"""step4_tool_calling.py —— 讓 LLM 透過 JSON Schema「要求」外層程式執行工具。

最重要的一句話
--------------
**LLM 本身不會執行程式。**

它只會根據你給的工具描述，回傳一段 `tool_calls` JSON，例如：

    {"name": "calculate", "arguments": "{\\"expression\\": \\"128*7+36\\"}"}

真正解析參數、呼叫 Python 函式、把結果變成字串的，是這支檔案裡的
`execute_tool()` 與 `run_tool_loop()`。模型從頭到尾都只是「產生文字」。

一次完整來回
------------
1. 呼叫端在 request 附上 `tools`（JSON Schema）。
2. 模型回傳 `finish_reason="tool_calls"` 與 `tool_calls` 陣列。
3. 外層程式逐一執行，收集結果。
4. 外層程式新增 `role="tool"` 訊息，帶上 `tool_call_id`。
5. 再呼叫一次模型；模型根據結果決定下一個工具，或給出最終答案。

與前一步的差異
--------------
step3 只把「檢索到的文字」塞進 Prompt，模型仍然只能被動閱讀。
step4 多了一個 `tools` 參數與一個執行迴圈，模型開始能「要求」外部動作。
但 step4 還沒有人工智慧式的自主規劃，只是把單一問題的工具來回跑完；
step5 才會把 Memory、RAG、多工具與 max_steps 組成真正的 Agent。

執行
----
    python examples/step4_tool_calling.py
"""

from __future__ import annotations

import argparse
import ast
import json
from datetime import datetime, timedelta, timezone as dt_timezone

from common import (
    DATA_DIR,
    PROJECT_ROOT,
    assistant_says,
    chat_completion,
    get_settings,
    info,
    make_client,
    print_settings,
    print_usage,
    run_cli,
    section,
    title,
    tool_call,
    tool_result,
    usage_dict,
    warn,
)

try:  # Python 3.9+ 內建；Windows 若缺少 tzdata 會走到固定偏移的備援。
    from zoneinfo import ZoneInfo
except ImportError:  # pragma: no cover
    ZoneInfo = None  # type: ignore[assignment]

SYSTEM_PROMPT = (
    "你是一個會使用工具的繁體中文助理。"
    "你沒有即時資訊，也不會心算。凡是涉及現在時間、算術計算、檔案內容，"
    "都必須呼叫對應工具，不要憑空回答。"
    "工具回傳錯誤時，請閱讀錯誤訊息並調整，不要假裝成功。"
)

# ---------------------------------------------------------------------------
# 工具 1：查詢目前時間
# ---------------------------------------------------------------------------

_WEEKDAYS = ["星期一", "星期二", "星期三", "星期四", "星期五", "星期六", "星期日"]

# Windows 的 zoneinfo 可能沒有系統時區資料庫；這些是教材會用到的固定偏移備援。
_FALLBACK_OFFSETS = {
    "UTC": 0,
    "Asia/Taipei": 8,
    "Asia/Tokyo": 9,
    "Asia/Shanghai": 8,
    "America/New_York": -5,
    "Europe/London": 0,
}


def get_current_time(timezone: str = "Asia/Taipei") -> str:
    """回傳指定時區的目前時間。

    正式專案應安裝 tzdata 並完全依賴 zoneinfo；這裡為了零依賴，
    在找不到時區資料時退回固定 UTC 偏移，並在輸出中標示。
    """
    tz_name = timezone or "Asia/Taipei"

    if ZoneInfo is not None:
        try:
            tz = ZoneInfo(tz_name)
            now = datetime.now(tz)
            label = tz_name
            return f"{now:%Y-%m-%d %H:%M:%S} {label}（{_WEEKDAYS[now.weekday()]}）"
        except Exception:  # noqa: BLE001 - 找不到時區就往下走備援
            pass

    hours = _FALLBACK_OFFSETS.get(tz_name)
    if hours is None:
        available = "、".join(sorted(_FALLBACK_OFFSETS))
        raise ValueError(f"不支援的時區：{tz_name}。可用時區：{available}")

    now = datetime.now(dt_timezone.utc).astimezone(dt_timezone(timedelta(hours=hours)))
    label = f"{tz_name}（固定 UTC{hours:+d} 偏移）"
    return f"{now:%Y-%m-%d %H:%M:%S} {label}（{_WEEKDAYS[now.weekday()]}）"


# ---------------------------------------------------------------------------
# 工具 2：安全計算機（用 AST 白名單，不呼叫 eval）
# ---------------------------------------------------------------------------

_ALLOWED_BINOPS = (
    ast.Add,
    ast.Sub,
    ast.Mult,
    ast.Div,
    ast.FloorDiv,
    ast.Mod,
    ast.Pow,
)


def _eval_node(node: ast.AST) -> float | int:
    """遞迴計算 AST，只允許數字、加減乘除、次方與正負號。"""
    if isinstance(node, ast.Expression):
        return _eval_node(node.body)

    if isinstance(node, ast.Constant):
        if isinstance(node.value, bool) or not isinstance(node.value, (int, float)):
            raise ValueError("只接受數字常數")
        return node.value

    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub)):
        value = _eval_node(node.operand)
        return value if isinstance(node.op, ast.UAdd) else -value

    if isinstance(node, ast.BinOp) and isinstance(node.op, _ALLOWED_BINOPS):
        left = _eval_node(node.left)
        right = _eval_node(node.right)

        if isinstance(node.op, ast.Pow):
            if abs(right) > 50:
                raise ValueError("指數過大（上限 50）")
            if abs(left) > 1_000_000:
                raise ValueError("底數過大（上限 1,000,000）")

        if isinstance(node.op, (ast.Div, ast.FloorDiv, ast.Mod)) and right == 0:
            raise ZeroDivisionError("除數不能為 0")

        if isinstance(node.op, ast.Add):
            return left + right
        if isinstance(node.op, ast.Sub):
            return left - right
        if isinstance(node.op, ast.Mult):
            return left * right
        if isinstance(node.op, ast.Div):
            return left / right
        if isinstance(node.op, ast.FloorDiv):
            return left // right
        if isinstance(node.op, ast.Mod):
            return left % right
        if isinstance(node.op, ast.Pow):
            return left**right

    raise ValueError(f"不支援的語法：{type(node).__name__}")


def calculate(expression: str) -> str:
    """計算四則運算表達式，回傳字串結果。"""
    expression = (expression or "").strip()
    if not expression:
        raise ValueError("expression 不能是空字串")
    if len(expression) > 200:
        raise ValueError("expression 過長（上限 200 字元）")

    tree = ast.parse(expression, mode="eval")
    value = _eval_node(tree)

    if isinstance(value, float) and value.is_integer():
        value = int(value)
    return str(value)


# ---------------------------------------------------------------------------
# 工具 3：唯讀檔案（限制在 data/ 目錄內）
# ---------------------------------------------------------------------------


def read_text_file(path: str, max_chars: int = 4000) -> str:
    """讀取 data/ 目錄下的文字檔。

    安全性：
      - 只允許 data/ 目錄，避免模型讀到 .env 或系統檔案。
      - 限制回傳長度，避免一次把大量內容塞進 context。
    """
    if not path:
        raise ValueError("path 不能是空字串")

    try:
        max_chars = int(max_chars)
    except (TypeError, ValueError):
        max_chars = 4000
    max_chars = max(200, min(max_chars, 8000))

    target = (PROJECT_ROOT / path).resolve()
    data_root = DATA_DIR.resolve()

    if not target.is_relative_to(data_root):
        raise PermissionError(f"只能讀取 data/ 目錄下的檔案，拒絕存取：{path}")

    if not target.exists():
        available = "、".join(sorted(p.name for p in DATA_DIR.glob("*") if p.is_file()))
        raise FileNotFoundError(
            f"找不到檔案：{path}。data/ 目前可用檔案：{available or '（空）'}"
        )

    text = target.read_text(encoding="utf-8")
    if len(text) > max_chars:
        return text[:max_chars] + f"\n\n（內容過長，只顯示前 {max_chars} 字元）"
    return text


# ---------------------------------------------------------------------------
# 工具註冊表與 JSON Schema
# ---------------------------------------------------------------------------

TOOL_REGISTRY = {
    "get_current_time": get_current_time,
    "calculate": calculate,
    "read_text_file": read_text_file,
}

TOOLS = [
    {
        "type": "function",
        "function": {
            "name": "get_current_time",
            "description": "查詢指定時區的目前日期與時間。當使用者問『現在幾點』時使用。",
            "parameters": {
                "type": "object",
                "properties": {
                    "timezone": {
                        "type": "string",
                        "description": "IANA 時區名稱，例如 Asia/Taipei、UTC、Asia/Tokyo。預設 Asia/Taipei。",
                    }
                },
                "required": [],
            },
        },
    },
    {
        "type": "function",
        "function": {
            "name": "calculate",
            "description": "計算數學四則運算表達式，支援 + - * / // % ** 與括號。",
            "parameters": {
                "type": "object",
                "properties": {
                    "expression": {
                        "type": "string",
                        "description": "要計算的表達式，例如 (128*7+36)/4。只能包含數字與運算子。",
                    }
                },
                "required": ["expression"],
            },
        },
    },
    {
        "type": "function",
        "function": {
            "name": "read_text_file",
            "description": "讀取 data/ 目錄下的 UTF-8 文字檔。檔案不存在時會回傳錯誤訊息與可用檔案清單。",
            "parameters": {
                "type": "object",
                "properties": {
                    "path": {
                        "type": "string",
                        "description": "相對於專案根目錄的路徑，例如 data/knowledge.txt。",
                    },
                    "max_chars": {
                        "type": "integer",
                        "description": "最多回傳幾個字元，預設 4000，上限 8000。",
                    },
                },
                "required": ["path"],
            },
        },
    },
]


def execute_tool(name: str, arguments: dict) -> tuple[bool, str]:
    """執行工具，回傳 (是否成功, 給模型看的結果字串)。

    這裡刻意「不把例外往外丟」，而是把錯誤轉成字串。
    因為錯誤訊息本身就是模型下一步的重要輸入：它會看到
    「除數不能為 0」或「找不到檔案，可用檔案有…」，再決定怎麼修正。
    """
    function = TOOL_REGISTRY.get(name)
    if function is None:
        available = "、".join(sorted(TOOL_REGISTRY))
        return False, f"ERROR: 未知工具 {name!r}。可用工具：{available}"

    if not isinstance(arguments, dict):
        return False, "ERROR: 工具參數必須是 JSON 物件（dict）。"

    try:
        result = function(**arguments)
        return True, str(result)
    except TypeError as exc:
        return False, f"ERROR: 參數不正確（{exc}）。請檢查 JSON Schema 的欄位名稱與型別。"
    except Exception as exc:  # noqa: BLE001 - 工具錯誤要回饋給模型，而不是中斷程式
        return False, f"ERROR: {type(exc).__name__}: {exc}"


# ---------------------------------------------------------------------------
# 工具呼叫迴圈
# ---------------------------------------------------------------------------


def run_tool_loop(
    client,
    settings,
    question: str,
    *,
    max_rounds: int = 6,
) -> str:
    """送出問題，直到模型不再要求呼叫工具為止。"""
    messages: list[dict] = [
        {"role": "system", "content": SYSTEM_PROMPT},
        {"role": "user", "content": question},
    ]
    total_tokens = 0

    section(f"問題：{question}")

    for round_no in range(1, max_rounds + 1):
        print(f"\n--- Round {round_no}/{max_rounds} ---")
        print(f"  [Harness] 送出 {len(messages)} 則訊息給 LLM")

        response = chat_completion(
            client,
            settings,
            messages,
            tools=TOOLS,
            temperature=0,
        )
        usage = usage_dict(response)
        total_tokens += usage.get("total_tokens", 0)
        print_usage(response)

        message = response.choices[0].message

        # 先把 assistant 這一則存進 messages。
        # 注意：有 tool_calls 時，content 可能是 None；為了相容各家端點，
        # 這裡一律補成空字串，並把 tool_calls 轉成純 dict。
        assistant_entry: dict = {"role": "assistant", "content": message.content or ""}
        if message.tool_calls:
            assistant_entry["tool_calls"] = [
                tool_call.model_dump() for tool_call in message.tool_calls
            ]
        messages.append(assistant_entry)

        # 沒有 tool_calls，代表模型要直接回答。
        if not message.tool_calls:
            answer = message.content or ""
            assistant_says(answer)
            print(f"  [Harness] 本題總 token：{total_tokens}")
            return answer

        # 有 tool_calls：把模型「要求」的內容原封不動印出來，證明它只是 JSON。
        print("  [LLM 回傳的 tool_calls]")
        print(
            json.dumps(
                [tool_call.model_dump() for tool_call in message.tool_calls],
                ensure_ascii=False,
                indent=2,
            )
        )

        for tool_call_item in message.tool_calls:
            name = tool_call_item.function.name
            raw_arguments = tool_call_item.function.arguments or "{}"
            tool_call(name, raw_arguments)

            try:
                arguments = json.loads(raw_arguments)
            except json.JSONDecodeError as exc:
                success, result = False, f"ERROR: 工具參數不是合法 JSON（{exc}）"
            else:
                success, result = execute_tool(name, arguments)

            tool_result(name, result, success=success)
            messages.append(
                {
                    "role": "tool",
                    "tool_call_id": tool_call_item.id,
                    "content": result,
                }
            )

    warn(f"已達 max_rounds={max_rounds}，模型仍未給出最終答案，強制停止。")
    return "（已達工具呼叫回合上限，任務未完成）"


def main() -> None:
    parser = argparse.ArgumentParser(description="Step 4：Tool Calling 工具呼叫")
    parser.add_argument("--max-rounds", type=int, default=6, help="單一問題最多幾次工具來回")
    args = parser.parse_args()

    settings = get_settings()
    client = make_client(settings)

    title("Step 4：Tool Calling —— LLM 只出張嘴，外層程式才動手")
    print_settings(settings)
    info("本檔提供三個工具：")
    for tool in TOOLS:
        function = tool["function"]
        info(f"  - {function['name']}: {function['description']}")

    questions = [
        (
            "時間 + 計算（同一輪可能要求兩個工具）",
            "現在台北時間是幾點？另外幫我算 (128 * 7 + 36) / 4 是多少。",
        ),
        (
            "讀檔（把檔案內容當成工具結果）",
            "請讀取 data/knowledge.txt，然後用一句話說明 Tool Calling 的核心概念。",
        ),
        (
            "錯誤回饋（工具會回傳 ERROR，觀察模型怎麼處理）",
            "請呼叫 calculate 工具計算 1/0，並把工具回傳的錯誤訊息告訴我。",
        ),
    ]

    for label, question in questions:
        print()
        print("=" * 78)
        print(f"  測試案例：{label}")
        print("=" * 78)
        run_tool_loop(client, settings, question, max_rounds=args.max_rounds)

    section("完成")
    info("請回頭看每個案例的 tool_calls JSON：模型從頭到尾沒有執行任何程式。")
    info("真正呼叫 calculate / read_text_file 的，是 execute_tool()。")
    info("下一步（step5）會把這個迴圈加上 Memory、RAG 與 max_steps，組成 Agent。")


if __name__ == "__main__":
    run_cli(main)
