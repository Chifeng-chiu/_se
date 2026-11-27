"""step5_mini_agent.py —— 把 Memory、RAG、多個工具與迴圈組成一個極簡 Agent。

這個檔案要驗證的核心概念
------------------------
Agent = LLM（大腦） + Tools（手腳） + Memory（記憶） + RAG（外部知識）
        + Harness（控制外殼） + 一個會根據環境回饋重複決策的 while 迴圈。

與前一步（step4）的差異
-----------------------
step4 已經有 tool calling 的來回，但它：
  - 每次問題都從空白 messages 開始，沒有記憶。
  - 只有三個工具，知識檢索沒有包成工具。
  - 只有 max_rounds 保險，沒有 token 預算、沒有清楚的步驟追蹤。
  - 工具錯誤只是回傳給模型，沒有把「錯誤 → 修正」當成主要教學場景。

step5 多了：
  1. `MiniAgent` 類別：保存跨問題的 messages，實現 Memory。
  2. `search_knowledge` 工具：把 step3 的檢索包成模型可呼叫的工具（RAG as a tool）。
  3. Harness 的 `while` 迴圈：每一步印出 `[Step n/max_steps]` 追蹤。
  4. `max_steps`、`max_turns`、`token_budget` 三層防呆。
  5. 複合任務：先讀一個不存在的檔案（觸發錯誤）→ 改用知識檢索 → 再計算 →
     最後統整。讓讀者看到 Agent 如何「連續呼叫 2 個以上工具」並從錯誤中修正。

執行
----
    python examples/step5_mini_agent.py
    python examples/step5_mini_agent.py --task simple
    python examples/step5_mini_agent.py --task rag
    python examples/step5_mini_agent.py --interactive
    python examples/step5_mini_agent.py --max-steps 2     # 故意觀察防呆

預期行為（複合任務）
--------------------
    [Step 1/8] LLM 決定呼叫 read_text_file  → 失敗（檔案不存在）
    [Step 2/8] LLM 改呼叫 search_knowledge    → 找到 max_steps 建議值
    [Step 3/8] LLM 呼叫 calculate             → 算出 40 秒
    [Step 4/8] LLM 不再呼叫工具               → [Final Answer]

模型與供應商不同時，步數與文字會略有差異，但「錯誤 → 修正 → 完成」的骨架不變。
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

# 讓 `python examples/step5_mini_agent.py` 與 `python -m examples.step5_mini_agent`
# 都能匯入同目錄的 step3 / step4。
sys.path.insert(0, str(Path(__file__).resolve().parent))

from common import (  # noqa: E402
    assistant_says,
    chat_completion,
    get_settings,
    info,
    make_client,
    preview,
    print_messages,
    print_settings,
    print_usage,
    run_cli,
    section,
    title,
    tool_result,
    trim_messages,
    usage_dict,
    user_says,
    warn,
)
from step3_rag import KNOWLEDGE_PATH, format_hits, load_chunks, retrieve  # noqa: E402
from step4_tool_calling import (  # noqa: E402
    TOOLS as BASE_TOOLS,
    calculate,
    get_current_time,
    read_text_file,
)

SYSTEM_PROMPT = (
    "你是一個極簡 Agent 的大腦，會透過工具與外部世界互動。\n"
    "規則：\n"
    "1. 需要即時資訊、計算或知識庫內容時，必須呼叫工具，不要憑空回答。\n"
    "2. 工具回傳以 ERROR 開頭時，請閱讀錯誤訊息，調整參數或改用其他工具；"
    "不要重複完全相同的失敗呼叫。\n"
    "3. 每次只做能推進任務的一步，完成後給出精簡的最終答案。\n"
    "4. 最終答案請用繁體中文，並說明你使用了哪些工具與資料來源。\n"
)

SEARCH_TOOL_SCHEMA = {
    "type": "function",
    "function": {
        "name": "search_knowledge",
        "description": (
            "在專案內的 data/knowledge.txt 知識庫中搜尋相關段落。"
            "當你需要課程概念、參數建議或設定說明時使用。"
        ),
        "parameters": {
            "type": "object",
            "properties": {
                "query": {
                    "type": "string",
                    "description": "搜尋關鍵字或問題，例如『max_steps 防呆 建議值』。",
                },
                "top_k": {
                    "type": "integer",
                    "description": "回傳前幾個段落，預設 3，上限 5。",
                },
            },
            "required": ["query"],
        },
    },
}

TOOL_SCHEMAS = [*BASE_TOOLS, SEARCH_TOOL_SCHEMA]

COMPOSITE_TASK = (
    "請完成以下複合任務，並且『實際呼叫工具』，不要憑空回答：\n"
    "1. 先呼叫 read_text_file 讀取 data/pricing.txt，"
    "看看裡面有沒有 max_steps 的設定建議。\n"
    "2. 如果該檔案不存在或沒有相關內容，改用 search_knowledge "
    "查詢「max_steps 防呆 建議值」。\n"
    "3. 取得建議值後，用 calculate 計算：每一步各一次 LLM 呼叫（平均 4 秒）"
    "與一次工具執行（平均 1 秒），跑滿該建議步數最多需要幾秒。\n"
    "4. 用 3 句以內的繁體中文總結，並標明每個數字來自哪個工具。"
)

SIMPLE_TASK = "現在台北時間是幾點？請使用工具確認，不要憑空回答。"

RAG_TASK = (
    "請使用 search_knowledge 查詢知識庫，"
    "用四個條列說明 RAG 的標準流程，並標註引用來源。"
)

TASKS = {
    "composite": COMPOSITE_TASK,
    "simple": SIMPLE_TASK,
    "rag": RAG_TASK,
}


# ---------------------------------------------------------------------------
# 工具註冊表（把 step3 的檢索包成一個工具）
# ---------------------------------------------------------------------------


def build_registry(chunks: list) -> dict:
    """建立工具名稱 → Python 函式的對照表。

    `search_knowledge` 用 closure 把 chunks 包起來，
    對模型而言它就是一個普通工具，對程式而言它就是 step3 的 retrieve()。
    """

    def search_knowledge(query: str, top_k: int = 3) -> str:
        if not chunks:
            raise FileNotFoundError(f"知識庫是空的或不存在：{KNOWLEDGE_PATH}")
        try:
            top_k = int(top_k)
        except (TypeError, ValueError):
            top_k = 3
        top_k = max(1, min(top_k, 5))

        hits = retrieve(query, chunks, top_k=top_k)
        return format_hits(hits, include_score=True, max_chars=1200)

    return {
        "get_current_time": get_current_time,
        "calculate": calculate,
        "read_text_file": read_text_file,
        "search_knowledge": search_knowledge,
    }


def execute_tool(name: str, arguments: dict, registry: dict) -> tuple[bool, str]:
    """執行工具並把任何例外轉成模型看得懂的字串。"""
    function = registry.get(name)
    if function is None:
        available = "、".join(sorted(registry))
        return False, f"ERROR: 未知工具 {name!r}。可用工具：{available}"

    if not isinstance(arguments, dict):
        return False, "ERROR: 工具參數必須是 JSON 物件。"

    try:
        return True, str(function(**arguments))
    except TypeError as exc:
        return False, f"ERROR: 參數不正確（{exc}）。請檢查欄位名稱與型別。"
    except Exception as exc:  # noqa: BLE001 - 工具錯誤是 Agent 的養分，不該讓程式崩潰
        return False, f"ERROR: {type(exc).__name__}: {exc}"


# ---------------------------------------------------------------------------
# MiniAgent：Harness + Memory + Tools
# ---------------------------------------------------------------------------


class MiniAgent:
    """一個刻意寫得很小、但五臟俱全的 Agent。"""

    def __init__(
        self,
        client,
        settings,
        chunks: list,
        *,
        max_steps: int = 8,
        max_turns: int = 6,
        token_budget: int = 20_000,
        debug: bool = False,
    ) -> None:
        self.client = client
        self.settings = settings
        self.max_steps = max(1, max_steps)
        self.max_turns = max(1, max_turns)
        self.token_budget = max(1_000, token_budget)
        self.debug = debug

        self.registry = build_registry(chunks)
        self.messages: list[dict] = [{"role": "system", "content": SYSTEM_PROMPT}]
        self.total_tokens = 0
        self.last_steps = 0

    # -- 記憶 ---------------------------------------------------------------

    def reset(self) -> None:
        """清空對話記憶，但保留 system prompt。"""
        self.messages = [{"role": "system", "content": SYSTEM_PROMPT}]
        self.total_tokens = 0
        self.last_steps = 0

    def _payload(self) -> list[dict]:
        """真正要送給 API 的訊息。

        self.messages 保留完整歷史；這裡只取最近 max_turns 輪，
        這樣記憶可以很長，但不會每次都把整本歷史送去燒 token。
        """
        return trim_messages(self.messages, max_turns=self.max_turns, notify=True)

    # -- 主迴圈 -------------------------------------------------------------

    def run(self, task: str) -> str:
        """Harness 的核心：思考 → 呼叫工具 → 讀結果 → 再思考。"""
        user_says(task)
        self.messages.append({"role": "user", "content": task})
        self.last_steps = 0

        for step in range(1, self.max_steps + 1):
            self.last_steps = step
            payload = self._payload()

            print()
            print(f"[Step {step}/{self.max_steps}] 送出 {len(payload)} 則訊息，等待 LLM 決定下一步…")
            if self.debug:
                print_messages(payload, limit=90)

            response = chat_completion(
                self.client,
                self.settings,
                payload,
                tools=TOOL_SCHEMAS,
                temperature=0,
            )

            usage = usage_dict(response)
            step_tokens = usage.get("total_tokens", 0)
            self.total_tokens += step_tokens
            print_usage(response)
            print(
                f"  [Harness] Token 累計：{self.total_tokens:,} / {self.token_budget:,}"
            )

            message = response.choices[0].message

            # 先把 assistant 這一則寫回完整歷史。
            assistant_entry: dict = {"role": "assistant", "content": message.content or ""}
            if message.tool_calls:
                assistant_entry["tool_calls"] = [
                    item.model_dump() for item in message.tool_calls
                ]
            self.messages.append(assistant_entry)

            # 沒有工具呼叫 → 這就是最終答案。
            if not message.tool_calls:
                answer = (message.content or "").strip()
                print()
                print("[Final Answer]")
                print(answer if answer else "（模型沒有回傳文字）")
                print()
                print(
                    f"[Harness] 任務結束：共 {step} 步、{self.total_tokens:,} tokens。"
                )
                return answer

            # 有工具呼叫 → 由 Harness 代為執行。
            names = [item.function.name for item in message.tool_calls]
            print(
                f"[Step {step}/{self.max_steps}] LLM 決定呼叫 "
                f"{len(names)} 個工具：{', '.join(names)}"
            )

            for item in message.tool_calls:
                name = item.function.name
                raw_arguments = item.function.arguments or "{}"

                print(f"  [Harness] 執行 {name}({preview(raw_arguments, 140)})")

                try:
                    arguments = json.loads(raw_arguments)
                except json.JSONDecodeError as exc:
                    success, result = False, f"ERROR: 參數不是合法 JSON（{exc}）"
                else:
                    success, result = execute_tool(name, arguments, self.registry)

                tool_result(name, result, success=success)
                self.messages.append(
                    {
                        "role": "tool",
                        "tool_call_id": item.id,
                        "content": result,
                    }
                )

            # token 預算防呆：超過就停，不讓它把錢燒完。
            if self.total_tokens >= self.token_budget:
                print()
                warn(
                    f"已達 token 預算 {self.token_budget:,}，Harness 強制停止。"
                )
                return "（已達 token 預算上限，任務未完成）"

        # for 迴圈跑完還沒 return，代表 max_steps 用盡。
        print()
        warn(f"已達 max_steps={self.max_steps}，Harness 強制停止。")
        info("這是防呆，不是失敗：與其讓 Agent 無限迴圈，不如帶著目前狀態停下。")
        info("可以調高 --max-steps，或把任務拆成更小的步驟。")
        return "（已達最大步數，任務未完成）"


# ---------------------------------------------------------------------------
# 互動模式
# ---------------------------------------------------------------------------


def interactive_loop(agent: MiniAgent) -> None:
    section("互動模式")
    info("直接輸入任務。Agent 會保留跨任務的記憶。")
    info("指令：/memory 查看記憶、/reset 清空、/exit 離開。")

    while True:
        try:
            line = input("\n你 > ").strip()
        except (EOFError, KeyboardInterrupt):
            print()
            break

        if not line:
            continue
        if line in {"/exit", "/quit"}:
            break
        if line == "/reset":
            agent.reset()
            info("記憶與 token 計數已清空。")
            continue
        if line == "/memory":
            print_messages(agent.messages, limit=90)
            continue

        try:
            agent.run(line)
        except Exception as exc:  # noqa: BLE001 - 互動模式不該因單次失敗而整個結束
            warn(f"這次任務失敗：{type(exc).__name__}: {exc}")
            info("你可以修正 .env 或換個問法再試。")

    info("互動模式結束。")


# ---------------------------------------------------------------------------
# 主程式
# ---------------------------------------------------------------------------


def main() -> None:
    parser = argparse.ArgumentParser(description="Step 5：極簡 Agent（Harness + Memory + RAG + Tools）")
    parser.add_argument(
        "--task",
        choices=sorted(TASKS),
        default="composite",
        help="要執行的預設任務（預設 composite）",
    )
    parser.add_argument("--max-steps", type=int, default=8, help="Agent 迴圈上限（預設 8）")
    parser.add_argument("--max-turns", type=int, default=6, help="記憶最多保留幾輪（預設 6）")
    parser.add_argument(
        "--token-budget", type=int, default=20_000, help="單一任務 token 預算（預設 20000）"
    )
    parser.add_argument("--interactive", action="store_true", help="進入互動模式")
    parser.add_argument("--debug", action="store_true", help="印出每次送出的完整訊息")
    args = parser.parse_args()

    settings = get_settings()
    client = make_client(settings)

    title("Step 5：Mini Agent —— 會記憶、會查資料、會用工具、會修正")
    print_settings(settings)

    if not KNOWLEDGE_PATH.exists():
        raise FileNotFoundError(f"找不到知識庫：{KNOWLEDGE_PATH}")

    chunks = load_chunks(KNOWLEDGE_PATH)
    info(f"知識庫：{len(chunks)} 個段落（{KNOWLEDGE_PATH.name}）")
    info("工具：" + "、".join(sorted(build_registry(chunks))))
    info(
        f"防呆：max_steps={args.max_steps}, max_turns={args.max_turns}, "
        f"token_budget={args.token_budget:,}"
    )

    agent = MiniAgent(
        client,
        settings,
        chunks,
        max_steps=args.max_steps,
        max_turns=args.max_turns,
        token_budget=args.token_budget,
        debug=args.debug,
    )

    if args.interactive:
        interactive_loop(agent)
        return

    task = TASKS[args.task]
    section(f"任務類型：{args.task}")
    agent.run(task)

    section("觀察重點")
    info("1. 每一步都是『LLM 決定 → Harness 執行 → 結果回饋』的循環。")
    info("2. 第一次讀檔失敗不是 bug，而是刻意設計的錯誤回饋場景。")
    info("3. 模型看到 ERROR 後改用 search_knowledge，這就是自我修正。")
    info("4. max_steps 與 token_budget 是防止 Agent 暴走的兩道煞車。")
    info("5. 想觀察煞車，執行：python examples/step5_mini_agent.py --max-steps 2")


if __name__ == "__main__":
    run_cli(main)
