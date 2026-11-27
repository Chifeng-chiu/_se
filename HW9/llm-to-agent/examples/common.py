"""common.py —— 所有範例共用的基礎設施。

這一支檔案刻意保持「薄」，只做四件事：

1. 讀取專案根目錄的 `.env`（OPENAI_BASE_URL / OPENAI_API_KEY / OPENAI_MODEL）。
2. 建立 OpenAI client，讓雲端服務與本地 Ollama 走同一條程式路徑。
3. 終端機排版：標題、角色發言、工具事件、token 用量。
4. 幾個與 Agent 無關的小工具：估算 token、截斷訊息、統一的錯誤提示。

它「不含」任何 Agent 邏輯。記憶、檢索、工具執行、迴圈控制，
全部留在 step1 ~ step5 裡，讓讀者一眼看見每一個運作細節。

執行環境：Python 3.10 以上（本專案以 3.14 測試）。
"""

from __future__ import annotations

import json
import os
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Callable, Sequence

# ---------------------------------------------------------------------------
# 路徑與相依套件
# ---------------------------------------------------------------------------

PROJECT_ROOT = Path(__file__).resolve().parent.parent
DATA_DIR = PROJECT_ROOT / "data"
ENV_FILE = PROJECT_ROOT / ".env"


def _force_utf8_stdio() -> None:
    """Windows 的預設主控台編碼有時是 cp950，會讓中文輸出變亂碼。

    這裡把 stdout/stderr 切成 UTF-8；現代 Windows Terminal 與 VS Code
    都能正確顯示。若你的環境不支援，可忽略這個錯誤。
    """
    for stream in (sys.stdout, sys.stderr):
        try:
            stream.reconfigure(encoding="utf-8")
        except (AttributeError, ValueError, OSError):
            pass


_force_utf8_stdio()

try:
    from dotenv import load_dotenv
except ImportError as exc:  # pragma: no cover - 只在環境沒裝套件時觸發
    raise SystemExit(
        "找不到 python-dotenv。\n"
        "請先在專案根目錄執行：\n"
        "  python -m pip install -r requirements.txt"
    ) from exc

try:
    from openai import OpenAI
except ImportError as exc:  # pragma: no cover
    raise SystemExit(
        "找不到 openai 套件。\n"
        "請先在專案根目錄執行：\n"
        "  python -m pip install -r requirements.txt"
    ) from exc

# ---------------------------------------------------------------------------
# 終端機顏色與排版
# ---------------------------------------------------------------------------

WIDTH = 78
USE_COLOR = sys.stdout.isatty() and os.getenv("NO_COLOR") is None

# Windows 10 以後的終端機預設多半支援 ANSI，但部分環境需要先開啟 VT 模式。
if os.name == "nt" and USE_COLOR:
    os.system("")

_COLORS = {
    "dim": "\033[2m",
    "cyan": "\033[36m",
    "green": "\033[32m",
    "yellow": "\033[33m",
    "red": "\033[31m",
    "magenta": "\033[35m",
    "blue": "\033[34m",
}


def paint(text: Any, color: str = "", bold: bool = False) -> str:
    """回傳帶有 ANSI 色彩的字串；不支援色彩時原樣回傳。"""
    text = str(text)
    if not USE_COLOR:
        return text
    prefix = ""
    if bold:
        prefix += "\033[1m"
    if color:
        prefix += _COLORS.get(color, "")
    return f"{prefix}{text}\033[0m" if prefix else text


def hr(char: str = "─", width: int = WIDTH) -> None:
    print(paint(char * width, "dim"))


def title(text: str) -> None:
    print()
    hr("═")
    print(paint(f"  {text}", "cyan", bold=True))
    hr("═")


def section(text: str) -> None:
    print()
    print(paint(f"▌ {text}", "magenta", bold=True))
    hr()


def info(text: str) -> None:
    print(f"  {text}")


def ok(text: str) -> None:
    print(f"  {paint('[OK]', 'green', bold=True)} {text}")


def warn(text: str) -> None:
    print(f"  {paint('[注意]', 'yellow', bold=True)} {text}")


def error(text: str) -> None:
    print(f"  {paint('[錯誤]', 'red', bold=True)} {text}")


def user_says(text: str) -> None:
    print()
    print(paint("[使用者]", "blue", bold=True) + f" {text}")


def assistant_says(text: str) -> None:
    print()
    print(paint("[助理]", "green", bold=True))
    print(text if text else "（空回應）")


def tool_call(name: str, arguments: Any) -> None:
    if not isinstance(arguments, str):
        arguments = json.dumps(arguments, ensure_ascii=False)
    print(paint(f"  [Tool Call] {name}({arguments})", "yellow"))


def tool_result(name: str, content: str, success: bool = True, limit: int = 220) -> None:
    tag = "成功" if success else "失敗"
    color = "green" if success else "red"
    print(paint(f"  [Tool Result/{tag}] {name}: {preview(content, limit)}", color))


def preview(text: Any, limit: int = 160) -> str:
    """把多行文字壓成單行，過長就截斷，方便放在終端機 log 裡。"""
    flat = " ".join(str(text).split())
    if len(flat) <= limit:
        return flat
    return flat[:limit] + "…"


def print_rule(label: str = "") -> None:
    if label:
        print(paint(f"--- {label} " + "-" * max(0, WIDTH - len(label) - 5), "dim"))
    else:
        hr()


# ---------------------------------------------------------------------------
# 設定與 client
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Settings:
    """從 .env 讀出來的三個核心設定。"""

    base_url: str
    api_key: str
    model: str
    temperature: float = 0.0
    is_local: bool = False

    @property
    def masked_key(self) -> str:
        if len(self.api_key) <= 8:
            return "***"
        return f"{self.api_key[:4]}...{self.api_key[-4:]}"


def _die_missing_config(missing: list[str]) -> None:
    """缺少設定時，給出可以直接照做的中文指示，而不是丟一整段 traceback。"""
    lines = [
        "",
        "=" * WIDTH,
        "  尚未完成環境設定，無法呼叫模型。",
        "=" * WIDTH,
        f"  缺少的變數：{', '.join(missing)}",
        f"  預期檔案：{ENV_FILE}",
        "",
        "  請執行以下步驟：",
        "    1. 複製範本：Copy-Item .env.example .env   （macOS/Linux 用 cp）",
        "    2. 打開 .env，填入 OPENAI_BASE_URL、OPENAI_API_KEY、OPENAI_MODEL",
        "    3. 若使用本地 Ollama，BASE_URL 可設為 http://localhost:11434/v1",
        "    4. 重新執行本程式",
        "",
        "  提醒：.env 含金鑰，請勿提交到版本控制。",
        "=" * WIDTH,
        "",
    ]
    raise SystemExit("\n".join(lines))


def get_settings() -> Settings:
    """讀取 .env 並驗證三個必要變數。

    - 本地端點（localhost / 127.0.0.1）允許 API key 留空，會自動補上 "ollama"。
    - 雲端端點若缺 key，直接給出友善的中文指示並結束。
    """
    load_dotenv(ENV_FILE)

    base_url = (os.getenv("OPENAI_BASE_URL") or "").strip()
    api_key = (os.getenv("OPENAI_API_KEY") or "").strip()
    model = (os.getenv("OPENAI_MODEL") or "").strip()

    if not base_url:
        base_url = "https://api.openai.com/v1"

    is_local = any(host in base_url for host in ("localhost", "127.0.0.1", "0.0.0.0"))

    missing: list[str] = []
    if not model:
        missing.append("OPENAI_MODEL")
    if not api_key and not is_local:
        missing.append("OPENAI_API_KEY")
    if missing:
        _die_missing_config(missing)

    if not api_key and is_local:
        api_key = "ollama"
        warn("偵測到本地端點且未設定 API key，已自動使用 'ollama' 作為佔位字串。")

    temperature_raw = (os.getenv("OPENAI_TEMPERATURE") or "0").strip()
    try:
        temperature = float(temperature_raw)
    except ValueError:
        temperature = 0.0

    return Settings(
        base_url=base_url,
        api_key=api_key,
        model=model,
        temperature=temperature,
        is_local=is_local,
    )


def make_client(settings: Settings) -> OpenAI:
    """建立官方 SDK 的 client。

    `base_url` 是唯一需要改的開關：
      - OpenAI：https://api.openai.com/v1
      - Gemini 相容端點：https://generativelanguage.googleapis.com/v1beta/openai/
      - Ollama：http://localhost:11434/v1
    """
    timeout = 180.0 if settings.is_local else 90.0
    return OpenAI(
        base_url=settings.base_url,
        api_key=settings.api_key,
        timeout=timeout,
        max_retries=1,
    )


def print_settings(settings: Settings) -> None:
    info(f"Base URL : {settings.base_url}")
    info(f"Model    : {settings.model}")
    info(f"API Key  : {settings.masked_key}")
    if settings.is_local:
        info("模式     : 本地端點（資料不會離開你的電腦）")


# ---------------------------------------------------------------------------
# 呼叫模型
# ---------------------------------------------------------------------------


def chat_completion(
    client: OpenAI,
    settings: Settings,
    messages: Sequence[dict],
    *,
    tools: Sequence[dict] | None = None,
    temperature: float | None = None,
    tool_choice: str = "auto",
) -> Any:
    """包一層 chat.completions.create，順便集中處理 tools 參數。

    回傳的是 openai SDK 的 ChatCompletion 物件，保留原始結構，
    讓各步驟可以自行檢查 finish_reason、tool_calls 與 usage。
    """
    kwargs: dict[str, Any] = {
        "model": settings.model,
        "messages": list(messages),
        "temperature": settings.temperature if temperature is None else temperature,
    }
    if tools:
        kwargs["tools"] = list(tools)
        kwargs["tool_choice"] = tool_choice
    return client.chat.completions.create(**kwargs)


def usage_dict(response: Any) -> dict[str, int]:
    usage = getattr(response, "usage", None)
    if usage is None:
        return {}
    return {
        "prompt_tokens": int(getattr(usage, "prompt_tokens", 0) or 0),
        "completion_tokens": int(getattr(usage, "completion_tokens", 0) or 0),
        "total_tokens": int(getattr(usage, "total_tokens", 0) or 0),
    }


def print_usage(response: Any, prefix: str = "[Usage]") -> None:
    usage = usage_dict(response)
    if not usage:
        print(paint(f"  {prefix} 此端點未回傳 token 用量。", "dim"))
        return
    print(
        paint(
            f"  {prefix} prompt={usage['prompt_tokens']}, "
            f"completion={usage['completion_tokens']}, "
            f"total={usage['total_tokens']}",
            "dim",
        )
    )


# ---------------------------------------------------------------------------
# 訊息陣列的小工具
# ---------------------------------------------------------------------------


def approx_tokens(text: str) -> int:
    """粗略估算 token 數，只用來教學與顯示，不是精確的 tokenizer。

    經驗法則：
      - 中文：1 個字大約 1 個 token（實際依模型而異）。
      - 英文：4 個字元大約 1 個 token。
    """
    if not text:
        return 0
    cjk = sum(1 for ch in text if "\u4e00" <= ch <= "\u9fff")
    other = len(text) - cjk
    return cjk + max(1, other // 4) if other else cjk


def approx_messages_tokens(messages: Sequence[dict]) -> int:
    total = 0
    for message in messages:
        total += 4  # 每則訊息的角色與分隔符粗略成本
        content = message.get("content")
        if isinstance(content, str):
            total += approx_tokens(content)
        if message.get("tool_calls"):
            total += approx_tokens(json.dumps(message["tool_calls"], ensure_ascii=False))
    return total


def trim_messages(
    messages: Sequence[dict],
    max_turns: int,
    *,
    notify: bool = True,
) -> list[dict]:
    """以「輪（turn）」為單位做滑動視窗，回傳要送給 API 的新陣列。

    一輪的定義：從一則 user 訊息開始，到下一則 user 訊息之前的所有訊息。
    這樣可以確保 assistant 的 tool_calls 與後續的 tool 結果不會被拆散，
    否則 API 會抱怨 tool_call_id 對不上。

    `notify=True` 時會插入一則 system 提示，讓模型知道前面被截斷了。
    """
    if max_turns <= 0:
        return list(messages)

    system_messages = [m for m in messages if m.get("role") == "system"]
    rest = [m for m in messages if m.get("role") != "system"]

    turns: list[list[dict]] = []
    for message in rest:
        if message.get("role") == "user" or not turns:
            turns.append([message])
        else:
            turns[-1].append(message)

    kept = turns[-max_turns:]
    dropped = len(turns) - len(kept)

    result: list[dict] = list(system_messages)
    if dropped and notify:
        result.append(
            {
                "role": "system",
                "content": (
                    f"（系統提示：較早的 {dropped} 輪對話已被滑動視窗截斷，"
                    "你現在看不到那些內容。若使用者問到被截斷的資訊，請誠實說明你不知道。）"
                ),
            }
        )
    for turn in kept:
        result.extend(turn)
    return result


def print_messages(messages: Sequence[dict], limit: int = 70) -> None:
    """以緊湊格式印出訊息陣列，方便觀察記憶內容。"""
    print(paint(f"  [Messages] 共 {len(messages)} 則", "dim"))
    for index, message in enumerate(messages, start=1):
        role = message.get("role", "?")
        content = message.get("content")
        if content is None and message.get("tool_calls"):
            content = f"<tool_calls x{len(message['tool_calls'])}>"
        if content is None:
            content = ""
        print(f"    {index:02d}. {role:<9} | {preview(content, limit)}")


# ---------------------------------------------------------------------------
# 錯誤提示
# ---------------------------------------------------------------------------


def explain_api_error(exc: Exception, settings: Settings | None = None) -> None:
    """把常見的 API 錯誤翻譯成「你可以怎麼做」。"""
    print()
    hr("═")
    print(paint("  執行失敗，以下是排查方向", "red", bold=True))
    hr("═")

    status = getattr(exc, "status_code", None)
    text = str(exc)
    lowered = text.lower()

    if status == 401 or "invalid_api_key" in lowered or "unauthorized" in lowered:
        error("金鑰驗證失敗（401）。")
        info("請檢查 .env 的 OPENAI_API_KEY 是否正確、是否過期。")
        info("若用 Ollama，key 可填任意非空字串，例如 ollama。")
    elif status == 404 or "model_not_found" in lowered or "not found" in lowered:
        error("找不到端點或模型（404）。")
        info("請檢查 OPENAI_MODEL 名稱，以及 OPENAI_BASE_URL 是否包含正確的 /v1 路徑。")
        info("Gemini 相容端點結尾是 /v1beta/openai/，不是 /v1。")
    elif status == 429 or "rate limit" in lowered:
        error("被限流（429）。")
        info("請稍候再試，或降低請求頻率、縮短上下文。")
    elif status == 400 and "tool" in lowered:
        error("模型或端點不支援 tools 參數（400）。")
        info("請換成支援 tool calling 的模型，或先執行 step1~step3 確認基本連線。")
    elif "connection" in lowered or "connect" in lowered or "refused" in lowered:
        error("連不上模型伺服器。")
        info("若使用 Ollama，請先在另一個終端機執行：ollama serve")
        info("並確認 http://localhost:11434/v1 沒有被防火牆阻擋。")
    elif "timeout" in lowered:
        error("請求逾時。")
        info("本地模型可能較慢，或上下文太長。可先縮短問題再試。")
    else:
        error(f"{type(exc).__name__}: {text}")

    if settings is not None:
        print()
        info(f"目前 Base URL：{settings.base_url}")
        info(f"目前 Model   ：{settings.model}")
    hr("═")


def run_cli(main_fn: Callable[[], None]) -> None:
    """統一的進入點包裝：處理 Ctrl+C 與未預期的例外。"""
    try:
        main_fn()
    except KeyboardInterrupt:
        print("\n\n已由使用者中止。")
    except SystemExit:
        raise
    except Exception as exc:  # noqa: BLE001 - 這是 CLI 的最外層，必須接住所有錯誤
        try:
            settings = get_settings()
        except SystemExit:
            settings = None
        explain_api_error(exc, settings)
        raise SystemExit(1) from exc
