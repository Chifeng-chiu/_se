"""step2_memory.py —— 用 messages 陣列做出多輪對話記憶。

核心概念
--------
1. LLM API 本身無狀態，但呼叫端可以「自己保存歷史」。
2. 每一輪的流程是：
     a. 把使用者的新訊息 append 進 history
     b. 把 history（必要時截斷）整包送給 API
     c. 把模型回覆 append 進 history
3. Context window 有上限，所以本檔示範「以輪為單位」的滑動視窗：
   只保留最近 N 輪，避免訊息陣列無限長大。

與前一步的差異
--------------
step1 只示範「把歷史手動塞回去」；step2 把它變成一個可重複使用的迴圈，
並且加上兩個工程細節：

  - `trim_messages()`：以 user 訊息為切點，整輪保留或整輪丟棄，
    確保 assistant 的 tool_calls 不會和 tool 結果被拆散。
  - `--interactive`：可以真的跟它聊天，觀察記憶如何累積與被截斷。

執行
----
    python examples/step2_memory.py
    python examples/step2_memory.py --interactive
    python examples/step2_memory.py --max-turns 2
"""

from __future__ import annotations

import argparse

from common import (
    assistant_says,
    chat_completion,
    get_settings,
    info,
    make_client,
    print_messages,
    print_settings,
    print_usage,
    run_cli,
    section,
    title,
    trim_messages,
    user_says,
    warn,
)

SYSTEM_PROMPT = (
    "你是一個繁體中文對話助理。請記住使用者在對話中提供的個人資訊，"
    "回答時自然沿用，不要每次都重新自我介紹。"
)

DEMO_TURNS = [
    "我叫小明，我正在學怎麼從 LLM API 打造 Agent。",
    "我叫什麼名字？我正在學什麼？",
    "請用一句話，把剛剛的名字和學習主題串起來。",
]


def build_payload(history: list[dict], max_turns: int) -> list[dict]:
    """把 history 加上 system prompt，並套用滑動視窗。

    history 只存 user / assistant，不存 system；
    system 每次都由這裡重新補上，避免歷史裡出現多份互相矛盾的 system。
    """
    trimmed = trim_messages(history, max_turns=max_turns, notify=True)
    return [{"role": "system", "content": SYSTEM_PROMPT}, *trimmed]


def run_turn(client, settings, history: list[dict], user_text: str, max_turns: int) -> str:
    """執行一輪對話：append user → 呼叫 → append assistant。"""
    history.append({"role": "user", "content": user_text})
    user_says(user_text)

    payload = build_payload(history, max_turns)
    print(
        f"  [Memory] history 目前 {len(history)} 則；"
        f"這次實際送出 {len(payload)} 則（max_turns={max_turns}）"
    )

    response = chat_completion(client, settings, payload)
    answer = response.choices[0].message.content or ""
    history.append({"role": "assistant", "content": answer})

    assistant_says(answer)
    print_usage(response)
    return answer


def show_history(history: list[dict]) -> None:
    section("目前的記憶內容（history 陣列）")
    print_messages(history, limit=64)
    print()
    info("這些內容會在下一輪『整包』重新送給 API，這就是短期記憶的真相。")


def demo_truncation(client, settings, history: list[dict]) -> None:
    """用 max_turns=1 故意讓模型失憶，證明視窗截斷真的會發生。"""
    section("視窗截斷實驗：把 max_turns 設成 1")
    warn("這次只保留最近 1 輪對話，前面的自我介紹會被丟掉。")

    # 先印出「如果 max_turns=1，payload 長什麼樣子」。
    probe_history = [*history, {"role": "user", "content": "我叫什麼名字？"}]
    payload = build_payload(probe_history, max_turns=1)
    print_messages(payload, limit=64)
    print()
    info("注意：system 後面多了一則『較早的對話已被截斷』的提示。")

    answer = run_turn(
        client,
        settings,
        history,
        "我叫什麼名字？",
        max_turns=1,
    )
    if "小明" not in answer:
        warn("模型這次確實不記得名字了。這不是 bug，是 context window 的取捨。")
    else:
        info("模型仍猜到了名字，可能從本輪 system 提示或語言線索推測；")
        info("請看上方 payload，歷史訊息確實已經不在裡面。")


def interactive_loop(client, settings, history: list[dict], max_turns: int) -> None:
    section("互動模式")
    info("直接輸入訊息開始聊天。")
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
            history.clear()
            info("記憶已清空。")
            continue
        if line == "/memory":
            show_history(history)
            continue

        run_turn(client, settings, history, line, max_turns)

    info("互動模式結束。")


def main() -> None:
    parser = argparse.ArgumentParser(description="Step 2：用 messages 陣列實作多輪記憶")
    parser.add_argument("--interactive", action="store_true", help="進入互動聊天模式")
    parser.add_argument("--max-turns", type=int, default=6, help="最多保留幾輪對話（預設 6）")
    args = parser.parse_args()

    settings = get_settings()
    client = make_client(settings)

    title("Step 2：Memory —— 用 messages 陣列記住對話")
    print_settings(settings)
    info("本檔會把每一輪的 user 與 assistant 都存進 history，下一輪整包重送。")

    history: list[dict] = []

    # ------------------------------------------------------------------
    # 腳本示範：三輪對話，觀察記憶如何累積
    # ------------------------------------------------------------------
    for index, text in enumerate(DEMO_TURNS, start=1):
        section(f"第 {index} 輪")
        run_turn(client, settings, history, text, max_turns=args.max_turns)

    show_history(history)

    # ------------------------------------------------------------------
    # 視窗截斷：證明記憶不是無限的
    # ------------------------------------------------------------------
    demo_truncation(client, settings, history)

    # ------------------------------------------------------------------
    # 選擇性互動
    # ------------------------------------------------------------------
    if args.interactive:
        interactive_loop(client, settings, history, args.max_turns)
    else:
        section("完成")
        info("想自己試試看多輪對話，請執行：")
        info("  python examples/step2_memory.py --interactive")
        info("想觀察更積極的截斷，請執行：")
        info("  python examples/step2_memory.py --max-turns 1")


if __name__ == "__main__":
    run_cli(main)
