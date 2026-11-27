"""step1_raw_api.py —— 起點：拆解最原始的 LLM API 呼叫。

核心概念
--------
1. 一次呼叫就是一個 HTTP POST：把 messages 陣列送給伺服器，拿回一段文字。
2. LLM 伺服器是「無狀態（stateless）」的：它不會記得你上一次問過什麼。
3. 所謂「記憶」不是模型內建功能，而是呼叫端每次把歷史訊息重新送上來。

與前一步的差異
--------------
這是第一步，還沒有任何 Agent 概念。本檔刻意只做「輸入 → 輸出」，
並用三個實驗證明：

  實驗 A：第一次呼叫，使用者自我介紹。
  實驗 B：另一次獨立呼叫，只問「我叫什麼名字」→ 模型不知道。
  實驗 C：手動把實驗 A 的問答塞回 messages → 模型就知道了。

實驗 C 的那三行程式，就是 step2 整支檔案要自動化的事情。

執行
----
    python examples/step1_raw_api.py
"""

from __future__ import annotations

import json

from common import (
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
    user_says,
    warn,
)

SYSTEM_PROMPT = (
    "你是一個精簡、精確的繁體中文助理。"
    "當使用者自我介紹時，請用「收到，<名字>」回應，不要反問其他問題。"
)


def print_request(settings, messages: list[dict]) -> None:
    """印出真正會放進 HTTP body 的 JSON。

    這裡沒有印 headers，因為 API key 不該出現在螢幕上；
    其餘欄位與 SDK 送出的內容一致（SDK 會再加一些預設值）。
    """
    payload = {
        "model": settings.model,
        "messages": messages,
        "temperature": settings.temperature,
    }
    print("  送出的 request body：")
    print(json.dumps(payload, ensure_ascii=False, indent=2))


def print_response(response) -> None:
    """只挑教學需要的欄位印出來，避免整包 JSON 洗版。"""
    choice = response.choices[0]
    message = choice.message

    print("\n  收到的 response（節錄）：")
    info(f"id            = {response.id}")
    info(f"model         = {response.model}")
    info(f"finish_reason = {choice.finish_reason}")
    info(f"message.role  = {message.role}")
    print("  message.content：")
    content = message.content or "（空）"
    for line in content.splitlines():
        print(f"    {line}")
    print_usage(response)


def ask(client, settings, messages: list[dict], label: str) -> str:
    """送一次請求，印出 request/response，回傳模型文字。"""
    section(label)
    print_request(settings, messages)

    response = chat_completion(client, settings, messages)
    print_response(response)
    return response.choices[0].message.content or ""


def main() -> None:
    settings = get_settings()
    client = make_client(settings)

    title("Step 1：最原始的 LLM API 呼叫")
    print_settings(settings)
    info("重點：接下來三次呼叫彼此完全獨立，伺服器不會幫你記住任何事。")

    # ------------------------------------------------------------------
    # 實驗 A：第一次呼叫，使用者說出自己的名字
    # ------------------------------------------------------------------
    messages_a = [
        {"role": "system", "content": SYSTEM_PROMPT},
        {"role": "user", "content": "我叫小明，我正在學怎麼從 LLM API 打造 Agent。"},
    ]
    answer_a = ask(client, settings, messages_a, "實驗 A：第一次呼叫（使用者自我介紹）")

    # ------------------------------------------------------------------
    # 實驗 B：全新的 messages，只送一個問題
    # 這是「另一個 HTTP request」，伺服器不會知道實驗 A 發生過什麼。
    # ------------------------------------------------------------------
    messages_b = [
        {"role": "system", "content": SYSTEM_PROMPT},
        {"role": "user", "content": "我叫什麼名字？"},
    ]
    answer_b = ask(client, settings, messages_b, "實驗 B：另一次獨立呼叫（只問名字）")

    section("實驗 B 的結論")
    warn("模型不知道你叫小明，因為這次 request 裡完全沒有那段歷史。")
    info("API 是無狀態的：每一次呼叫都是一張白紙。")

    # ------------------------------------------------------------------
    # 實驗 C：手動把實驗 A 的 user 與 assistant 訊息塞回 messages
    # 這正是「記憶」的全部秘密：不是模型記得，是我們把歷史重送。
    # ------------------------------------------------------------------
    messages_c = [
        {"role": "system", "content": SYSTEM_PROMPT},
        {"role": "user", "content": "我叫小明，我正在學怎麼從 LLM API 打造 Agent。"},
        {"role": "assistant", "content": answer_a},
        {"role": "user", "content": "我叫什麼名字？"},
    ]
    answer_c = ask(client, settings, messages_c, "實驗 C：手動把歷史塞回去（模擬記憶）")

    section("三個實驗的對照")
    print("  實驗   送出的 messages                         模型知道名字嗎？")
    print("  ----   -------------------------------------  ----------------")
    print("  A      system + user(自我介紹)                 不適用（第一次見面）")
    print("  B      system + user(只問名字)                 不知道")
    print("  C      system + user + assistant + user(再問)  知道")
    print()
    info("差別只有一個：messages 陣列裡有沒有先前的對話。")
    info("step2_memory.py 會把「保存 assistant 回覆、下一輪再送上」自動化。")

    # 若模型在實驗 C 仍然答錯，通常是因為它把 system 的「不要反問」解讀得太嚴格，
    # 或模型本身較小。這不影響結論：沒有歷史就一定不知道。
    if "小明" not in answer_c:
        warn("這次實驗 C 沒有明確說出『小明』，可能與模型能力或溫度有關；")
        warn("但實驗 B 的結果已足以證明 API 不會自動保留歷史。")


if __name__ == "__main__":
    run_cli(main)
