# 第 2 章：起點——拆解最原始的 LLM API

> 對應程式碼：`examples/step1_raw_api.py`
> 核心問題：一次 API 呼叫到底送出了什麼？模型又回傳了什麼？為什麼它不記得上一句？

---

## 2.0 與前一步的差異

這是整條學習路線的第一步，沒有「前一步」可以比較。本階段的目標只有一個：**把 LLM API 當成一個普通的輸入輸出函式，看清楚它收到什麼、回傳什麼、以及它不會做什麼。**

此時還沒有 Memory、RAG、Tool Calling，也沒有 Harness。你只會看到一個 `messages` 陣列與一個 `client.chat.completions.create()`。後面的所有能力，都是從這個最小的起點長出來的。

---

## 2.1 白話比喻：把 LLM API 想成一個「很貴的函式」

假設你有一個函式：

```python
def ask_llm(messages: list[dict]) -> str:
    ...
```

你丟給它一個訊息陣列，它回傳一段文字。沒有更多了。

它不會幫你保存變數，不會記得你昨天呼叫過它，也不會在回傳文字的同時幫你開檔案。它就是一個**輸入 → 輸出**的函式，只是這個函式跑在別人的伺服器上，而且按 token 收費。

這個比喻很重要，因為它直接推翻了「模型會記得我」的錯覺。模型不會記得，是應用程式在幫它記得。

### 底層技術原理

OpenAI 相容的 Chat Completions API，本質上是一個 HTTP POST：

```http
POST /v1/chat/completions
Authorization: Bearer sk-...
Content-Type: application/json

{
  "model": "gpt-4o-mini",
  "messages": [
    {"role": "system", "content": "你是一個繁體中文助理。"},
    {"role": "user", "content": "你好"}
  ],
  "temperature": 0
}
```

伺服器收到 request 後，把 `messages` 轉成 token 序列，跑一次推論，回傳 JSON。整個過程結束，伺服器不保存這次對話。下一次 request 是全新的，除非你自己把歷史再送上來。

### 對應程式碼

`step1_raw_api.py` 的 `ask()` 就是把這個 HTTP 請求包成一個函式：

```python
def ask(client, settings, messages: list[dict], label: str) -> str:
    section(label)
    print_request(settings, messages)

    response = chat_completion(client, settings, messages)
    print_response(response)
    return response.choices[0].message.content or ""
```

`chat_completion()` 在 `common.py` 裡，實際上就是呼叫官方 SDK：

```python
return client.chat.completions.create(
    model=settings.model,
    messages=list(messages),
    temperature=...,
)
```

---

## 2.2 Request JSON 拆解

以下是一個最小可用的 request：

```json
{
  "model": "gpt-4o-mini",
  "messages": [
    {
      "role": "system",
      "content": "你是一個精簡、精確的繁體中文助理。"
    },
    {
      "role": "user",
      "content": "我叫小明，我正在學怎麼從 LLM API 打造 Agent。"
    }
  ],
  "temperature": 0
}
```

| 欄位 | 用途 | 常見錯誤 |
|---|---|---|
| `model` | 指定要用的模型 | 名稱拼錯、端點不支援該模型（404） |
| `messages` | 這次推論要看的完整對話 | 以為只要送最新一句 |
| `role` | 這則訊息是誰說的 | 把工具結果誤標成 `user` |
| `content` | 訊息內容 | 送出 `None` 或非字串 |
| `temperature` | 隨機程度，0 最穩定 | 設太高讓工具參數格式不穩 |
| `tools` | 可用工具的 JSON Schema | Step 4 才會用到 |
| `tool_choice` | 是否強制呼叫工具 | 多數情況用 `"auto"` 即可 |

### 三個角色的分工

| 角色 | 是誰在說話 | 用途 | 範例 |
|---|---|---|---|
| `system` | 開發者 | 設定行為、規則、人格、輸出格式 | 「你是一個嚴謹的助理，只能根據參考資料回答。」 |
| `user` | 使用者 | 提出問題或指令 | 「幫我整理這份文件。」 |
| `assistant` | 模型 | 先前的回覆，或工具呼叫意圖 | 「好的，我先讀取檔案。」 |
| `tool` | 外層程式 | 工具執行結果 | `{"role": "tool", "tool_call_id": "...", "content": "40"}` |

`system` 不是「比較高級的 user」，它是模型行為的護欄。把規則寫在 `system`，比寫在 `user` 更不容易被後續對話稀釋。但要注意：`system` 也不是絕對安全，Prompt Injection 仍然可能繞過它，第 7 章會談。

### temperature 為什麼設 0？

本專案所有範例都預設 `temperature=0`，原因不是「0 就一定確定」，而是：

- 工具呼叫需要穩定的 JSON 格式。
- 教學需要可重現的輸出。
- 檢索問答不需要創意。

如果你在做腦力激盪，可以調高；但做 Agent 的工具決策時，通常越低越好。

---

## 2.3 Response JSON 拆解

一個典型的回應長這樣（欄位已簡化）：

```json
{
  "id": "chatcmpl-abc123",
  "object": "chat.completion",
  "created": 1730000000,
  "model": "gpt-4o-mini",
  "choices": [
    {
      "index": 0,
      "message": {
        "role": "assistant",
        "content": "收到，小明。"
      },
      "finish_reason": "stop"
    }
  ],
  "usage": {
    "prompt_tokens": 42,
    "completion_tokens": 6,
    "total_tokens": 48
  }
}
```

| 欄位 | 意義 | 教學重點 |
|---|---|---|
| `choices[0].message.content` | 模型產生的文字 | 一般問答就看這裡 |
| `choices[0].message.tool_calls` | 模型要求呼叫的工具 | Step 4 的主角 |
| `finish_reason` | 為什麼停下來 | `stop` 正常結束、`tool_calls` 要求工具、`length` 被長度截斷 |
| `usage.prompt_tokens` | 輸入 token 數 | 歷史越長，這個數字越大 |
| `usage.completion_tokens` | 輸出 token 數 | 模型講越多越貴 |
| `usage.total_tokens` | 兩者相加 | 本專案用來做預算控制 |

### 為什麼要印出 usage？

因為 Agent 的成本幾乎都藏在「你以為很小的輸入」裡。Step 2 把歷史整包重送、Step 3 把三個段落塞進 Prompt、Step 5 每一步都重送一次工具結果，這些都會讓 `prompt_tokens` 快速膨脹。

沒有養成看 usage 的習慣，很容易寫出「功能正常但帳單爆炸」的 Agent。

---

## 2.4 為什麼原生 API 是無狀態的？

### 白話比喻

你去便利商店買咖啡，店員不會記得你昨天買過什麼。每次結帳都是獨立交易。這不是店員笨，而是「不保存客戶狀態」讓系統更容易規模化、更容易保護隱私。

### 底層技術原理

HTTP 本身是無狀態協定。伺服器要記得你，必須額外做 session、cookie、資料庫。對 LLM 供應商來說，每次請求都攜帶完整上下文，有以下好處：

1. **水平擴充容易**：任何一台伺服器都能處理任何一個請求，不需要 sticky session。
2. **隱私與隔離**：伺服器不需要長期保存你的對話內容。
3. **計費透明**：你送多少 token，就付多少錢。
4. **可重現**：同樣的 request 可以重跑，不需要重建伺服器狀態。

代價就是：**記憶的責任落到呼叫端身上**。

```mermaid
sequenceDiagram
    autonumber
    participant App as 你的程式
    participant API as LLM API

    Note over App,API: 第一次請求（實驗 A）
    App->>API: messages = [system, user(我叫小明)]
    API-->>App: assistant(收到，小明)
    Note over API: 請求結束，伺服器不保存對話

    Note over App,API: 第二次請求（實驗 B）
    App->>API: messages = [system, user(我叫什麼名字？)]
    API-->>App: assistant(我不知道你的名字)
    Note over API: 對伺服器來說，這是全新的對話
```

### 對應程式碼

Step 1 的實驗 B 只送 system 與新的 user 訊息：

```python
messages_b = [
    {"role": "system", "content": SYSTEM_PROMPT},
    {"role": "user", "content": "我叫什麼名字？"},
]
answer_b = ask(client, settings, messages_b, "實驗 B：另一次獨立呼叫（只問名字）")
```

模型答不出來是**正確行為**，不是模型壞掉。它真的沒有拿到那段歷史。

---

## 2.5 三大限制

| 限制 | 現象 | 原因 | 本專案的解法 |
|---|---|---|---|
| **沒有記憶** | 第二句話就忘了名字 | 每次請求獨立，伺服器不保存歷史 | Step 2 保存 `messages` 並重送 |
| **成本隨歷史成長** | 聊越久越貴、越慢 | 每次都要重送完整上下文 | Step 2 滑動視窗、Step 5 token 預算 |
| **Context Window 有上限** | 長對話被截斷或報錯 | 模型單次能看的 token 有限 | 摘要、檢索、外部記憶 |

這三個限制會一路跟著你到第 7 章。Agent 的很多工程設計，本質上都是在跟這三個限制搏鬥。

---

## 2.6 程式碼拆解：三個實驗

`step1_raw_api.py` 的 `main()` 依序跑三個實驗。以下只節錄關鍵片段。

### 實驗 A：第一次呼叫

```python
messages_a = [
    {"role": "system", "content": SYSTEM_PROMPT},
    {"role": "user", "content": "我叫小明，我正在學怎麼從 LLM API 打造 Agent。"},
]
answer_a = ask(client, settings, messages_a, "實驗 A：第一次呼叫（使用者自我介紹）")
```

這一步的 `messages` 只有兩則。模型看到 system 的規則與 user 的自我介紹，回覆「收到，小明。」之類的句子。

### 實驗 B：另一次獨立呼叫

```python
messages_b = [
    {"role": "system", "content": SYSTEM_PROMPT},
    {"role": "user", "content": "我叫什麼名字？"},
]
answer_b = ask(client, settings, messages_b, "實驗 B：另一次獨立呼叫（只問名字）")
```

注意：`messages_b` 裡**沒有** `answer_a`。對 API 來說，這是第一次見到這位使用者。模型會說不知道，或請你重新介紹。

### 實驗 C：手動把歷史塞回去

```python
messages_c = [
    {"role": "system", "content": SYSTEM_PROMPT},
    {"role": "user", "content": "我叫小明，我正在學怎麼從 LLM API 打造 Agent。"},
    {"role": "assistant", "content": answer_a},
    {"role": "user", "content": "我叫什麼名字？"},
]
answer_c = ask(client, settings, messages_c, "實驗 C：手動把歷史塞回去（模擬記憶）")
```

這一次，`messages_c` 有四則訊息。模型看到先前的 user 與 assistant，就能回答「你叫小明」。

**這四行就是 Step 2 的全部秘密**：把先前的問答保存下來，下一輪再送上。Step 2 只是把「手動」變成「自動」，再加上截斷策略。

```mermaid
flowchart LR
    A["實驗 A<br/>system + user"] --> R1["assistant 回覆"]
    R1 --> C["實驗 C<br/>system + user + assistant + user"]
    C --> R2["模型知道名字"]
    B["實驗 B<br/>system + user(只問名字)"] --> R3["模型不知道"]
    style C fill:#d4edda,stroke:#28a745
    style B fill:#f8d7da,stroke:#dc3545
```

---

## 2.7 預期終端機輸出

以下是示意輸出。實際文字會因模型、供應商、temperature 而略有不同，但結構與結論一致。

```text
══════════════════════════════════════════════════════════════════════════════
  Step 1：最原始的 LLM API 呼叫
══════════════════════════════════════════════════════════════════════════════
  Base URL : https://api.openai.com/v1
  Model    : gpt-4o-mini
  API Key  : sk-a...1234
  重點：接下來三次呼叫彼此完全獨立，伺服器不會幫你記住任何事。

▌ 實驗 A：第一次呼叫（使用者自我介紹）
──────────────────────────────────────────────────────────────────────────────
  送出的 request body：
{
  "model": "gpt-4o-mini",
  "messages": [
    {
      "role": "system",
      "content": "你是一個精簡、精確的繁體中文助理。當使用者自我介紹時，請用「收到，<名字>」回應，不要反問其他問題。"
    },
    {
      "role": "user",
      "content": "我叫小明，我正在學怎麼從 LLM API 打造 Agent。"
    }
  ],
  "temperature": 0.0
}

  收到的 response（節錄）：
  id            = chatcmpl-...
  model         = gpt-4o-mini
  finish_reason = stop
  message.role  = assistant
  message.content：
    收到，小明。
  [Usage] prompt=42, completion=6, total=48

▌ 實驗 B：另一次獨立呼叫（只問名字）
──────────────────────────────────────────────────────────────────────────────
  送出的 request body：
{
  "model": "gpt-4o-mini",
  "messages": [
    {
      "role": "system",
      "content": "你是一個精簡、精確的繁體中文助理。當使用者自我介紹時，請用「收到，<名字>」回應，不要反問其他問題。"
    },
    {
      "role": "user",
      "content": "我叫什麼名字？"
    }
  ],
  "temperature": 0.0
}

  message.content：
    我不知道你的名字，這是我們第一次對話。請告訴我你叫什麼名字。

▌ 實驗 B 的結論
──────────────────────────────────────────────────────────────────────────────
  [注意] 模型不知道你叫小明，因為這次 request 裡完全沒有那段歷史。
  這是無狀態（stateless）的設計：每一次呼叫都是一張白紙。

▌ 實驗 C：手動把歷史塞回去（模擬記憶）
──────────────────────────────────────────────────────────────────────────────
  ...
  message.content：
    你叫小明，正在學怎麼從 LLM API 打造 Agent。

▌ 三個實驗的對照
──────────────────────────────────────────────────────────────────────────────
  實驗   送出的 messages                         模型知道名字嗎？
  ----   -------------------------------------  ----------------
  A      system + user(自我介紹)                 不適用（第一次見面）
  B      system + user(只問名字)                 不知道
  C      system + user + assistant + user(再問)  知道

  差別只有一個：messages 陣列裡有沒有先前的對話。
```

---

## 2.8 常見錯誤與排查

| 錯誤 | 可能原因 | 怎麼修 |
|---|---|---|
| `401 Unauthorized` | 金鑰錯誤、過期、貼到別家供應商 | 檢查 `.env` 的 `OPENAI_API_KEY` |
| `404 Not Found` | 模型名稱錯、base URL 少了 `/v1` | 確認 `OPENAI_MODEL` 與 `OPENAI_BASE_URL` |
| `Connection refused` | 本地 Ollama 沒開 | 先執行 `ollama serve` |
| 回應是空字串 | 模型把內容放進 `tool_calls`，或內容被過濾 | 檢查 `finish_reason` 與 `message` |
| 每次答案都不一樣 | `temperature` 太高 | 設為 0 或很低的值 |
| 中文變亂碼 | 終端機編碼不是 UTF-8 | `common.py` 已嘗試把 stdout 切成 UTF-8；必要時設定 `PYTHONIOENCODING=utf-8` |

`common.py` 的 `explain_api_error()` 會把常見錯誤翻譯成中文提示，並印出目前的 base URL 與 model，方便你第一時間定位問題。

---

## 2.9 本章重點回顧

1. 一次 Chat Completions 呼叫就是一個 HTTP POST，攜帶 `model`、`messages`、`temperature` 等欄位。
2. `system` 設定行為，`user` 提出問題，`assistant` 是模型先前的回覆，`tool` 是外層程式的執行結果。
3. API 是無狀態的：伺服器不保存歷史，記憶必須由呼叫端負責。
4. 沒有歷史，模型就真的不知道你是誰；這不是 bug，是設計。
5. `usage` 是成本與上下文長度的溫度計，越早養成看的習慣越好。

---

## 2.10 練習

1. 把實驗 B 的 `messages` 改成只送 `user`，不送 `system`，觀察回答風格有什麼變化。
2. 把 `temperature` 改成 `1.2`，連續跑三次實驗 A，比較回覆的隨機程度。
3. 在實驗 C 中故意把 `assistant` 的內容改成錯的（例如「你叫小王」），觀察模型會不會被錯誤歷史誤導。
4. 印出 `response.model_dump_json(indent=2)`，找出課本沒提到的欄位。

---

下一章：[第 3 章：Memory 記憶系統怎麼做出來的](03-memory.md)
