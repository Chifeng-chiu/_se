# 第 3 章：Memory 記憶系統怎麼做出來的

> 對應程式碼：`examples/step2_memory.py`
> 核心問題：模型明明不記得，為什麼聊天機器人看起來有記憶？代價是什麼？

---

## 3.0 與前一步的差異

Step 1 已經證明：「只要把先前的問答塞回 `messages`，模型就會表現得像有記憶。」但那時候是**手動**塞的，而且只塞一輪。

Step 2 把這個動作自動化，並且補上幾個工程細節：

| 多出來的東西 | 解決的問題 |
|---|---|
| `history` 陣列與兩個 `append()` | 不用每次手動複製貼上歷史 |
| `build_payload()` | 每次呼叫前自動補上 system 與截斷後的歷史 |
| `trim_messages()` 滑動視窗 | 避免歷史無限成長、撞上 context window |
| `--interactive` 模式 | 可以真的多聊幾輪，觀察記憶累積與失憶 |

換句話說，Step 2 沒有改變「模型是無狀態的」這個事實，它只是把「重送歷史」這件苦工寫成程式。

---

## 3.1 白話比喻：模型是金魚腦，筆記本才是記憶

想像你請了一位記憶只有七秒的專家。為了解決這個問題，你準備了一本筆記本：

1. 每次問問題前，先把筆記本上「到目前為止的對話」念給他聽。
2. 他回答完，你把他的回答也抄進筆記本。
3. 下次再問，重複同樣的動作。

這位專家的腦袋仍然只有七秒，但因為你每次都會把筆記本念一遍，他表現得好像記得一切。

這就是短期記憶的真相：**不是模型記住了，是你每次把歷史重新送進去。**

### 底層技術原理

Chat Completions API 的 `messages` 陣列就是那本筆記本。每一輪的流程是：

```text
history.append(user 訊息)
payload = [system] + history（可能經過截斷）
response = API(payload)
history.append(assistant 訊息)
```

只要 `history` 裡有先前的 `user` 與 `assistant`，模型就能在這次推論中看到它們。它仍然沒有跨請求的記憶，但「這一次的上下文」包含了歷史，所以回答會連貫。

### 對應程式碼

`step2_memory.py` 的 `run_turn()` 就是上面四步的實作：

```python
def run_turn(client, settings, history: list[dict], user_text: str, max_turns: int) -> str:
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
```

注意兩個 `append`：一個是使用者的話，一個是模型的回覆。少寫任何一個，下一輪的記憶就會斷掉。

---

## 3.2 一輪對話的資料流

```mermaid
sequenceDiagram
    autonumber
    participant U as 使用者
    participant App as 應用程式（history 陣列）
    participant API as LLM API

    U->>App: 我叫小明
    App->>App: history.append(user: 我叫小明)
    App->>API: [system, user: 我叫小明]
    API-->>App: 收到，小明
    App->>App: history.append(assistant: 收到，小明)

    U->>App: 我叫什麼名字？
    App->>App: history.append(user: 我叫什麼名字？)
    App->>API: [system, user, assistant, user]
    API-->>App: 你叫小明
    App->>App: history.append(assistant: 你叫小明)
```

圖中最重要的地方是：第二次送出的陣列**包含第一次的完整問答**。這就是「記憶」在工程上的實作方式。

---

## 3.3 為什麼不能無限保留歷史？

### 白話比喻

筆記本越寫越厚，每次念給專家聽的時間就越長。總有一天，你還沒念完，專家就說「夠了，我記不住這麼多」。這就是 Context Window 的上限。

### 底層技術原理

Context Window 是模型單次推論能處理的 token 上限，包含：

- system prompt
- 所有歷史訊息
- 檢索到的文件
- 工具回傳結果
- 模型即將產生的輸出

當總量超過上限，常見結果是：

1. 供應商直接回傳 400 錯誤。
2. 較舊的內容被截斷（依實作而定）。
3. 模型開始忽略中間的資訊（Lost in the Middle）。

即使沒有超過硬上限，歷史越長也代表：

- `prompt_tokens` 越大，成本越高。
- 延遲越長。
- 模型越容易被不相關的舊訊息干擾。

### 三種常見策略

| 策略 | 做法 | 優點 | 缺點 | 適用場景 |
|---|---|---|---|---|
| **滑動視窗** | 只保留最近 N 輪 | 簡單、可預測、成本穩定 | 突然失憶 | 閒聊、短任務 |
| **摘要壓縮** | 把舊對話請模型摘要成幾句 | 保留主軸、節省 token | 摘要可能遺漏細節、多一次呼叫 | 長對話、客服 |
| **外部長期記憶** | 把重要事實寫進資料庫，需要時檢索 | 可長期保存、可跨 session | 要多做索引與檢索 | 個人助理、專案管理 |

本專案的 Step 2 實作第一種，Step 5 再加上 token 預算。第 4 章的 RAG 則是第三種策略的親戚：把「外部知識」換成「外部記憶」。

```mermaid
flowchart TD
    A["準備送出 messages"] --> B{"估算 token 是否接近上限？"}
    B -- "否" --> C["直接送出"]
    B -- "是" --> D{"歷史中有可丟棄的舊輪次？"}
    D -- "有" --> E["滑動視窗：丟掉最舊的整輪"]
    D -- "沒有" --> F{"是否允許摘要？"}
    F -- "是" --> G["摘要舊對話，保留最近幾輪"]
    F -- "否" --> H["外部記憶：寫入資料庫，只保留檢索結果"]
    E --> C
    G --> C
    H --> C
```

---

## 3.4 滑動視窗的實作：以「輪」為單位

`common.py` 的 `trim_messages()` 是 Step 2 與 Step 5 共用的核心。簡化後的邏輯如下：

```python
def trim_messages(messages, max_turns, notify=True):
    system_messages = [m for m in messages if m["role"] == "system"]
    rest = [m for m in messages if m["role"] != "system"]

    turns = []
    for message in rest:
        if message["role"] == "user" or not turns:
            turns.append([message])
        else:
            turns[-1].append(message)

    kept = turns[-max_turns:]
    dropped = len(turns) - len(kept)

    result = list(system_messages)
    if dropped and notify:
        result.append({
            "role": "system",
            "content": f"（系統提示：較早的 {dropped} 輪對話已被截斷…）",
        })
    for turn in kept:
        result.extend(turn)
    return result
```

### 為什麼要「整輪」丟，而不是「逐則」丟？

因為在 Step 4 / Step 5 裡，一則 `assistant` 訊息可能帶著 `tool_calls`，後面必須跟著對應的 `role="tool"` 訊息。如果你只刪掉 `assistant` 卻留下 `tool`，API 會抱怨 `tool_call_id` 對不上；反過來只刪 `tool` 也會壞。

以 `user` 訊息作為一輪的起點，就能保證：

- `assistant(tool_calls)` 與後續的 `tool` 結果永遠在同一輪。
- 不會產生孤兒訊息。
- 截斷後的陣列仍然是合法的對話結構。

### 為什麼要插入「已截斷」的 system 提示？

因為模型不知道自己被截斷了。如果不告訴它，它可能會假裝記得，或把不相關的內容硬湊成答案。插入一則提示，等於誠實地告訴模型：「你現在看不到更早的內容，如果被問到，請說不知道。」

這是工程上的小技巧，但對可信任度影響很大。

---

## 3.5 程式碼拆解：Step 2 的三輪示範

`step2_memory.py` 的 `DEMO_TURNS` 有三句話：

```python
DEMO_TURNS = [
    "我叫小明，我正在學怎麼從 LLM API 打造 Agent。",
    "我叫什麼名字？我正在學什麼？",
    "請用一句話，把剛剛的名字和學習主題串起來。",
]
```

主程式對每一句呼叫 `run_turn()`：

```python
history: list[dict] = []

for index, text in enumerate(DEMO_TURNS, start=1):
    section(f"第 {index} 輪")
    run_turn(client, settings, history, text, max_turns=args.max_turns)
```

跑完三輪後，`history` 會長這樣（內容為示意）：

```python
[
    {"role": "user", "content": "我叫小明，我正在學怎麼從 LLM API 打造 Agent。"},
    {"role": "assistant", "content": "收到，小明。…"},
    {"role": "user", "content": "我叫什麼名字？我正在學什麼？"},
    {"role": "assistant", "content": "你叫小明，正在學…"},
    {"role": "user", "content": "請用一句話，把剛剛的名字和學習主題串起來。"},
    {"role": "assistant", "content": "小明正在學…"},
]
```

下一輪再把這六則加上新的 user，整包送出去。

---

## 3.6 程式碼拆解：故意讓它失憶

只證明「有記憶」還不夠，還要證明「記憶是有限的」。`demo_truncation()` 把 `max_turns` 設成 1：

```python
probe_history = [*history, {"role": "user", "content": "我叫什麼名字？"}]
payload = build_payload(probe_history, max_turns=1)
print_messages(payload, limit=64)
```

這時 payload 只剩：

```text
system   | 你是一個繁體中文對話助理…
system   | （系統提示：較早的 3 輪對話已被滑動視窗截斷…）
user     | 我叫什麼名字？
```

先前自我介紹的那一輪已經被丟掉。模型如果回答「我不知道」，那是正確行為。

這個實驗的價值在於：它把「失憶」從一個模糊的抱怨，變成一個可以觀察、可以預期的工程行為。

---

## 3.7 預期終端機輸出

```text
══════════════════════════════════════════════════════════════════════════════
  Step 2：Memory —— 用 messages 陣列記住對話
══════════════════════════════════════════════════════════════════════════════
  Base URL : https://api.openai.com/v1
  Model    : gpt-4o-mini
  API Key  : sk-a...1234
  本檔會把每一輪的 user 與 assistant 都存進 history，下一輪整包重送。

▌ 第 1 輪
──────────────────────────────────────────────────────────────────────────────
[使用者] 我叫小明，我正在學怎麼從 LLM API 打造 Agent。
  [Memory] history 目前 1 則；這次實際送出 2 則（max_turns=6）

[助理]
收到，小明。…
  [Usage] prompt=58, completion=18, total=76

▌ 第 2 輪
──────────────────────────────────────────────────────────────────────────────
[使用者] 我叫什麼名字？我正在學什麼？
  [Memory] history 目前 3 則；這次實際送出 4 則（max_turns=6）

[助理]
你叫小明，正在學怎麼從 LLM API 打造 Agent。
  [Usage] prompt=96, completion=22, total=118

▌ 目前的記憶內容（history 陣列）
──────────────────────────────────────────────────────────────────────────────
  [Messages] 共 6 則
    01. user      | 我叫小明，我正在學怎麼從 LLM API 打造 Agent。
    02. assistant | 收到，小明。…
    03. user      | 我叫什麼名字？我正在學什麼？
    04. assistant | 你叫小明，正在學…
    05. user      | 請用一句話，把剛剛的名字和學習主題串起來。
    06. assistant | 小明正在學…

  這些內容會在下一輪『整包』重新送給 API，這就是短期記憶的真相。

▌ 視窗截斷實驗：把 max_turns 設成 1
──────────────────────────────────────────────────────────────────────────────
  [注意] 這次只保留最近 1 輪對話，前面的自我介紹會被丟掉。
  [Messages] 共 3 則
    01. system    | 你是一個繁體中文對話助理…
    02. system    | （系統提示：較早的 3 輪對話已被滑動視窗截斷…）
    03. user      | 我叫什麼名字？

  注意：system 後面多了一則『較早的對話已被截斷』的提示。
[使用者] 我叫什麼名字？

[助理]
很抱歉，先前的對話已經被截斷，我看不到你之前提供的名字。
  [Usage] prompt=52, completion=24, total=76
  [注意] 模型這次確實不記得名字了。這不是 bug，是 context window 的取捨。
```

---

## 3.8 從短期記憶到長期記憶

Step 2 的 `history` 只存在於程式執行期間，關掉程式就消失。這叫**短期記憶**。

真實產品通常需要**長期記憶**：

| 類型 | 儲存方式 | 例子 |
|---|---|---|
| 短期記憶 | 記憶體陣列 | 這次對話的 `history` |
| 工作記憶 | 任務狀態物件 | 當前任務的待辦清單、已完成步驟 |
| 長期記憶 | 資料庫、檔案、向量索引 | 使用者偏好、過去專案、常用指令 |

長期記憶的難點不是「存」，而是「什麼時候存、存什麼、什麼時候取、取多少」。存太多會污染上下文，存太少又沒用。第 4 章的 RAG 提供了一套「先檢索、再放入」的思路，可以直接套用到長期記憶。

---

## 3.9 本章重點回顧

1. 模型沒有跨請求記憶；記憶是呼叫端保存 `messages` 並重送的結果。
2. 每一輪都要 append user 與 assistant，少一個就會斷。
3. Context Window 是硬限制，歷史不能無限成長。
4. 滑動視窗要以「輪」為單位，避免拆散 `tool_calls` 與 `tool` 結果。
5. 插入「已截斷」提示，讓模型誠實面對自己看不到的內容。

---

## 3.10 練習

1. 把 `--max-turns` 設成 2，觀察第幾輪開始失憶。
2. 修改 `DEMO_TURNS`，加入第四輪「請列出我剛剛說過的每一個名詞」，觀察模型能否從歷史中提取。
3. 把 `notify=False` 傳給 `trim_messages()`，比較模型在失憶時的回答差異。
4. 設計一個「摘要壓縮」版本：當歷史超過 6 輪，請模型把最舊的 3 輪摘要成 2 句話，再放回 system。先不要寫程式，畫出資料流即可。

---

下一章：[第 4 章：RAG 檢索增強生成——幫大腦外掛知識庫](04-rag.md)
