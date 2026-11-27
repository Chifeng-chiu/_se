# 第 1 章：全景地圖與核心名詞白話對照

> 對應程式碼：無（本章建立心智模型）
> 建議先讀完本章，再打開 `examples/step1_raw_api.py`。

---

## 1.1 這份專題到底在學什麼？

很多人第一次接觸 LLM，是打開一個聊天視窗，輸入問題，得到一段回答。這個體驗很容易讓人產生一種錯覺：

> 「模型好像什麼都會，只要再幫它接上工具，它就會自己完成任務了吧？」

實際動手之後才會發現，中間隔著一大堆工程問題：

- 模型不會記得上一句話，因為 API 是無狀態的。
- 模型不知道你的私有文件，因為它只看到你送進去的 prompt。
- 模型不會真的執行程式，它只會輸出一段 JSON 說「我想呼叫這個工具」。
- 模型可能呼叫錯工具、傳錯參數、陷入重複迴圈，甚至被文件裡的惡意指令騙走。

這份專題要做的，就是把這些問題一層一層拆開，用**純 Python 標準函式庫 + `openai` 官方 SDK + `python-dotenv`**，從最原始的 API 呼叫開始，手刻到一個可以運作的極簡 Agent。

整條學習路線只有五步：

| 階段 | 檔案 | 多出來的核心能力 | 解決了什麼問題 |
|---|---|---|---|
| Step 1 | `examples/step1_raw_api.py` | 單次 Chat Completions 呼叫 | 先確認模型到底收到什麼、回傳什麼 |
| Step 2 | `examples/step2_memory.py` | `messages` 歷史陣列 + 滑動視窗 | 讓對話不再一句就失憶 |
| Step 3 | `examples/step3_rag.py` | 切塊、檢索、把段落拼進 Prompt | 讓模型回答私有知識 |
| Step 4 | `examples/step4_tool_calling.py` | JSON Schema 工具 + 外層執行迴圈 | 讓模型能要求外部動作 |
| Step 5 | `examples/step5_mini_agent.py` | Memory + RAG + 多工具 + Harness 迴圈 + 防呆 | 讓模型能連續決策、從錯誤中修正 |

---

## 1.2 先講結論：LLM 不是 Agent

### 白話比喻

LLM 像一位**博學但被關在電話亭裡的顧問**。

你可以打電話問他問題，他會給你很好的建議。但他：

- 看不到外面的世界，除非你把資料念給他聽。
- 不會記得你昨天打過電話，除非你每次重講一遍。
- 不能幫你開門、查帳、寄信，除非你另外派人去執行他的指示。

Agent 則是**把這位顧問放進一間辦公室**：給他電話（LLM API）、檔案櫃（Memory / RAG）、助理（Tools）、以及一位會盯著流程的專案經理（Harness）。顧問負責判斷，助理負責動手，經理負責防止大家無限迴圈。

### 底層技術原理

LLM 的輸出本質上是 token 序列。它沒有 side effect，不會在生成文字的同時去讀檔或發送 HTTP 請求。所謂「工具呼叫」，是模型輸出一段符合 schema 的結構化文字，外層程式再根據這段文字去執行動作。

因此，一個系統要被稱為 Agent，至少需要：

1. 一個 LLM 作為決策核心。
2. 一組可執行的工具。
3. 一個能把工具結果回饋給模型的控制迴圈。
4. 某種形式的狀態（記憶或工作記憶）。
5. 煞車機制（步數、預算、權限）。

### 對應程式碼

- Step 1 只有「打電話」：`client.chat.completions.create(...)`。
- Step 4 有「顧問下指示、助理動手」：`tool_calls` → `execute_tool()` → `role="tool"`。
- Step 5 才有「辦公室」：`MiniAgent.run()` 裡的 `for step in range(1, max_steps + 1)`。

---

## 1.3 Agent 系統全景圖

下圖是整份專題的總架構。最外層是 `Agent`，內部包含 `Shell / Harness`、`LLM`、`Tool`、`Memory`、`RAG`；右側是外部環境，透過工具形成雙向回饋。

```mermaid
flowchart LR
    subgraph AGENT["Agent（會自己決定下一步的系統）"]
        direction TB
        H["Shell / Harness<br/>控制外殼<br/>while 迴圈、防呆、日誌、權限"]
        L["LLM<br/>接收 input（messages）<br/>輸出文字或 tool_calls"]
        T["Tool<br/>Python 函式 + JSON Schema"]
        M["Memory<br/>對話歷史、摘要、外部儲存"]
        R["RAG<br/>切塊、索引、檢索"]

        H -->|"1. 送出上下文與工具描述"| L
        L -->|"2. 回傳 tool_calls 或最終答案"| H
        H -->|"3. 執行工具"| T
        T -->|"4. 結果或錯誤"| H
        H <-->|"讀寫"| M
        H <-->|"檢索"| R
        H -->|"5. 把結果寫回 messages"| L
    end

    ENV["外部環境 Environment<br/>檔案、網路、資料庫、API、作業系統"]
    T <-->|"讀取 / 寫入 / 執行"| ENV
```

### 這張圖怎麼讀

1. **LLM 只連到 Harness**。模型不會直接碰到工具或環境；它只能「要求」。
2. **Harness 是唯一的中控中心**。它決定何時送出、何時執行、何時停止。
3. **Tool 是唯一的出口**。所有對外部世界的影響都經過工具，因此權限與稽核都該放在這裡。
4. **Memory 與 RAG 是兩條不同的資料流**。Memory 存「我們聊過什麼」，RAG 存「文件裡寫了什麼」。
5. **環境會回饋**。檔案可能不存在、API 可能逾時、計算可能除以零；這些錯誤會變成下一輪的輸入。

---

## 1.4 一次 Agent 任務的序列圖

下圖是一次「需要連續呼叫兩個工具」的任務。注意：LLM 與 Harness 之間來回了好幾次，這就是 Agent Loop。

```mermaid
sequenceDiagram
    autonumber
    participant U as 使用者
    participant H as Shell / Harness
    participant L as LLM
    participant T as Tool
    participant E as 外部環境

    U->>H: 提出複合任務
    H->>L: messages + tools（JSON Schema）
    L-->>H: tool_calls: read_text_file(...)
    H->>T: 執行 read_text_file
    T->>E: 讀取檔案
    E-->>T: FileNotFoundError
    T-->>H: ERROR 字串
    H->>L: 追加 role=tool 的錯誤訊息
    L-->>H: tool_calls: search_knowledge(...)
    H->>T: 執行 search_knowledge
    T->>E: 檢索知識庫
    E-->>T: 相關段落
    T-->>H: 段落文字
    H->>L: 追加 role=tool 的檢索結果
    L-->>H: tool_calls: calculate(...)
    H->>T: 執行 calculate
    T-->>H: 40
    H->>L: 追加 role=tool 的計算結果
    L-->>H: 最終答案（不再呼叫工具）
    H-->>U: 整理後的最終答案
```

這張圖有兩個教學重點：

- **錯誤不是例外，而是資料**。`FileNotFoundError` 被轉成字串，塞回 `role="tool"`，模型看到之後才能改變策略。
- **最終答案是最後一輪的產物**。模型不是一次就想好全部步驟，而是邊做邊看。

---

## 1.5 核心名詞速查表

| 名詞 | 一句話解釋 | 白話比喻 | 在本專案哪裡出現 |
|---|---|---|---|
| **API** | 兩個程式之間約定好的呼叫介面 | 餐廳的點菜窗口：你照格式點，廚房照格式出餐 | 所有步驟的 `client.chat.completions.create()` |
| **Stateless** | 伺服器不保存兩次請求之間的狀態 | 每次點餐都要重新講一次「不要香菜」 | Step 1 的三個實驗 |
| **Context** | 這一次請求中模型能看到的全部內容 | 顧問桌上這一次攤開的所有文件 | `messages` 陣列 |
| **Context Window** | 單次推論能容納的 token 上限 | 桌子就這麼大，文件太多會掉到地上 | Step 2 的滑動視窗 |
| **Memory** | 呼叫端自己保存的對話狀態 | 你自己的筆記本，不是顧問的腦袋 | `history`、`MiniAgent.messages` |
| **RAG** | 先檢索外部資料，再放進 Prompt 生成 | 先翻檔案櫃，再把相關頁面拿給顧問 | Step 3、Step 5 的 `search_knowledge` |
| **Tool Calling** | 模型輸出結構化 JSON，要求外層執行動作 | 顧問寫一張便條紙：「請幫我查這個」 | Step 4、Step 5 |
| **MCP** | 標準化「模型應用 ↔ 外部工具」的協定 | 辦公室的通用插座規格 | 第 5 章介紹 |
| **Shell / Harness** | 包住 LLM 的控制外殼 | 專案經理：排流程、盯進度、踩煞車 | `MiniAgent.run()` |
| **Agent Loop** | 思考 → 行動 → 觀察 → 再思考的迴圈 | 邊做邊修正的工作循環 | Step 5 的 `for step in ...` |
| **Token** | 模型處理文字的基本單位，也是計費單位 | 以「字詞碎片」計價的影印費 | `usage`、`approx_tokens()` |

### 三個最容易搞混的名詞，再深一點

#### Context vs Memory

- **Context** 是「這一次送進模型的所有 token」，是模型的視野。
- **Memory** 是「呼叫端保存了什麼」，是應用程式的資料結構。

Memory 不會自動變成 Context。你必須在每次呼叫前，把 Memory 的一部分組裝進 Context。這也是為什麼 Step 2 要寫 `build_payload()`。

#### RAG vs Memory

- **Memory** 回答的是「我們之前說過什麼」。
- **RAG** 回答的是「文件裡寫了什麼」。

兩者都可能被放進 Context，但來源、更新頻率、檢索方式都不同。第 4 章有完整對照表。

#### Tool Calling vs Agent Loop

- **Tool Calling** 是一次「模型要求、程式執行、結果回傳」的來回。
- **Agent Loop** 是把這個來回放進迴圈，讓模型可以根據結果決定下一次要做什麼。

只有 Tool Calling 而沒有迴圈，仍然只是「單次工具呼叫」；有了迴圈與停止條件，才逐漸像 Agent。

---

## 1.6 易混淆觀念對照

### Memory vs RAG

| 比較項目 | Memory | RAG |
|---|---|---|
| 資料來源 | 對話歷史、使用者偏好、任務狀態 | 外部文件、知識庫、資料庫 |
| 主要問題 | 「我們剛剛說到哪？」 | 「這份文件怎麼寫？」 |
| 更新時機 | 每一輪對話後 | 文件更新時重建索引 |
| 常見儲存 | 記憶體陣列、Redis、關聯式資料庫 | 向量資料庫、搜尋引擎、檔案索引 |
| 失敗模式 | 視窗截斷導致失憶 | 檢索不到、檢索到錯的段落 |
| 本專案實作 | `history`、`MiniAgent.messages` | `load_chunks()`、`retrieve()` |

### Workflow vs Agent

| 比較項目 | 固定 Workflow | 自主 Agent |
|---|---|---|
| 控制流由誰決定 | 工程師寫死的 if/else、DAG | LLM 根據上下文即時決定 |
| 步驟數量 | 事先已知 | 事先不確定 |
| 可預測性 | 高 | 低 |
| 除錯難度 | 低 | 高，需要 trace |
| 成本 | 較穩定 | 可能因迴圈而暴增 |
| 適合場景 | 流程固定、合規要求高 | 開放式任務、需要判斷 |
| 本專案 | Step 4 的 `run_tool_loop` 較接近固定流程 | Step 5 的 `MiniAgent.run` |

實務上通常是混合：外層用 Workflow 管大方向，內層用 Agent 處理需要判斷的片段。

### 單次 Tool Calling vs Agent Loop

| 比較項目 | 單次 Tool Calling | Agent Loop |
|---|---|---|
| 工具呼叫次數 | 通常 1 次 | 0 到 N 次 |
| 是否根據結果改變策略 | 不一定 | 會 |
| 是否有停止條件 | 通常不需要 | 必須有 `max_steps` |
| 記憶 | 通常沒有 | 通常有 |
| 本專案 | Step 4 | Step 5 |

---

## 1.7 五個階段的演進圖

```mermaid
flowchart TD
    S1["Step 1<br/>Raw API<br/>單次 request / response"]
    S2["Step 2<br/>Memory<br/>messages 歷史 + 滑動視窗"]
    S3["Step 3<br/>RAG<br/>切塊 → 檢索 → 拼 Prompt"]
    S4["Step 4<br/>Tool Calling<br/>JSON Schema → 外層執行 → role=tool"]
    S5["Step 5<br/>Mini Agent<br/>Memory + RAG + Tools + Harness + 防呆"]

    S1 -->|"發現沒有記憶"| S2
    S2 -->|"發現沒有私有知識"| S3
    S3 -->|"發現只能被動閱讀"| S4
    S4 -->|"發現需要多步決策與煞車"| S5
```

每一步都不是「打掉重寫」，而是**在上一步的骨架上多加一層**。這也是本專案刻意把程式碼拆成五支檔案的原因：你可以清楚看到「多出來的那幾行，到底解決了什麼問題」。

---

## 1.8 專案檔案地圖

```text
llm-to-agent/
├── README.md                     ← 總覽、安裝、執行指南
├── requirements.txt              ← 只有 openai + python-dotenv
├── .env.example                  ← 雲端與本地模型的設定範本
├── .gitignore                    ← 避免把 .env 與快取提交
├── data/
│   └── knowledge.txt             ← Step 3 / Step 5 的檢索素材
├── docs/
│   ├── 01-overview-and-glossary.md   ← 你現在讀的這一章
│   ├── 02-raw-llm-api.md             ← 對應 step1
│   ├── 03-memory.md                  ← 對應 step2
│   ├── 04-rag.md                     ← 對應 step3
│   ├── 05-tool-calling.md            ← 對應 step4
│   ├── 06-harness-and-agent-loop.md  ← 對應 step5
│   ├── 07-engineering-and-safety.md  ← 實務工程與安全
│   └── 08-self-learning-log.md       ← 自學紀錄模板
└── examples/
    ├── common.py                 ← 共用 client 與終端機排版
    ├── step1_raw_api.py
    ├── step2_memory.py
    ├── step3_rag.py
    ├── step4_tool_calling.py
    └── step5_mini_agent.py
```

---

## 1.9 建議的閱讀與實作順序

1. 先讀本章，建立「LLM 不是 Agent」的直覺。
2. 讀第 2 章，執行 `step1`，親眼看到兩次獨立呼叫之間沒有記憶。
3. 讀第 3 章，執行 `step2`，觀察 `messages` 陣列如何長大、如何被截斷。
4. 讀第 4 章，先跑 `step3 --dry-run` 看檢索，再真的呼叫模型。
5. 讀第 5 章，執行 `step4`，把 `tool_calls` JSON 看清楚。
6. 讀第 6 章，執行 `step5`，觀察 `[Step n/8]` 的完整迴圈。
7. 讀第 7 章，回頭檢查自己的程式缺了哪些防呆。
8. 用第 8 章的模板，寫下自己的提問、盲點與檢核結果。

---

## 1.10 本章檢核

在進入下一章之前，請試著不看筆記回答：

1. 為什麼「模型回答得很好」不代表它是一個 Agent？
2. Memory 和 Context 的差別是什麼？為什麼 Memory 不會自動出現在 Context 裡？
3. Tool Calling 的流程中，哪一步是模型做的？哪一步是外層程式做的？
4. Harness 為什麼需要 `max_steps`？沒有它會發生什麼事？
5. RAG 和 Memory 都可能被放進 Prompt，但它們各自解決什麼問題？

如果有一題答不出來，沒關係，後面的章節會用程式碼把答案補齊。

---

下一章：[第 2 章：起點——拆解最原始的 LLM API](02-raw-llm-api.md)
