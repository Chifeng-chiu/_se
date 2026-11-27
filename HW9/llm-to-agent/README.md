# 從 LLM API 到 Agent：用純 Python 手刻一個極簡 Agent

> 一份「看得到每個細節」的教學專題。
> 不使用 LangChain、LlamaIndex、CrewAI、AutoGen。
> 只用 **Python 標準函式庫 + `openai` 官方 SDK + `python-dotenv`**，從一次 HTTP 呼叫開始，逐步長出 Memory、RAG、Tool Calling 與 Agent Loop。

---

## 這個專案在做什麼？

很多人學 Agent，是從「安裝一個框架、照範例貼上」開始。這樣可以很快跑出 demo，但出了問題往往不知道從何除錯：是模型沒回 tool_calls？是記憶被截斷？是工具參數型別錯？還是迴圈根本沒把結果送回去？

這個專案反過來做：**先把框架拆掉，只留下最原始的零件。**

五個階段，每一步只多加一層能力：

| 階段 | 檔案 | 多出來的能力 | 解決的問題 |
|---|---|---|---|
| Step 1 | [`examples/step1_raw_api.py`](examples/step1_raw_api.py) | 單次 Chat Completions | 先看清楚 request / response |
| Step 2 | [`examples/step2_memory.py`](examples/step2_memory.py) | `messages` 歷史 + 滑動視窗 | 對話不再一句就失憶 |
| Step 3 | [`examples/step3_rag.py`](examples/step3_rag.py) | 切塊、檢索、拼 Prompt | 模型能回答私有知識 |
| Step 4 | [`examples/step4_tool_calling.py`](examples/step4_tool_calling.py) | JSON Schema + 外層執行 | 模型能要求外部動作 |
| Step 5 | [`examples/step5_mini_agent.py`](examples/step5_mini_agent.py) | Memory + RAG + 多工具 + Harness + 防呆 | 能連續決策、從錯誤中修正 |

每一步的程式碼都是**完整可執行**的，不是片段。文件會明確指出「跟上一歩相比，多了哪幾行、為什麼要加」。

---

## 總架構圖

```mermaid
flowchart LR
    subgraph AGENT["Agent"]
        direction TB
        H["Shell / Harness<br/>控制外殼<br/>while 迴圈、防呆、日誌"]
        L["LLM（接收 input）<br/>messages + tools"]
        T["Tool<br/>Python 函式 + JSON Schema"]
        M["Memory<br/>messages、摘要、外部儲存"]
        R["RAG<br/>chunking、retrieval"]

        H -->|"1. 組裝 Context"| L
        L -->|"2. tool_calls 或最終答案"| H
        H -->|"3. 執行工具"| T
        T -->|"4. 結果或錯誤"| H
        H <--> M
        H <--> R
        H -->|"5. 結果寫回 messages"| L
    end

    ENV["外部環境 Environment<br/>檔案、時間、知識庫、API"]
    T <-->|"讀取 / 查詢 / 執行"| ENV
```

一句話總結：

> **LLM 負責決定，Harness 負責控制，Tool 負責行動，Memory 負責記得，RAG 負責查資料。**

更完整的名詞解釋與序列圖，請看 [第 1 章](docs/01-overview-and-glossary.md)。

---

## 環境需求

| 項目 | 版本 / 說明 |
|---|---|
| Python | 3.10 以上（本專案以 3.14 測試） |
| 作業系統 | Windows / macOS / Linux 皆可 |
| 模型端點 | OpenAI、Gemini 相容端點、Ollama、vLLM、LM Studio 等 |
| 相依套件 | 只有 `openai` 與 `python-dotenv` |

---

## 安裝

### 1. 進入專案目錄

```bash
cd llm-to-agent
```

### 2. 建立虛擬環境（建議）

**Windows PowerShell：**

```powershell
python -m venv .venv
.\.venv\Scripts\Activate.ps1
```

**macOS / Linux：**

```bash
python3 -m venv .venv
source .venv/bin/activate
```

### 3. 安裝相依套件

```bash
python -m pip install -r requirements.txt
```

### 4. 建立 `.env`

**Windows PowerShell：**

```powershell
Copy-Item .env.example .env
```

**macOS / Linux：**

```bash
cp .env.example .env
```

然後打開 `.env`，填入你要用的端點。三個變數是所有範例共用的：

```dotenv
OPENAI_BASE_URL=https://api.openai.com/v1
OPENAI_API_KEY=sk-你的金鑰
OPENAI_MODEL=gpt-4o-mini
```

---

## 三種常見設定

### A. OpenAI 官方

```dotenv
OPENAI_BASE_URL=https://api.openai.com/v1
OPENAI_API_KEY=sk-...
OPENAI_MODEL=gpt-4o-mini
```

### B. Google Gemini 的 OpenAI 相容端點

```dotenv
OPENAI_BASE_URL=https://generativelanguage.googleapis.com/v1beta/openai/
OPENAI_API_KEY=你的_GEMINI_API_KEY
OPENAI_MODEL=gemini-2.5-flash
```

注意結尾是 `/v1beta/openai/`，不是 `/v1`。

### C. 本地 Ollama

先安裝 [Ollama](https://ollama.com/)，在另一個終端機執行：

```bash
ollama serve
ollama pull qwen2.5:7b
```

`.env`：

```dotenv
OPENAI_BASE_URL=http://localhost:11434/v1
OPENAI_API_KEY=ollama
OPENAI_MODEL=qwen2.5:7b
```

本地端點的 API key 可以填任意非空字串。`common.py` 偵測到 `localhost` 時，若 key 為空也會自動補上 `ollama`。

> 注意：不是所有本地模型都支援 tool calling。若 Step 4 / Step 5 只回文字、不產生 `tool_calls`，請換成支援 tools 的模型（例如 `qwen2.5:7b` 或更新版本）。

---

## 執行指南

所有指令都在專案根目錄執行。

### Step 1：最原始的 API 呼叫

```bash
python examples/step1_raw_api.py
```

**你應該看到：**

- 實驗 A：模型回覆「收到，小明。」
- 實驗 B：另一次獨立呼叫，模型不知道名字。
- 實驗 C：手動把歷史塞回去，模型就知道名字了。

這一步證明：**記憶不是模型內建的，是呼叫端重送歷史。**

### Step 2：多輪記憶與滑動視窗

```bash
python examples/step2_memory.py
```

進階觀察：

```bash
python examples/step2_memory.py --max-turns 1   # 故意讓它失憶
python examples/step2_memory.py --interactive   # 自己跟它聊
```

**你應該看到：**

- 每一輪的 `history` 逐漸變長。
- `max_turns=1` 時，先前的自我介紹被丟掉，模型回答不知道。
- payload 中出現「較早的對話已被截斷」的 system 提示。

### Step 3：RAG 檢索

先跑不需要金鑰的檢索：

```bash
python examples/step3_rag.py --dry-run
```

**你應該看到：**

- `data/knowledge.txt` 被切成 14 個 chunk。
- `max_steps` 問題命中第 6 節。
- 天氣問題完全沒有命中。

再真的呼叫模型：

```bash
python examples/step3_rag.py
python examples/step3_rag.py --query "MCP 是什麼？"
python examples/step3_rag.py --show-prompt
```

**你應該看到：**

- 有命中的問題，答案會引用 `[1]`、`[2]`。
- 沒命中的問題，模型會說「知識庫沒有提到」。

### Step 4：Tool Calling

```bash
python examples/step4_tool_calling.py
```

**你應該看到：**

- `[LLM 回傳的 tool_calls]` 印出一段 JSON。
- `[Harness]` 或 `[Tool Call]` 執行真正的 Python 函式。
- 計算 `1/0` 時，工具回傳 `ERROR: ZeroDivisionError`，模型解釋不能除以零。

這一步證明：**LLM 只產出 JSON，執行的是外層程式。**

### Step 5：完整 Mini Agent

```bash
python examples/step5_mini_agent.py
```

**你應該看到：**

```text
[Step 1/8] LLM 決定呼叫 1 個工具：read_text_file
  [Harness] 執行 read_text_file({"path": "data/pricing.txt"})
  [Tool Result/失敗] ERROR: FileNotFoundError…

[Step 2/8] LLM 決定呼叫 1 個工具：search_knowledge
  [Tool Result/成功] … max_steps 建議值為 8 …

[Step 3/8] LLM 決定呼叫 1 個工具：calculate
  [Tool Result/成功] calculate: 40

[Step 4/8] 不再呼叫工具
[Final Answer] … max_steps=8，最多約 40 秒 …
```

其他玩法：

```bash
python examples/step5_mini_agent.py --task simple
python examples/step5_mini_agent.py --task rag
python examples/step5_mini_agent.py --max-steps 2      # 觀察防呆
python examples/step5_mini_agent.py --interactive      # 自己下任務
python examples/step5_mini_agent.py --debug            # 印出完整 payload
```

---

## 完整章節目錄

| 章 | 標題 | 內容 | 對應程式碼 |
|---|---|---|---|
| 1 | [全景地圖與核心名詞白話對照](docs/01-overview-and-glossary.md) | 為什麼 LLM 不是 Agent、名詞速查、系統全景圖 | 無 |
| 2 | [起點——拆解最原始的 LLM API](docs/02-raw-llm-api.md) | Request / Response、角色分工、無狀態、三大限制 | `step1` |
| 3 | [Memory 記憶系統怎麼做出來的](docs/03-memory.md) | 歷史重送、滑動視窗、摘要、長期記憶 | `step2` |
| 4 | [RAG 檢索增強生成](docs/04-rag.md) | Chunking → Embedding → Retrieval → Generation | `step3` |
| 5 | [Tool Calling 工具呼叫](docs/05-tool-calling.md) | JSON Schema、tool_calls、role=tool、MCP | `step4` |
| 6 | [Shell / Harness 與回饋迴圈](docs/06-harness-and-agent-loop.md) | Harness 職責、Agent Loop、錯誤自癒、Workflow vs Agent | `step5` |
| 7 | [真實 Agent 的工程挑戰與防呆設計](docs/07-engineering-and-safety.md) | max_steps、token 預算、重試、HITL、Prompt Injection | `step5` |
| 8 | [我的 AI 自學歷程與觀念檢核](docs/08-self-learning-log.md) | 提問紀錄、盲點對照、五題靈魂拷問（空白模板） | 全部 |

建議閱讀順序：1 → 2 → 3 → 4 → 5 → 6 → 7 → 8。每讀完一章，就跑一次對應的程式。

---

## 專案結構

```text
llm-to-agent/
├── README.md
├── requirements.txt
├── .env.example
├── .gitignore
├── data/
│   └── knowledge.txt
├── docs/
│   ├── 01-overview-and-glossary.md
│   ├── 02-raw-llm-api.md
│   ├── 03-memory.md
│   ├── 04-rag.md
│   ├── 05-tool-calling.md
│   ├── 06-harness-and-agent-loop.md
│   ├── 07-engineering-and-safety.md
│   └── 08-self-learning-log.md
└── examples/
    ├── common.py
    ├── step1_raw_api.py
    ├── step2_memory.py
    ├── step3_rag.py
    ├── step4_tool_calling.py
    └── step5_mini_agent.py
```

### 各檔案職責

| 檔案 | 職責 | 不含什麼 |
|---|---|---|
| `common.py` | 讀 `.env`、建 client、終端機排版、token 估算、訊息截斷 | 不含 Agent 邏輯 |
| `step1` | 單次 API 呼叫與無狀態實驗 | 不含記憶 |
| `step2` | 歷史陣列與滑動視窗 | 不含檢索與工具 |
| `step3` | 切塊、檢索、RAG Prompt | 不含工具呼叫 |
| `step4` | 工具 schema、執行器、單一問題的工具迴圈 | 不含跨問題記憶 |
| `step5` | 完整 Mini Agent：Memory + RAG + Tools + Harness | 不含框架 |

---

## 設計原則

### 1. 不用高階 Agent 框架

沒有 LangChain、LlamaIndex、CrewAI、AutoGen。原因不是這些框架不好，而是這個專案的目標是**理解**，不是**快速交付**。

當你看完 Step 5，你應該能自己回答：

- `messages` 陣列怎麼組？
- `tool_calls` 怎麼解析？
- 工具錯誤怎麼回饋？
- 迴圈什麼時候停？
- 記憶怎麼截斷？

這些問題，框架會幫你回答，但也會把答案藏起來。

### 2. 雲端與本地共用同一條路徑

所有範例都只讀三個變數：

```dotenv
OPENAI_BASE_URL=...
OPENAI_API_KEY=...
OPENAI_MODEL=...
```

換供應商時，只改 `.env`，不改程式。這是 OpenAI 相容介面最大的價值。

### 3. 文件與程式碼一對一

第 2～6 章直接對應 `step1`～`step5`。文件中的程式碼片段是從實際檔案節錄，不是另外寫的 pseudocode。終端機輸出也以實際跑過的格式為準（模型文字會因供應商而異）。

### 4. 每個範例都能單獨執行

不需要先跑 Step 1 才能跑 Step 5。每一支檔案都有自己的 docstring、進口點與錯誤提示。

### 5. 錯誤要能被看見

- 缺少 `.env`：給中文指示，不是丟 traceback。
- API 401 / 404 / 連線失敗：給排查方向。
- 工具錯誤：轉成字串回饋給模型。
- 超過步數 / 預算：誠實說「任務未完成」。

---

## 常見問題

### Q1：執行時說找不到 `python-dotenv` 或 `openai`

```bash
python -m pip install -r requirements.txt
```

如果你用虛擬環境，請確認已經 activate。

### Q2：`401 Unauthorized`

- 檢查 `OPENAI_API_KEY` 是否正確。
- 確認金鑰屬於 `OPENAI_BASE_URL` 指向的供應商。
- Ollama 的 key 可以填 `ollama`。

### Q3：`404 Not Found`

- 檢查 `OPENAI_MODEL` 名稱。
- Gemini 相容端點結尾是 `/v1beta/openai/`。
- Ollama 端點結尾是 `/v1`。

### Q4：`Connection refused`

本地伺服器沒開：

```bash
ollama serve
```

或確認 vLLM / LM Studio 的埠號。

### Q5：模型只回文字，不呼叫工具

- 該模型可能不支援 `tools` 參數。
- 先跑 Step 1～3 確認基本連線。
- 換成支援 tool calling 的模型（例如 `qwen2.5:7b` 或雲端模型）。

### Q6：中文輸出變亂碼

`common.py` 會嘗試把 stdout 切成 UTF-8。若仍然異常，設定環境變數：

**Windows PowerShell：**

```powershell
$env:PYTHONIOENCODING="utf-8"
```

**macOS / Linux：**

```bash
export PYTHONIOENCODING=utf-8
```

### Q7：Agent 一直重複呼叫同一個工具

- 檢查工具回傳的錯誤訊息是否具體。
- 確認 `SYSTEM_PROMPT` 有要求它根據錯誤調整。
- 用 `--max-steps 2` 觀察它卡在哪一步。
- 必要時把任務拆小。

### Q8：Step 5 跑不到 4 步就停了

- 模型可能一次要求多個工具，步數計算的是「LLM 決策次數」，不是工具數量。
- 也可能是模型直接給出答案，沒有照劇本走。這是正常的，Agent 不是錄影帶。

---

## 自我檢查：這樣算不算真的懂了？

試著不看程式碼回答：

1. 為什麼清空 `messages` 陣列，模型就失憶？
2. `tool_calls` 的 `arguments` 是什麼型別？為什麼不能直接 `**arguments`？
3. 為什麼滑動視窗要以「輪」為單位？
4. RAG 的哪一個階段最容易造成「檢索到錯的段落」？
5. `max_steps` 和 `token_budget` 各自保護什麼？

如果答不出來，第 8 章有更完整的五題靈魂拷問與空白模板。

---

## 授權與使用

這份教材是為學習與教學而寫。你可以自由修改、用於課程或個人專案。若你要公開發布，請保留原始出處與這份說明。

程式碼刻意保持精簡，不代表生產環境的最佳實踐。正式上線前，請參考[第 7 章](docs/07-engineering-and-safety.md)的檢查清單，補上權限、沙箱、人工確認、trace 與評估。

---

## 開始吧

```bash
python examples/step1_raw_api.py
```

從最小的一步開始。當你看見 `messages` 陣列如何長大、`tool_calls` 如何被執行、錯誤如何變成下一輪的養分，你就會發現：

> Agent 不是魔法，是一連串可以被拆解、被觀察、被修正的工程選擇。
