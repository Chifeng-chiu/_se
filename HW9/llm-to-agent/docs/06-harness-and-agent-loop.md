# 第 6 章：Shell / Harness 與回饋迴圈——組裝完整 Agent

> 對應程式碼：`examples/step5_mini_agent.py`
> 核心問題：把 LLM、工具、記憶、檢索放在一起，為什麼還需要一層「外殼」？這一層到底管了什麼？

---

## 6.0 與前一步的差異

Step 4 每次問題都從空白的 `messages` 開始，工具迴圈只處理「這一個問題」。它沒有跨問題記憶，也沒有把檢索包成工具，更沒有 token 預算。

Step 5 把五個零件裝進同一個 `MiniAgent`：

| 新增的能力 | 解決的問題 |
|---|---|
| `self.messages` 跨任務保存 | 讓 Agent 記得先前的對話與任務 |
| `search_knowledge` 工具 | 把 Step 3 的檢索變成模型可主動呼叫的能力 |
| `MiniAgent.run()` 的 `for step` 迴圈 | 讓模型能連續決策，而不是只做一次工具來回 |
| `max_steps` / `max_turns` / `token_budget` | 防止暴走、失憶與成本失控 |
| `[Step n/max_steps]` 與工具 log | 讓整個決策過程可觀察、可除錯 |

如果 Step 4 是「一次工具呼叫」，Step 5 就是「一個會自己決定要不要再呼叫工具的小型作業系統」。

---

## 6.1 白話比喻：Harness 是 Agent 的「作業系統」

想像一台機器人：

- **LLM** 是大腦，負責判斷。
- **Tools** 是手腳，負責動作。
- **Memory** 是筆記本，記住發生過什麼。
- **RAG** 是檔案櫃，提供外部知識。
- **Harness** 是作業系統與專案經理：決定何時把資料送給大腦、何時讓手腳動作、動作失敗怎麼辦、什麼時候該強制關機。

沒有 Harness，大腦再聰明也只是一個會聊天的模型；有了 Harness，才有「感知 → 決策 → 行動 → 觀察 → 再決策」的循環。

### 底層技術原理

Harness 本質上是一個控制迴圈：

```text
while 還沒完成 and 步數 < max_steps:
    1. 組裝 Context（system + 記憶 + 工具描述）
    2. 呼叫 LLM
    3. 如果 LLM 要求工具：
         a. 執行工具
         b. 把結果或錯誤寫回 Context
         c. 回到步驟 1
    4. 否則：
         回傳最終答案
```

這個迴圈就是 **Agent Loop**。它讓模型能根據環境回饋改變下一步，而不是一次把答案想完。

### 對應程式碼

`step5_mini_agent.py` 的 `MiniAgent.run()` 就是這個迴圈的實作：

```python
for step in range(1, self.max_steps + 1):
    payload = self._payload()
    response = chat_completion(..., payload, tools=TOOL_SCHEMAS, temperature=0)
    message = response.choices[0].message

    if not message.tool_calls:
        return message.content or ""

    for item in message.tool_calls:
        success, result = execute_tool(item.function.name, arguments, self.registry)
        self.messages.append({
            "role": "tool",
            "tool_call_id": item.id,
            "content": result,
        })
```

短短十幾行，就是 Agent 的心臟。

---

## 6.2 完整 Agent 系統全景圖

```mermaid
flowchart TB
    subgraph AGENT["Agent"]
        direction TB

        subgraph HARNESS["Shell / Harness（控制外殼）"]
            CTX["1. 組裝 Context<br/>system + memory + tools"]
            LOOP["2. while step < max_steps"]
            DISPATCH["3. 工具執行器<br/>parse args → call function"]
            NORMALIZE["4. 錯誤正規化<br/>exception → ERROR 字串"]
            GUARD["5. 防呆<br/>max_steps / token budget / 權限"]
            TRACE["6. Trace / 日誌<br/>Step、tool、usage"]
        end

        LLM["LLM（接收 input）<br/>messages + tools → 文字或 tool_calls"]
        TOOLS["Tools<br/>get_current_time<br/>calculate<br/>read_text_file<br/>search_knowledge"]
        MEM["Memory<br/>messages 歷史<br/>滑動視窗 / 摘要"]
        RAG["RAG<br/>chunks + retrieve<br/>data/knowledge.txt"]

        CTX --> LOOP
        LOOP --> LLM
        LLM -->|"tool_calls（只是 JSON）"| DISPATCH
        DISPATCH --> TOOLS
        TOOLS -->|"結果或錯誤"| NORMALIZE
        NORMALIZE --> MEM
        MEM --> CTX
        RAG --> TOOLS
        GUARD -.->|"超過上限就停止"| LOOP
        TRACE -.->|"記錄每一步"| LOOP
        LLM -->|"最終答案"| OUT["使用者"]
    end

    ENV["外部環境 Environment<br/>檔案系統、時間、知識庫、API"]
    TOOLS <-->|"讀取 / 查詢 / 執行"| ENV
```

### 這張圖比第 1 章多了什麼？

第 1 章是概念圖，這一章是**責任圖**。每一個箭頭都對應到 `MiniAgent` 裡的一個方法或一段邏輯：

| 圖上的元件 | 程式碼位置 | 責任 |
|---|---|---|
| 組裝 Context | `MiniAgent._payload()` | 套用滑動視窗，補上 system |
| while 迴圈 | `MiniAgent.run()` 的 `for step in ...` | 控制步數與流程 |
| 工具執行器 | `execute_tool()` | 解析參數、呼叫函式 |
| 錯誤正規化 | `execute_tool()` 的 `except` | 把例外轉成模型看得懂的字串 |
| 防呆 | `max_steps`、`token_budget` | 防止暴走與成本失控 |
| Trace | 每個 `print()` | 讓人看得懂 Agent 在想什麼 |
| Memory | `self.messages` | 跨步驟、跨任務的對話狀態 |
| RAG | `build_registry()` 的 `search_knowledge` | 把檢索包成工具 |

---

## 6.3 Harness 到底管了哪些事？

很多人以為 Harness 只是「一個 while 迴圈」，其實它至少管了八件事：

| 職責 | 沒有它會怎樣 | 本專案的做法 |
|---|---|---|
| **Context 組裝** | 模型看不到歷史或工具 | `_payload()` + `trim_messages()` |
| **工具註冊與分派** | 模型要求了卻沒人執行 | `build_registry()` + `execute_tool()` |
| **參數解析** | `arguments` 是字串，直接呼叫會爆 | `json.loads()` + 型別檢查 |
| **錯誤正規化** | 一個例外就讓整個 Agent 掛掉 | 把例外轉成 `ERROR: ...` 字串 |
| **迴圈控制** | 模型可能無限呼叫工具 | `max_steps` |
| **成本控制** | 上下文與工具結果越滾越大 | `token_budget`、`max_turns` |
| **權限控制** | 模型可能讀到 `.env` 或亂寫檔 | `read_text_file` 限制在 `data/` |
| **可觀測性** | 出錯時不知道哪一步壞掉 | `[Step n/max_steps]`、tool log、usage |

### 為什麼錯誤正規化這麼重要？

因為 Agent 的「智慧」有很大一部分來自**看到錯誤後調整**。如果你把例外直接往外丟：

```python
result = read_text_file(path)  # FileNotFoundError → 程式結束
```

Agent 就死了。但如果你把它轉成字串：

```python
except Exception as exc:
    return False, f"ERROR: {type(exc).__name__}: {exc}"
```

模型下一輪會看到：

```text
ERROR: FileNotFoundError: 找不到檔案：data/pricing.txt。
data/ 目前可用檔案：knowledge.txt
```

它就有機會說：「那我改讀 `knowledge.txt`。」這就是第 5 章鋪陳、第 6 章驗收的自我修正能力。

---

## 6.4 複合任務的完整序列圖

Step 5 的預設任務刻意設計成「先失敗、再修正、再計算」：

```mermaid
sequenceDiagram
    autonumber
    participant U as 使用者
    participant H as MiniAgent（Harness）
    participant L as LLM
    participant T as Tools
    participant E as 環境

    U->>H: 複合任務（讀 pricing.txt → 查知識庫 → 計算）
    H->>L: Step 1：messages + 4 個工具
    L-->>H: tool_calls: read_text_file("data/pricing.txt")
    H->>T: 執行 read_text_file
    T->>E: 讀取檔案
    E-->>T: 檔案不存在
    T-->>H: ERROR: FileNotFoundError…
    H->>L: Step 2：追加 role=tool 的錯誤
    L-->>H: tool_calls: search_knowledge("max_steps 防呆")
    H->>T: 執行 search_knowledge
    T->>E: 檢索 knowledge.txt
    E-->>T: 第 6 節：max_steps 建議 8
    T-->>H: 段落文字
    H->>L: Step 3：追加檢索結果
    L-->>H: tool_calls: calculate("8*(4+1)")
    H->>T: 執行 calculate
    T-->>H: 40
    H->>L: Step 4：追加計算結果
    L-->>H: 最終答案（不再呼叫工具）
    H-->>U: max_steps=8，最多約 40 秒
```

注意 Step 2：模型不是「重試同一個失敗呼叫」，而是**改用另一個工具**。這是因為錯誤訊息裡明確列出了可用檔案，模型才有足夠資訊做決策。

---

## 6.5 程式碼拆解：`MiniAgent` 的五個部分

### 6.5.1 初始化：把零件裝進來

```python
class MiniAgent:
    def __init__(self, client, settings, chunks, *, max_steps=8, max_turns=6,
                 token_budget=20_000, debug=False):
        self.client = client
        self.settings = settings
        self.max_steps = max(1, max_steps)
        self.max_turns = max(1, max_turns)
        self.token_budget = max(1_000, token_budget)
        self.debug = debug

        self.registry = build_registry(chunks)
        self.messages = [{"role": "system", "content": SYSTEM_PROMPT}]
        self.total_tokens = 0
        self.last_steps = 0
```

| 參數 | 作用 | 為什麼要有上限 |
|---|---|---|
| `max_steps` | 最多幾次 LLM 決策 | 防止無限迴圈 |
| `max_turns` | 記憶最多保留幾輪 | 防止 context 無限成長 |
| `token_budget` | 單一任務最多燒多少 token | 防止帳單失控 |
| `debug` | 是否印出完整 payload | 除錯用，平常關掉 |

### 6.5.2 記憶：完整歷史 vs 送出視窗

```python
def _payload(self) -> list[dict]:
    return trim_messages(self.messages, max_turns=self.max_turns, notify=True)
```

這裡有一個很重要的設計：**`self.messages` 保留完整歷史，`_payload()` 只取最近幾輪。** 為什麼不直接截斷 `self.messages`？

- 完整歷史可以用來除錯、稽核、之後做摘要。
- 只截斷「送出的內容」不會破壞內部的 tool_call 配對。
- 之後如果要做長期記憶，可以從完整歷史裡挑選重要事實。

### 6.5.3 主迴圈：每一步都印出來

```python
for step in range(1, self.max_steps + 1):
    self.last_steps = step
    payload = self._payload()

    print(f"[Step {step}/{self.max_steps}] 送出 {len(payload)} 則訊息，等待 LLM 決定下一步…")

    response = chat_completion(..., payload, tools=TOOL_SCHEMAS, temperature=0)
    message = response.choices[0].message

    assistant_entry = {"role": "assistant", "content": message.content or ""}
    if message.tool_calls:
        assistant_entry["tool_calls"] = [item.model_dump() for item in message.tool_calls]
    self.messages.append(assistant_entry)

    if not message.tool_calls:
        return message.content or ""
```

三個關鍵：

1. **先印再送**：出問題時知道是哪一步。
2. **assistant 訊息一定要存**：包含 `tool_calls`，否則下一輪模型會失憶。
3. **沒有 tool_calls 就是最終答案**：這是迴圈的唯一正常出口。

### 6.5.4 工具執行：錯誤也要回傳

```python
for item in message.tool_calls:
    name = item.function.name
    raw_arguments = item.function.arguments or "{}"

    try:
        arguments = json.loads(raw_arguments)
    except json.JSONDecodeError as exc:
        success, result = False, f"ERROR: 參數不是合法 JSON（{exc}）"
    else:
        success, result = execute_tool(name, arguments, self.registry)

    self.messages.append({
        "role": "tool",
        "tool_call_id": item.id,
        "content": result,
    })
```

即使參數不是合法 JSON，也要產生一則 `tool` 訊息。否則 API 會抱怨「你要求了工具，卻沒有回傳結果」。

### 6.5.5 防呆：兩種煞車

```python
if self.total_tokens >= self.token_budget:
    warn(f"已達 token 預算 {self.token_budget:,}，Harness 強制停止。")
    return "（已達 token 預算上限，任務未完成）"

# for 迴圈跑完還沒 return
warn(f"已達 max_steps={self.max_steps}，Harness 強制停止。")
return "（已達最大步數，任務未完成）"
```

| 煞車 | 觸發條件 | 保護什麼 |
|---|---|---|
| `max_steps` | 決策次數用完 | 防止鬼打牆、無限工具呼叫 |
| `token_budget` | 累計 token 超過 | 防止成本失控、context 爆炸 |

注意：這兩種停止都會回傳「任務未完成」，而不是假裝成功。這是可信任 Agent 的基本誠實。

---

## 6.6 為什麼模型會「自己修正」？

Step 5 的複合任務不是靠模型一次想通，而是靠三件事：

1. **錯誤訊息具體**：不是「失敗」，而是「找不到 `data/pricing.txt`，可用檔案有 `knowledge.txt`」。
2. **工具描述清楚**：`search_knowledge` 的 description 說明了它會查 `data/knowledge.txt`。
3. **System prompt 要求修正**：

```text
2. 工具回傳以 ERROR 開頭時，請閱讀錯誤訊息，調整參數或改用其他工具；
   不要重複完全相同的失敗呼叫。
```

這三件事加起來，模型才有足夠的「環境資訊」做出不同選擇。如果錯誤訊息只寫「error」，模型很可能重試同一個呼叫，然後撞上 `max_steps`。

### 自我修正不是萬能

模型仍可能：

- 忽略錯誤，繼續硬幹。
- 改用另一個也錯的工具。
- 把錯誤解釋成「已完成」。
- 陷入兩個工具之間的來回。

所以 Harness 的防呆與日誌仍然必要。Agent 的可靠性不是「相信模型」，而是「設計一個讓模型容易做對、做錯也能被發現的環境」。

---

## 6.7 預期終端機輸出

以下是複合任務的示意輸出（模型與供應商不同時，文字與步數會略有差異）：

```text
══════════════════════════════════════════════════════════════════════════════
  Step 5：Mini Agent —— 會記憶、會查資料、會用工具、會修正
══════════════════════════════════════════════════════════════════════════════
  Base URL : https://api.openai.com/v1
  Model    : gpt-4o-mini
  知識庫：14 個段落（knowledge.txt）
  工具：calculate、get_current_time、read_text_file、search_knowledge
  防呆：max_steps=8, max_turns=6, token_budget=20,000

▌ 任務類型：composite
──────────────────────────────────────────────────────────────────────────────
[使用者] 請完成以下複合任務，並且「實際呼叫工具」，不要憑空回答：
1. 先呼叫 read_text_file 讀取 data/pricing.txt…
2. 如果該檔案不存在…改用 search_knowledge 查詢「max_steps 防呆 建議值」。
3. 取得建議值後，用 calculate 計算…
4. 用 3 句以內的繁體中文總結…

[Step 1/8] 送出 2 則訊息，等待 LLM 決定下一步…
  [Usage] prompt=486, completion=52, total=538
  [Harness] Token 累計：538 / 20,000
[Step 1/8] LLM 決定呼叫 1 個工具：read_text_file
  [Harness] 執行 read_text_file({"path": "data/pricing.txt"})
  [Tool Result/失敗] read_text_file: ERROR: FileNotFoundError: 找不到檔案：
  data/pricing.txt。data/ 目前可用檔案：knowledge.txt

[Step 2/8] 送出 4 則訊息，等待 LLM 決定下一步…
  [Usage] prompt=642, completion=48, total=690
  [Harness] Token 累計：1,228 / 20,000
[Step 2/8] LLM 決定呼叫 1 個工具：search_knowledge
  [Harness] 執行 search_knowledge({"query": "max_steps 防呆 建議值", "top_k": 3})
  [Tool Result/成功] search_knowledge: [1] 分數 0.74｜標題：6. Agent Loop 與
  max_steps 防呆 ## 6. Agent Loop 與 max_steps 防呆 Agent 可以拆成五個零件…

[Step 3/8] 送出 6 則訊息，等待 LLM 決定下一步…
  [Usage] prompt=1,284, completion=44, total=1,328
  [Harness] Token 累計：2,556 / 20,000
[Step 3/8] LLM 決定呼叫 1 個工具：calculate
  [Harness] 執行 calculate({"expression": "8*(4+1)"})
  [Tool Result/成功] calculate: 40

[Step 4/8] 送出 8 則訊息，等待 LLM 決定下一步…
  [Usage] prompt=1,462, completion=68, total=1,530
  [Harness] Token 累計：4,086 / 20,000

[Final Answer]
知識庫建議 `max_steps` 預設值為 8，硬上限不超過 12 [1]。依照每次 LLM 呼叫
4 秒、每次工具執行 1 秒計算，跑滿 8 步最多約需 8 × (4 + 1) = 40 秒 [2]。
其中 8 來自 `search_knowledge`，40 來自 `calculate`。

[Harness] 任務結束：共 4 步、4,086 tokens。

▌ 觀察重點
──────────────────────────────────────────────────────────────────────────────
  1. 每一步都是『LLM 決定 → Harness 執行 → 結果回饋』的循環。
  2. 第一次讀檔失敗不是 bug，而是刻意設計的錯誤回饋場景。
  3. 模型看到 ERROR 後改用 search_knowledge，這就是自我修正。
  4. max_steps 與 token_budget 是防止 Agent 暴走的兩道煞車。
  5. 想觀察煞車，執行：python examples/step5_mini_agent.py --max-steps 2
```

### 觀察重點

| 行 | 意義 |
|---|---|
| `[Step 1/8]` | 第 1 次決策，不是第 1 個工具 |
| `LLM 決定呼叫 1 個工具` | 模型輸出 `tool_calls`，還沒執行 |
| `[Harness] 執行 …` | 真正執行動作的是外層程式 |
| `[Tool Result/失敗]` | 錯誤被正規化成字串 |
| `[Step 2/8]` | 模型看到錯誤後，重新決策 |
| `[Final Answer]` | 模型不再要求工具，迴圈正常結束 |

---

## 6.8 故意踩煞車：`--max-steps 2`

想親眼看到防呆，可以跑：

```bash
python examples/step5_mini_agent.py --max-steps 2
```

輸出會停在：

```text
[Step 2/8] LLM 決定呼叫 1 個工具：search_knowledge
  [Harness] 執行 search_knowledge(...)
  [Tool Result/成功] search_knowledge: …

[注意] 已達 max_steps=2，Harness 強制停止。
  這是防呆，不是失敗：與其讓 Agent 無限迴圈，不如帶著目前狀態停下。
  可以調高 --max-steps，或把任務拆成更小的步驟。
```

這個設計的重點是：**停止時要說清楚為什麼停、停在這裡意味著什麼。** 不要讓使用者以為任務成功了。

---

## 6.9 固定 Workflow 與自主 Agent 的分水嶺

```mermaid
flowchart LR
    subgraph WF["固定 Workflow"]
        W1["讀取檔案"] --> W2["抽取欄位"] --> W3["分類"] --> W4["寄信"]
    end

    subgraph AG["自主 Agent"]
        A1["LLM 判斷下一步"] --> A2{"需要工具？"}
        A2 -- "是" --> A3["執行工具"] --> A4["觀察結果"] --> A1
        A2 -- "否" --> A5["給出答案"]
    end
```

| 問題 | 固定 Workflow | 自主 Agent |
|---|---|---|
| 誰決定下一步？ | 工程師 | LLM |
| 步驟數量 | 事先已知 | 動態 |
| 失敗處理 | 每個步驟寫好 | 模型根據錯誤調整 |
| 測試 | 可用固定輸入驗證 | 需要 trace 與評估集 |
| 風險 | 流程僵化 | 成本、迴圈、不可預測 |
| 適合 | 合規、重複性高 | 開放式、需要判斷 |

### 分水嶺不是「有沒有用 LLM」

很多 Workflow 也用了 LLM（例如分類、摘要），但那仍然是固定流程。真正的分水嶺是：**控制流由誰決定？**

Step 4 的 `run_tool_loop()` 比較接近固定流程：它只處理「一個問題的工具來回」。Step 5 的 `MiniAgent.run()` 則讓模型在同一個任務裡連續決定要用哪個工具、要不要換工具、什麼時候結束。這就是從 Workflow 跨到 Agent 的那一步。

---

## 6.10 本章重點回顧

1. Harness 是 Agent 的控制外殼，負責 Context、工具分派、錯誤正規化、防呆與日誌。
2. Agent Loop 是「思考 → 行動 → 觀察 → 再思考」，不是一次把答案想完。
3. 錯誤要變成模型看得懂的資料，而不是讓程式直接崩潰。
4. `max_steps` 與 `token_budget` 是兩道必要的煞車，停止時要誠實說明。
5. Workflow 與 Agent 的分水嶺是「控制流由誰決定」，不是「有沒有用 LLM」。

---

## 6.11 練習

1. 執行 `--max-steps 2`，觀察 Agent 停在哪一步，並思考如何把任務拆成更小的步驟。
2. 把 `token_budget` 設成 `1000`，觀察它多快觸發。
3. 在 `SYSTEM_PROMPT` 加一條規則：「每次呼叫工具前，先用一句話說明理由。」觀察輸出變化。
4. 新增一個 `save_note` 工具，把最終答案寫進 `data/notes.md`，並思考這個工具需要什麼權限與人工確認。
5. 把 `search_knowledge` 從工具清單移除，觀察 Agent 在讀檔失敗後會怎麼做。

---

下一章：[第 7 章：真實 Agent 的工程挑戰與防呆設計](07-engineering-and-safety.md)
