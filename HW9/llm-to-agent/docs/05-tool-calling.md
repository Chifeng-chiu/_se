# 第 5 章：Tool Calling 工具呼叫——幫大腦裝上手腳

> 對應程式碼：`examples/step4_tool_calling.py`
> 核心問題：模型是怎麼「使用工具」的？它真的會執行程式嗎？

---

## 5.0 與前一步的差異

Step 3 把檢索結果塞進 Prompt，模型仍然只是「讀資料、寫答案」。它不能要求外層程式去查時間、算數學或讀另一個檔案。

Step 4 在 request 裡多了 `tools`，在 response 裡多了 `tool_calls`，並在外層多了 `execute_tool()` 與一個工具迴圈。這是一個質變：模型開始能「要求」外部動作，而不只是被動閱讀。

但 Step 4 還不是完整的 Agent：它每次問題都從空白訊息開始，沒有記憶，也沒有把檢索包成工具。這些會在 Step 5 補上。

---

## 5.1 先打破一個大誤解：LLM 不會執行程式

### 白話比喻

你請一位顧問幫你查天氣。顧問不會自己走出去看天空，他會寫一張便條紙：

> 「請幫我查台北市現在的天氣。」

你把便條紙拿給助理，助理去查，再把結果回報給顧問。顧問從頭到尾都坐在電話亭裡。

Tool Calling 就是這張便條紙。模型輸出的不是「執行結果」，而是「我想呼叫哪個工具、用什麼參數」。

### 底層技術原理

當你在 request 裡附上 `tools` 陣列，模型可以選擇：

1. 直接回答（`finish_reason="stop"`）。
2. 要求呼叫一或多個工具（`finish_reason="tool_calls"`）。

要求呼叫時，回應的 `message.tool_calls` 會長這樣：

```json
[
  {
    "id": "call_abc123",
    "type": "function",
    "function": {
      "name": "calculate",
      "arguments": "{\"expression\": \"(128*7+36)/4\"}"
    }
  }
]
```

注意：`arguments` 是一個**字串**，內容是 JSON，不是已經解析好的 dict。這是很多初學者踩的坑。

### 對應程式碼

真正執行工具的是 `step4_tool_calling.py` 的 `execute_tool()`：

```python
def execute_tool(name: str, arguments: dict) -> tuple[bool, str]:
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
    except Exception as exc:
        return False, f"ERROR: {type(exc).__name__}: {exc}"
```

模型沒有辦法跳過這段程式直接呼叫 `calculate()`。它只能「要求」，要不要執行、怎麼執行，完全由你的程式決定。

---

## 5.2 完整時序圖

```mermaid
sequenceDiagram
    autonumber
    participant U as 使用者
    participant H as 外層程式（Harness）
    participant L as LLM
    participant F as 工具函式
    participant E as 環境

    U->>H: 現在幾點？順便算 (128*7+36)/4
    H->>L: messages + tools（JSON Schema）
    L-->>H: finish_reason=tool_calls<br/>tool_calls=[get_current_time, calculate]
    Note over H: 模型只回傳 JSON，沒有執行任何程式
    H->>F: get_current_time(timezone="Asia/Taipei")
    F-->>H: "2026-11-27 10:07:17 …"
    H->>F: calculate(expression="(128*7+36)/4")
    F-->>H: "233"
    H->>L: 追加兩則 role="tool" 訊息
    L-->>H: 最終答案（finish_reason=stop）
    H-->>U: 現在台北時間是…；計算結果是 233
```

圖中的關鍵是第 3 步到第 6 步：模型與工具之間沒有直接連線，所有動作都經過外層程式。

---

## 5.3 工具描述：JSON Schema 是給模型看的說明書

模型怎麼知道有哪些工具？靠你提供的 `tools` 陣列。以下是 `step4` 的計算機工具：

```python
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
}
```

| 欄位 | 作用 | 寫不好的後果 |
|---|---|---|
| `name` | 工具的唯一名稱 | 模型呼叫不存在的名字 |
| `description` | 告訴模型「什麼時候該用」 | 模型不知道何時用、亂用 |
| `parameters.type` | 參數的型別 | 模型送出錯誤結構 |
| `properties` | 每個參數的名稱、型別、說明 | 參數名對不上，`TypeError` |
| `required` | 必填欄位 | 模型漏填，函式缺參數 |

### 寫 description 的技巧

好的 description 會回答三個問題：

1. **這個工具做什麼？**（查時間、算數學、讀檔案）
2. **什麼時候該用？**（「當使用者問現在幾點時」）
3. **有什麼限制？**（「只能讀 data/ 目錄」、「只支援四則運算」）

模型是根據這些文字做選擇的。description 寫得含糊，模型就會亂猜。

---

## 5.4 模型回傳的 `tool_calls`

當模型決定使用工具，回應會包含：

```json
{
  "choices": [
    {
      "message": {
        "role": "assistant",
        "content": null,
        "tool_calls": [
          {
            "id": "call_abc123",
            "type": "function",
            "function": {
              "name": "get_current_time",
              "arguments": "{\"timezone\": \"Asia/Taipei\"}"
            }
          },
          {
            "id": "call_def456",
            "type": "function",
            "function": {
              "name": "calculate",
              "arguments": "{\"expression\": \"(128*7+36)/4\"}"
            }
          }
        ]
      },
      "finish_reason": "tool_calls"
    }
  ]
}
```

三個容易忽略的細節：

1. `content` 可能是 `null`。不要假設它一定有文字。
2. 一次可能回傳多個 `tool_calls`（平行工具呼叫）。你的迴圈要逐一處理。
3. 每個 `tool_call` 都有唯一的 `id`，之後的 `tool` 訊息必須用同一個 `id` 對應。

---

## 5.5 把結果送回模型：`role="tool"`

執行完工具後，要新增一則 `role="tool"` 的訊息：

```json
{
  "role": "tool",
  "tool_call_id": "call_abc123",
  "content": "2026-11-27 10:07:17 Asia/Taipei（星期五）"
}
```

| 欄位 | 必填 | 說明 |
|---|---|---|
| `role` | 是 | 固定是 `"tool"` |
| `tool_call_id` | 是 | 對應哪一個 `tool_call` |
| `content` | 是 | 執行結果字串；錯誤也放這裡 |
| `name` | 部分端點需要 | 工具名稱；本專案省略，靠 `tool_call_id` 對應 |

### 為什麼錯誤也要放進 `content`？

因為對 Agent 來說，錯誤不是「程式掛了」，而是「環境給了新資訊」。例如：

```text
ERROR: FileNotFoundError: 找不到檔案：data/pricing.txt。
data/ 目前可用檔案：knowledge.txt
```

模型看到這段，就有機會改用 `knowledge.txt` 或改用 `search_knowledge`。如果你把例外直接往外丟，Agent 就失去了一次自我修正的機會。

---

## 5.6 程式碼拆解：`run_tool_loop()`

`step4` 的核心迴圈如下（簡化版）：

```python
for round_no in range(1, max_rounds + 1):
    response = chat_completion(client, settings, messages, tools=TOOLS, temperature=0)
    message = response.choices[0].message

    assistant_entry = {"role": "assistant", "content": message.content or ""}
    if message.tool_calls:
        assistant_entry["tool_calls"] = [tc.model_dump() for tc in message.tool_calls]
    messages.append(assistant_entry)

    if not message.tool_calls:
        return message.content or ""

    for tool_call_item in message.tool_calls:
        name = tool_call_item.function.name
        raw_arguments = tool_call_item.function.arguments or "{}"
        arguments = json.loads(raw_arguments)
        success, result = execute_tool(name, arguments)
        messages.append({
            "role": "tool",
            "tool_call_id": tool_call_item.id,
            "content": result,
        })
```

### 四個必須做對的步驟

| 步驟 | 為什麼 |
|---|---|
| 把 assistant 的 `tool_calls` 存進 `messages` | 下一輪模型才知道自己剛剛要求了什麼 |
| 用 `json.loads()` 解析 `arguments` | SDK 給你的是字串，不是 dict |
| 用原本的 `tool_call.id` 當 `tool_call_id` | 對不上會被 API 拒絕 |
| 把工具結果 append 回去 | 模型才有東西可以根據 |

少做任何一個，輕則模型重複呼叫，重則 API 回 400。

---

## 5.7 三個工具各自示範什麼？

`step4_tool_calling.py` 提供三個工具，刻意涵蓋不同類型：

| 工具 | 類型 | 教學重點 |
|---|---|---|
| `get_current_time` | 唯讀、外部狀態 | 模型沒有即時資訊，必須查 |
| `calculate` | 純函式 | 模型不會心算，必須算 |
| `read_text_file` | 唯讀、有權限邊界 | 工具要有安全限制，不能亂讀 |

### `read_text_file` 的安全設計

```python
target = (PROJECT_ROOT / path).resolve()
data_root = DATA_DIR.resolve()

if not target.is_relative_to(data_root):
    raise PermissionError(f"只能讀取 data/ 目錄下的檔案，拒絕存取：{path}")
```

這段做了兩件事：

1. **限制目錄**：即使模型要求讀 `.env`，也會被拒絕。
2. **解析真實路徑**：`resolve()` 會處理 `..` 與符號連結，避免路徑逃逸。

這是工具權限最小化的最小示範。正式系統還需要更多層防護，第 7 章會談。

---

## 5.8 預期終端機輸出

```text
══════════════════════════════════════════════════════════════════════════════
  Step 4：Tool Calling —— LLM 只出張嘴，外層程式才動手
══════════════════════════════════════════════════════════════════════════════
  Base URL : https://api.openai.com/v1
  Model    : gpt-4o-mini
  本檔提供三個工具：
    - get_current_time: 查詢指定時區的目前日期與時間。…
    - calculate: 計算數學四則運算表達式…
    - read_text_file: 讀取 data/ 目錄下的 UTF-8 文字檔…

══════════════════════════════════════════════════════════════════════════════
  測試案例：時間 + 計算（同一輪可能要求兩個工具）
══════════════════════════════════════════════════════════════════════════════

▌ 問題：現在台北時間是幾點？另外幫我算 (128 * 7 + 36) / 4 是多少。
──────────────────────────────────────────────────────────────────────────────

--- Round 1/6 ---
  [Harness] 送出 2 則訊息給 LLM
  [Usage] prompt=412, completion=58, total=470
  [LLM 回傳的 tool_calls]
[
  {
    "id": "call_abc123",
    "type": "function",
    "function": {
      "name": "get_current_time",
      "arguments": "{\"timezone\":\"Asia/Taipei\"}"
    }
  },
  {
    "id": "call_def456",
    "type": "function",
    "function": {
      "name": "calculate",
      "arguments": "{\"expression\":\"(128*7+36)/4\"}"
    }
  }
]
  [Tool Call] get_current_time({"timezone":"Asia/Taipei"})
  [Tool Result/成功] get_current_time: 2026-11-27 10:07:17 Asia/Taipei（星期五）
  [Tool Call] calculate({"expression":"(128*7+36)/4"})
  [Tool Result/成功] calculate: 233

--- Round 2/6 ---
  [Harness] 送出 6 則訊息給 LLM
  [Usage] prompt=596, completion=42, total=638

[助理]
現在台北時間是 2026 年 11 月 27 日上午 10 點 7 分；`(128 * 7 + 36) / 4` 的計算結果是 233。
  [Harness] 本題總 token：1,108
```

第二個案例會看到模型呼叫 `read_text_file`，第三個案例會看到 `calculate` 回傳 `ERROR: ZeroDivisionError: 除數不能為 0`，模型再解釋「不能除以零」。

---

## 5.9 MCP：把「工具插座」標準化

### 白話比喻

如果每個電器都用不同的插頭，你家裡會堆滿轉接頭。MCP（Model Context Protocol）想做的是**統一插座規格**：工具提供者寫一次 server，任何支援 MCP 的 client 都能接上。

### 底層技術原理

MCP 定義了幾個核心概念：

| 概念 | 作用 | 類比 |
|---|---|---|
| **Tools** | 可執行的函式，帶 JSON Schema | 插座上的電器 |
| **Resources** | 可讀取的資料，例如檔案、資料庫紀錄 | 檔案櫃 |
| **Prompts** | 可重用的提示範本 | 標準表單 |
| **Transport** | client 與 server 的溝通方式（stdio、HTTP） | 電線 |

對 Agent 開發者來說，MCP 的價值是：

1. **工具可重用**：不用為每個框架重寫一次 GitHub、Slack、資料庫整合。
2. **權限集中管理**：MCP server 可以統一控管認證與存取範圍。
3. **生態系互通**：同一個 server 可以被不同的 Agent 產品使用。

```mermaid
flowchart LR
    A["Agent A（Python）"] --> M["MCP Client"]
    B["Agent B（TypeScript）"] --> M["MCP Client"]
    M <-->|"標準協定"| S1["MCP Server：檔案"]
    M <-->|"標準協定"| S2["MCP Server：資料庫"]
    M <-->|"標準協定"| S3["MCP Server：GitHub"]
```

### 但 MCP 沒有改變底層事實

即使有了 MCP，模型仍然只是產生「呼叫意圖」。MCP client 收到意圖後，透過協定請 server 執行，再把結果回傳。**執行仍然發生在模型之外。**

MCP 解決的是「整合介面不統一」的痛點，不是「模型會自己執行程式」的魔法。

---

## 5.10 常見錯誤

| 錯誤 | 原因 | 解法 |
|---|---|---|
| `400 tool_call_id not found` | `tool` 訊息的 id 與 `tool_calls` 對不上 | 用同一個 `tool_call.id` |
| 模型重複呼叫同一個工具 | 沒把 assistant 的 `tool_calls` 存回 messages | 補上 `assistant_entry["tool_calls"]` |
| `arguments` 解析失敗 | 把字串當成 dict 用 | 先 `json.loads()`，並處理 `JSONDecodeError` |
| 模型只回文字、不呼叫工具 | 模型不支援 tools，或 description 太模糊 | 換模型、把 description 寫清楚 |
| 工具執行後模型仍說不知道 | 忘了把 `role="tool"` 結果送回去 | 檢查 messages 內容 |
| 模型呼叫不存在的工具 | schema 名稱與 registry 不一致 | 用同一份常數產生 schema 與 registry |

---

## 5.11 本章重點回顧

1. LLM 不會執行程式；它只會輸出 `tool_calls` JSON。
2. 工具的描述（JSON Schema）是模型決定要不要用的唯一依據。
3. 一次可能有多個 `tool_calls`，每個都要用對應的 `tool_call_id` 回傳結果。
4. 工具錯誤要轉成字串放進 `role="tool"`，這是 Agent 自我修正的養分。
5. MCP 標準化的是整合介面，不是執行模型。

---

## 5.12 練習

1. 新增一個 `get_weather` 工具，但故意讓它回傳「無法取得天氣」的錯誤，觀察模型怎麼反應。
2. 把 `calculate` 的 description 改得很模糊（例如「算東西」），看模型是否還會正確使用。
3. 故意在 `execute_tool()` 裡把 `tool_call_id` 改錯，觀察 API 的錯誤訊息。
4. 把 `read_text_file` 的路徑限制拿掉，試著讀 `.env`，再想想為什麼這樣很危險。
5. 查閱 MCP 官方文件，列出三個你日常會用到的 MCP server。

---

下一章：[第 6 章：Shell / Harness 與回饋迴圈——組裝完整 Agent](06-harness-and-agent-loop.md)
