# 第 4 章：RAG 檢索增強生成——幫大腦外掛知識庫

> 對應程式碼：`examples/step3_rag.py`
> 核心問題：模型沒看過你的私有文件，要怎麼讓它回答得有憑有據，而不是胡說八道？

---

## 4.0 與前一步的差異

Step 2 的記憶只存在「我們聊過什麼」。模型仍然只能根據對話內容回答，沒有外部知識；你也不可能把整本文件貼進每一輪對話。

Step 3 多了三件事：

| 多出來的能力 | 解決的問題 |
|---|---|
| `load_chunks()` | 把長文件切成可獨立閱讀、可檢索的段落 |
| `tokenize()` / `score_chunk()` / `retrieve()` | 不用 embedding API，也能先跑通檢索流程 |
| `build_rag_prompt()` | 把 top-k 段落與問題一起送進模型，並要求引用 |

Step 3 仍然沒有工具呼叫，也沒有迴圈；它只是把「查資料」這件事從模型腦袋移到外層程式。

---

## 4.1 白話比喻：考試前先翻書

想像你要回答一個關於公司內部規章的問題。你有兩種做法：

1. **憑記憶回答**：你可能記得大概，但細節容易錯，甚至會自信地編造。
2. **先翻規章，再回答**：你先找到相關章節，照著內容回答，必要時標註「第 3 頁第 2 條」。

RAG（Retrieval-Augmented Generation）就是第二種。它不會把整本規章塞進模型腦袋，而是：

1. 事先把文件切成小塊。
2. 把每個小塊變成可搜尋的索引。
3. 使用者提問時，先找出最相關的幾塊。
4. 把這幾塊與問題一起放進 Prompt，請模型根據它們回答。

### 底層技術原理

標準的 RAG 流程有四個階段：

```mermaid
flowchart LR
    A["原始文件<br/>Markdown / PDF / HTML"] --> B["Chunking<br/>切成語意完整的段落"]
    B --> C["Embedding<br/>每段轉成向量"]
    C --> D["向量資料庫<br/>建立索引"]
    Q["使用者問題"] --> QE["問題轉成向量"]
    QE --> E["Retrieval<br/>找 top-k 相近段落"]
    D --> E
    E --> F["Generation<br/>段落 + 問題拼成 Prompt"]
    F --> G["LLM 產生有根據的答案"]
```

| 階段 | 做什麼 | 常見工具 | 本專案的做法 |
|---|---|---|---|
| Chunking | 把長文件切成段落 | 依標題、固定長度、語意切分 | 用 `## ` 標題切 |
| Embedding | 把文字轉成語意向量 | `text-embedding-3-small`、BGE、E5 | 用中文 bigram + 英文關鍵字集合 |
| Retrieval | 找最相近的 top-k | 餘弦相似度、向量資料庫 | 關鍵字覆蓋率 + 標題加成 |
| Generation | 把資料放進 Prompt | 任意 LLM | `build_rag_prompt()` |

### 對應程式碼

`step3_rag.py` 的 `main()` 把這四步串起來：

```python
chunks = load_chunks(KNOWLEDGE_PATH)          # Chunking
hits = retrieve(query, chunks, top_k=args.top_k)  # Retrieval（含輕量「向量化」）
prompt = build_rag_prompt(query, hits)        # Generation 的輸入
response = chat_completion(client, settings, [{"role": "user", "content": prompt}])
```

---

## 4.2 Chunking：切得好，檢索才會準

### 白話比喻

把一本書撕成紙片，如果每張紙片只撕到半句話，檢索到了也讀不懂。如果一張紙片包含三章，又太長、太雜。切塊的目標是：**每一塊都能獨立讀懂，而且長度適中。**

### 常見切法

| 切法 | 做法 | 優點 | 缺點 |
|---|---|---|---|
| 固定字元數 | 每 500 字切一刀 | 簡單、長度可控 | 可能切斷句子或表格 |
| 依段落 | 用空行切 | 保留語意 | 長度不均 |
| 依標題 | 用 Markdown `##` 切 | 結構清楚、可保留主題 | 依賴文件格式 |
| 語意切分 | 用模型判斷語意邊界 | 品質最好 | 成本高、流程複雜 |
| 重疊視窗 | 每塊重疊 10~20% | 降低邊界資訊遺失 | 索引變大、可能重複檢索 |

本專案用「依標題切」，因為 `data/knowledge.txt` 本來就是一個個 `##` 章節。`load_chunks()` 的重點如下：

```python
raw = path.read_text(encoding="utf-8")
parts = re.split(r"(?m)^##\s+", raw)

for part in parts[1:]:
    lines = part.splitlines()
    heading = lines[0].strip()
    body = "\n".join(lines[1:]).strip()
    text = f"## {heading}\n{body}".strip()
    if body:
        chunks.append(Chunk(index=len(chunks) + 1, heading=heading, text=text))
```

`(?m)` 讓 `^` 匹配每一行的開頭；`re.split` 會把文件切成「前言 + 每個 `##` 章節」。前言也保留成一個 chunk，避免文件開頭的說明被丟掉。

### Chunk 太大或太小會怎樣？

| 問題 | 現象 | 調整方向 |
|---|---|---|
| 太大 | 檢索到一大段，模型找不到重點；prompt token 暴增 | 切小一點，或先做段落摘要 |
| 太小 | 缺少上下文，答案片段化 | 加大 chunk，或加入前後文重疊 |
| 邊界切斷 | 表格、程式碼、句子被腰斬 | 用語意切分，或保留標題與前後段 |

實務上沒有唯一正解，通常要用真實問題集做評估。先求「可讀」，再求「可搜」。

---

## 4.3 Embedding：把文字變成語意座標

### 白話比喻

想像一個巨大的地圖，每個句子都是地圖上的一個點。意思相近的句子，點與點的距離就近；意思差很遠的，距離就遠。Embedding 就是把文字放到這張地圖上的座標。

### 底層技術原理

Embedding 模型會把一段文字轉成一個固定長度的浮點數向量，例如 1536 維。檢索時：

1. 文件段落 → 向量 → 存進索引。
2. 使用者問題 → 向量。
3. 計算問題向量與每個段落向量的相似度（常用餘弦相似度）。
4. 取分數最高的 top-k。

這樣做的好處是**語意泛化**：問「如何降低成本」也能找到寫著「減少開銷」的段落，即使字面不完全相同。

### 本專案為什麼不用 Embedding？

因為教學目標是「看見流程」，不是「追求最佳檢索品質」。如果一開始就引入 embedding API 與向量資料庫，讀者會被安裝、金鑰、索引格式分散注意力，反而看不清 RAG 的骨架。

所以 `step3_rag.py` 用了一個零依賴的替代方案：**中文 bigram + 英文關鍵字的集合**。

---

## 4.4 輕量檢索：中文 bigram 與覆蓋率

### 為什麼不用 `text.split()`？

中文沒有空白分詞。`"我喜歡吃蘋果".split()` 只會得到一個元素，無法比較。用單字比對又太容易誤命中（「的」、「是」、「我」到處都是）。

### bigram 的做法

把連續兩個中文字當成一個詞彙：

```text
記憶系統 → 記憶、憶系、系統
防呆設計 → 防呆、呆設、設計
```

這樣「記憶」與「系統」都會被保留下來，而且不需要斷詞器。

`step3_rag.py` 的 `tokenize()`：

```python
def tokenize(text: str) -> set[str]:
    lowered = text.lower()
    tokens: set[str] = set(_WORD_RE.findall(lowered))

    cjk_only = "".join(_CJK_RE.findall(lowered))
    tokens.update(cjk_only[i : i + 2] for i in range(len(cjk_only) - 1))
    return tokens
```

- 英文與數字用 `[a-zA-Z0-9_]+` 抓，所以 `max_steps`、`RAG`、`gpt-4o` 都能保留。
- 中文只取漢字，忽略標點與空白，再切成 bigram。

### 計分方式

```python
coverage = len(overlap) / max(1, len(query_tokens))
heading_bonus = 0.35 * len(heading_overlap) / max(1, len(query_tokens))
score = coverage + heading_bonus
```

| 成分 | 意義 | 為什麼這樣設計 |
|---|---|---|
| `coverage` | 問題的詞彙有多少比例出現在 chunk 裡 | 避免長 chunk 因為字多而佔便宜 |
| `heading_bonus` | 標題命中的額外加分 | 標題通常最能代表段落主題 |
| 丟棄 0 分 | 完全沒有重疊就不放進 Prompt | 避免用不相關資料污染模型 |

這種做法是「字面檢索」，不是「語意檢索」。它很適合當 baseline：快、可解釋、可離線測試，但遇到同義詞就沒轍。

---

## 4.5 把檢索結果拼進 Prompt

檢索只是找到資料，真正讓模型「照著資料回答」的是 Prompt 的約束。`build_rag_prompt()` 做了四件事：

```python
def build_rag_prompt(query: str, hits: list[Hit]) -> str:
    references = format_hits(hits, include_score=False)
    return (
        "你是一個嚴謹的繁體中文知識助理。\n"
        "請只根據下方【參考資料】回答問題，不要使用參考資料以外的知識。\n"
        "如果參考資料不足以回答，請明確說「知識庫沒有提到這個問題」，不要猜測。\n"
        "回答時請用 [1]、[2] 標註你引用的段落。\n\n"
        "【參考資料】\n"
        f"{references}\n\n"
        "【問題】\n"
        f"{query}\n\n"
        "【作答規則】\n"
        "1. 先給出直接答案，再補充必要的細節。\n"
        "2. 每個關鍵數字或名詞後面加上對應的引用編號。\n"
        "3. 若資料互相矛盾，請指出矛盾之處。\n"
    )
```

| 約束 | 目的 |
|---|---|
| 只能根據參考資料 | 降低幻覺 |
| 資料不足要說不知道 | 避免硬掰 |
| 用 `[1]`、`[2]` 標註 | 讓答案可追溯 |
| 指出矛盾 | 避免模型擅自選一個版本 |

注意：Prompt 約束不是萬靈丹。模型仍可能忽略指令，所以正式系統還需要評估與人工抽查。

---

## 4.6 程式碼拆解：一次完整的 RAG 查詢

`step3_rag.py` 的 `main()` 流程：

```python
chunks = load_chunks(KNOWLEDGE_PATH)

for query in queries:
    hits = retrieve(query, chunks, top_k=args.top_k)
    print_hits(query, hits)

    prompt = build_rag_prompt(query, hits)
    response = chat_completion(
        client,
        settings,
        [{"role": "user", "content": prompt}],
        temperature=0,
    )
    assistant_says(response.choices[0].message.content or "")
```

三個值得注意的設計：

1. **每次查詢都重新檢索**。知識庫不變時可以快取，但教學版本先求正確。
2. **沒有命中就不硬塞資料**。`retrieve()` 會丟掉 0 分的 chunk，Prompt 會顯示「知識庫沒有找到相關段落」。
3. **temperature 設 0**。RAG 要的是根據資料回答，不是創意發揮。

---

## 4.7 預期輸出：先看 `--dry-run`

強烈建議先跑 `--dry-run`，它不需要 API 金鑰，可以確認切塊與檢索是否符合預期：

```bash
python examples/step3_rag.py --dry-run
```

```text
══════════════════════════════════════════════════════════════════════════════
  Step 3：RAG —— 切塊、檢索、把段落拼進 Prompt
══════════════════════════════════════════════════════════════════════════════
  知識檔：…/llm-to-agent/data/knowledge.txt
  切塊結果：14 個 chunk
    - chunk 01｜ 172 字｜> 這份文件是 `examples/step3_rag.py`（RAG）與 `e
    - chunk 02｜ 343 字｜## 1. LLM 是什麼：下一個 token 的機率模型
    - chunk 03｜ 400 字｜## 2. Stateless：API 不會幫你記住上一句話
    …
    - chunk 07｜ 449 字｜## 6. Agent Loop 與 max_steps 防呆

▌ 檢索：Agent 的 max_steps 應該設多少？
──────────────────────────────────────────────────────────────────────────────
  排名  分數    段落標題
  ----  ------  ------------------------------------------
  1     0.53    6. Agent Loop 與 max_steps 防呆
  2     0.34    11. Workflow 與 Agent 的差別
  3     0.29    7. Token 預算與成本控制

  [1] 命中詞彙：max_steps、agent、應該
      Agent 可以拆成五個零件：LLM（大腦）、Tools（手腳）…
  [2] 命中詞彙：agent、多少
      Workflow 是事先寫好的固定流程…
  [3] 命中詞彙：max_steps、agent
      Token 同時是上下文長度的單位，也是帳單的單位…
  （--dry-run：略過模型呼叫）

▌ 檢索：Ollama 本地模型要怎麼設定？
──────────────────────────────────────────────────────────────────────────────
  排名  分數    段落標題
  ----  ------  ------------------------------------------
  1     0.60    9. 本地模型：Ollama 的 OpenAI 相容端點
  2     0.44    12. 常見錯誤排查
  3     0.15    1. LLM 是什麼：下一個 token 的機率模型

▌ 檢索：高雄明天會下雨嗎？
──────────────────────────────────────────────────────────────────────────────
  [注意] 沒有任何段落命中關鍵字。這代表問題可能超出知識庫範圍。
```

從這個輸出可以看到三件事：

1. 切塊結果與檔案的 `##` 章節一致，沒有把句子切斷。
2. `max_steps` 問題正確命中第 6 節，而且標題加分讓它排第一。
3. 天氣問題完全沒有命中，這是好事：與其亂檢索，不如誠實說沒有資料。

### 真的呼叫模型

```bash
python examples/step3_rag.py
```

```text
▌ 檢索：Agent 的 max_steps 應該設多少？
…
[助理]
知識庫建議 `max_steps` 預設值為 8，硬上限不要超過 12 [1]。這是為了避免模型
鬼打牆、工具重複失敗或成本失控 [1]。

[Usage] prompt=1,842, completion=96, total=1,938
```

```text
▌ 檢索：高雄明天會下雨嗎？
…
[助理]
知識庫沒有提到這個問題，因此我無法根據現有資料回答高雄明天的天氣。
```

第二個回答才是 RAG 應有的行為：**不知道就說不知道**。

---

## 4.8 輕量檢索 vs 正式 Embedding

| 比較項目 | 本專案的 bigram 檢索 | 正式 Embedding + 向量資料庫 |
|---|---|---|
| 相依套件 | 無 | embedding 模型、向量資料庫 |
| 語意理解 | 只懂字面重疊 | 懂同義詞與語意相近 |
| 同義詞查詢 | 容易漏 | 表現較好 |
| 可解釋性 | 高，能列出命中詞 | 較低，只能看相似度分數 |
| 索引成本 | 幾乎為零 | 需要建索引、更新索引 |
| 適合 | 教學、小型固定文件、baseline | 生產環境、大量文件、多語系 |
| 失敗模式 | 問「省錢」找不到「降低成本」 | 檢索到語意相近但事實錯誤的段落 |

### 升級路徑

如果你要把 Step 3 換成正式版本，可以照這個順序：

1. **先保留 chunking 與 prompt**：這兩部分與檢索方式無關，換 embedding 不用重寫。
2. **加入 embedding 模型**：把每個 chunk 轉成向量，存成 `[(chunk, vector)]`。
3. **加入相似度計算**：先用 numpy 手算餘弦相似度，確認流程正確，再換向量資料庫。
4. **加入 rerank**：先檢索 top-20，再用交叉編碼器或 LLM 重新排序 top-5。
5. **加入評估**：準備 20~50 個問題與標準答案，量測 recall@k 與答案正確率。
6. **加入引用與版本**：每個 chunk 帶來源檔名、段落編號、更新時間。

### 一個常見誤解

> 「用了 RAG 就不會幻覺。」

錯。RAG 只降低幻覺，不能消除。模型仍可能：

- 忽略檢索到的資料，照自己的記憶回答。
- 把不同段落的內容拼錯。
- 過度推論資料沒寫的結論。
- 被文件中的 Prompt Injection 影響。

所以正式系統還需要：嚴格的 Prompt、答案引用、離線評估、人工抽查，以及第 7 章談的防護設計。

---

## 4.9 本章重點回顧

1. RAG 的四階段：Chunking → Embedding → Retrieval → Generation。
2. 切塊要「可獨立讀懂、長度適中」，依標題切是常見的實務做法。
3. Embedding 把文字變成語意座標，能用來找同義詞；bigram 只懂字面重疊。
4. Prompt 要明確要求「只根據參考資料」與「資料不足就說不知道」。
5. 先跑 `--dry-run` 檢查檢索，再花錢呼叫模型，是最便宜的除錯方式。

---

## 4.10 練習

1. 把 `top_k` 改成 1 與 5，觀察答案的完整性與 token 用量。
2. 新增一個 `## 14. 常見問答` 章節到 `knowledge.txt`，重新跑 `--dry-run`，確認它被切成新的 chunk。
3. 故意問一個字面不同但語意相近的問題（例如「要怎麼避免 Agent 跑到破產？」），觀察 bigram 檢索是否命中「Token 預算」。
4. 修改 `build_rag_prompt()`，要求模型在答案最後列出「使用到的段落編號」，比較輸出差異。
5. 畫出如果你要加入 embedding，`load_chunks()`、`retrieve()`、`main()` 各需要改哪幾行。

---

下一章：[第 5 章：Tool Calling 工具呼叫——幫大腦裝上手腳](05-tool-calling.md)
