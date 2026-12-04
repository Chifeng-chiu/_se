# 第 13 週習題：用 AI 與 minilib 學習 Lean 4 形式化數學證明

本專案為課程第 13 週習題實作，目標是透過 **Lean 4** 搭配輕量級函式庫 **`lean-minilib`**，並在 AI 輔助除錯與學習的流程下，完成基礎命題邏輯與自然數代數的形式化數學證明（Formal Verification）。

---

## 1. 什麼是 Lean？它在幹嘛？

**Lean 4** 同時是一個**函數式程式語言（Functional Programming Language）**，也是一套**互動式定理證明器（Interactive Theorem Prover, ITP）**。

在傳統的數學課上，我們在紙上寫證明，最後靠老師或人類審稿人用肉眼檢查邏輯有沒有漏洞；但在 Lean 的世界裡，我們是**把數學證明寫成程式碼，交給編譯器（型別檢查器）來做 100% 嚴格的邏輯驗證**。

### 核心概念：程式即證明（Curry-Howard Correspondence）
Lean 的底層建立在「依賴型別理論（Dependent Type Theory）」上，簡單來說：
* **數學命題（Proposition） ＝ 程式的型別（Type）**
* **數學證明（Proof） ＝ 符合該型別的程式（Term）**

只要你寫出來的證明能通過 Lean 編譯器檢查（沒有紅線報錯、也沒有使用跳過證明的 `sorry` 關鍵字），就代表這段數學推導在最底層的公理系統下**絕對嚴謹、零邏輯漏洞**。

### 為什麼軟體工程與 AI 領域都在學 Lean？
1. **軟硬體形式化驗證**：在晶片設計、航空航太、密碼學或關鍵系統中，單元測試只能測出「有 Bug」，但形式化驗證可以從數學上證明「絕對沒有某類 Bug」。
2. **解決 AI 數學幻覺的終極武器**：大型語言模型（LLM）寫數學證明時常常會一本正經地胡說八道，但只要把 Lean 接在後面當「裁判」，AI 只要有一步推導不嚴謹，Lean 編譯器就會立刻報錯打槍。這也是目前「AI 輔助數學證明（AI for Math）」最熱門的研究方向。

---

## 2. 為什麼這次使用 `lean-minilib`？

Lean 官方生態系有一個非常龐大的數學函式庫叫 **Mathlib**，幾乎涵蓋了大學到研究所的所有數學定理，但缺點是體積龐大、初次下載與編譯極為耗時。

因此本習題採用老師提供的輕量級教材專案 [`lean-minilib`](https://github.com/ccc-lean/lean-minilib/)，讓我們能快速專注在「邏輯推導」與「證明策略（Tactics）」本身。此外，由於配套參考書 [`minilib 書 (Logic.html)`](https://ccc-lean.github.io/lean-minilib-books/book/html/Logic.html) 的版本偏舊，部分語法在現行 Lean 4 環境中已淘汰，這正好成為我們練習**「用 AI 協助翻譯舊語法、理解報錯訊息與重構證明」**的最佳實戰場景。

---

## 3. 這次專案我們做了什麼？

### 專案檔案結構
* `Week13_Proofs.lean`：本週核心實作檔案，包含 **10 個完整定理證明**，皆採用 Lean 4 原生核心語法撰寫，**0 Error、0 Warning、完全不使用 `sorry`**。
* `README_Week13.md`：本專案說明文件、語法差異筆記與證明拆解紀錄。

### 完成的證明清單（共 10 題）

#### 一、命題邏輯證明（對應 `Logic.html`，共 6 題）
這部分練習如何在沒有任何外部工具的情況下，純粹用邏輯規則拆解與組合命題：
1. **`syllogism`（三段論）**：已知 $P \to Q$ 且 $Q \to R$，證明 $P \to R$。
2. **`and_comm_proof`（且的交換律）**：證明 $P \land Q \to Q \land P$。
3. **`or_comm_proof`（或的交換律）**：證明 $P \lor Q \to Q \lor P$。
4. **`contrapositive`（逆否命題）**：證明 $(P \to Q) \to (\neg Q \to \neg P)$。
5. **`iff_symm_proof`（雙條件對稱性）**：證明 $(P \leftrightarrow Q) \to (Q \leftrightarrow P)$。
6. **`de_morgan_or`（笛摩根定律）**：證明 $\neg(P \lor Q) \leftrightarrow \neg P \land \neg Q$。

#### 二、自然數歸納法與基礎代數證明（共 4 題）
這部分從皮亞諾公理（Peano Axioms）的結構出發，利用數學歸納法（`induction`）與等式改寫（`rw`）證明看似理所當然的算術性質：
7. **`my_zero_add`（左加法單位元）**：證明對所有自然數 $n$，$0 + n = n$。
8. **`my_add_assoc`（自然數加法結合律）**：證明 $(a + b) + c = a + (b + c)$。
9. **`my_add_comm`（自然數加法交換律）**：證明 $a + b = b + a$（並複用前面自證的 `my_zero_add`）。
10. **`my_zero_mul`（零乘法性質）**：證明 $0 \times n = 0$。

---

## 4. 核心證明策略（Tactics）與 Proof State 拆解

在 Lean 4 的 `by` 證明區塊中，每一行指令（Tactic）都是在操作右側 **Infoview** 裡的狀態：把「待證目標（Goal，`⊢`）」一步步化簡，直到出現 `No goals` 代表證明完成。

### 本次實作使用的主要 Tactics

| Tactic | 白話功能說明 | 常見使用時機 |
|---|---|---|
| `intro` | 把前提收進口袋當已知條件 | 目標是 `P → Q` 或 `¬P` 時 |
| `apply` | 倒推法（用已知定理反推） | 目標是 `Q`，手上有 `P → Q`，改去證 `P` |
| `exact` | 直接交卷結案 | 手上的已知條件與目標完全一模一樣時 |
| `constructor` | 把目標拆成多個子目標 | 目標是 `P ∧ Q` 或 `P ↔ Q` 時 |
| `cases` | 把已知條件拆開或分情況討論 | 已知條件是 `P ∧ Q` 或 `P ∨ Q` 時 |
| `induction` | 數學歸納法 | 對自然數 `Nat` 進行 `zero` 與 `succ k` 兩階段證明 |
| `rw` | 等式代換（Rewrite） | 利用已知等式或歸納假設 `ih` 替換目標中的算式 |
| `rfl` | 反身性（Reflexivity） | 目標等號兩邊在定義上完全相同（如 `0 + 0 = 0`） |

### 代表性定理步驟拆解

#### 範例一：三段論 (`syllogism`)
```lean
theorem syllogism (P Q R : Prop) (hpq : P → Q) (hqr : Q → R) : P → R := by
  intro hp        -- 目標從 ⊢ P → R 變成 ⊢ R，並新增已知條件 hp : P
  apply hqr       -- 因為有 Q → R，倒推將目標從 ⊢ R 改為 ⊢ Q
  apply hpq       -- 因為有 P → Q，倒推將目標從 ⊢ Q 改為 ⊢ P
  exact hp        -- 目標 P 與 hp 完全吻合，達成 No goals！
