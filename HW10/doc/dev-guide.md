# minilib 開發者指南：設計想法與證明方法

這份文件不是使用手冊（見 `README.md` 與 `Examples/`），
而是解釋 minilib **為什麼這樣設計**、以及**函式庫內部的證明是怎麼寫出來的**。
目標讀者：想讀懂 `Minilib/` 原始碼、或想貢獻新定理的人。

---

## 1. 設計想法

### 1.1 極小化：只依賴 Lean core

minilib 不依賴 Mathlib。整個函式庫約 5,500 行，編譯產物（`.olean`）約 4.6 MB，
因為 Lean 的證明檢查只需要 **kernel + 本庫的公理與定理**。
規模小到可以考慮讓純前端（WASM）的 Lean 檢查器離線載入。

代價是：沒有 Mathlib 的 `ring`、`linarith` 與數千條引理。因此每一層只挑選最重要的定理。
v1.0 以前只用 core 的 `simp`／`omega`／`decide`，證明寫法偏手工（見第 2 節）；
**v1.1 起允許 core 的 `grind`**（透過 `Minilib.Grind` 的橋接，同時取代 `ring` 與 `linarith`），
使用政策見第 5 節。

### 1.2 公理透明：每層的公理是「看得見的」

本庫的核心承諾：**使用者能明確知道每個定理的驗證依據**。
做法有三：

1. **公理數量極少且集中**。例如邏輯層唯一公理是排中律：
   ```lean
   axiom em (p : Prop) : p ∨ ¬ p
   ```
2. **代數結構的公理就是 class 欄位**。`Monoid`/`Group`/`Ring`/`Field`
   的每個欄位（`mul_assoc`、`add_left_neg`、`mul_inv_cancel`…）
   就是該結構的公理清單，寫在 `Minilib/Algebra.lean` 裡一目了然。
3. **每個模組檔頭附公理清單**，彙整於 `doc/axioms.md`。
   並且任何定理都可以隨時稽核：
   ```lean
   #print axioms Minilib.ProbSpace.p_compl
   -- 依賴：propext, Minilib.Real, Minilib.em, instLinearOrderedFieldReal, Quot.sound
   ```
   若某定理意外混入 `sorryAx`，這裡會立刻現形。

### 1.3 分層：上層只依賴下層

依賴圖見 [README](../README.md#模組)。只需要邏輯與代數時，就不必載入微積分。
每層檔頭註明自己引入了哪些公理，沒寫的就是零公理層
（`Set`、`Geometry`、`Polynomial`、`Complex` 都不新增公理）。

### 1.4 幾個關鍵的取捨

| 決策 | 理由 | 放棄了什麼 |
|---|---|---|
| 集合定義為謂詞 `Set α := α → Prop` | 零公理、零依賴；外延性由 `funext`＋`propext` 導出 | 不做 ZFC 集合理論、不有大基數 |
| 實數直接公理化（`axiom Real : Type`） | 從 ℚ 構造實數（Cauchy 列/Dedekind 割切）是 Mathlib 中最龐大的部分之一 | `Real` 不是可計算型別；所有用到 `Real` 的定義要 `noncomputable` |
| 距離用「距離平方」`distSq` | 開方函數的存在性需要從完備性另證，成本高 | 語句以平方距離呈現 |
| 機率先做抽象機率空間 class | 有限/離散場景即可使用；連續版本需要測度論，工作量接近微積分 | 只有離散模型（`uniformProbSpace`） |
| 環的 `zero_mul`、群的右反元素等**不列為公理** | 都可由更少的公理導出；公理越少，信任面越小 | 定理檔稍長 |

### 1.5 字面值的設計細節：`0`/`1` 從哪來

環類別繼承 core 的 `Zero`/`One`：

```lean
class Ring (R : Type) extends Zero R, One R, Add R, Mul R, Neg R where
  add_zero : ∀ a : R, a + 0 = a
  ...
```

並在類別**之前**宣告：

```lean
scoped instance {R : Type} [Zero R] : OfNat R 0 := ⟨Zero.zero⟩
scoped instance {R : Type} [One R]  : OfNat R 1 := ⟨One.one⟩
```

這樣類別欄位與定理都寫同一個 `0`/`1`，`rw` 的語法匹配才不會
因為「`OfNat.ofNat` 對上 `Zero.zero` 兩個不同常數」而失敗。
這是本庫踩過最隱蔽的坑（見 2.5 節）。

---

## 2. 證明方法

以下用庫裡真實的證明，介紹本庫的六種基本套路。
讀者只需要 Lean 基礎（`intro`、`exact`、`rw`）。

### 2.1 逐案分析：`cases`

古典邏輯的核心手法——對排中律分案：

```lean
theorem by_contra {p : Prop} (h : ¬ p → False) : p := by
  cases em p with
  | inl hp => exact hp          -- p 成立，直接用
  | inr hnp => exact absurd hnp h   -- ¬p 成立，與假設矛盾
```

對 `Or`、`Exists` 的分解一律用 tactic `cases`，不要用 term-mode 的
`h.left`／`h.elim`：`Exists` 的投影受宇宙限制（無法從
`∃ x, p x` 直接取出 `x : α`），而且 `Or.elim` 在型別未定案時
容易產生難解的統一錯誤。要取出存在量詞的內容，用 `Exists.elim`：

```lean
| inl hx => exact Exists.elim hx fun x hp => ⟨x, Or.inl hp⟩
```

### 2.2 等式鏈：`calc` 與 `rw`

代數層的標準證明長這樣（群的左消去律）：

```lean
theorem mul_left_cancel (a x y : G) (h : a * x = a * y) : x = y :=
  calc x = one * x := (one_mul x).symm
    _ = (inv a * a) * x := by rw [mul_left_inv]
    _ = inv a * (a * x) := mul_assoc _ _ _
    _ = inv a * (a * y) := by rw [h]
    _ = (inv a * a) * y := (mul_assoc _ _ _).symm
    _ = one * y := by rw [mul_left_inv]
    _ = y := one_mul y
```

要點：

- **每一步只動一個地方**，方向與理由並列，讀起來像紙筆證明。
- `calc` 步驟接受**定義等價**（defeq），所以混合 `rw` 步與 term 步沒有問題。
- 寫 `rw` 時若目標裡有兩處長得一樣，先給顯式參數定位：
  `rw [← add_assoc (-b) a b]` 比 `rw [← add_assoc]` 安全。
- 注意 `rw` 結束後會自動嘗試 `rfl`，但那是**可歸約透明度**的 `rfl`；
  若需要展開普通 `def` 才能關閉目標，要自己補一行 `rfl`。

### 2.3 「唯一性」套路：先證唯一性引理，其餘免費

代數層最有價值的模式。先證一個夠通用的唯一性引理：

```lean
-- 群：反元素唯一性
theorem inv_unique {a b c : G} (h1 : b * a = one) (h2 : a * c = one) : b = c :=
  calc b = b * one := (mul_one b).symm
    _ = b * (a * c) := by rw [h2]
    _ = b * a * c := (mul_assoc b a c).symm
    _ = one * c := by rw [h1]
    _ = c := one_mul c

-- 環：加法反元素唯一性
theorem neg_unique {a b : R} (h : b + a = 0) : b = -a := ...
```

之後的定理全變成一行代填空：

```lean
theorem inv_inv (a : G) : inv (inv a) = a :=
  inv_unique (mul_left_inv (inv a)) (mul_left_inv a)
--          ^^^^^^ b := inv (inv a)      ^^^^^^ c := a，中間元素都是 inv a
```

寫這種證明時，先在紙上把引理的每個變數對應到誰，再下筆。

### 2.4 展開定義：`simp only` 只餵「正好需要」的引理

集合層的恆等式幾乎都是「外延性 + 逐點邏輯」：

```lean
theorem compl_union (s t : Set α) : compl (s ∪ t) = compl s ∩ compl t :=
  ext fun a =>
    ⟨fun h => ⟨fun hs => h (Or.inl hs), fun ht => h (Or.inr ht)⟩,
     fun h hp => by
       cases hp with
       | inl hs => exact h.left hs
       | inr ht => exact h.right ht⟩
```

（`ext` 是本庫自己證的外延性定理：`funext` + `propext`。）

需要展開 `def` 時，用 `simp only [名字]` 而不是 `unfold`：

```lean
theorem distSq_self (p : Point) : distSq p p = 0 := by
  simp only [distSq, sq, sub_self, mul_zero, add_zero]
```

原則：`simp only` 清單裡只放「正好需要」的，
讓每個改寫都有明確理由——這也是本庫不放全域 `@[simp]` 集合的原因。

### 2.5 公理欄位與定理必須「同一個詞項」

本庫踩過最隱蔽的坑，值得記錄。最初環類別寫成：

```lean
add_zero : ∀ a : R, a + Zero.zero = a   -- 類別欄位用 Zero.zero
theorem foo ... := by rw [add_zero]      -- 定理裡卻寫 0（= OfNat.ofNat ...）
```

`rw` 做的是**語法匹配**：`Zero.zero` 和 `@OfNat.ofNat R 0 inst`
是兩個不同的常數，即使 def-eq 也不匹配，改寫直接失敗。
解法就是 1.5 節的設計：把 `OfNat` 實例掛在 `[Zero R]` 上、
宣告在類別之前，讓欄位與定理都產生**同一個詞項**。

同類陷阱還有：

- 類別欄位 `zero_ne_one : 0 ≠ 1` 中，`0` 沒有任何 `R` 型別的項可錨定，
  會被推成 `Nat` 字面值——要寫 `(0 : R) ≠ 1`。
- 敘述裡完全沒用到類別參數 `G` 的定理（如 `inv one = one`），
  型別類推導會卡死——要在敘述中給錨：`inv (one : G) = (one : G)`。

### 2.6 把具體型別接上層級：`congrArg` 技巧

`Examples/Algebra.lean` 示範了如何為自訂型別 `MulInt`（包裝 `Int`）寫環實例。
因為運算定義在包裝層（`a + b = ⟨a.val + b.val⟩`），
結合律這類公理的證明全部化約為「對建構子作用」：

```lean
instance : Ring MulInt where
  add_assoc a b c := congrArg MulInt.mk (Int.add_assoc a.val b.val c.val)
  add_zero a      := congrArg MulInt.mk (Int.add_zero a.val)
  ...
```

`exact` 接受 def-eq，所以 `congrArg mk h` 的型別
`⟨x⟩ = ⟨y⟩` 與目標 `a + b + c = a + (b + c)` 統一得起來
（實例投影與結構 eta 會自動展開）。
另一個極端是有限型別：直接窮舉＋計算即可——

```lean
instance : Monoid Two where
  one := .e
  mul_assoc := by intro x y z; cases x <;> cases y <;> cases z <;> rfl
  one_mul := by intro x; cases x <;> rfl
  mul_one := by intro x; cases x <;> rfl
```

### 2.7 定義等價的兩個小工具

- **`show`**：把目標換成 def-eq 的敘述，讓後續改寫有具體形狀可抓。
- **`have` 型別歸屬**：假設的名字常裹著 `Membership`/實例投影，
  `omega` 等自動化看不到算術內容。先歸屬一次：

  ```lean
  example : 5 ∉ evens := fun h => by
    have h' : (5 : Nat) % 2 = 0 := h   -- def-eq 歸屬，脫去包裝
    omega
  ```

---

## 3. 加入新定理的工作流

1. **選對層**：只用環公理 → `Algebra`；只用序與域公理 → `Order`（極限類 → `Limits`）；
   用到完備性 → `Real` 或 `RealAnalysis`。
   上層定理不得在下層重複。
2. **先查引理再動手**：本庫引理少，但 `Algebra.lean` 的
   `neg_*`/`sub_*` 系列已覆蓋大部分負號搬移。
3. **寫完即稽核**：
   ```lean
   #print axioms Minilib.你的定理
   ```
   確認依賴的公理與該層檔頭宣告一致。CI 也會用 `scripts/AxiomAudit.lean`
   檢查全部定理、定義與實例，出現 `sorryAx` 或白名單外公理就失敗。
4. **在 `Examples/<模組>.lean` 加一個具體實例**：這既是使用說明，
   也是迴歸測試——`lake build` 通過即代表新定理可用且敘述合理。
5. **更新定理總覽**：執行 `python3 scripts/gen_theorems.py` 重新產生 `doc/theorems.md`
   （CI 會檢查是否同步）；新定理請寫 docstring，招牌結果用 `**粗體**` 標記。
6. **保持可讀**：跑 `./scripts/budget.sh`，單一檔案 ≤ 1,000 行、
   單一證明 ≤ 120 行（見 [`roadmap.md`](roadmap.md) §2）。

## 4. 設計決策紀錄：ε-δ 極限與導數

動工前（v0.14）評估過的取捨，至今仍成立：

1. **沒有 Filter 抽象。** 每種「趨近」（函數極限、數列極限、一致連續）都要各寫一套引理。
   緩解方式是把「序引理」和「極限定義」分層，讓序引理可以共用；
   函數極限與數列極限之間以 `Sequence` 的數列刻劃（`continuousAt_iff_seq`）接起來。
2. **定義形狀一經發布就固定。** `TendsTo` 採教科書形式
   `0 < |x − a| < δ → |f x − L| < ε`，導數、連續都建立在它上面，不再更動。
3. **極限與連續對任意帶距離的空間成立（v0.38 起），導數仍是一維。** 原本只支援 `F → F`；
   v0.38 把定義域推廣成 `DistSpace X F`（只有一個 `dist` 欄位），`Point` 以方框距離成為實例。
   類別**刻意不帶距離公理**：極限的定理只用到 `dist x a < δ` 的形狀，
   若把對稱、三角不等式寫成欄位，實例的證明會把排中律 `em` 帶進 `deriv_id` 這類定理
   （v0.38 開發時實測發生過）。極限唯一性改由 `NotIsolated` 前提處理，在 `F` 上自動成立。
   值域仍是 `F`：向量值函數（如曲線）逐分量處理。
4. **`abs`／`min` 用 `if` 定義而非公理化。** 展開 `if` 比較麻煩，
   但守住了「不新增公理」；相關引理一次備齊。
5. **除法是全函數**（`x / 0 = 0`）。差商在 `x = a` 處沒有意義，由前提 `x ≠ a` 排除。
6. **極限與導數不需要完備性。** 它們在任何有序域都成立，所以寫成泛型 `F`；
   完備性只在 √2、IVT、EVT、MVT 用到（公理稽核會列出這些定理）。

## 5. 證明自動化：`grind` 與 `ring_ac`

### 5.1 tactic 政策（v1.1 起）

| 可以用 | 不可以用 |
|---|---|
| core 的 `grind`、`omega`、`simp`、`decide`、`exact?` 找到的結果 | Mathlib（任何形式） |
| `import Lean` 寫自己的 tactic，**只放在專門的 tactic 模組** | 在一般數學模組裡 `import Lean` |

`grind` 原本不認得本庫的類別。`Minilib/Grind.lean` 把它們接上 core 的類別：

- `CommRing R` → `Lean.Grind.CommRing R`（環恆等式，含減法與消去）；
- `LinearOrderedField F` → `Std.IsLinearOrder`、`Std.LawfulOrderLT`、`Lean.Grind.OrderedRing`（線性不等式）。

橋接實例必須是 `@[reducible]`，否則 `grind` 會報「instance … not definitionally equal …
when only reducible definitions and instances are reduced」。刻意不接 `Lean.Grind.Field`：
它要求 `inv 0 = 0`，本庫的 `Field.inv` 對 `0` 沒有規定。

**何時用 `grind`**

1. **代數雜務**：展開、移項、消去、代入假設。例如 `(a + b) * c - b * c = a * c`、
   3×3 行列式乘法性（`simp only [mul_apply, sumFin_three]; grind`，約 2 秒）。
2. **線性不等式**：把幾個 `≤`／`<` 假設湊成目標（`linarith` 的工作），例如 ε-δ 證明最後的
   `|f x − L| < ε/2 + ε/2 = ε`。
3. **非線性的部分要給提示**：`grind` 的不等式推理是線性的，乘積的正負要當提示傳入，
   例如 `grind [mul_nonneg ha hb]`、`grind [sq_nonneg (a - b)]`。
4. **絕對值與 `min`／`max`**：`grind [abs]`、`grind [LinearOrderedField.min]` 讓 `grind` 展開定義、
   對 `if` 分情況。ε-δ 證明的收尾通常是「把幾個 `abs (… − …) < ε/2` 的假設與 `half_add ε` 放進脈絡，
   再 `grind [abs]`」。**注意**：每個 `abs` 都會分成兩種情況，脈絡中帶 `abs` 的假設一多就會指數爆炸
   （v1.5 曾有一個呼叫要 5 秒）；這時先用 `abs_triangle` 把目標化成線性的，再用不帶 `[abs]` 的 `grind`。
5. **除法要先化掉**：用 `div` 的定義與 `mul_inv_cancel` 把 `a / b` 換成乘法，或把
   `b * b⁻¹ = 1` 當提示。

**何時不用 `grind`（關鍵論證仍明寫）**

- 數學上的主要步驟要看得見：選 `δ`、取見證、歸納、套用大定理（IVT、MVT、完備性）
  仍用 `have`／`obtain`／`refine` 明寫，`grind` 只負責每一步之間的代數與不等式。
- 一行 `grind` 取代的若是「讀者需要看到的推導」（例如定理本身就是一條恆等式的教學示範），保留原證明。
- **本庫文件明說「不用任何公理」的定理**不用 `grind`：`grind` 的證明會帶進 `Classical.choice`
  （見 `axioms.md` §3.5）。若要改，先修改文件的說法。

**編譯時間上限**

- 全庫乾淨重建（`rm -rf .lake/build && time lake build`）的牆鐘時間不超過 v1.0 基準的 1.5 倍
  （v1.0：約 20 秒，8 核；上限 30 秒）。每版在 `changelog.md` 記錄「行數前後」與「編譯時間前後」。
- 單一 `grind` 呼叫應在 2 秒內；超過 5 秒的證明要拆成小引理或先 `simp only` 化簡再 `grind`。
  不調高 `maxHeartbeats`。

### 5.2 `ring_ac`（v1.0 以前的迷你正規化）

`Algebra.lean` 提供 `ring_ac`：它展開分配律、把負號推到單項式外，
再用結合律與交換律做有序改寫，讓等式兩邊化成同一個單項式和。

- 它**不會消去** `x + -x`：simp 的有序改寫不會把 `t` 與 `-t` 排在一起。
  需要消去時用 **`ring_ac_cancel t`**（左邊有 `t` 與 `-t`）或
  **`ring_ac_cancel_left t`**（右邊有）：巨集在另一邊補上 `t + -t` 再 `ring_ac`。
  `t` 可以是多項之和，一次消掉多對。
- **效能注意**：項數一多（數十項以上）或單項式裡有 `A 0 0`、`p.1` 這類複合式時會逾時；
  舊證明常先用 `generalize` 把複合式換成變數。`grind` 沒有這些限制。
- **去留（v1.7 決定）**：v1.2–v1.7 已把 `Grind` 之後各模組的 `ring_ac`／`ring_ac_cancel`／`generalize`
  雜務全部改成 `grind`。`ring_ac` 只剩 `Algebra`、`Order` 內部使用（這兩層在 `Grind` 之前，不能用 `grind`），
  **保留**這三個巨集：它們是公開 API（§7.1），而且不需要任何 Lean 標準公理以外的東西。新證明一律用 `grind`。

另一個常用手法是**抽出共同論證**（v0.41 再進一步：三者共同的上確界延拓抽成 `interval_induction`，`bound_extend` 與 `heine_cantor` 都由它推出）：`continuousOn_bddAbove` 與 `EVT`
原本各自重寫同一段 sup 延拓論證（合計 300 多行），抽成 `bound_extend`
（「好上界」謂詞當參數）後兩者都只剩幾十行。

## 6. 已知限制

- `Real` 的字面值：`0`、`1` 由 `Zero`/`One` 實例提供（scoped），
  `≥ 2` 的所有自然數由 `instance : OfNat Real (n + 2)`（即 `natCast`）提供，
  例如可直接寫 `b * b - 4 * a * c`；`four_eq : (4 : Real) = 2 * 2` 示範字面值如何接上乘法。
- 所有命名都在 `Minilib` 命名空間內，與 Mathlib 共存不衝突。

## 7. 命名慣例

| 位置 | 放什麼 | 例子 |
|---|---|---|
| `Minilib`（頂層） | 只放邏輯層定理，以及基本定義（`natCast`、`npow`、`Set`） | `em`、`dne`、`demorgan_and` |
| 類別命名空間 | 對任何符合該結構的型別都成立的定理 | `Ring.neg_neg`、`Field.mul_eq_zero`、`LinearOrderedField.abs_triangle` |
| `Real` | 只對實數成立的定理（用到嵌入、完備性） | `Real.archimedean`、`Real.sqrt2_exists`、`Real.sqrt_mul` |
| `RealAnalysis` | 實分析大定理 | `RealAnalysis.IVT`、`RealAnalysis.monotone_convergence` |
| 結構命名空間 | 某個具體結構的定理 | `Complex.abs_add`、`Point.dist_triangle`、`Poly.eval_mul` |
| `ProbSpace`／`Stats` | 機率公理推得的定理／有限資料統計與均勻模型 | `ProbSpace.bayes`、`Stats.variance_eq`、`Stats.markov` |
| 主題命名空間 | 一個模組一個主題 | `Exp.exp_add`、`Log.log_mul`、`Trig.deriv_sin`、`Integral.integral_add`、`FTC.ftc2`、`Topology.heine_borel`、`FiniteGroup.lagrange`、`SetTheory.pair_bijective` |

- 定理名用 `snake_case`，並沿用 Mathlib 的詞彙（`mul_comm`、`le_of_lt`、`_iff`、`_of_`）。
- 命題（`Prop`）定義、結構與類別用 `UpperCamelCase`（`TendsTo`、`HasDerivAt`、`IsOpen`、`ProbSpace`）；
  取值的定義（函數、數）用 `lowerCamelCase`（`exp`、`det`、`rsum`、`binomPmf`），與 Mathlib 一致；
  以定義開頭的定理名把它轉成 lowerCamel（`tendsTo_comp`，不是 `TendsTo_comp`）。
- 大定理沿用通用縮寫（`IVT`、`EVT`、`MVT`）。
- `Real.sqrt` 放在 `Real` 命名空間，因此可用點記法 `x.sqrt`（與 Mathlib 的 `Real.sqrt` 一致）。

### 7.1 API 穩定性（v1.0 起）

v1.0 起公開名稱視為穩定。需要改名時，保留舊名一個次版本，並標記棄用：

```lean
@[deprecated new_name (since := "1.1")]
theorem old_name := @new_name
```

新增定理不受限制；刪除或改變敘述（不只是改名）要在 `changelog.md` 註明。

## 8. 與 Mathlib 的對照

下表的 Mathlib 名稱都已在 Mathlib 原始碼中確認存在。
Mathlib 的版本通常更一般（拓撲、濾子、測度），本庫是特例或簡化版。

| minilib | Mathlib | 差異 |
|---|---|---|
| `em` | `Classical.em` | 本庫是公理；Mathlib 由選擇公理推出 |
| `NumberTheory.exists_prime_gt` | `Nat.exists_infinite_primes` | |
| `NumberTheory.exists_prime_dvd` | `Nat.exists_prime_and_dvd` | |
| `GroupHom.hom_one`、`hom_inv` | `map_one`、`map_inv` | Mathlib 用 `MonoidHomClass` |
| `GroupHom.injective_iff_ker` | `MonoidHom.ker_eq_bot_iff` | |
| `FiniteGroup.lagrange` | `Subgroup.card_subgroup_dvd_card` | Mathlib 用 `Nat.card` |
| `RingHom.IsRingHom` | `RingHom` | Mathlib 是結構（bundled），本庫是謂詞 |
| `RingHom.ker_isIdeal` | `RingHom.ker` | Mathlib 直接把核定義成 `Ideal` |
| `RingHom.injective_iff_ker` | `RingHom.injective_iff_ker_eq_bot` | |
| `RingHom.field_ideal` | `Ideal.eq_bot_or_top` | |
| `RingHom.field_hom_injective` | `RingHom.injective` | Mathlib 對除環 |
| `Fn.Bijective` | `Function.Bijective` | 單射、滿射直接用 Lean core 的 `Function.Injective`／`Surjective` |
| `Fn.bijective_iff_has_inverse` | `Function.bijective_iff_has_inverse` | 同名 |
| `Fn.preimage_image_of_injective` | `Function.Injective.preimage_image` | |
| `Fn.image_preimage_of_surjective` | `Function.Surjective.image_preimage` | |
| `Fn.cantor` | `Function.cantor_surjective` | |
| `SetTheory.lfp_fixed` | `OrderHom.map_lfp` | Mathlib 對任意完備格 |
| `SetTheory.schroeder_bernstein` | `Function.Embedding.schroeder_bernstein` | |
| `SetTheory.pair_bijective` | `Nat.pairEquiv` | Mathlib 用另一種配對公式 |
| `SetTheory.zigzag_bijective` | `Equiv.intEquivNat` | |
| `SetTheory.countable_iUnion` | `Set.countable_iUnion` | |
| `Fin.le_of_injective` | `Fin.le_of_injective` | |
| `pigeonhole` | `Fintype.exists_ne_map_eq_of_card_lt` | Mathlib 對任意有限型別 |
| `completeness` | `Real.exists_isLUB` | 本庫是公理；Mathlib 由構造實數證明 |
| `Real.archimedean` | `exists_nat_gt` | Mathlib 對任何 Archimedean 有序體 |
| `LinearOrderedField.lim_unique` | `tendsto_nhds_unique` | Mathlib 用濾子，對 Hausdorff 空間 |
| `LinearOrderedField.deriv_mul` | `HasDerivAt.mul` | |
| `LinearOrderedField.deriv_comp` | `HasDerivAt.comp` | |
| `LinearOrderedField.deriv_inv` | `HasDerivAt.inv` | |
| `LinearOrderedField.deriv_div` | `HasDerivAt.div` | |
| `LinearOrderedField.deriv_inverse` | `HasDerivAt.of_local_left_inverse` | Mathlib 只要求在 `f a` 附近是反函數 |
| `LinearOrderedField.fermat` | `IsLocalMax.hasDerivAt_eq_zero` | |
| `RealAnalysis.IVT` | `intermediate_value_Icc` | |
| `RealAnalysis.EVT` | `IsCompact.exists_isMaxOn` | Mathlib 對緊緻集 |
| `RealAnalysis.rolle` | `exists_deriv_eq_zero` | |
| `RealAnalysis.MVT` | `exists_deriv_eq_slope` | |
| `RealAnalysis.monotone_of_deriv_nonneg` | `monotoneOn_of_deriv_nonneg` | |
| `RealAnalysis.strictMono_of_deriv_pos` | `strictMonoOn_of_deriv_pos` | |
| `RealAnalysis.deriv_npow` | `hasDerivAt_pow` | |
| `RealAnalysis.convex_of_deriv_mono` | `MonotoneOn.convexOn_of_deriv` | Mathlib 對任意凸集 |
| `RealAnalysis.convex_of_deriv2_nonneg` | `convexOn_of_deriv2_nonneg` | |
| `RealAnalysis.taylor2` | `taylor_mean_remainder_lagrange` | Mathlib 對任意階數 |
| `RealAnalysis.darboux` | `exists_hasDerivWithinAt_eq_of_gt_of_lt` | |
| `RealAnalysis.cauchy_mvt` | `exists_ratio_hasDerivAt_eq_ratio_slope` | |
| `RealAnalysis.lhopital` | `HasDerivAt.lhopital_zero_nhds` | Mathlib 只要求在 `a` 的去心鄰域可微 |
| `LinearOrderedField.tendsTo_squeeze` | `tendsto_of_tendsto_of_tendsto_of_le_of_le` | Mathlib 用濾子，只需「最終」成立 |
| `Series.hasSum_of_le` | `Summable.of_nonneg_of_le` | Mathlib 用無窮和 `tsum` 與濾子 |
| `Series.hasSum_of_abs` | `Summable.of_norm` | |
| `Series.hasSum_of_ratio_le` | `summable_of_ratio_norm_eventually_le` | |
| `Series.ratio_test_abs` | `summable_of_ratio_test_tendsto_lt_one` | Mathlib 對完備賦範群 |
| `Series.exp` | `Real.exp` | Mathlib 由複數指數定義 |
| `Exp.deriv_exp` | `Real.hasDerivAt_exp` | |
| `Exp.exp_add` | `Real.exp_add` | |
| `Exp.exp_pos` | `Real.exp_pos` | |
| `Log.log` | `Real.log` | Mathlib 對 `x ≤ 0` 取 `log \|x\|`，本庫取 `0` |
| `Log.log_mul` | `Real.log_mul` | |
| `Log.deriv_log` | `Real.hasDerivAt_log` | |
| `Trig.sin`、`Trig.cos` | `Real.sin`、`Real.cos` | Mathlib 由複數指數定義 |
| `Trig.deriv_sin`、`deriv_cos` | `Real.hasDerivAt_sin`、`hasDerivAt_cos` | |
| `Trig.sin_sq_add_cos_sq` | `Real.sin_sq_add_cos_sq` | |
| `Trig.sin_add_cos_add` | `Real.sin_add`、`Real.cos_add` | |
| `Integral.integral` | `intervalIntegral` | Mathlib 用 Lebesgue 積分 |
| `Integral.integral_add_interval` | `intervalIntegral.integral_add_adjacent_intervals` | |
| `Integral.integral_mono` | `intervalIntegral.integral_mono_on` | |
| `FTC.ftc1` | `intervalIntegral.integral_hasDerivAt_right` | |
| `FTC.ftc2` | `intervalIntegral.integral_eq_sub_of_hasDerivAt` | |
| `FTC.integral_by_parts` | `intervalIntegral.integral_mul_deriv_eq_deriv_mul` | |
| `Topology.IsOpen` | `IsOpen`（`Metric.isOpen_iff`） | Mathlib 用一般拓撲空間 |
| `Topology.continuous_iff_isOpen_preimage` | `continuous_def` | |
| `Topology.heine_borel` | `IsCompact.tendsto_subseq` | Mathlib 用子數列 |
| `Topology.exists_max` | `IsCompact.exists_isMaxOn` | |
| `deriv_inverse_local` | `HasStrictDerivAt.to_localInverse` | |
| `Contraction.contraction_fixed` | `ContractingWith.exists_fixedPoint` | Mathlib 對完備度量空間 |
| `Series.alternating_series` | `Antitone.tendsto_alternating_series_of_tendsto_zero` | |
| `Series.cauchy_schwarz_sum` | `Finset.sum_mul_sq_le_sq_mul_sq` | |
| `Series.hasSum_geom` | `hasSum_geometric_of_abs_lt_one` | |
| `Series.npow_tendsto_zero` | `tendsto_pow_atTop_nhds_zero_of_lt_one` | |
| `Series.harmonic_diverges` | `Real.not_summable_one_div_natCast` | |
| `Series.one_add_le_exp` | `Real.add_one_le_exp` | Mathlib 對所有實數 |
| `RealAnalysis.heine_cantor` | `CompactSpace.uniformContinuous_of_continuous` | Mathlib 對緊緻空間 |
| `RealAnalysis.monotone_convergence` | `tendsto_atTop_ciSup` | |
| `RealAnalysis.bolzano_weierstrass` | `tendsto_subseq_of_bounded` | Mathlib 給收斂子列；本庫給聚點 |
| `RealAnalysis.tendsTo_of_cauchy` | `cauchySeq_tendsto_of_complete` | Mathlib 對任意完備一致空間 |
| `LinearOrderedField.cauchy_of_tendsTo` | `Filter.Tendsto.cauchySeq` | |
| `RealAnalysis.seq_inv_nat` | `tendsto_one_div_add_atTop_nhds_zero_nat` | |
| `Real.mul_self_sqrt` | `Real.mul_self_sqrt` | 同名 |
| `Real.sqrt_two_irrational` | `irrational_sqrt_two` | Mathlib 用 `Irrational` 謂詞 |
| `NumberTheory.euclid_lemma` | `Nat.Prime.dvd_mul` | |
| `NumberTheory.bezout` | `Nat.gcd_eq_gcd_ab` | Mathlib 給出明確的係數 `gcdA`、`gcdB` |
| `NumberTheory.crt` | `Nat.chineseRemainder` | Mathlib 在 `Nat` 上用同餘敘述 |
| `NumberTheory.exists_prime_factorization` | `Nat.prod_primeFactorsList` | Mathlib 直接給出分解串列 |
| `NumberTheory.prime_factorization_unique` | `Nat.primeFactorsList_unique` | |
| `NumberTheory.fermat_little` | `Int.ModEq.pow_prime_eq_self` | Mathlib 寫成同餘 `n ^ p ≡ n [ZMOD p]` |
| `NumberTheory.wilson` | `ZMod.wilsons_lemma` | Mathlib 在 `ZMod p` 中寫成 `(p − 1)! = −1` |
| `NumberTheory.prime_dvd_choose` | `Nat.Prime.dvd_choose_self` | |
| `NumberTheory.choose_absorb` | `Nat.add_one_mul_choose_eq` | 兩邊對調 |
| `Real.sqrt_prime_irrational` | `Nat.Prime.irrational_sqrt` | |
| `Real.am_gm` | `two_mul_le_add_sq` | Mathlib 版本是 `2ab ≤ a² + b²` |
| `Real.sqrt_mul_self` | `Real.sqrt_mul_self` | 同名 |
| `Real.cauchy_schwarz` | `real_inner_le_norm` | Mathlib 對任意實內積空間 |
| `Field.quadratic_eq_zero_iff` | `quadratic_eq_zero_iff` | 同樣要求給出 `s` 使判別式 `= s * s`；本庫以參數 `t = 1 + 1` 代表 2 |
| `Field.vieta` | `vieta_formula_quadratic` | |
| `Point.thales` | `EuclideanGeometry.Sphere.thales_theorem` | Mathlib 用角度敘述 |
| `Point.circumcenter_exists` | `Affine.Simplex.dist_circumcenter_eq_circumradius` | Mathlib 對任意維單形 |
| `Real.quadratic_formula` | `quadratic_eq_zero_iff` | 實數特例，`s = √D` |
| `Complex.csqrt` | `Complex.cpow` 取 `1/2` | Mathlib 經由複數指數；本庫用實數開方的公式直接構造 |
| `Complex.I_mul_I` | `Complex.I_mul_I` | 同名 |
| `Complex.normSq_mul` | `Complex.normSq_mul` | 同名 |
| `Matrix.mul_assoc` | `Matrix.mul_assoc` | 同名；Mathlib 對任意有限型別指標 |
| `Matrix.transpose_mul` | `Matrix.transpose_mul` | 同名 |
| `Matrix.sumFin_comm` | `Finset.sum_comm` | |
| `Matrix.det2_mul`、`det3_mul` | `Matrix.det_mul` | Mathlib 對一般 `n` |
| `Matrix.det` | `Matrix.det` | Mathlib 用 Leibniz 公式（對排列求和），本庫用 Laplace 展開 |
| `Matrix.skip` | `Fin.succAbove` | |
| `Matrix.det_update_row` | `Matrix.det_updateRow_add`、`det_updateRow_smul` | |
| `Matrix.det_lower_triangular` | `Matrix.det_of_lowerTriangular` | |
| `Matrix.det_upper_triangular` | `Matrix.det_of_upperTriangular` | |
| `Matrix.detRows_lc_left` 等 | `Matrix.det_updateRow_add`、`det_updateRow_smul` | |
| `Matrix.detRows_self_left` 等 | `Matrix.det_zero_of_row_eq` | |
| `Matrix.det2_transpose`、`det3_transpose` | `Matrix.det_transpose` | |
| `Matrix.mul_adj2` | `Matrix.mul_adjugate` | |
| `Matrix.cramer2` | `Matrix.mulVec_cramer` | Mathlib 對一般 `n` |
| `Matrix.trace_mul_comm` | `Matrix.trace_mul_comm` | 同名 |
| `Matrix.cayley_hamilton2` | `Matrix.aeval_self_charpoly` | Mathlib 對一般 `n`，用特徵多項式 |
| `Binomial.binomial` | `add_pow` | Mathlib 用 `Finset.range` 的和與 `Nat.cast` |
| `Binomial.choose` | `Nat.choose` | 同樣是 Pascal 遞迴 |
| `Binomial.choose_symm` | `Nat.choose_symm` | |
| `Binomial.sum_choose` | `Nat.sum_range_choose` | |
| `Binomial.succ_mul_choose` | `Nat.add_one_mul_choose_eq` | |
| `Binomial.geom_sum` | `mul_neg_geom_sum` | 同樣是無除法形式 |
| `Series.gauss_sum` | `Finset.sum_range_id_mul_two` | |
| `Point.apollonius` | `EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq` | Mathlib 寫成 `2PM² + AB²/2` |
| `Real.bernoulli` | `one_add_mul_le_pow` | Mathlib 只要求 `x ≥ −2` |
| `LinearOrderedField.abs_abs_sub_le` | `abs_abs_sub_abs_le_abs_sub` | |
| `Point.law_of_cosines` | `EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle` | Mathlib 用角度與餘弦；本庫用內積 |
| `Complex.eval_conj` | `Polynomial.aeval_conj` | Mathlib 對 `RCLike` |
| `Poly.eval_mul` | `Polynomial.eval_mul` | Mathlib 的多項式是正規化的有限支撐函數 |
| `Poly.factor_of_root` | `Polynomial.mul_divByMonic_eq_iff_isRoot` | |
| `Poly.card_roots_le` | `Polynomial.card_roots'` | Mathlib 以重根計數的 multiset |
| `Poly.continuousAt_eval` | `Polynomial.continuous` | |
| `Poly.deriv_eval` | `Polynomial.hasDerivAt` | |
| `Point.pythagoras` | `EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two` | Mathlib 用角度敘述 |
| `Point.parallelogram` | `parallelogram_law` | Mathlib 對內積空間 |
| `Point.schwarz` | `second_derivative_symmetric` | Mathlib 對一般賦範空間的二階 Fréchet 導數 |
| `Point.HasFDerivAt` | `HasFDerivAt` | Mathlib 對一般賦範空間，導數是連續線性映射；本庫是 `ℝ²` 上的梯度向量 |
| `Point.fderiv_continuousAt` | `HasFDerivAt.continuousAt` | |
| `Point.fderiv_comp_curve` | `HasFDerivAt.comp_hasDerivAt` | |
| `ProbSpace.bayes` | `ProbabilityTheory.cond_eq_inv_mul_cond_mul` | Mathlib 用測度 |
| `ProbSpace.p_union_le` | `MeasureTheory.measure_union_le` | Mathlib 對外測度 |
| `Stats.markov` | `MeasureTheory.mul_meas_ge_le_integral` | |
| `Stats.chebyshev` | `ProbabilityTheory.meas_ge_le_variance_div_sq` | |
| `Stats.binom_mean` | `ProbabilityTheory.integral_of_hasLaw_binomial` | Mathlib 用測度與積分 |
| `Stats.weak_lln_tendsTo` | `ProbabilityTheory.strong_law_ae` 等 | Mathlib 有一般的大數法則（含強大數法則） |
