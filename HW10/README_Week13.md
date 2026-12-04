# mini-lean-lib

[![CI](https://github.com/ccc-lean/lean-minilib/actions/workflows/ci.yml/badge.svg)](https://github.com/ccc-lean/lean-minilib/actions/workflows/ci.yml)

精簡的 Lean 4 數學框架（「small mathlib」）：涵蓋邏輯與集合論、數論、群環域、線性代數、
多項式、實分析（極限、導數、級數、`exp`／`log`／三角函數、Riemann 積分與微積分基本定理）、
度量拓撲、幾何、多變數微積分、複數、機率統計等領域的**骨幹定理**。**不依賴 Mathlib**，只用 Lean core；
函式庫約 13,000 行、約 1,200 個宣告，適合教學、展示與離線驗證。

**v1.0**：每個主要領域都有骨幹定理（見下方「招牌定理」）。
**v1.x 引入 tactic**：v1.1 起透過 `Minilib.Grind` 的橋接使用 core 的 `grind`（環恆等式與線性不等式），
先用它簡化既有證明，再擴充數學內容；仍不依賴 Mathlib。計畫見 [`doc/roadmap.md`](doc/roadmap.md) §5。

**核心承諾：公理透明。** 整個函式庫只有 4 條公理（排中律 `em`、實數 `Real`、
有序域結構、Dedekind 完備性）加上代數／機率類別的欄位；
CI 會對**每一個**定理、定義與實例做公理稽核，出現 `sorry` 或其他公理就失敗。

## 模組

| 模組 | 內容 | 新增公理 |
|---|---|---|
| `Minilib.Logic` | 命題邏輯、量詞邏輯、Peano 包裝、Russell 悖論 | 1（排中律 `em`） |
| `Minilib.NumberTheory` | 初等數論：**算術基本定理**、**Bézout 恆等式**、**中國剩餘定理**、**Wilson 定理**、**Euler 定理** `a^φ(n) ≡ 1`、質因數存在、**質數有無限多個**、**Euclid 引理**、`x² = p·y²` 無正整數解（√p 無理的核心）、**費馬小定理** | 0 |
| `Minilib.WilsonIff` | **Wilson 定理的逆**：`n ≥ 2` 時 **`n` 是質數 ⇔ `n ∣ (n − 1)! + 1`** | 0 |
| `Minilib.Fibonacci` | **Fibonacci 數**：**Cassini 恆等式** `F(n)F(n+2) − F(n+1)² = (−1)ⁿ⁺¹`、相鄰兩項互質、加法公式 | 0 |
| `Minilib.Nicomachus` | **Nicomachus 定理** `1³ + 2³ + ⋯ + n³ = (1 + 2 + ⋯ + n)²` | 0 |
| `Minilib.Binet` | **Binet 公式** `√5·Fₙ = φⁿ − ψⁿ`（黃金比 `φ = (1 + √5)/2`，`φ² = φ + 1`） | 0 |
| `Minilib.GoldenRatio` | **`Fₙ₊₁/Fₙ → φ`**（`Fₙ₊₁ − φFₙ = ψⁿ`，`\|ψ\| < 1`）、`2 < √5 < 3` | 0 |
| `Minilib.FermatNumbers` | **Fermat 數兩兩互質**：`F₀F₁⋯Fₙ₋₁ = Fₙ − 2`（`Fₙ = 2^(2ⁿ) + 1`） | 0 |
| `Minilib.FibGcd` | **`gcd(Fₘ, Fₙ) = F_{gcd(m, n)}`**（Fibonacci 數；沿 Euclid 演算法歸納） | 0 |
| `Minilib.FibSums` | **Fibonacci 求和**：`Σ_{k<n} Fₖ = Fₙ₊₁ − 1`、`Σ_{k≤n} Fₖ² = FₙFₙ₊₁`、`F₂ₙ₊₁ = Fₙ² + Fₙ₊₁²` | 0 |
| `Minilib.RationalRoot` | **有理根定理**：`p/q`（既約）是整係數多項式的根 ⇒ `p ∣ a₀`、`q ∣ aₙ` | 0 |
| `Minilib.Mersenne` | **Mersenne／Fermat 質數的必要條件**：`2ⁿ − 1` 質數 ⇒ `n` 質數；`2ⁿ + 1` 質數 ⇒ `n` 沒有大於 1 的奇因數 | 0 |
| `Minilib.Perfect` | **因數和 `σ`** 與 **完全數（Euclid）**：`2ᵏ⁺¹ − 1` 質數 ⇒ `σ(2ᵏ(2ᵏ⁺¹ − 1)) = 2·2ᵏ(2ᵏ⁺¹ − 1)`；`σ(2ᵏq) = (2ᵏ⁺¹ − 1)(1 + q)` | 0 |
| `Minilib.Set` | 謂詞式集合 `α → Prop`：併、交、補、差、映像、原像 | 0 |
| `Minilib.SigmaAlgebra` | **測度論 (1)**：**σ-代數**（含全集、對補集與可數聯集封閉）；可數聯集／交集 `iUnion`、`iInter`；空集、有限聯集／交集、差集、可數交集可測 | 0 |
| `Minilib.Measure` | **測度論 (2)**：**有限測度**（可數可加）；有限可加、單調、`μ(B \ A) = μB − μA`、次可加 | 0 |
| `Minilib.MeasureCont` | **測度論 (3)**：**測度的連續性**（遞增列由下、遞減列由上）、**可數次可加** `μ(⋃ Aₙ) ≤ Σ μ(Aₙ)` | 0 |
| `Minilib.LebesgueInt` | **Lebesgue 積分 (1)：可測函數與分層和**——`Measurable`（`{f > c}` 可測）、分層和 `Lₙ f = Σ_{k<4ⁿ} 2⁻ⁿ μ{f > (k+1)2⁻ⁿ}` 對 `n` 遞增、對 `f` 遞增；非負可測函數的積分 `HasLInt`（`Lₙ f → I`） | 0 |
| `Minilib.MCT` | **Lebesgue 積分 (2)：單調收斂定理**——積分唯一、單調；`Fⱼ ↑ f` ⇒ `{f > c} = ⋃ {Fⱼ > c}`；**`0 ≤ Fⱼ ↑ f`、`∫ Fⱼ` 有界 ⇒ `∫ Fⱼ → ∫ f`** | 0 |
| `Minilib.LebesgueAdd` | **Lebesgue 積分 (3)：加法性**——`LayerCount`：分層計數恆等式 `Σ μ(Aₖ) = Σ μ{N > j}`；`LebesgueAdd`：上界 `Lₙf + Lₙg ≤ Lₙ₊₁(f + g)`、下界與尾項估計、**`∫(f + g) = ∫f + ∫g`** | 0 |
| `Minilib.MeasClosure` | **可測函數的封閉性**——二進位格點 `k·2⁻ⁿ − n` 稠密；**和**、差、常數倍、**絕對值**、max、**可數上確界**都可測 | 0 |
| `Minilib.DCT` | **Lebesgue 積分 (5)：控制收斂定理**——被可積函數控制 ⇒ 可積；**`0 ≤ Fₙ ≤ g`、`g` 可積、`Fₙ → f` ⇒ `∫ Fₙ → ∫ f`**（`sup_{k≥n} \|Fₖ − f\|` 與單調收斂定理） | 0 |
| `Minilib.LebRiemann` | **Lebesgue 積分 (6)：與 Riemann 積分一致**——`LIntStep`：`∫ c·1_A = c·μ(A)`、階梯函數的積分；`LebRiemann`：`[0, 1]` 上連續 `f ≥ 0` 的 `f·1_{(0,1]}` 可測，且 **`∫ f dλ = ∫₀¹ f(x) dx`**（二進位階梯函數夾擠） | 0 |
| `Minilib.BorelCantelli` | **測度論 (4)**：**Borel–Cantelli 第一引理** `Σ μ(Aₙ) < ∞` ⇒ `μ(limsup Aₙ) = 0`；尾部級數 | 0 |
| `Minilib.MeasureExamples` | **測度論 (5)**：**Dirac 測度**、測度的和與非負倍數、**機率測度** `μ(univ) = 1`、`P(Aᶜ) = 1 − P(A)` | 0 |
| `Minilib.OuterMeasure` | **測度論 (6)**：**外測度**（定義在所有集合上、單調、可數次可加）；非負、有限次可加 | 0 |
| `Minilib.Caratheodory` | **測度論 (7)**：**Carathéodory 可測集**構成代數（空集、補集、聯集、交集、差集），外測度在其上有限可加 | 0 |
| `Minilib.CaraTheorem` | **測度論 (8)**：**Carathéodory 定理**——可測集構成 σ-代數、外測度限制在上面是測度（`caraSigma`、`toMeasure`） | 0 |
| `Minilib.DoubleSeries` | **測度論 (9)**：**非負二重級數**——沿對角線列舉 `ℕ×ℕ`（每一對恰好一次），`Σᵢ Σⱼ uᵢⱼ = S` ⇒ 列舉後收斂且和 `≤ S` | 0 |
| `Minilib.LebesgueOuter` | **測度論 (10)**：**`[0, 1]` 上的 Lebesgue 外測度**（開區間覆蓋總長的下確界）；下確界存在、可數次可加 | 0 |
| `Minilib.HeineBorelCover` | **測度論 (11)**：**Heine–Borel（開覆蓋版）**——`[p, q]` 被可數個開區間覆蓋 ⇒ 有限子覆蓋 | 0 |
| `Minilib.IntervalLength` | **測度論 (12)**：有限開覆蓋的總長 `≥` 區間長度，**`λ*([p, q]) = q − p`** | 0 |
| `Minilib.LebesgueMeasure` | **測度論 (13)**：**`[0, 1]` 上的 Lebesgue 測度**——半直線可測、`λ((p, q]) = q − p`、`λ` 是機率測度 | 0 |
| `Minilib.BernoulliProc` | **機率 (1)**：**Bernoulli 過程**（`Aₙ` 與由前 `n` 個決定的事件獨立）、成功數 `Sₙ`，**`P(Sₙ = k) = C(n, k) pᵏ(1 − p)ⁿ⁻ᵏ`** | 0 |
| `Minilib.BernoulliMoments` | **機率 (2)**：二項分布的離散期望、遞迴 `E g(Sₙ₊₁) = E((1−p)g(Sₙ) + p g(Sₙ+1))`；均值、變異數 `np(1 − p)`、**四階中心動差 `≤ 3n²`** | 0 |
| `Minilib.RandomWalk` | **隨機過程 (1)：簡單隨機漫步**——**離散 Itô 公式** `2 Σ Sₖ Xₖ = Sₙ² − n`、**鞅性質**（增量在過去事件上平均為 0）、`E Sₙ² = n` | 0 |
| `Minilib.WalkMartingale` | **隨機過程 (2)：鞅變換與 `Sₙ² − n`**——可預測的 `g(Sₙ)·Xₙ` 在過去事件上平均為 0（離散隨機積分是鞅）、**`Sₙ² − n` 是鞅** | 0 |
| `Minilib.BernoulliMarkov` | **機率 (3)**：由成功數決定的事件可測且 `P(c(Sₙ)) = Σ [c k] P(Sₙ = k)`；**四階 Markov 不等式** `t⁴ P(\|Sₙ − np\| ≥ t) ≤ 3n²` | 0 |
| `Minilib.StrongLLN` | **機率 (4)**：**強大數法則**（Bernoulli）——存在零測集 `N`，`x ∉ N` ⇒ `Sₙ(x)/n → p`（四階 Markov＋Borel–Cantelli） | 0 |
| `Minilib.Function` | 單射、滿射、雙射、合成、反函數、與 `image`／`preimage` 的關係、**Cantor 定理** | 0 |
| `Minilib.SetTheory` | **Knaster–Tarski 不動點定理**（集合版）、**Schröder–Bernstein 定理**、**可數性**（`ℕ × ℕ ≅ ℕ`、`ℤ ≅ ℕ`、可數個可數集的併可數、`Set ℕ` 不可數） | 0 |
| `Minilib.Finite` | **鴿籠原理**：`Fin n → Fin m` 單射 ⇒ `n ≤ m`、碰撞形式 | 0 |
| `Minilib.TwoSquares` | **Fermat 二平方和定理**：質數 `p ≡ 1 (mod 4)` 是兩平方數之和（Wilson 定理給 `x² ≡ −1`，Thue 引理用鴿籠原理） | 0 |
| `Minilib.QuadResidue` | **`−1` 是模 `p` 的平方 ⇔ `p ≡ 1 (mod 4)`**、**`4k + 1` 型質數有無限多個** | 0 |
| `Minilib.SqrtOneMod` | **`x² ≡ 1 (mod p)` ⇒ `x ≡ ±1`**、`a^((p−1)/2) ≡ ±1 (mod p)`（Euler 判別法的一半） | 0 |
| `Minilib.PrimeThree` | **`4k + 3` 型質數有無限多個**（`4·n! − 1` 的質因數） | 0 |
| `Minilib.Algebra` | 群、環、交換環、域；`ring_ac` 迷你正規化 tactic | 類別欄位 |
| `Minilib.GroupHom` | 群同態（保單位元、反元素）、子群、核與像是子群、**單射 ⇔ 核平凡** | 0 |
| `Minilib.FiniteGroup` | 有限群（列舉串列）、陪集與 `H` 一樣大、**Lagrange 定理**、質數階群的子群 | 0 |
| `Minilib.GroupOrder` | 元素的階（鴿籠原理＋最小元）、`{aᵏ}` 是子群、**`a^|G| = 1`**、**質數階群是循環群** | 0 |
| `Minilib.RingHom` | 環同態（保 `0`、負元、減法）、理想、**核是理想**、**單射 ⇔ 核平凡**、主理想、**域只有平凡理想**、域出發的同態必單射 | 0 |
| `Minilib.Binomial` | 二項式係數（Pascal、對稱性、吸收恆等式、`Σ C(n,k) = 2ⁿ`）、自然數倍、有限和、等比數列求和、**二項式定理**（任意交換環） | 0 |
| `Minilib.ChooseIdent` | 二項式係數恆等式（自然數）：**曲棍球棒** `Σ_{i≤n} C(i, k) = C(n+1, k+1)`、`Σ C(n, k) = 2ⁿ`、`Σ k·C(n+1, k) = (n+1)·2ⁿ` | 0 |
| `Minilib.Vandermonde` | **Vandermonde 恆等式** `Σ_{k≤r} C(m, k)·C(n, r − k) = C(m + n, r)` | 0 |
| `Minilib.CentralBinom` | **中央二項式係數**：`Σ C(n, k)² = C(2n, n)`、`C(2n, n) ≤ 4ⁿ` | 0 |
| `Minilib.BinomUnimodal` | **二項式係數的單峰性**（`C(2n, k) ≤ C(2n, n)`）與 **`4ⁿ ≤ (2n + 1)·C(2n, n)`** | 0 |
| `Minilib.Catalan` | **Catalan 數是整數**：`(n + 1)·(C(2n, n) − C(2n, n + 1)) = C(2n, n)`，即 `(n + 1) ∣ C(2n, n)` | 0 |
| `Minilib.Matrix` | 任意交換環上的 `n×n` 矩陣：有限和、乘法結合律、分配律、單位矩陣、`(AB)ᵀ = BᵀAᵀ`、跡 `tr(AB) = tr(BA)`；2×2 行列式乘法性、伴隨矩陣與反矩陣、**Cramer 法則**、Cayley–Hamilton；3×3 行列式的**乘法性** | 0 |
| `Minilib.Det` | **一般 `n×n` 行列式**（沿第一列 Laplace 展開）：每列線性、零列 ⇒ 0、某列乘 `c` ⇒ 行列式乘 `c`、**三角矩陣 ⇒ 對角線乘積**、`det I = 1`、與 2×2／3×3 公式一致；**交錯性**（兩列相同 ⇒ 0、交換兩列變號、列運算不變，任意交換環） | 0 |
| `Minilib.DetMul` | **行列式乘法性** `det(AB) = det A · det B`（一般 `n`，任意交換環）；多線性交錯函數由 `D(I)` 決定（`D A = det A · D(I)`） | 0 |
| `Minilib.Adjugate` | **沿任意一列的 Laplace 展開**、**伴隨矩陣** `A · adj A = det A · I`、域上 **`A` 有反矩陣 ⇔ `det A ≠ 0`** | 0 |
| `Minilib.Transpose` | **`det Aᵀ = det A`**、行的多線性與交錯性、**沿任意一行展開**、`adj A · A = det A · I`、域上右反矩陣也是左反矩陣 | 0 |
| `Minilib.CayleyHamilton` | 特徵多項式 `χ_A = det(tI − A)`（係數在冪級數環）、次數上界、**一般 Cayley–Hamilton 定理** `χ_A(A) = 0`（任意交換環） | 0 |
| `Minilib.CharPoly` | 冪級數的截斷求值（低次時是環同態、與行列式交換）、**`χ_A(λ) = det(λI − A)`**、**特徵多項式是首一的** | 0 |
| `Minilib.Polynomial` | 係數串列多項式、求值同態、因式定理、`n` 次至多 `n` 根 | 0 |
| `Minilib.PowerSeries` | **形式冪級數環** `ℕ → R`（卷積乘法，任意交換環）、單項式與平移、`C` 是環同態、次數上界 `deg(fg) ≤ deg f + deg g` | 0 |
| `Minilib.Order` | 泛型線性有序域、序引理、`abs`／`min`／`max` | 類別欄位 |
| `Minilib.Grind` | 把 `CommRing`、`LinearOrderedField` 橋接到 core `grind` 的類別：任意交換環上的環恆等式、任意有序域上的線性不等式都可一行 `grind` | 0 |
| `Minilib.Real` | 公理化實數、自然數嵌入、Archimedean、√2 | 3 |
| `Minilib.Limits` | ε-δ 極限與連續（任意帶距離的空間 `X → F`）、導數（和、積、商、鏈式法則、反函數，一維） | 0 |
| `Minilib.RealAnalysis` | 區間歸納原理、連續 ⇒ 有界、EVT、IVT、Rolle、MVT 與其推論（單調、常數）、Cauchy 均值定理、L'Hôpital、二階 Taylor 定理、冪函數導數、Heine–Cantor、一維不動點定理、Darboux 定理（用到完備性） | 0 |
| `Minilib.InverseFun` | **實數的反函數定理**——`[a, b]` 上連續嚴格遞增的 `f` 有反函數 `g`（IVT＋單調），`g` 在內點連續，且 **`g'(f x) = 1/f'(x)`** | 0 |
| `Minilib.PolyCalculus` | 多項式連續、形式導數與可微、無窮遠行為、**奇次實多項式必有實根** | 0 |
| `Minilib.Sequence` | 數列極限、`1/(n+1) → 0`、**單調收斂定理**、**Bolzano–Weierstrass**、**Cauchy 判準**、連續的數列刻劃 | 0 |
| `Minilib.UniformLimit` | **一致收斂的極限是連續函數**（ε/3 論證；任意有序域） | 0 |
| `Minilib.TermwiseSeries` | **一致收斂的級數**——Weierstrass **M 判別法**、一致極限在內點連續、**逐項積分**、**逐項微分**、**冪級數**在 `[−R, R]` 上一致收斂且可逐項微分 | 0 |
| `Minilib.Topology` | 度量拓撲：開集、閉集、開球、**連續 ⇔ 開集原像為開**、閉集含數列極限、**Heine–Borel**（數列版）、**緊集上的最大值定理** | 0 |
| `Minilib.GenTopology` | **一般拓樸 (1)**：拓樸空間、連續、開覆蓋**緊緻**、**緊緻集的連續像緊緻**、閉子集緊緻、**Hausdorff 中緊緻集是閉集**、度量拓樸 | 0 |
| `Minilib.CompactInterval` | **一般拓樸 (2)**：**`[a, b]` 是緊緻的**（任意開覆蓋，上確界論證）；**子空間拓樸**與包含映射連續 | 0 |
| `Minilib.Connected` | **一般拓樸 (3)：連通**——連通集的連續像連通、**`[a, b]` 是連通的** | 0 |
| `Minilib.ProdTop` | **一般拓樸 (4)：乘積、商、道路連通**——乘積拓樸（投影連續、`(f, g)` 連續的泛性質）、商拓樸（泛性質）、**道路連通 ⇒ 連通** | 0 |
| `Minilib.MetricCompact` | **一般拓樸 (5)：度量空間的序列緊緻**——`MetricSp`（度量公理）、**序列緊緻 ⇒ 完全有界**（貪婪取點）、**序列緊緻 ⇒ 完備** | 0 |
| `Minilib.UrysohnMetric` | **一般拓樸 (6)：Urysohn 引理（度量空間）**——到集合的距離 `d(x, A)` 是 1-Lipschitz、閉集上 `d(x, A) = 0 ⇔ x ∈ A`；**不交閉集可被連續函數 `f : X → [0, 1]` 分開** | 0 |
| `Minilib.NormedSpace` | **泛函分析 (1)：賦範向量空間**——範數公理、反三角不等式、極限唯一、Cauchy、**Banach（完備）**、**有界線性算子**（Lipschitz、合成）、`ℝ` 是 Banach 空間 | 0 |
| `Minilib.BanachFixed` | **泛函分析 (2)：Banach 空間的壓縮映射定理**——唯一不動點、迭代收斂（`‖xₙ₊ⱼ − xₙ‖ ≤ kⁿ d/(1 − k)`） | 0 |
| `Minilib.BanachSeries` | **泛函分析 (3)**：Banach 空間中**絕對收斂的級數收斂**（`‖Σ uᵢ‖ ≤ Σ ‖uᵢ‖`） | 0 |
| `Minilib.BoundedOps` | **泛函分析 (4)：有界線性算子空間**——極限與運算可交換；**有界線性算子構成 Banach 空間**（一致 Cauchy ⇒ 一致收斂到有界線性算子）；**算子範數** `‖T‖ = inf{C}`、`‖Tu‖ ≤ ‖T‖‖u‖`、`‖S + T‖ ≤ ‖S‖ + ‖T‖` | 0 |
| `Minilib.Baire` | **泛函分析 (5)：Baire 範疇定理**——序列閉集的補集是開集；**完備賦範空間是可數多個閉集的聯集 ⇒ 其中一個含開球**（套疊閉球、Cauchy 球心） | 0 |
| `Minilib.UniformBound` | **泛函分析 (6)：一致有界原理**（Banach–Steinhaus）——逐點有界的有界線性算子族在完備空間上**一致有界** `‖Tᵢ v‖ ≤ K‖v‖`（Baire 範疇定理） | 0 |
| `Minilib.OpenMapping` | **泛函分析 (7)：開映射定理**——Banach 空間之間的有界線性滿射：每個 `w` 有原像 `v` 且 **`‖v‖ ≤ K‖w‖`**（Baire＋逐次逼近）；**有界逆定理** | 0 |
| `Minilib.Hilbert` | **Hilbert 空間 (3)：閉凸集的最近點**——`HilbertVS`（賦範空間＋內積，`⟨u,u⟩ = ‖u‖²`）、平行四邊形律、**完備空間中非空閉凸集上存在最近點**（極小化序列是 Cauchy 數列） | 0 |
| `Minilib.Riesz` | **Hilbert 空間 (4)：正交投影與 Riesz 表示定理**——最近點 ⇒ `x − y ⊥ N`、**閉子空間上的正交投影存在**、**Riesz 表示定理**：有界線性泛函都形如 `f(v) = ⟨v, z⟩` | 0 |
| `Minilib.Parseval` | **Hilbert 空間 (5)：Parseval 恆等式**——標準正交系 `‖u − Sₙ‖² = ‖u‖² − Σ⟨u,eᵢ⟩²`、Bessel 不等式、**展開收斂 ⇔ Parseval `Σ⟨u,eᵢ⟩² = ‖u‖²`** | 0 |
| `Minilib.InnerProduct` | **Hilbert 空間 (1)：內積空間**——**Cauchy–Schwarz**、平行四邊形律、Pythagoras、標準正交族的 **Bessel 不等式** | 0 |
| `Minilib.BestApprox` | **Hilbert 空間 (2)：最佳逼近與正交分解**——`‖u − Σ cᵢeᵢ‖² = ‖u‖² − Σ aᵢ² + Σ (cᵢ − aᵢ)²`、投影是最近點、`u − Pu ⊥ eⱼ` | 0 |
| `Minilib.Series` | 級數：比較判別法、絕對收斂 ⇒ 收斂、**比值判別法**（極限形式）、**幾何級數**、**調和級數發散**、**交錯級數判別法**；**`exp x = Σ xⁿ/n!`** | 0 |
| `Minilib.InvSquares` | **`Σ 1/(k + 1)²` 收斂且和 `≤ 2`**（部分和 `≤ 2 − 1/n`：伸縮和比較＋單調收斂） | 0 |
| `Minilib.QMAM` | **平方平均 ≥ 算術平均** `(Σ aₖ)² ≤ n·Σ aₖ²` | 0 |
| `Minilib.AMHM` | **算術–調和平均不等式** `n² ≤ (Σ aₖ)(Σ 1/aₖ)`（`aₖ > 0`） | 0 |
| `Minilib.ChebyshevSum` | **Chebyshev 和不等式**：`a`、`b` 同向單調 ⇒ `(Σ aₖ)(Σ bₖ) ≤ n·Σ aₖbₖ` | 0 |
| `Minilib.Cesaro` | **Cesàro 平均**：`aₙ → L` ⇒ `(a₀ + ⋯ + aₙ)/(n + 1) → L` | 0 |
| `Minilib.EIrrational` | **`e` 是無理數**（`N!·e` 與 `N!·Σ_{k≤N} 1/k!` 都是整數，差卻在 `(0, 1)`） | 0 |
| `Minilib.EBounds` | **`e` 的估計** `8/3 ≤ e ≤ 17/6`（`2 < e < 3`）、**`n! ≥ (n/e)ⁿ`** | 0 |
| `Minilib.FactUpper` | **階乘的上界** `eⁿ·n! ≤ (n + 1)ⁿ⁺¹`（與 v1.61 合起來 `(n/e)ⁿ ≤ n! ≤ (n + 1)ⁿ⁺¹/eⁿ`）、`e ≤ (1 + 1/m)ᵐ⁺¹` | 0 |
| `Minilib.VectorNorm` | `n` 維向量的內積與歐氏範數、Cauchy–Schwarz `\|a·b\| ≤ ‖a‖‖b‖`、**三角不等式** `‖a + b‖ ≤ ‖a‖ + ‖b‖` | 0 |
| `Minilib.Convex` | 凸函數：**導數遞增 ⇒ 凸**、**f'' ≥ 0 ⇒ 凸**、Jensen（兩點與中點形式） | 0 |
| `Minilib.JensenN` | **`n` 點 Jensen 不等式** `W·f(Σ wₖpₖ / W) ≤ Σ wₖ f(pₖ)`（正權重；權重和為 1 時 `f(Σ wₖpₖ) ≤ Σ wₖ f(pₖ)`） | 0 |
| `Minilib.Exp` | 指數函數：部分和的 Taylor 估計、**`exp' = exp`**、**加法公式**、`exp > 0`、嚴格遞增；**ODE 唯一性** `f' = k·f` ⇒ `f = f(0)·e^{kx}` | 0 |
| `Minilib.TaylorN` | **`n` 階 Taylor 定理**（Lagrange 餘項，係數用 `hᵏ/k!`）、Taylor 和的導數伸縮、`exp` 的 Taylor 誤差 | 0 |
| `Minilib.Log` | 自然對數（`exp` 的反函數）：**`log(xy) = log x + log y`**、嚴格遞增、連續、**`log' = 1/x`** | 0 |
| `Minilib.ExpIneq` | 指數與對數的基本不等式：對所有實數 **`1 + x ≤ exp x`**、**`log y ≤ y − 1`**、`1 − 1/y ≤ log y` | 0 |
| `Minilib.AMGM` | **`n` 元算幾不等式** `Π aᵢ ≤ ((Σ aᵢ)/n)ⁿ`（Pólya 的證法：`aᵢ ≤ A·exp(aᵢ/A − 1)` 相乘） | 0 |
| `Minilib.WeightedAMGM` | **加權算幾不等式** `Π aₖ^{wₖ} = exp(Σ wₖ log aₖ) ≤ Σ wₖ aₖ`（`Σ wₖ = 1`） | 0 |
| `Minilib.ExpGrowth` | **指數成長勝過多項式**：`x` 夠大時 `xⁿ ≤ ε·exp x`（`exp x ≥ xⁿ⁺¹/(n + 1)!`） | 0 |
| `Minilib.ExpPowBound` | **`(1 + x/n)ⁿ ≤ exp x`**（複利不超過連續複利）、`(exp y)ⁿ = exp(n·y)` | 0 |
| `Minilib.Rpow` | **實數次方** `xʸ = exp(y log x)`：指數律 `x^{y+z} = xʸxᶻ`、`(xʸ)ᶻ = x^{yz}`、`(xy)ᶻ = xᶻyᶻ`、與 `npow` 一致、單調 | 0 |
| `Minilib.Young` | **Young 不等式** `ab ≤ aᵖ/p + b^q/q`（`1/p + 1/q = 1`）、兩點加權算幾 | 0 |
| `Minilib.Holder` | **Hölder 不等式**（有限和）`Σ aₖbₖ ≤ (Σ aₖᵖ)^{1/p}(Σ bₖ^q)^{1/q}`（`1/p + 1/q = 1`） | 0 |
| `Minilib.ELimit` | **`(1 + 1/n)ⁿ → e`**（`e(1 − 1/(n + 1)) ≤ (1 + 1/n)ⁿ ≤ e`） | 0 |
| `Minilib.ExpLimit` | **`(1 + x/n)ⁿ → eˣ`**（對所有實數 `x`；`(1 − x²/n)eˣ ≤ (1 + x/n)ⁿ ≤ eˣ`） | 0 |
| `Minilib.LogGrowth` | **對數成長慢於線性**：`x` 夠大時 `log x ≤ ε·x` | 0 |
| `Minilib.EulerGamma` | **Euler–Mascheroni 常數存在**：`Hₙ − log(n + 1)` 遞增且 `≤ 1`，收斂到 `γ ∈ [0, 1]`；`log(n + 1) ≤ Hₙ ≤ 1 + log n` | 0 |
| `Minilib.LogBounds` | **`log` 的二階估計**：`0 ≤ t ≤ 1/2` 時 `2t ≤ log(1 + t) − log(1 − t) ≤ 2t + t³`（Stirling 公式用） | 0 |
| `Minilib.StirlingSeq` | **Stirling 數列收斂**：`Dₙ = log((m!)² e^{2m}/m^{2m+1})` 遞減、`Dₙ − Dₙ₊₁ ≤ 1/m²` | 0 |
| `Minilib.Stirling` | **Stirling 公式**：`(m!)² e^{2m}/m^{2m+1} → 2π`（即 `m! ~ √(2πm)(m/e)ᵐ`；常數由 Wallis 乘積決定） | 0 |
| `Minilib.LogTaylor` | **`log(1 ± u)` 的三階估計**：`0 ≤ log(1+u) − u + u²/2 ≤ u³`（`u ≥ 0`）、`−s³ ≤ log(1−s) + s + s²/2 ≤ 0`（`0 ≤ s ≤ 1/2`） | 0 |
| `Minilib.BinomLog` | **二項機率的對數分解**：`C(n,k)·k!·(n−k)! = n!`、`log(xᵏ) = k log x`、`2 log P(Sₙ = k)` 用 Stirling 數列 `D_m` 表示 | 0 |
| `Minilib.LocalLimit` | **機率 (5)：局部極限定理**（對數形式、一致）：`(k − np)² ≤ Bn` 時 `\|2 log P(Sₙ = k) + log(2πnpq) + (k − np)²/(npq)\| → 0` | 0 |
| `Minilib.CLTPrep` | **機率 (6)：CLT 的準備**——常態密度 `φ`、`P(Sₙ = k) = h·φ(xₖ)·e^{η/2}`、`(a, b]` 中的格點是一段連續的 `k` | 0 |
| `Minilib.CLT` | **機率 (7)：中央極限定理**（de Moivre–Laplace）：`P(a < (Sₙ − np)/√(npq) ≤ b) → ∫ₐᵇ e^{−x²/2}/√(2π) dx` | 0 |
| `Minilib.Trig` | `sin`、`cos`（級數定義）、有界係數級數的**逐項微分**、**`sin' = cos`**、**`cos' = −sin`**、**`sin² + cos² = 1`**、**加法公式** | 0 |
| `Minilib.Integral` | **Riemann 積分**（連續函數）：分割與左端點 Riemann 和、加細估計（共同加細用 `mergeSort`）、積分存在、任何細分割的和趨近積分、**線性**、**單調**、**對區間可加** | 0 |
| `Minilib.FTC` | **微積分基本定理**（兩部分）、**分部積分** | 0 |
| `Minilib.Substitution` | **變數變換** `∫ₐᵇ f(g x) g'(x) dx = ∫_{g a}^{g b} f`、`∫₀^π sin = 2`、`∫₀^{π/2} cos = 1`、`∫₀^{2π} sin = 0`、`∫₀ˣ 2t e^{t²} = e^{x²} − 1` | 0 |
| `Minilib.IntegralMVT` | **積分均值定理** `∫ₐᵇ f = f(c)(b − a)`、`∫ₐᵇ xⁿ = (bⁿ⁺¹ − aⁿ⁺¹)/(n + 1)` | 0 |
| `Minilib.Leibniz` | **Leibniz 級數** `π/4 = 1 − 1/3 + 1/5 − ⋯`——`sin(π/4) = cos(π/4)`、`(tan x)' = 1/cos² x`、局部變數變換、`∫₀¹ dt/(1 + t²) = π/4`、誤差 `≤ 1/(2n + 1)` | 0 |
| `Minilib.IntegralCS` | **積分的 Cauchy–Schwarz** `(∫ fg)² ≤ ∫ f² · ∫ g²`（二次式 `∫ (s f + t g)² ≥ 0`，不用除法） | 0 |
| `Minilib.IntegralAbs` | **積分的三角不等式** `\|∫ₐᵇ f\| ≤ ∫ₐᵇ \|f\|`、`\|f\|` 連續 | 0 |
| `Minilib.IntegralTest` | **積分判別法**：`f` 非增 ⇒ `Σ_{k<n} f(k+1) ≤ ∫₀ⁿ f ≤ Σ_{k<n} f(k)`；積分有界 ⇒ 級數收斂 | 0 |
| `Minilib.LatticeRiemann` | **格點上的 Riemann 和**：`yᵢ = c + (k₀+i)h` 覆蓋 `(a, b]` 時 `Σ h f(yᵢ) → ∫ₐᵇ f`（`h → 0`，對位移一致） | 0 |
| `Minilib.LogIntegral` | **`∫₁ˣ 1/t dt = log x`**（微積分基本定理＋`log' = 1/x`） | 0 |
| `Minilib.ExpLogIntegral` | **`∫ₐᵇ eˣ = eᵇ − eᵃ`**、**`∫₁ˣ log t dt = x log x − x + 1`**（`(t log t − t)' = log t`） | 0 |
| `Minilib.SinSqIntegral` | **倍角公式** `sin 2x = 2 sin x cos x`、`cos 2x = 1 − 2 sin² x`；**`∫₀^π sin² = π/2`** | 0 |
| `Minilib.FourierOrtho` | **Fourier 分析 (1)：三角函數系的正交性**——`[0, 2π]` 上 `∫ sin(mx)sin(nx) = ∫ cos(mx)cos(nx) = 0`（`m ≠ n`）、`∫ sin(mx)cos(nx) = 0`、`∫ sin²(nx) = π` | 0 |
| `Minilib.FourierBessel` | **Fourier 分析 (2)：Bessel 不等式**——連續函數以 `∫₀^{2π} fg` 成為內積空間、`sin((m+1)x)/√π`、`cos((m+1)x)/√π` 標準正交、`Σ ⟨f, eₖ⟩² ≤ ∫₀^{2π} f²` | 0 |
| `Minilib.RiemannLebesgue` | **Fourier 分析 (3)：Riemann–Lebesgue 引理**（`C¹` 版）——分部積分給出 `λ·\|∫ₐᵇ f sin(λx)\| ≤ \|f(a)\| + \|f(b)\| + ∫\|f'\|`，故 `λ → ∞` 時積分趨於 0 | 0 |
| `Minilib.Basel` | **Basel 問題** **`Σ 1/n² = π²/6`**（Matsuoka 的積分證明）——`Iₙ = ∫₀^{π/2} cos²ⁿ`、`Jₙ = ∫₀^{π/2} x²cos²ⁿ` 的分部積分遞迴、`1/(n+1)² = 2(Jₙ/Iₙ − Jₙ₊₁/Iₙ₊₁)`、Jordan 不等式給 `Jₙ/Iₙ → 0` | 0 |
| `Minilib.FejerKernel` | **Dirichlet 核與 Fejér 核**——`2 sin(x/2)·Dₙ(x) = sin((n + ½)x)`、`(2 sin(x/2))²·Σ_{n<N} Dₙ = 1 − cos Nx`、**Fejér 核非負**、`∫₀^{2π} Dₙ = π` | 0 |
| `Minilib.SinPowIntegral` | **`∫₀^π sinⁿ` 的遞迴公式** `(n + 2)Iₙ₊₂ = (n + 1)Iₙ`（分部積分；Wallis 的基礎）、`I₀ = π`、`I₁ = 2`、`2I₂ = π`、`3I₃ = 4` | 0 |
| `Minilib.WallisPrep` | `Iₙ = ∫₀^π sinⁿ` **遞減**，**封閉形式** `I₂ₖ = π·Π (2j+1)/(2j+2)`、`I₂ₖ₊₁ = 2·Π (2j+2)/(2j+3)` | 0 |
| `Minilib.Wallis` | **Wallis 乘積** `Π_{j<k} (2j+2)²/((2j+1)(2j+3)) → π/2`（`I₂ₖ₊₂ ≤ I₂ₖ₊₁ ≤ I₂ₖ` 夾擠） | 0 |
| `Minilib.Fubini` | 一致連續模 `UnifOn`／`UnifOn2`、等分 Riemann 和的收斂與誤差估計、**Fubini 定理**（矩形上一致連續 ⇒ 累次積分可交換順序） | 0 |
| `Minilib.EVT2` | 夾住 `clamp`（一致連續模 ⇒ 雙側連續）、模版本的極值定理、**矩形上的極值定理** | 0 |
| `Minilib.Green` | **矩形上的 Green 定理** `∬ (Qₓ − P_y) = ∮ P dx + Q dy`；一致連續模版本的微積分基本定理與積分線性；面積範例 | 0 |
| `Minilib.CauchyRect` | **複變函數 (2)：矩形上的 Cauchy 定理**——滿足 Cauchy–Riemann 方程（偏導數一致連續）時 `∮ f dz = 0`（由 Green 定理） | 0 |
| `Minilib.Contraction` | **壓縮映射定理**（Banach，實數版）：不動點存在、唯一、迭代收斂 | 0 |
| `Minilib.Sqrt` | 平方根（由 IVT）、Cauchy–Schwarz、Minkowski 三角不等式、二次方程求根公式 | 0 |
| `Minilib.SqrtIrrational` | **`√n` 是無理數，除非 `n` 是完全平方**（`x² = n y²` ⇒ `n = r²`，約去 `gcd(x, y)`） | 0 |
| `Minilib.VectorCalculus` | 平面曲線的導數、圓的切線垂直半徑、偏導數、梯度、散度、旋度、**Schwarz 定理** | 0 |
| `Minilib.FDeriv` | 平面全微分：⇒ 偏導與連續、線性法則、**C¹ 判準**、**曲線上的鏈式法則** | 0 |
| `Minilib.LineIntegral` | **線積分** `∫_γ F·dr`、線性、**梯度定理** `∫_γ ∇φ·dr = φ(γ(b)) − φ(γ(a))`、保守場環路積分為零、與路徑無關 | 0 |
| `Minilib.Geometry` | 座標點、距離（平方）、內外積、共線、畢氏定理、平行四邊形定律、三角不等式、**外心存在** | 0 |
| `Minilib.PlaneCurve` | **微分幾何 (1)：平面曲線**——速率、弧長、曲率 `κ = (x'y'' − y'x'')/|γ'|³`；**圓的曲率 `1/r`**、圓弧長 `rθ`、直線曲率 0 | 0 |
| `Minilib.CurveRigid` | **微分幾何 (2)**：**曲率在剛體運動下不變**（旋轉保持 `x'y'' − y'x''` 與 `\|γ'\|`）；函數圖形的曲率 `f''/(1 + f'²)^{3/2}` | 0 |
| `Minilib.Hyperbolic` | **非歐幾何 (1)：Poincaré 上半平面**——不變量 `\|z − w\|²/(Im z · Im w)` 在平移、伸縮、**反演 `z ↦ −1/z`** 下不變（生成 Möbius 群） | 0 |
| `Minilib.Mobius` | **非歐幾何 (2)**：**一般 Möbius 變換** `(az + b)/(cz + d)`（`ad − bc = 1`）保持上半平面與雙曲不變量；`Im M(z) = Im z/\|cz + d\|²` | 0 |
| `Minilib.Prob` | 機率空間公理、Bayes、獨立性、Boole 不等式 | 類別欄位 |
| `Minilib.Stats` | 有限統計：總和、平均數、變異數、`Var = E[X²] − E[X]²` | 0 |
| `Minilib.DiscreteProb` | 均勻模型、n-ary 全機率、期望值、Markov、Chebyshev、**二項分布**（期望值 `np`、變異數 `np(1 − p)`）、**弱大數法則** | 0 |
| `Minilib.Weierstrass` | **Weierstrass 逼近定理**——Bernstein 多項式 `Bₙf(x) = Σ f(k/n)C(n,k)xᵏ(1 − x)ⁿ⁻ᵏ` 在 `[0, 1]` 上一致逼近連續函數（二項分布的變異數＋一致連續） | 0 |
| `Minilib.Complex` | 複數域、共軛、模平方與模長（乘法性、三角不等式）、**複數平方根**、複係數二次方程有根、實係數多項式的根成對 | 0 |
| `Minilib.ComplexDeriv` | **複變函數 (1)：複可微**——`z²` 的導數 `2z`、**Cauchy–Riemann 方程** `uₓ = v_y`、`u_y = −vₓ` | 0 |
| `Minilib.ComplexRules` | **複變函數 (3)：複導數的運算法則**——和、積 `(fg)' = f'g + fg'`、合成 `(f ∘ g)' = f'(g z)·g'`、常數倍；**多項式全純**（導數是形式導數） | 0 |
| `Minilib.CExpDeriv` | **複變函數 (4)：`exp` 全純**——`(e^z)' = e^z`；複三角函數 `ccos`、`csin` 的導數 `ccos' = −csin`、`csin' = ccos`，與 `sin² z + cos² z = 1` | 0 |
| `Minilib.PathIntegral` | **複變函數 (5)：路徑積分**——沿線段 `∫_{[a,b]} f dz`、**路徑積分的基本定理**（`F' = f` ⇒ `F(b) − F(a)`）、折線積分；**有原函數 ⇒ 閉折線積分為 0** | 0 |
| `Minilib.SegIntAlg` | **複變函數 (6)：線段積分的代數**——仿射代換、反向 `∫_{[b,a]} = −∫_{[a,b]}`、中點分割、**ML 估計** `\|∫ f\| ≤ 2M\|b − a\|`、三角形積分的**四分** | 0 |
| `Minilib.Goursat` | **複變函數 (7)：Goursat 定理**——整函數（處處複可微，不假設導數連續）沿任何三角形的積分為 0；四分、套疊三角形、頂點收斂（完備性）、ML 估計。準備在 `GoursatPrep`（線性函數積分為 0、周長減半、套疊序列） | 0 |
| `Minilib.CPrimitive` | **複變函數 (8)：例外點版 Goursat 與原函數**——`GoursatVertex`：凸包、避開例外點的 Goursat、外積下界、共線情形、**例外頂點的三角形積分為 0**；`CPrimitive`：`G(z) = ∫_{[e,z]} g` 滿足 **`G' = g`**、閉折線上的 Cauchy 定理 | 0 |
| `Minilib.CMeanValue` | **複變函數 (9)：圓周積分與均值性質**——`CircleInt`：曲線導數與鏈鎖律、圓周積分 `∮_{\|z−a\|=r}`、有原函數 ⇒ `∮ = 0`、`(1/z)' = −1/z²`、`∮ dz/(z − a) = 2πi`；`CMeanValue`：**均值性質** `∫₀^{2π} f(a + re^{it}) dt = 2πf(a)`、**圓心的 Cauchy 積分公式** | 0 |
| `Minilib.Liouville` | **複變函數 (10)：Cauchy 積分公式與 Liouville 定理**——圓周積分的線性與 ML 估計、`∮ dz/(z − w) = 2πi`（`\|w − a\| < R`）、**Cauchy 積分公式** `∮ f(z)/(z − w) dz = 2πi f(w)`、**Liouville**（有界整函數是常數）、**代數基本定理的第二個證明** | 0 |
| `Minilib.MaxModulus` | **複變函數 (11)：最大模原理**——非負連續函數在內點為正 ⇒ 積分為正；`|f|` 在圓周上不超過 `|f(a)|` ⇒ `f` 在圓周上恆等於 `f(a)`；**`|f|` 在圓盤上於圓心取最大值 ⇒ `f` 在圓盤上是常數** | 0 |
| `Minilib.CExp` | 複數指數 `cexp`：**加法公式** `e^{z+w} = e^z e^w`、**Euler 公式** `e^{iy} = cos y + i sin y`、`\|e^{iy}\| = 1`、`\|e^z\| = e^{Re z}`、**De Moivre**、`cis` 是 `z' = iz`、`z(0) = 1` 的唯一解 | 0 |
| `Minilib.Pi` | **圓周率 `π`**（`cos` 的第一個正零點的兩倍）、`sin (π/2) = 1`、`cos π = −1`、週期 `2π`、**Euler 恆等式** `e^{iπ} + 1 = 0` | 0 |
| `Minilib.Polar` | `cos (−x) = cos x`、`[0, π]` 上 `sin ≥ 0`、**單位複數都是 `cis θ`**、**極座標** `z = \|z\| cis θ`（`0 ≤ θ < 2π`） | 0 |
| `Minilib.RootsOfUnity` | **單位根** `cis(2πk/n)ⁿ = 1` 且 `k < n` 時兩兩不同；`(0, π)` 上 `sin > 0`、`cis` 在 `[0, 2π)` 上單射 | 0 |
| `Minilib.RootsSum` | **單位根之和為 0**：`1 + ω + ⋯ + ωⁿ⁻¹ = 0`（`ω = cis(2π/n)`，`n ≥ 2`） | 0 |
| `Minilib.TrigIneq` | 三角函數的基本不等式：`\|sin x\|, \|cos x\| ≤ 1`、**`\|sin x\| ≤ \|x\|`**、**`2(1 − cos x) ≤ x²`** | 0 |
| `Minilib.PiBounds` | **`3 < π < 3.2`**：反覆積分得 `sin`、`cos` 的 Taylor 型上下界（到 `x⁶`），於是 `cos 1.5 > 0 > cos 1.6` | 0 |
| `Minilib.SinLimit` | **`lim_{x→0} sin x / x = 1`**（`\|sin x / x − 1\| ≤ x²`） | 0 |
| `Minilib.Jordan` | **Jordan 不等式** `sin x ≥ (2/π)·x`（`0 ≤ x ≤ π/2`；`−sin` 在 `[0, π/2]` 上凸） | 0 |
| `Minilib.PolyEst` | 複係數多項式的估計：`\|p(z)\| ≤ Σ\|aᵢ\|Rⁱ`、Lipschitz 估計、`\|p\|` 在矩形上一致連續、**`\|p(z)\| → ∞`** | 0 |
| `Minilib.FTA` | 複數 `k` 次方根、多項式平移、**d'Alembert 引理**、**代數基本定理**（次數 `≥ 1` 的複係數多項式有根） | 0 |
| `Minilib.Eigen` | **每個複方陣都有特徵值**：`χ_A` 首一，由代數基本定理有根 `λ`，`det(λI − A) = 0`，`λI − A` 不可逆 | 0 |

上層只依賴下層：

```mermaid
flowchart LR
  Logic --> Set
  Set --> SigmaAlgebra
  SigmaAlgebra --> Measure
  Measure --> MeasureCont
  MeasureCont --> LebesgueInt
  LebesgueInt --> MCT
  LebesgueInt --> LayerCount
  LayerCount --> LebesgueAdd
  MCT --> LebesgueAdd
  LebesgueAdd --> MeasClosure
  MeasClosure --> DCT
  DCT --> LIntStep
  LIntStep --> LebRiemann
  LebesgueMeasure --> LebRiemann
  MeasureCont --> BorelCantelli
  BorelCantelli --> MeasureExamples
  MeasureExamples --> OuterMeasure
  OuterMeasure --> Caratheodory
  Caratheodory --> CaraTheorem
  Series --> DoubleSeries
  DoubleSeries --> LebesgueOuter
  Sequence --> HeineBorelCover
  IntervalLength --> LebesgueMeasure
  MeasureExamples --> BernoulliProc
  Binomial --> BernoulliProc
  BernoulliProc --> BernoulliMoments
  BernoulliMoments --> RandomWalk
  RandomWalk --> WalkMartingale
  BernoulliMoments --> BernoulliMarkov
  BernoulliMarkov --> StrongLLN
  BorelCantelli --> StrongLLN
  InvSquares --> StrongLLN
  CaraTheorem --> LebesgueMeasure
  LebesgueOuter --> IntervalLength
  HeineBorelCover --> IntervalLength
  OuterMeasure --> LebesgueOuter
  MeasureCont --> CaraTheorem
  Series --> Measure
  Logic --> NumberTheory
  Set --> Function
  Function --> SetTheory
  Function --> Finite
  NumberTheory --> Sqrt
  Sqrt --> SqrtIrrational
  NumberTheory --> WilsonIff
  NumberTheory --> Fibonacci
  NumberTheory --> Nicomachus
  Fibonacci --> Binet
  Binet --> GoldenRatio
  Fibonacci --> FibGcd
  Fibonacci --> FibSums
  ChooseIdent --> FibSums
  NumberTheory --> RationalRoot
  NumberTheory --> Mersenne
  Mersenne --> Perfect
  NumberTheory --> FermatNumbers
  Series --> GoldenRatio
  Sqrt --> Binet
  Binomial --> NumberTheory
  Logic --> Algebra
  Grind --> Polynomial
  Grind --> Binomial
  Binomial --> PowerSeries
  Binomial --> ChooseIdent
  ChooseIdent --> Vandermonde
  Vandermonde --> CentralBinom
  CentralBinom --> BinomUnimodal
  BinomUnimodal --> Catalan
  Algebra --> GroupHom
  Set --> GroupHom
  Algebra --> RingHom
  GroupHom --> FiniteGroup
  NumberTheory --> FiniteGroup
  FiniteGroup --> GroupOrder
  Finite --> GroupOrder
  Set --> RingHom
  Grind --> Matrix
  Matrix --> Det
  Det --> DetMul
  DetMul --> Adjugate
  Adjugate --> Transpose
  Transpose --> CayleyHamilton
  PowerSeries --> CayleyHamilton
  CayleyHamilton --> CharPoly
  Algebra --> Order
  Order --> Grind
  Grind --> Real
  Set --> Real
  Order --> Limits
  Real --> RealAnalysis
  Limits --> RealAnalysis
  RealAnalysis --> InverseFun
  RealAnalysis --> Sqrt
  RealAnalysis --> Convex
  Convex --> JensenN
  Series --> JensenN
  Real --> Sequence
  Limits --> Sequence
  Limits --> UniformLimit
  UniformLimit --> TermwiseSeries
  IntegralAbs --> TermwiseSeries
  Sequence --> Series
  Series --> InvSquares
  Series --> QMAM
  Series --> AMHM
  Series --> ChebyshevSum
  Exp --> Cesaro
  Sequence --> Topology
  Topology --> GenTopology
  GenTopology --> CompactInterval
  CompactInterval --> Connected
  Connected --> ProdTop
  ProdTop --> MetricCompact
  MetricCompact --> UrysohnMetric
  Sequence --> NormedSpace
  NormedSpace --> BanachFixed
  BanachFixed --> BanachSeries
  NormedSpace --> BoundedOps
  BoundedOps --> Baire
  Baire --> UniformBound
  UniformBound --> OpenMapping
  BanachSeries --> OpenMapping
  OpenMapping --> Hilbert
  Hilbert --> Riesz
  Riesz --> Parseval
  Contraction --> BanachFixed
  NormedSpace --> InnerProduct
  InnerProduct --> BestApprox
  DoubleSeries --> InnerProduct
  Series --> Contraction
  Series --> EIrrational
  EIrrational --> EBounds
  EBounds --> FactUpper
  EulerGamma --> FactUpper
  ExpGrowth --> EBounds
  Series --> VectorNorm
  Sqrt --> VectorNorm
  NumberTheory --> EIrrational
  NumberTheory --> TwoSquares
  Finite --> TwoSquares
  TwoSquares --> QuadResidue
  QuadResidue --> SqrtOneMod
  QuadResidue --> PrimeThree
  Series --> Exp
  RealAnalysis --> Exp
  Exp --> Log
  Log --> ExpIneq
  ExpIneq --> AMGM
  ExpIneq --> WeightedAMGM
  JensenN --> WeightedAMGM
  AMGM --> ExpGrowth
  ExpGrowth --> ExpPowBound
  ExpPowBound --> Rpow
  Rpow --> Young
  Young --> Holder
  JensenN --> Holder
  ExpPowBound --> ELimit
  FactUpper --> ExpLimit
  ExpGrowth --> LogGrowth
  ExpIneq --> EulerGamma
  ExpIneq --> LogBounds
  LogBounds --> StirlingSeq
  StirlingSeq --> Stirling
  LogBounds --> LogTaylor
  Stirling --> BinomLog
  BinomLog --> LocalLimit
  LocalLimit --> CLTPrep
  CLTPrep --> CLT
  BernoulliMarkov --> CLT
  LatticeRiemann --> CLTPrep
  LogTaylor --> LocalLimit
  BernoulliProc --> BinomLog
  Wallis --> Stirling
  InvSquares --> StirlingSeq
  TrigIneq --> ExpIneq
  Exp --> Trig
  Exp --> TaylorN
  RealAnalysis --> Integral
  Series --> Integral
  Integral --> FTC
  Integral --> Fubini
  PowerSeries --> Fubini
  Fubini --> Green
  Green --> CauchyRect
  ComplexDeriv --> CauchyRect
  Fubini --> EVT2
  FTC --> Green
  Polynomial --> PolyCalculus
  RealAnalysis --> PolyCalculus
  Sqrt --> Geometry
  Substitution --> PlaneCurve
  PlaneCurve --> CurveRigid
  Geometry --> Hyperbolic
  Hyperbolic --> Mobius
  Matrix --> Geometry
  Geometry --> VectorCalculus
  RealAnalysis --> VectorCalculus
  VectorCalculus --> FDeriv
  FDeriv --> LineIntegral
  FTC --> LineIntegral
  Real --> Prob
  Real --> Stats
  Prob --> DiscreteProb
  Stats --> DiscreteProb
  DiscreteProb --> Weierstrass
  IntegralAbs --> Weierstrass
  Binomial --> DiscreteProb
  Sequence --> DiscreteProb
  Sqrt --> Complex
  Complex --> ComplexDeriv
  ComplexDeriv --> ComplexRules
  PolyCalculus --> ComplexRules
  ComplexRules --> CExpDeriv
  CExp --> CExpDeriv
  ComplexRules --> PathIntegral
  FTC --> PathIntegral
  PathIntegral --> SegIntAlg
  IntegralAbs --> SegIntAlg
  SegIntAlg --> GoursatPrep
  CExpDeriv --> GoursatPrep
  GoursatPrep --> Goursat
  Goursat --> GoursatVertex
  GoursatVertex --> CPrimitive
  CPrimitive --> CircleInt
  CircleInt --> CMeanValue
  CMeanValue --> Liouville
  FTA --> Liouville
  Liouville --> MaxModulus
  Polar --> MaxModulus
  Polynomial --> Complex
  Complex --> CExp
  Trig --> CExp
  CExp --> Pi
  Pi --> Polar
  Polar --> RootsOfUnity
  RootsOfUnity --> RootsSum
  Polar --> TrigIneq
  TrigIneq --> PiBounds
  PiBounds --> SinLimit
  TrigIneq --> Jordan
  Convex --> Jordan
  FTC --> Substitution
  FTC --> IntegralMVT
  IntegralMVT --> Leibniz
  Polar --> Leibniz
  Green --> Leibniz
  Integral --> IntegralCS
  IntegralCS --> IntegralAbs
  Integral --> IntegralTest
  Integral --> LatticeRiemann
  FTC --> LogIntegral
  LogIntegral --> ExpLogIntegral
  Substitution --> SinSqIntegral
  SinSqIntegral --> FourierOrtho
  FourierOrtho --> FourierBessel
  FourierOrtho --> RiemannLebesgue
  IntegralAbs --> RiemannLebesgue
  SinPowIntegral --> Basel
  FourierOrtho --> FejerKernel
  Polar --> FejerKernel
  Jordan --> Basel
  InnerProduct --> FourierBessel
  Polar --> FourierOrtho
  SinSqIntegral --> SinPowIntegral
  SinPowIntegral --> WallisPrep
  WallisPrep --> Wallis
  TrigIneq --> WallisPrep
  IntegralCS --> SinSqIntegral
  Log --> LogIntegral
  Pi --> Substitution
  Complex --> PolyEst
  EVT2 --> PolyEst
  PolyEst --> FTA
  FTA --> Eigen
  CharPoly --> Eigen
  Polar --> FTA
```

`Minilib.Calculus` 是匯入 `Order`、`Real`、`Limits`、`RealAnalysis` 的彙總檔；
`Minilib.ProbStat` 是匯入 `Prob`、`Stats`、`DiscreteProb` 的彙總檔。

## 招牌定理

| 領域 | 定理 |
|---|---|
| 數論 | **算術基本定理**（質因數分解存在且唯一）、**Bézout 恆等式**、**中國剩餘定理**、**費馬小定理** `p ∣ aᵖ − a`、**Euler 定理** `a^φ(n) ≡ 1 (mod n)`、**Wilson 定理** `(p − 1)! ≡ −1 (mod p)`、**Fermat 二平方和定理**、**質數有無限多個**（Euclid）、每個 `n ≥ 2` 都有質因數、**Euclid 引理**、`x² = p·y²` 無正整數解 |
| 集合與函數 | 德摩根律、**Knaster–Tarski 不動點定理**、**Schröder–Bernstein 定理**、**`ℕ × ℕ ≅ ℕ`** 與可數併、**鴿籠原理**、**雙射 ⇔ 有雙邊反函數**、**Cantor 定理**（無 `α → Set α` 的滿射） |
| 代數 | **二項式定理**（任意交換環）、**Vieta 公式**與二次式因式分解、**Lagrange 定理**、群（環）同態單射 ⇔ 核平凡、環同態的核是理想、域只有平凡理想、矩陣乘法結合律、一般 `n×n` 的 `det(AB) = det A · det B`、交錯性、`det Aᵀ = det A`、伴隨矩陣、**Cramer 法則**、**Cayley–Hamilton**（一般 `n`）、複數是域（`instance : Field Complex`）、`i² = −1`、`\|zw\| = \|z\|\|w\|`、**每個複數都有平方根**、**複係數二次方程必有根**、**代數基本定理**、**Euler 公式** `e^{iy} = cos y + i sin y` 與 De Moivre、**Euler 恆等式** `e^{iπ} + 1 = 0` |
| 多項式 | 求值是環同態、因式定理、`n` 次多項式至多 `n` 個根、**奇次實多項式必有實根**、實係數多項式的複數根成對 |
| 實數 | Archimedean 性質、√2 存在、**對每個質數 p，√p 是無理數**、非負實數開方、**二次方程求根公式**（對任意域） |
| 級數 | **幾何級數** `Σ rⁿ = 1/(1 − r)`、**調和級數發散**、**交錯級數判別法**、等差與等比數列求和、平方和與奇數和、比較判別法、絕對收斂 ⇒ 收斂、**比值判別法**（`\|aₙ₊₁/aₙ\| → L < 1`）、`exp` 收斂、`exp 0 = 1`、**`exp' = exp`**、`exp(x + y) = exp x · exp y`、`1 + x ≤ exp x`、`log(xy) = log x + log y`、`log' = 1/x`、**`sin² + cos² = 1`** 與三角加法公式 |
| 分析 | ε-δ 極限與導數（含商的求導法則、鏈式法則、反函數的導數、`(xⁿ)' = n·xⁿ⁻¹`）、夾擠定理、導數符號決定單調、**L'Hôpital 法則**、**Taylor 定理**（二階、Lagrange 餘項）、**中間值定理**、**極值定理**、Rolle、**均值定理**、**單調收斂定理**、**Bolzano–Weierstrass**、**Cauchy 判準**（收斂 ⇔ Cauchy）、**Heine–Cantor**（均勻連續）、**一維不動點定理**、**壓縮映射定理**、**Darboux 定理**（導函數的中間值性質）、連續 ⇔ 保持數列收斂、**Schwarz 定理**（混合偏導可交換）、全微分與多變數鏈式法則、**Riemann 積分**（線性、單調、區間可加）、**微積分基本定理**、分部積分、**Fubini 定理**、線積分的**梯度定理**、矩形上的 **Green 定理** |
| 不等式 | **n 維 Cauchy–Schwarz**、三角不等式與反向三角不等式、**Jensen 不等式**（凸函數）、**Bernoulli 不等式**、Cauchy–Schwarz、Minkowski、**算幾不等式**、Markov、Chebyshev |
| 拓撲 | 開集與閉集、**連續 ⇔ 開集的原像是開集**、**Heine–Borel**（有界閉集中的數列有聚點在集合內）、**緊集上的最大值定理** |
| 幾何 | **畢氏定理**、**餘弦定理**、**Thales 定理**、**外心存在**、中線長公式（Apollonius）、平行四邊形定律、距離三角不等式、圓的切線垂直半徑 |
| 機率 | **Bayes 定理**、**二項分布的期望值 `np` 與變異數 `np(1 − p)`**、**弱大數法則**（Bernoulli）、期望值的線性性、Boole 不等式、變異數的平移與縮放、全機率公式、獨立性、變異數公式 `E[X²] − E[X]²` |

完整清單見 [`doc/theorems.md`](doc/theorems.md)（由原始碼自動產生）。

## 文件

| 文件 | 內容 |
|---|---|
| [`doc/theorems.md`](doc/theorems.md) | 已證明定理總覽（由 `scripts/gen_theorems.py` 自動產生） |
| [`doc/axioms.md`](doc/axioms.md) | 各層公理清單 |
| [`doc/dev-guide.md`](doc/dev-guide.md) | 設計想法、證明方法、貢獻流程、命名慣例、Mathlib 對照 |
| [`doc/roadmap.md`](doc/roadmap.md) | 路線圖：現況、原則與階段規劃 |
| [`doc/changelog.md`](doc/changelog.md) | 版本歷史 |

教程與問答（`tutorial.md`、`QA.md`）已移到另一個專案 `lean-minilib-books`，本庫只保留程式碼與參考文件。

## 使用

```lean
import Minilib

-- 檢查某定理依賴哪些公理
#print axioms Minilib.ProbSpace.p_compl
```

閱讀程式碼時，建議用 VS Code 安裝 Lean 4 擴充套件，打開 `Minilib/*.lean`，
游標停在證明中的任一位置，Infoview 就會顯示當下的目標與變數。

沒有安裝環境時，可以把單一檔案貼到 [live.lean-lang.org](https://live.lean-lang.org/) 試用。

## 建置與測試

```bash
lake build
```

```bash
lake env lean scripts/AxiomAudit.lean
```

```bash
./scripts/budget.sh
```

- `lake build` 建置函式庫與範例。範例依模組分檔放在 `Examples/`（`Examples.lean` 匯入全部），
  同時是迴歸測試：編譯通過，所有範例就都成立。
- `scripts/AxiomAudit.lean` 對全部定理、定義與實例做公理稽核。
- `scripts/budget.sh` 檢查可讀性規則（單檔 ≤ 1,000 行、單一證明 ≤ 120 行），並記錄總行數。
- `scripts/gen_theorems.py` 從原始碼產生 `doc/theorems.md`（`--check` 檢查是否同步）。

需求：Lean 4（見 `lean-toolchain`）。
