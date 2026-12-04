# 各層公理清單

原則：公理越少越好，其餘皆為定理。每條公理可用 `#print axioms <定理名>` 追蹤。

## 1. 邏輯（`Minilib/Logic.lean`）

| 公理 | 敘述 | 說明 |
|---|---|---|
| `em` | `∀ p : Prop, p ∨ ¬ p` | 排中律；本層唯一公理，經典邏輯的標記 |

註：Peano 公理由內建 `Nat` 歸納型別實現（`succ_ne_zero`、`peano_induction`），
kernel 已保證，不需額外公理。

## 2. 集合（`Minilib/Set.lean`）

**無公理。** 集合定義為謂詞 `Set α := α → Prop`，所有運算（併、交、補、差、
子集、映像、原像）皆為定義，恆等式（外延性、德摩根、分配律）皆為定理。

## 2.5 函數（`Minilib/Function.lean`）

**無新增公理。** `Injective`／`Surjective`／`LeftInverse`／`RightInverse` 沿用 Lean core 的定義；
`bijective_iff_has_inverse` 的「⇒」方向用 `Classical.choose` 選原像。

## 2.6 集合論（`Minilib/SetTheory.lean`）

**無新增公理。** Knaster–Tarski 的最小不動點是謂詞的交集，證明只用集合外延性；
Schröder–Bernstein 用排中律分情況、`Classical.choose` 取原像。
可數性的配對與 `ℤ ≅ ℕ` 不用任何公理；`countable_iUnion` 用 `Classical.choose` 挑出每個集合的單射。

## 2.7 有限計數（`Minilib/Finite.lean`）

**無新增公理。** 鴿籠原理（單射形式）對籠子數歸納，完全構造性；
碰撞形式 `pigeonhole` 用排中律（`by_contra`）從「不單射」得到兩個撞在一起的點。

## 2.8 二平方和（`Minilib/TwoSquares.lean`）

**無新增公理。** 用 Wilson 定理與鴿籠原理（Thue 引理）；整數運算沿用 Lean core 的 `Int`。

## 2.9 `−1` 的平方根與 `4k + 1` 型質數（`Minilib/QuadResidue.lean`）

**無新增公理。**

## 2.10 `4k + 3` 型質數（`Minilib/PrimeThree.lean`）

**無新增公理。**

## 2.11 模質數的 `±1`（`Minilib/SqrtOneMod.lean`）

**無新增公理。**

## 2.12 Wilson 定理的逆（`Minilib/WilsonIff.lean`）

**無新增公理。**

## 2.13 Fibonacci 數（`Minilib/Fibonacci.lean`）

**無新增公理。**

## 2.14 Nicomachus 定理（`Minilib/Nicomachus.lean`）

**無新增公理。**

## 2.15 Binet 公式（`Minilib/Binet.lean`）

**無新增公理**（用到完備性：平方根）。

## 2.16 黃金比（`Minilib/GoldenRatio.lean`）

**無新增公理**（用到完備性）。

## 2.17 Fermat 數（`Minilib/FermatNumbers.lean`）

**無新增公理。**

## 2.18 `gcd(Fₘ, Fₙ) = F_{gcd(m, n)}`（`Minilib/FibGcd.lean`）

**無新增公理。**

## 2.18.5 Fibonacci 求和（`Minilib/FibSums.lean`）

**無新增公理。**

## 2.19 有理根定理（`Minilib/RationalRoot.lean`）

**無新增公理。**

## 2.20 Mersenne／Fermat 質數（`Minilib/Mersenne.lean`）

**無新增公理。**

## 2.21 因數和與完全數（`Minilib/Perfect.lean`）

**無新增公理。**

## 3. 代數（`Minilib/Algebra.lean`）

類別（class）欄位即為該結構的公理清單：

### 群 `Group`（繼承么半群 `Monoid`）
- `mul_assoc`：`(a * b) * c = a * (b * c)`
- `one_mul`、`mul_one`：單位元
- `mul_left_inv`：`a⁻¹ * a = 1`
- （右反元素、消去律、`a⁻¹⁻¹ = a` 均為定理）

### 環 `Ring`
- 加法：`add_assoc`、`add_comm`、`add_zero`、`add_left_neg`
- 乘法：`mul_assoc`、`one_mul`、`mul_one`
- 分配：`left_distrib`、`right_distrib`
- `zero_ne_one`

### 域 `Field`（繼承交換環 `CommRing`）
- `mul_comm`：乘法交換
- `mul_inv_cancel`：`a ≠ 0 → a * a⁻¹ = 1`

## 3.5 `grind` 橋接（`Minilib/Grind.lean`，v1.1）

**無新增公理。** 只把 `CommRing`、`LinearOrderedField` 接到 core 的 `Lean.Grind.CommRing`、
`Std.IsLinearOrder`、`Std.LawfulOrderLT`、`Lean.Grind.OrderedRing`，所有欄位都由本庫的類別欄位證出。

注意：`grind` 產生的證明會用到 Lean 標準的 `propext`、`Classical.choice`、`Quot.sound`
（都在 `scripts/AxiomAudit.lean` 的白名單內）。因此一條原本「不用任何公理」的定理改用 `grind` 後，
`#print axioms` 會多出 `Classical.choice`。本文件**明說「不用任何公理」的定理**
（例如 `SetTheory` 的可數性配對）刻意不改用 `grind`，見 `dev-guide.md` §5。

## 4. 微積分（`Order`／`Real`／`Limits`／`RealAnalysis`）

微積分層分成四個檔案（`Minilib/Calculus.lean` 只是匯入彙總）。
**三條公理全部在 `Minilib/Real.lean`**；`Order`（序公理就是類別欄位）、
`Limits`、`RealAnalysis` 都不新增公理（`Limits` 的 `DistSpace` 類別只有 `dist` 一個欄位，不帶距離公理）。實數**直接公理化**，不從有理數構造：

| 公理 | 敘述 |
|---|---|
| `Real : Type` | 實數型別 |
| `instLinearOrderedFieldReal : LinearOrderedField Real` | 實數是線性有序域（序公理見類別欄位：`le_refl`、`le_trans`、`le_antisymm`、`le_total`、`add_le_add_left`、`mul_le_mul_left`、`zero_le_one`） |
| `completeness` | 完備性：非空有上界的集合有最小上界（Dedekind） |

定理：`zero_lt_one`、`add_le_add_right`、`add_nonneg`、`add_le_add`、
`le_add_of_nonneg_*`、`neg_nonneg`、`mul_le_mul_right`、`mul_nonneg`、
`inv_pos`、`sq_nonneg`（平方非負）、`natCast_*`（嵌入的代數與序性質：
`natCast_add/mul`、`natCast_nonneg/pos`、`natCast_le/lt_natCast`、
`natCast_inj`）等。

## 4.5 實數的反函數定理（`Minilib/InverseFun.lean`）

**無新增公理**（用到完備性：IVT）。

## 5. 幾何（`Minilib/Geometry.lean`）

**無新增公理。** 點定義為 `Point := Real × Real`，全部依賴微積分層的
實數公理。距離以「距離平方」表示（避免引進開方）。

定理：`distSq_self`（`distSq p p = 0`）、`distSq_comm`（對稱性）、
`distSq_eq_zero_iff`（`distSq p q = 0 ↔ p = q`）、
`cross_zero_left/right`、`cross_self`、
`collinear_self/left/right`（三種退化共線）、
`dot_comm`、`dot_zero_left/right`、`dot_neg_right`、
`distSq_eq_dot_self`（`distSq p q = dot (p−q) (p−q)`）、
`distSq_nonneg`、**`pythagoras`（畢氏定理：垂直則距離平方相加）**。

## 5.1 平面曲線（`Minilib/PlaneCurve.lean`）

**無新增公理**（用到完備性：平方根、積分）。

## 5.1.5 曲率的剛體不變性（`Minilib/CurveRigid.lean`）

**無新增公理。**

## 5.2 Poincaré 上半平面（`Minilib/Hyperbolic.lean`）

**無新增公理。**

## 5.3 Möbius 變換（`Minilib/Mobius.lean`）

**無新增公理。**

## 6. 機率統計（`Prob`／`Stats`／`DiscreteProb`）

機率公理全在 `Minilib/Prob.lean` 的 `ProbSpace` 類別；`Stats`（有限統計）與
`DiscreteProb`（均勻模型、期望值、Markov、Chebyshev）都不新增公理。`Minilib/ProbStat.lean` 只是匯入彙總。

機率空間為類別 `ProbSpace Ω`，欄位即公理：

| 公理 | 敘述 |
|---|---|
| `P : Set Ω → Real` | 機率測度 |
| `p_nonneg` | `∀ s, 0 ≤ P s` |
| `p_empty` | `P ∅ = 0` |
| `p_full` | `P univ = 1` |
| `p_add` | 不相交則可加：`Disjoint s t → P s + P t = P (s ∪ t)` |

定理：`p_compl`（補集公式 `P sᶜ = 1 − P s`）、`p_mono`（單調性）、
`p_union`（容斥 `P(s∪t) = P s + P t − P(s∩t)`）、`p_compl_union`、
`p_inter_le_left/right`（交集不超過任一事件）、
`p_diff`（差集公式 `P(s\t) = P s − P(s∩t)`）、`p_le_one`（`P s ≤ 1`）、
**`p_cond`（條件機率）＋`bayes`（Bayes 定理）＋`p_total`（全機率公式）**；
有限統計：`listSum`、`mean`、`variance`，及 `variance_nonneg`、
`mean_nonneg`（非負資料的平均非負）。
**具體模型**：`uniformProbSpace`——非空列表上的均勻分佈滿足全部公理，
故公理至少相對一致。

## 6.3.5 Weierstrass 逼近定理（`Minilib/Weierstrass.lean`）

**無新增公理**（用到完備性：Heine–Cantor、有界性）。

## 6.4 群同態（`Minilib/GroupHom.lean`）

**無新增公理**，只依賴 `Algebra` 與 `Set`。同態、子群、核、像都是定義；
`injective_iff_ker` 等定理只用群公理（類別欄位）。

**有限群與 Lagrange 定理**（`Minilib/FiniteGroup.lean`）無新增公理；計數用 core 的 `List.countP`
與古典可判定性，陪集等大用 core 的 `List.Perm`。

**環同態與理想**（`Minilib/RingHom.lean`）同樣無新增公理；只有 `field_hom_injective`
用排中律（`by_contra`）把「`a ≠ 0` 推出矛盾」轉成 `a = 0`。

## 6.4.5 元素的階（`Minilib/GroupOrder.lean`）

**無新增公理**（計數用古典可判定性）。

## 6.5 二項式定理（`Minilib/Binomial.lean`）

**無新增公理**，只依賴 `Algebra`。係數用 `nsmul`（重複加法）乘到環元素上，
因此對任意交換環成立，不需要自然數嵌入。

## 6.5.5 二項式係數恆等式（`Minilib/ChooseIdent.lean`）

**無新增公理。**

## 6.5.6 Vandermonde 恆等式（`Minilib/Vandermonde.lean`）

**無新增公理。**

## 6.5.7 中央二項式係數（`Minilib/CentralBinom.lean`）

**無新增公理。**

## 6.5.8 單峰性（`Minilib/BinomUnimodal.lean`）

**無新增公理。**

## 6.5.9 Catalan 數（`Minilib/Catalan.lean`）

**無新增公理。**

## 6.6 矩陣（`Minilib/Matrix.lean`）

**無新增公理**，只依賴 `Algebra`。矩陣是 `Fin n → Fin n → R`；單位矩陣用 `Fin` 的可判定相等
（Lean core 的 `DecidableEq (Fin n)`）。

## 6.7 一般行列式（`Minilib/Det.lean`）

**無新增公理。** 行列式以 Laplace 展開遞迴定義；`det_three` 直接由定義展開（`show` 化成多項式）。
交錯性（v1.8）只用多線性與有限和的配對消去，不需要「`2 ≠ 0`」，所以對特徵 2 的環也成立。

## 6.8 行列式乘法性（`Minilib/DetMul.lean`）

**無新增公理。** 多線性交錯函數的唯一性對 `n` 歸納（展開第 0 列、清掉一行、遞迴到子式）；
`det(AB) = det A · det B` 由 `A ↦ det(AB)` 的多線性與交錯性得到。不用排列與 Leibniz 公式。

## 6.9 伴隨矩陣（`Minilib/Adjugate.lean`）

**無新增公理。** 沿任意列展開由多線性（把第 `i` 列寫成標準基底的組合）與「把一列移到最上面」的符號 `(−1)ⁱ` 得到；
`A · adj A = det A · I` 的非對角項是兩列相同的行列式。

## 6.10 轉置不變（`Minilib/Transpose.lean`）

**無新增公理。** 行的多線性與交錯性都對 `n` 歸納（沿第 0 列展開）；`det Aᵀ = det A` 由多線性交錯函數的唯一性得到。

## 6.11 Cayley–Hamilton（`Minilib/CayleyHamilton.lean`）

**無新增公理。** 特徵多項式取在形式冪級數環上；`(tI − A)·adj(tI − A) = χ·I` 逐係數比較後做伸縮和，再用次數上界。

## 6.12 特徵多項式的求值與首一性（`Minilib/CharPoly.lean`）

**無新增公理。**

## 7. 多項式（`Minilib/Polynomial.lean`）

**無新增公理**，只依賴 `Algebra`。交換環 `R` 上的多項式為係數串列
`Poly R := List R`（低次在前），不做尾端 0 正規化。

定理：`eval_add`、`eval_smul`、**`eval_mul`**（求值是環同態）、
`length_divLin`（綜合除法商的次數降一）、
**`eval_eq_divLin`／`factor_of_root`（因式定理）**、
**`card_roots_le`**（域上 `n` 次多項式至多 `n` 個相異根）。
`#print axioms Minilib.Poly.eval_eq_divLin` 只依賴 `propext`。

## 7.5 形式冪級數（`Minilib/PowerSeries.lean`）

**無新增公理。** `PS R := ℕ → R`，環公理逐係數驗證；卷積的結合律化成三重和 `Σ_{i+j+l=k}`。

## 8. 複數（`Minilib/Complex.lean`）

**無新增公理。** `Complex` 是實部 `re`、虛部 `im` 的結構，
依賴微積分層的實數公理（`Real`、`instLinearOrderedFieldReal`，不需完備性）。

**`instance : Field Complex`**：環公理逐分量化為實數恆等式；
倒數 `z⁻¹ = conj z / |z|²`，`mul_inv_cancel` 由 `normSq_ne_zero` 得證。
定理：**`I_mul_I`**（`i² = −1`）、`re_add_im`、`ofReal_add/mul/neg/inj`、
`conj_conj`、`conj_add`、**`conj_mul`**、`conj_eq_self`、**`mul_conj`**
（`z · conj z = |z|²`）、`normSq_nonneg`、`normSq_eq_zero`、`normSq_pos`、
**`normSq_mul`**（`|zw|² = |z|²|w|²`）；
複數平方根 `csqrt`（實數 `sqrt` 的公式構造）與 **`quadratic_has_root`**（複係數二次方程有根）；
**`conj_root`**（實係數多項式 `p(z) = 0` ⇒ `p(z̄) = 0`）。

## 8.1 複可微（`Minilib/ComplexDeriv.lean`）

**無新增公理**（用到完備性：平方根）。

## 8.2 複導數的運算法則（`Minilib/ComplexRules.lean`）

**無新增公理**（用到完備性：平方根）。

## 8.5 複數指數（`Minilib/CExp.lean`）

**無新增公理。** `cexp z` 直接以 `exp`、`cos`、`sin` 定義（不用複數冪級數）；加法公式來自實指數與三角函數的加法公式，
`cis` 的唯一性用能量法（`eq_of_deriv_zero`）。

## 8.5.5 複指數全純（`Minilib/CExpDeriv.lean`）

**無新增公理**（用到完備性）。

## 8.5.6 複路徑積分（`Minilib/PathIntegral.lean`）

**無新增公理**（用到完備性）。

## 8.5.7 線段積分的代數（`Minilib/SegIntAlg.lean`）

**無新增公理**（用到完備性）。

## 8.5.8 Goursat 定理（`Minilib/GoursatPrep.lean`、`Minilib/Goursat.lean`）

**無新增公理**（用到完備性：實數 Cauchy 數列收斂）。

## 8.5.9 例外點版 Goursat 與原函數（`Minilib/GoursatVertex.lean`、`Minilib/CPrimitive.lean`）

**無新增公理**（用到完備性）。

## 8.5.10 圓周積分與均值性質（`Minilib/CircleInt.lean`、`Minilib/CMeanValue.lean`）

**無新增公理**（用到完備性）。

## 8.5.11 Cauchy 積分公式與 Liouville 定理（`Minilib/Liouville.lean`）

**無新增公理**（用到完備性）。

## 8.5.12 最大模原理（`Minilib/MaxModulus.lean`）

**無新增公理**（用到完備性）。

## 8.6 圓周率（`Minilib/Pi.lean`）

**用到完備性**（透過中間值定理、均值定理與上確界）：`π/2` 取為 `cos` 的第一個正零點（上確界），不新增公理。

## 8.7 極座標（`Minilib/Polar.lean`）

**無新增公理**（用到完備性：中間值定理）。

## 8.7.5 單位根（`Minilib/RootsOfUnity.lean`）

**無新增公理**（用到完備性）。

## 8.7.6 三角不等式（`Minilib/TrigIneq.lean`）

**無新增公理**（用到完備性：均值定理）。

## 8.7.7 `π` 的估計（`Minilib/PiBounds.lean`）

**無新增公理**（用到完備性：均值定理）。

## 8.7.8 `sin x / x → 1`（`Minilib/SinLimit.lean`）

**無新增公理**（用到完備性：均值定理）。

## 8.7.9 Jordan 不等式（`Minilib/Jordan.lean`）

**無新增公理**（用到完備性：均值定理）。

## 8.7.10 單位根之和（`Minilib/RootsSum.lean`）

**無新增公理**（用到完備性）。

## 8.8 多項式估計（`Minilib/PolyEst.lean`）

**無新增公理。**

## 8.9 代數基本定理（`Minilib/FTA.lean`）

**無新增公理**（用到完備性：矩形上的極值定理、`log` 的存在）。d'Alembert 最小模論證。

## 8.10 特徵值（`Minilib/Eigen.lean`）

**無新增公理**（用到完備性：代數基本定理）。

## 9. 平方根（`Minilib/Sqrt.lean`）

**無新增公理。** 平方根的存在性由中間值定理 IVT 得到，所以
`sqrt` 及其後的 `Complex.abs`、`Point.dist`、三角不等式**依賴完備性**；
`Complex`、`Geometry` 其餘不涉及開方的定理仍只依賴 `Real` 與有序域（公理稽核可逐條確認）。
`sqrt` 以 `Classical.choose` 取定，另用到 `Classical.choice`（Lean 標準公理）。

## 9.1 `√n` 的無理性（`Minilib/SqrtIrrational.lean`）

**無新增公理**（用到完備性：平方根）。

## 9.5 凸函數（`Minilib/Convex.lean`）

**無新增公理。** 凸性由均值定理推出，因此依賴完備性。

## 9.6 `n` 點 Jensen（`Minilib/JensenN.lean`）

**無新增公理。**

## 10. 多項式與微積分（`Minilib/PolyCalculus.lean`）

**無新增公理。** 連續、形式導數、無窮遠行為對任意有序域成立（不需完備性）；
`odd_degree_root` 用到 IVT，因此依賴完備性。

## 11. 數列（`Minilib/Sequence.lean`）

**無新增公理。** 數列極限的代數（`seq_add`、`seq_neg`、`seq_unique`）對任意有序域成立；
`seq_inv_nat` 用 Archimedean 性質、`monotone_convergence` 用上確界，兩者依賴完備性。
`continuousAt_seq`（連續 ⇒ 保持數列收斂）對任意有序域成立；反方向 `continuousAt_of_seq`
用 `seq_inv_nat` 與 `Classical.choose`，因此依賴完備性。
Cauchy 數列（`IsCauchy`）、收斂 ⇒ Cauchy、Cauchy ⇒ 有界對任意有序域成立；
`limsup_exists`、`bolzano_weierstrass`、`tendsTo_of_cauchy`（Cauchy ⇒ 收斂）用上確界，依賴完備性。

## 11.1 一致收斂（`Minilib/UniformLimit.lean`）

**無新增公理**（任意有序域）。

## 11.2 一致收斂的級數（`Minilib/TermwiseSeries.lean`）

**無新增公理**（用到完備性）。

## 11.5 度量拓撲（`Minilib/Topology.lean`）

**無新增公理。** 開集對任意 `DistSpace` 定義；Heine–Borel 由 Bolzano–Weierstrass（完備性），
緊集上的最大值用完備性取上確界、`Classical.choose` 取逼近數列。

## 11.6 一般拓樸空間（`Minilib/GenTopology.lean`）

**無新增公理**（選擇公理用來替每個開集選代表）。

## 11.6.5 `[a, b]` 的緊緻性與子空間拓樸（`Minilib/CompactInterval.lean`）

**無新增公理**（用到完備性）。

## 11.6.6 連通性（`Minilib/Connected.lean`）

**無新增公理**（用到完備性）。

## 11.6.7 乘積、商、道路連通（`Minilib/ProdTop.lean`）

**無新增公理**（用到完備性：`[0, 1]` 連通）。

## 11.6.8 度量空間的序列緊緻（`Minilib/MetricCompact.lean`）

**無新增公理**。

## 11.6.9 Urysohn 引理（`Minilib/UrysohnMetric.lean`）

**無新增公理**（用到完備性：下確界）。

## 11.7 賦範向量空間（`Minilib/NormedSpace.lean`）

**無新增公理**（類別欄位只是「什麼叫賦範空間」的定義；`ℝ` 的完備性來自完備性公理）。

## 11.7.5 Banach 不動點定理（`Minilib/BanachFixed.lean`）

**無新增公理**（用到完備性）。

## 11.7.6 Banach 空間中的級數（`Minilib/BanachSeries.lean`）

**無新增公理**（用到完備性）。

## 11.7.7 有界線性算子空間（`Minilib/BoundedOps.lean`）

**無新增公理**（用到完備性：下確界）。

## 11.7.8 Baire 範疇定理（`Minilib/Baire.lean`）

**無新增公理**（用到完備性）。

## 11.7.9 一致有界原理（`Minilib/UniformBound.lean`）

**無新增公理**（用到完備性）。

## 11.7.10 開映射定理（`Minilib/OpenMapping.lean`）

**無新增公理**（用到完備性）。

## 11.7.11 Hilbert 空間：最近點（`Minilib/Hilbert.lean`）

**無新增公理**（用到完備性）。

## 11.7.12 正交投影與 Riesz 表示定理（`Minilib/Riesz.lean`）

**無新增公理**（用到完備性）。

## 11.7.13 Parseval 恆等式（`Minilib/Parseval.lean`）

**無新增公理**（用到完備性）。

## 11.8 內積空間（`Minilib/InnerProduct.lean`）

**無新增公理**（類別欄位是內積空間的定義）。

## 11.9 最佳逼近（`Minilib/BestApprox.lean`）

**無新增公理。**

## 12. 向量微積分（`Minilib/VectorCalculus.lean`）

**無新增公理。** 曲線導數與偏導數都重用一維 `HasDerivAt`，不需完備性；
`schwarz`、`curl_grad` 用了兩次均值定理 MVT，因此依賴完備性。

## 13. 全微分（`Minilib/FDeriv.lean`）

**無新增公理。** 全微分的定義、線性法則、全微分 ⇒ 偏導與連續、
**曲線上的鏈式法則** `fderiv_comp_curve` 都**不需完備性**（只用導數的線性誤差界）；
只有 **C¹ 判準** `fderiv_of_continuous_partials`（以及用它的 `fderiv_xy`）因為用了均值定理而依賴完備性。

## 13.5 線積分（`Minilib/LineIntegral.lean`）

**無新增公理。** 線積分是一維 Riemann 積分；梯度定理由曲線上的鏈式法則與微積分基本定理得到。

## 14. 級數（`Minilib/Series.lean`）

**無新增公理。** 收斂判別都經由單調收斂定理，因此依賴完備性；
`exp` 以 `Classical.choose` 從收斂性取出和（用到 Lean 標準的 `Classical.choice`）。

## 14.3.5 `Σ 1/k²`（`Minilib/InvSquares.lean`）

**無新增公理**（用到完備性：單調收斂定理）。

## 14.3.6 平方平均與算術平均（`Minilib/QMAM.lean`）

**無新增公理。**

## 14.3.7 算術–調和平均（`Minilib/AMHM.lean`）

**無新增公理。**

## 14.3.8 Chebyshev 和不等式（`Minilib/ChebyshevSum.lean`）

**無新增公理。**

## 14.3.9 Cesàro 平均（`Minilib/Cesaro.lean`）

**無新增公理**（用到完備性：Archimedes 性質）。

## 14.4 `e` 是無理數（`Minilib/EIrrational.lean`）

**無新增公理**（用到完備性：`exp` 的和）。

## 14.4.1 `e` 的估計（`Minilib/EBounds.lean`）

**無新增公理**（用到完備性：`exp`）。

## 14.4.2 階乘的上界（`Minilib/FactUpper.lean`）

**無新增公理**（用到完備性：`exp`、`log`）。

## 14.4.5 `n` 維範數（`Minilib/VectorNorm.lean`）

**無新增公理**（用到完備性：平方根）。

## 14.5 壓縮映射（`Minilib/Contraction.lean`）

**無新增公理。** 經由 Cauchy 判準取極限，因此依賴完備性。

## 14.6 指數函數（`Minilib/Exp.lean`）

**無新增公理。** `exp' = exp` 由部分和的二階 Taylor 估計與「極限保持 `≤`」推出，
沒有建立一般的冪級數理論。

## 14.6.5 `n` 階 Taylor 定理（`Minilib/TaylorN.lean`）

**無新增公理**（用到完備性：Rolle 定理）。

## 14.7 對數（`Minilib/Log.lean`）

**無新增公理。** `log y` 以 `Classical.choose` 取 `exp x = y` 的解（存在性由 IVT）；
其餘性質都由 `exp` 單射推出。

## 14.7.5 指數與對數的不等式（`Minilib/ExpIneq.lean`）

**無新增公理**（用到完備性：均值定理）。

## 14.7.6 `n` 元算幾不等式（`Minilib/AMGM.lean`）

**無新增公理**（用到完備性：`exp`）。

## 14.7.7 指數成長（`Minilib/ExpGrowth.lean`）

**無新增公理**（用到完備性：`exp`）。

## 14.7.8 `(1 + x/n)ⁿ ≤ exp x`（`Minilib/ExpPowBound.lean`）

**無新增公理**（用到完備性：`exp`）。

## 14.7.9 `(1 + 1/n)ⁿ → e`（`Minilib/ELimit.lean`）

**無新增公理**（用到完備性：`exp`、`log`）。

## 14.7.10 對數成長（`Minilib/LogGrowth.lean`）

**無新增公理**（用到完備性：`exp`、`log`）。

## 14.7.11 Euler–Mascheroni 常數（`Minilib/EulerGamma.lean`）

**無新增公理**（用到完備性：單調收斂、`log`）。

## 14.7.12 `(1 + x/n)ⁿ → eˣ`（`Minilib/ExpLimit.lean`）

**無新增公理**（用到完備性）。

## 14.7.13 加權算幾不等式（`Minilib/WeightedAMGM.lean`）

**無新增公理**（用到完備性：`exp`、`log`）。

## 14.7.14 實數次方（`Minilib/Rpow.lean`）

**無新增公理**（用到完備性：`exp`、`log`）。

## 14.7.15 Young 不等式（`Minilib/Young.lean`）

**無新增公理**（用到完備性）。

## 14.7.16 Hölder 不等式（`Minilib/Holder.lean`）

**無新增公理**（用到完備性）。

## 14.7.17 `log` 的二階估計（`Minilib/LogBounds.lean`）

**無新增公理**（用到完備性：均值定理）。

## 14.7.18 Stirling 數列（`Minilib/StirlingSeq.lean`）

**無新增公理**（用到完備性）。

## 14.7.19 Stirling 公式（`Minilib/Stirling.lean`）

**無新增公理**（用到完備性）。

## 14.7.20 `log` 的三階估計（`Minilib/LogTaylor.lean`）

**無新增公理**（用到完備性：均值定理）。

## 14.7.21 二項機率的對數分解（`Minilib/BinomLog.lean`）

**無新增公理**（用到完備性）。

## 14.7.22 局部極限定理（`Minilib/LocalLimit.lean`）

**無新增公理**（用到完備性）。

## 14.7.23 CLT 的準備（`Minilib/CLTPrep.lean`）

**無新增公理**（用到完備性）。

## 14.7.24 中央極限定理（`Minilib/CLT.lean`）

**無新增公理**（用到完備性）。

## 14.8 三角函數（`Minilib/Trig.lean`）

**無新增公理。** 級數和 `psum` 以 `Classical.choose` 取極限；`sin² + cos² = 1` 與加法公式
都用「導數為零 ⇒ 常數」（MVT），不需要幾何或角度的概念。

## 14.9 Riemann 積分（`Minilib/Integral.lean`）

**無新增公理。** 分割是 core 的 `List Real`，共同加細用 core 的 `List.mergeSort`
（比較用古典可判定性）；估計只用一致連續（Heine–Cantor）。

## 14.10 微積分基本定理（`Minilib/FTC.lean`）

**無新增公理。** 第二部分在每個小區間上用 MVT；第一部分用對區間可加性與連續性。

## 14.10.5 變數變換（`Minilib/Substitution.lean`）

**無新增公理**（用到完備性：微積分基本定理）。

## 14.10.6 積分均值定理（`Minilib/IntegralMVT.lean`）

**無新增公理**（用到完備性：極值定理、中間值定理）。

## 14.10.6.5 Leibniz 級數（`Minilib/Leibniz.lean`）

**無新增公理**（用到完備性）。

## 14.10.7 積分的 Cauchy–Schwarz（`Minilib/IntegralCS.lean`）

**無新增公理**（用到完備性：積分存在）。

## 14.10.8 `∫ 1/t = log`（`Minilib/LogIntegral.lean`）

**無新增公理**（用到完備性）。

## 14.10.9 `∫₀^π sin² = π/2`（`Minilib/SinSqIntegral.lean`）

**無新增公理**（用到完備性）。

## 14.10.10 積分的三角不等式（`Minilib/IntegralAbs.lean`）

**無新增公理**（用到完備性：積分存在）。

## 14.10.11 `∫₀^π sinⁿ` 的遞迴（`Minilib/SinPowIntegral.lean`）

**無新增公理**（用到完備性）。

## 14.10.12 `∫₀^π sinⁿ` 的封閉形式（`Minilib/WallisPrep.lean`）

**無新增公理**（用到完備性）。

## 14.10.13 Wallis 乘積（`Minilib/Wallis.lean`）

**無新增公理**（用到完備性）。

## 14.10.14 積分判別法（`Minilib/IntegralTest.lean`）

**無新增公理**（用到完備性）。

## 14.10.15 `∫ exp` 與 `∫ log`（`Minilib/ExpLogIntegral.lean`）

**無新增公理**（用到完備性）。

## 14.10.16 格點 Riemann 和（`Minilib/LatticeRiemann.lean`）

**無新增公理**（用到完備性）。

## 14.10.17 三角函數系的正交性（`Minilib/FourierOrtho.lean`）

**無新增公理**（用到完備性）。

## 14.10.18 Fourier 係數的 Bessel 不等式（`Minilib/FourierBessel.lean`）

**無新增公理**（用到完備性）。

## 14.10.19 Riemann–Lebesgue 引理（`Minilib/RiemannLebesgue.lean`）

**無新增公理**（用到完備性）。

## 14.10.20 Basel 問題（`Minilib/Basel.lean`）

**無新增公理**（用到完備性）。

## 14.10.21 Dirichlet 核與 Fejér 核（`Minilib/FejerKernel.lean`）

**無新增公理**（用到完備性）。

## 14.11 Fubini（`Minilib/Fubini.lean`）

**無新增公理**（用到完備性：Riemann 和的 Cauchy 收斂）。改用一致連續模（`UnifOn`、`UnifOn2`），
因為 `ContinuousOn` 要求端點的雙側連續；兩個累次積分都逼近同一個雙重 Riemann 和。

## 14.11.5 矩形上的極值定理（`Minilib/EVT2.lean`）

**無新增公理**（用到完備性：1 維極值定理）。

## 14.12 Green 定理（`Minilib/Green.lean`）

**無新增公理。** 由 Fubini 與（一致連續模版本的）微積分基本定理得到。

## 14.13 矩形上的 Cauchy 定理（`Minilib/CauchyRect.lean`）

**無新增公理**（用到完備性）。

## 15. 初等數論（`Minilib/NumberTheory.lean`）

**無新增公理**，只依賴 Lean core 的 `Nat`。`no_sqrt_prime`（`x² = p·y²` 無正整數解，`p` 質數）
由 Euclid 引理與無窮遞降證明（`no_sqrt_two` 是特例）；實數版 `Real.sqrt_prime_irrational` 在 `Sqrt`。
**算術基本定理** `exists_prime_factorization`／`prime_factorization_unique`（排列借用 core 的 `List.Perm`）。
**費馬小定理** `fermat_little` 用 `Binomial` 的二項式定理；為此以 core 的 `Int` 引理建立 `CommRing Int` 實例（不新增公理）。
質數 `Prime`、階乘 `fact`、`exists_prime_dvd`、**`exists_prime_gt`（質數無限多）**；整除沿用 Lean core。
**Euler 定理** `euler`（v1.10）：排列用 core 的 `List.Perm`（`List.perm_ext_iff_of_nodup`），模反元素由 Bézout 得到。

## 16. 測度論

測度取**實數值、有限**，不引入廣義實數（見 `roadmap.md`「測度論（v1.89 起）」）。

## 16.1 σ-代數（`Minilib/SigmaAlgebra.lean`）

**無新增公理**（集合相等用 `propext`，補集的補集用排中律）。

## 16.2 有限測度（`Minilib/Measure.lean`）

**無新增公理**（用到完備性：級數）。

## 16.3 測度的連續性（`Minilib/MeasureCont.lean`）

**無新增公理**（用到完備性：級數）。

## 16.3.5 Lebesgue 積分：分層和（`Minilib/LebesgueInt.lean`）

**無新增公理**（用到完備性：單調有界數列收斂）。

## 16.3.6 單調收斂定理（`Minilib/MCT.lean`）

**無新增公理**（用到完備性）。

## 16.3.7 Lebesgue 積分的加法性（`Minilib/LayerCount.lean`、`Minilib/LebesgueAdd.lean`）

**無新增公理**（用到完備性）。

## 16.3.8 可測函數的封閉性（`Minilib/MeasClosure.lean`）

**無新增公理**（用到完備性：上確界）。

## 16.3.9 控制收斂定理（`Minilib/DCT.lean`）

**無新增公理**（用到完備性）。

## 16.3.10 Lebesgue 積分與 Riemann 積分一致（`Minilib/LIntStep.lean`、`Minilib/LebRiemann.lean`）

**無新增公理**（用到完備性）。

## 16.4 Borel–Cantelli（`Minilib/BorelCantelli.lean`）

**無新增公理**（用到完備性：級數）。

## 16.5 測度的例子（`Minilib/MeasureExamples.lean`）

**無新增公理**（用到完備性：級數）。

## 16.6 外測度（`Minilib/OuterMeasure.lean`）

**無新增公理**（用到完備性：級數）。

## 16.7 Carathéodory 可測集（`Minilib/Caratheodory.lean`）

**無新增公理**（補集的補集用排中律）。

## 16.8 Carathéodory 定理（`Minilib/CaraTheorem.lean`）

**無新增公理**（用到完備性：單調收斂）。

## 16.9 非負二重級數（`Minilib/DoubleSeries.lean`）

**無新增公理**（用到完備性：單調收斂）。

## 16.10 Lebesgue 外測度（`Minilib/LebesgueOuter.lean`）

**無新增公理**（用到完備性：下確界、級數；選擇公理 `Classical.choose` 選覆蓋）。

## 16.11 Heine–Borel（開覆蓋版）（`Minilib/HeineBorelCover.lean`）

**無新增公理**（用到完備性：Bolzano–Weierstrass；選擇公理取反例數列）。

## 16.12 區間的外測度（`Minilib/IntervalLength.lean`）

**無新增公理**（用到完備性）。

## 16.13 Lebesgue 測度（`Minilib/LebesgueMeasure.lean`）

**無新增公理**（用到完備性；選擇公理選覆蓋與切法）。

## 16.14 Bernoulli 過程（`Minilib/BernoulliProc.lean`）

**無新增公理**（`cnt` 用排中律判斷 `x ∈ Aₙ`）。

## 16.15 二項分布的動差（`Minilib/BernoulliMoments.lean`）

**無新增公理。**

## 16.16 四階 Markov 不等式（`Minilib/BernoulliMarkov.lean`）

**無新增公理。**

## 16.17 強大數法則（`Minilib/StrongLLN.lean`）

**無新增公理**（用到完備性）。

## 16.18 隨機漫步（`Minilib/RandomWalk.lean`）

**無新增公理。**

## 16.19 鞅變換（`Minilib/WalkMartingale.lean`）

**無新增公理。**

## 已知可再緊縮處

- 環的 `right_distrib` 可由 `left_distrib`＋`mul_comm` 導出（僅在交換環中）；
  非交換環需保留兩條。
- `zero_mul`、`mul_zero`、`zero_add` 均可由現有公理導出，列為定理。
