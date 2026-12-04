/-
# Examples.ProbStat

機率與統計的範例（同時是迴歸測試：編譯通過即所有範例成立）。
-/

import Minilib

set_option autoImplicit false

/-! ## 6. 機率（`Minilib.ProbStat`） -/

namespace Examples.ProbStat

open Minilib ProbSpace Set Ring Stats Real

/-- 公理：空事件機率為零。 -/
example (Ω : Type) [ProbSpace Ω] : P (∅ : Set Ω) = 0 := p_empty

/-- 公理：全集機率為一。 -/
example (Ω : Type) [ProbSpace Ω] : P (univ : Set Ω) = 1 := p_full

/-- 公理：機率非負。 -/
example (Ω : Type) [ProbSpace Ω] (s : Set Ω) : 0 ≤ P s := p_nonneg s

/-- 庫存定理：補集公式。 -/
example (Ω : Type) [ProbSpace Ω] (s : Set Ω) : P (compl s) = 1 - P s := p_compl s

/-- 結合環層引理推論：`P s + P sᶜ = 1`。 -/
example (Ω : Type) [ProbSpace Ω] (s : Set Ω) : P s + P (compl s) = 1 := by
  rw [p_compl, add_comm, sub_eq_add_neg, add_assoc, add_left_neg, add_zero]

/-- 具體模型：非空列表上的均勻分佈滿足全部五條公理。 -/
noncomputable example (xs : List Nat) (h : xs ≠ []) : ProbSpace Nat :=
  uniformProbSpace xs h

/-- 在模型上使用庫存定理：均勻分佈也滿足 `P s + P sᶜ = 1`。
    用 `@` 顯式提供模型實例，再以歸屬後的等式改寫。 -/
example (xs : List Nat) (h : xs ≠ []) (s : Set Nat) :
    uniform xs s + uniform xs (compl s) = 1 := by
  have h1 : uniform xs (compl s) = 1 - uniform xs s :=
    @p_compl Nat (uniformProbSpace xs h) s
  rw [h1, add_comm, sub_eq_add_neg, add_assoc, add_left_neg, add_zero]

/-- 模型上的容斥公式。 -/
example (xs : List Nat) (h : xs ≠ []) (s t : Set Nat) :
    uniform xs (s ∪ t) = uniform xs s + uniform xs t - uniform xs (s ∩ t) :=
  @p_union Nat (uniformProbSpace xs h) s t

/-- 模型上的單調性。 -/
example (xs : List Nat) (h : xs ≠ []) (s t : Set Nat) (hst : s ⊆ t) :
    uniform xs s ≤ uniform xs t :=
  @p_mono Nat (uniformProbSpace xs h) s t hst

/-- 模型上的差集公式。 -/
example (xs : List Nat) (h : xs ≠ []) (s t : Set Nat) :
    uniform xs (s \ t) = uniform xs s - uniform xs (s ∩ t) :=
  @p_diff Nat (uniformProbSpace xs h) s t

/-- 交集機率不超過任一事件。 -/
example (Ω : Type) [ProbSpace Ω] (s t : Set Ω) : P (s ∩ t) ≤ P s :=
  p_inter_le_left s t

/-- 差集機率不超過被減事件。 -/
example (Ω : Type) [ProbSpace Ω] (s t : Set Ω) : P (t \ s) ≤ P t :=
  p_diff_le s t

/-- 條件機率不超過一。 -/
example (Ω : Type) [ProbSpace Ω] (s t : Set Ω) (ht : P t ≠ 0) :
    p_cond s t ht ≤ 1 := p_cond_le_one s t ht

/-- Bayes 定理。 -/
example (Ω : Type) [ProbSpace Ω] (s t : Set Ω) (hs : P s ≠ 0) (ht : P t ≠ 0) :
    p_cond s t ht = p_cond t s hs * P s / P t := bayes s t hs ht

/-- 條件機率的可加性。 -/
example (Ω : Type) [ProbSpace Ω] (s₁ s₂ t : Set Ω) (h : Disjoint s₁ s₂)
    (ht : P t ≠ 0) :
    p_cond (s₁ ∪ s₂) t ht = p_cond s₁ t ht + p_cond s₂ t ht :=
  p_cond_add s₁ s₂ t h ht

/-- 獨立性與條件機率的等價。 -/
example (Ω : Type) [ProbSpace Ω] (s t : Set Ω) (ht : P t ≠ 0) :
    Independent s t ↔ p_cond s t ht = P s := independent_iff_cond s t ht

/-- 變異數非負。 -/
example (xs : List Real) : 0 ≤ variance xs := variance_nonneg xs

/-- 變異數計算公式：E[X²] − E[X]²。 -/
example (xs : List Real) (h : xs ≠ []) :
    variance xs = mean (xs.map (fun x => Ring.sq x)) - Ring.sq (mean xs) :=
  variance_eq xs h

/-- 非負資料的平均數非負。 -/
example (xs : List Real) (h : xs ≠ []) (h2 : ∀ x ∈ xs, (0 : Real) ≤ x) :
    0 ≤ mean xs := mean_nonneg h h2

/-- 非空常數列表的平均數就是該常數。 -/
example (xs : List Real) (h : xs ≠ []) (c : Real) :
    mean (xs.map fun _ => c) = c := mean_map_const h c

/-- 逐點不超過則平均數不超過。 -/
example (xs : List Real) (h : xs ≠ []) (f g : Real → Real)
    (hf : ∀ x ∈ xs, f x ≤ g x) : mean (xs.map f) ≤ mean (xs.map g) :=
  mean_mono h hf

/-- 全非負且總和為零，則每項為零。 -/
example (xs : List Real) (h : ∀ x ∈ xs, (0 : Real) ≤ x) (hz : listSum xs = 0) :
    ∀ x ∈ xs, x = 0 := listSum_eq_zero h hz

/-- 機率不超過一。 -/
example (Ω : Type) [ProbSpace Ω] (s : Set Ω) : P s ≤ 1 := p_le_one s

/-- Archimedean 性質：每個實數小於某個自然數的嵌入。 -/
example (x : Real) : ∃ n : Nat, x < natCast n := archimedean x

/-- 上確界刻劃：sup 與上界差 ε 內必有集合元素。 -/
example (s : Set Real) (L ε : Real) (hε : 0 < ε)
    (hne : ∃ x, x ∈ s) (hbd : ∃ b, ∀ x ∈ s, x ≤ b)
    (hL : (∀ x ∈ s, x ≤ L) ∧ (∀ b, (∀ x ∈ s, x ≤ b) → L ≤ b)) :
    ∃ x, x ∈ s ∧ L - ε < x := exists_lt_of_sup hε hne hbd hL

/-- 均勻分佈：命中樣本點的事件機率嚴格為正。 -/
example (xs : List Nat) (h : xs ≠ []) (s : Set Nat)
    (hs : ∃ x, x ∈ xs ∧ s x) : 0 < uniform xs s := uniform_pos h hs

/-- Markov 不等式。 -/
example (xs : List Nat) (h : xs ≠ []) (f : Nat → Real)
    (hpos : ∀ x ∈ xs, (0 : Real) ≤ f x) (c : Real) (hc : 0 < c) :
    uniform xs (fun x => c ≤ f x) ≤ expectation xs f / c :=
  markov xs h f hpos c hc

/-- Chebyshev 不等式（平方形式）。 -/
example (xs : List Real) (h : xs ≠ []) (c : Real) (hc : 0 < c) :
    uniform xs (fun x => c ≤ Ring.sq (x - mean xs)) ≤ variance xs / c :=
  chebyshev xs h c hc

/-- 平均數平移不變性。 -/
example (xs : List Real) (h : xs ≠ []) (c : Real) :
    mean (xs.map fun x => x + c) = mean xs + c := mean_add_const h c

/-- 變異數：`Var(X + c) = Var(X)`、`Var(cX) = c²·Var(X)`；Boole 不等式。 -/
example (xs : List Minilib.Real) (hne : xs ≠ []) (c : Minilib.Real) :
    variance (xs.map fun x => x + c) = variance xs := variance_add_const hne c
example (xs : List Minilib.Real) (c : Minilib.Real) :
    variance (xs.map fun x => c * x) = c * c * variance xs := variance_const_mul xs c

/-- **期望值的線性性**。 -/
example (xs : List Nat) (f g : Nat → Minilib.Real) :
    expectation xs (fun x => f x + g x) = expectation xs f + expectation xs g :=
  expectation_add xs f g

/-- **二項分布**：機率總和為 1，期望值 `np`。 -/
example (n : Nat) (p : Minilib.Real) : Binomial.sumRange (binomPmf n p) (n + 1) = 1 :=
  binomPmf_sum n p
example (n : Nat) (p : Minilib.Real) :
    Binomial.sumRange (fun k => natCast k * binomPmf n p k) (n + 1) = natCast n * p :=
  binom_mean n p

/-- **二項分布的變異數** `np(1 − p)`。 -/
example (n : Nat) (p : Minilib.Real) :
    Binomial.sumRange (fun k => (natCast k - natCast n * p) * (natCast k - natCast n * p) * binomPmf n p k)
      (n + 1) = natCast n * p * (1 - p) := binom_var n p

/-- **弱大數法則**：`P(|X/n − p| ≥ ε) → 0`。 -/
example (p ε : Minilib.Real) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 < ε) :
    LinearOrderedField.SeqTendsTo (fun n => devProb (n + 1) p ε) 0 := weak_lln_tendsTo hp0 hp1 hε

/-- **二項分布**（v1.102）。 -/
example {α : Type} {M : Minilib.MeasureTheory.SigmaAlgebra α} {m : Minilib.MeasureTheory.FiniteMeasure M}
    (B : Minilib.MeasureTheory.BernoulliProc m) (n k : Nat) :
    m.μ (B.Sev n k) = Minilib.natCast (Minilib.Binomial.choose n k) * Minilib.npow B.p k * Minilib.npow (1 - B.p) (n - k) :=
  B.prob_Sev n k

/-- **四階中心動差 `≤ 3n²`**（v1.103）。 -/
example {α : Type} {M : Minilib.MeasureTheory.SigmaAlgebra α} {m : Minilib.MeasureTheory.FiniteMeasure M}
    (B : Minilib.MeasureTheory.BernoulliProc m) (n : Nat) :
    B.E n (fun k => B.dev n k * B.dev n k * B.dev n k * B.dev n k) ≤ 3 * (Minilib.natCast n * Minilib.natCast n) :=
  B.E_dev4_le n

/-- **四階 Markov 不等式**（v1.104）。 -/
example {α : Type} {M : Minilib.MeasureTheory.SigmaAlgebra α} {m : Minilib.MeasureTheory.FiniteMeasure M}
    (B : Minilib.MeasureTheory.BernoulliProc m) (n : Nat) (t : Minilib.Real) (ht : 0 ≤ t) :
    t * t * t * t * m.μ (B.Ev n fun k => t ≤ Minilib.LinearOrderedField.abs (B.dev n k))
      ≤ 3 * (Minilib.natCast n * Minilib.natCast n) := B.markov4 n ht

/-- **強大數法則**（v1.105）。 -/
example {α : Type} {M : Minilib.MeasureTheory.SigmaAlgebra α} {m : Minilib.MeasureTheory.FiniteMeasure M}
    (B : Minilib.MeasureTheory.BernoulliProc m) :
    ∃ N, M.meas N ∧ m.μ N = 0 ∧ ∀ x, x ∉ N →
      Minilib.LinearOrderedField.SeqTendsTo
        (fun n => Minilib.natCast (B.cnt (n + 1) x) * Minilib.Field.inv (Minilib.natCast n + 1)) B.p :=
  B.strong_lln

/-- **局部極限定理**（v1.111）。 -/
example (p : Minilib.Real) (hp : 0 < p) (hq : 0 < 1 - p) (B : Minilib.Real) (hB : 0 ≤ B) (ε : Minilib.Real) (hε : 0 < ε) :
    ∃ N0 : Nat, ∀ n k, N0 ≤ n → k ≤ n →
      (Minilib.natCast k - Minilib.natCast n * p) * (Minilib.natCast k - Minilib.natCast n * p) ≤ B * Minilib.natCast n →
      Minilib.LinearOrderedField.abs ((1 + 1) * Minilib.Log.log (Minilib.Log.binomP p n k)
        + (Minilib.Log.log (Minilib.Trig.pi + Minilib.Trig.pi) + Minilib.Log.log (Minilib.natCast n)
          + Minilib.Log.log p + Minilib.Log.log (1 - p))
        + (Minilib.natCast k - Minilib.natCast n * p) * ((Minilib.natCast k - Minilib.natCast n * p)
          * Minilib.Field.inv (Minilib.natCast n * p)
          + (Minilib.natCast k - Minilib.natCast n * p) * Minilib.Field.inv (Minilib.natCast n * (1 - p)))) ≤ ε :=
  Minilib.Log.local_limit hp hq hB hε

/-- **`φ > 0`**（v1.113）。 -/
example (x : Minilib.Real) : 0 < Minilib.Log.phi x := Minilib.Log.phi_pos x

/-- **中央極限定理**（v1.114）。 -/
example {α : Type} {M : Minilib.MeasureTheory.SigmaAlgebra α} {m : Minilib.MeasureTheory.FiniteMeasure M}
    (B : Minilib.MeasureTheory.BernoulliProc m) (hp : 0 < B.p) (hq : 0 < 1 - B.p) (a b : Minilib.Real) (hab : a < b) :
    Minilib.LinearOrderedField.SeqTendsTo (fun n => m.μ (B.Ev n fun k => a < B.xnk n k ∧ B.xnk n k ≤ b))
      (Minilib.Integral.integral Minilib.Log.phi a b) :=
  B.clt hp hq hab

/-- **離散 Itô 公式**（v1.123）。 -/
example {α : Type} {M : Minilib.MeasureTheory.SigmaAlgebra α} {m : Minilib.MeasureTheory.FiniteMeasure M}
    (B : Minilib.MeasureTheory.BernoulliProc m) (x : α) (n : Nat) :
    (1 + 1) * Minilib.Series.partialSum (fun k => B.S k x * B.X k x) n = B.S n x * B.S n x - Minilib.natCast n :=
  B.discrete_ito x n

/-- **`Sₙ² − n` 是鞅**（v1.135）。 -/
example {α : Type} {M : Minilib.MeasureTheory.SigmaAlgebra α} {m : Minilib.MeasureTheory.FiniteMeasure M}
    (B : Minilib.MeasureTheory.BernoulliProc m) (hp : B.p + B.p = 1) (n : Nat) {E : Minilib.Set α} (hE : M.meas E)
    (hd : Minilib.MeasureTheory.Determined B.A n E) :
    B.incr E n (fun k => (1 + 1) * ((1 + 1) * Minilib.natCast k - Minilib.natCast n)) = 0 :=
  B.sq_martingale hp n hE hd

/-- **Weierstrass 逼近定理**（v1.145）。 -/
example {f : Minilib.Real → Minilib.Real} (hf : Minilib.LinearOrderedField.ContinuousOn f 0 1) {ε : Minilib.Real}
    (hε : 0 < ε) : ∃ n : Nat, ∀ x, 0 ≤ x → x ≤ 1 →
      Minilib.LinearOrderedField.abs (Minilib.Stats.bernstein f n x - f x) < ε :=
  Minilib.Stats.weierstrass hf hε

/-- **分層和對刻度遞增**（v1.147）。 -/
example {α : Type} {M : Minilib.MeasureTheory.SigmaAlgebra α} (m : Minilib.MeasureTheory.FiniteMeasure M) (n : Nat)
    {f : α → Minilib.Real} (hf : Minilib.MeasureTheory.Measurable M f) :
    Minilib.MeasureTheory.L m n f ≤ Minilib.MeasureTheory.L m (n + 1) f :=
  Minilib.MeasureTheory.L_mono_n m n hf

/-- **單調收斂定理**（v1.148）。 -/
example {α : Type} {M : Minilib.MeasureTheory.SigmaAlgebra α} (m : Minilib.MeasureTheory.FiniteMeasure M)
    {F : Nat → α → Minilib.Real} {f : α → Minilib.Real} (hF : ∀ j, Minilib.MeasureTheory.Measurable M (F j))
    (hmono : ∀ j x, F j x ≤ F (j + 1) x) (hlim : ∀ x, Minilib.LinearOrderedField.SeqTendsTo (fun j => F j x) (f x))
    {I : Nat → Minilib.Real} (hI : ∀ j, Minilib.MeasureTheory.HasLInt m (F j) (I j)) {C : Minilib.Real} (hC : ∀ j, I j ≤ C) :
    Minilib.MeasureTheory.Measurable M f ∧ ∃ J, Minilib.MeasureTheory.HasLInt m f J ∧ Minilib.LinearOrderedField.SeqTendsTo I J :=
  Minilib.MeasureTheory.mct m hF hmono hlim hI hC

/-- **Lebesgue 積分的加法性**（v1.149）。 -/
example {α : Type} {M : Minilib.MeasureTheory.SigmaAlgebra α} (m : Minilib.MeasureTheory.FiniteMeasure M)
    {f g : α → Minilib.Real} (hf : Minilib.MeasureTheory.Measurable M f) (hg : Minilib.MeasureTheory.Measurable M g)
    (hfg : Minilib.MeasureTheory.Measurable M (fun x => f x + g x)) (h0f : ∀ x, 0 ≤ f x) (h0g : ∀ x, 0 ≤ g x)
    {I J : Minilib.Real} (hI : Minilib.MeasureTheory.HasLInt m f I) (hJ : Minilib.MeasureTheory.HasLInt m g J) :
    Minilib.MeasureTheory.HasLInt m (fun x => f x + g x) (I + J) :=
  Minilib.MeasureTheory.hasLInt_add m hf hg hfg h0f h0g hI hJ

/-- **兩個可測函數的和可測**（v1.150）。 -/
example {α : Type} {M : Minilib.MeasureTheory.SigmaAlgebra α} {f g : α → Minilib.Real}
    (hf : Minilib.MeasureTheory.Measurable M f) (hg : Minilib.MeasureTheory.Measurable M g) :
    Minilib.MeasureTheory.Measurable M (fun x => f x + g x) :=
  Minilib.MeasureTheory.meas_add hf hg

/-- **控制收斂定理**（v1.151）。 -/
example {α : Type} {M : Minilib.MeasureTheory.SigmaAlgebra α} (m : Minilib.MeasureTheory.FiniteMeasure M)
    {F : Nat → α → Minilib.Real} {f g : α → Minilib.Real} (hF : ∀ n, Minilib.MeasureTheory.Measurable M (F n))
    (hf : Minilib.MeasureTheory.Measurable M f) (hg : Minilib.MeasureTheory.Measurable M g) (h0 : ∀ n x, 0 ≤ F n x)
    (hdom : ∀ n x, F n x ≤ g x) (hlim : ∀ x, Minilib.LinearOrderedField.SeqTendsTo (fun n => F n x) (f x))
    {G : Minilib.Real} (hG : Minilib.MeasureTheory.HasLInt m g G) :
    ∃ I : Nat → Minilib.Real, ∃ J, (∀ n, Minilib.MeasureTheory.HasLInt m (F n) (I n)) ∧
      Minilib.MeasureTheory.HasLInt m f J ∧ Minilib.LinearOrderedField.SeqTendsTo I J :=
  Minilib.MeasureTheory.dct m hF hf hg h0 hdom hlim hG

/-- **Lebesgue 積分 = Riemann 積分**（v1.152）。 -/
example {f : Minilib.Real → Minilib.Real} (hf : Minilib.LinearOrderedField.ContinuousOn f 0 1)
    (h0 : ∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ f x) :
    Minilib.MeasureTheory.HasLInt Minilib.MeasureTheory.lebesgue (Minilib.MeasureTheory.res f) (Minilib.Integral.integral f 0 1) :=
  Minilib.MeasureTheory.lebesgue_eq_riemann hf h0

end Examples.ProbStat
