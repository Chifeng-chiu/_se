/-
# Examples.Series

級數、exp、壓縮映射的範例（同時是迴歸測試：編譯通過即所有範例成立）。
-/

import Minilib

set_option autoImplicit false

/-! ## 13. 級數與 `exp`（`Minilib.Series`） -/

namespace Examples.Series

open Minilib Series

/-- **比較判別法**。 -/
example (u v : Nat → Minilib.Real) (T : Minilib.Real) (h0 : ∀ n, 0 ≤ u n) (hle : ∀ n, u n ≤ v n)
    (hv : HasSum v T) : ∃ S, HasSum u S ∧ S ≤ T := hasSum_of_le h0 hle hv

/-- **絕對收斂 ⇒ 收斂**。 -/
example (u : Nat → Minilib.Real) (T : Minilib.Real)
    (h : HasSum (fun n => LinearOrderedField.abs (u n)) T) : ∃ S, HasSum u S := hasSum_of_abs h

/-- **比值判別法（極限形式）**：`|aₙ₊₁|/|aₙ| → L < 1` ⇒ `Σ aₙ` 收斂。 -/
example (a : Nat → Minilib.Real) (L : Minilib.Real) (h0 : ∀ n, a n ≠ 0)
    (hL : LinearOrderedField.SeqTendsTo
      (fun n => LinearOrderedField.abs (a (n + 1)) * Field.inv (LinearOrderedField.abs (a n))) L)
    (hL1 : L < 1) : ∃ S, HasSum a S := ratio_test_abs h0 hL hL1

/-- `exp x = Σ xⁿ/n!` 對所有實數收斂；`exp 0 = 1`；`x ≥ 0` 時 `1 + x ≤ exp x`。 -/
example (x : Minilib.Real) : HasSum (expTerm x) (exp x) := hasSum_exp x
example : exp 0 = 1 := exp_zero
example (x : Minilib.Real) (hx : 0 ≤ x) : 1 + x ≤ exp x := one_add_le_exp hx

/-- **`exp' = exp`**（`Minilib.Exp`）。 -/
example (x : Minilib.Real) : LinearOrderedField.HasDerivAt exp x (exp x) := Exp.deriv_exp x

/-- **加法公式**、`exp > 0`、嚴格遞增。 -/
example (x y : Minilib.Real) : exp (x + y) = exp x * exp y := Exp.exp_add x y
example (x : Minilib.Real) : 0 < exp x := Exp.exp_pos x
example (x y : Minilib.Real) (h : x < y) : exp x < exp y := Exp.exp_lt_exp h

/-- **`log`**：`exp` 的反函數、`log(xy) = log x + log y`、`log' = 1/x`。 -/
example (y : Minilib.Real) (hy : 0 < y) : exp (Log.log y) = y := Log.exp_log hy
example (x y : Minilib.Real) (hx : 0 < x) (hy : 0 < y) :
    Log.log (x * y) = Log.log x + Log.log y := Log.log_mul hx hy
example (y : Minilib.Real) (hy : 0 < y) :
    LinearOrderedField.HasDerivAt Log.log y (Field.inv y) := Log.deriv_log hy

/-- **三角函數**：`sin' = cos`、`cos' = −sin`、`sin² + cos² = 1`、加法公式。 -/
example (x : Minilib.Real) : LinearOrderedField.HasDerivAt Trig.sin x (Trig.cos x) :=
  Trig.deriv_sin x
example (x : Minilib.Real) : Trig.sin x * Trig.sin x + Trig.cos x * Trig.cos x = 1 :=
  Trig.sin_sq_add_cos_sq x
example (x y : Minilib.Real) :
    Trig.sin (x + y) = Trig.sin x * Trig.cos y + Trig.cos x * Trig.sin y :=
  (Trig.sin_add_cos_add x y).1

/-- **ODE 唯一性**：`f' = k·f` 的解必為 `f(0)·exp(k·x)`。 -/
example (f : Minilib.Real → Minilib.Real) (k : Minilib.Real)
    (hf : ∀ t, LinearOrderedField.HasDerivAt f t (k * f t)) (x : Minilib.Real) :
    f x = f 0 * exp (k * x) := Exp.ode_solution hf x

/-- **等差數列求和**（Gauss）：`2·(0 + 1 + ⋯ + n) = n(n + 1)`。 -/
example (n : Nat) :
    2 * partialSum (fun k => natCast k) (n + 1) = natCast n * (natCast n + 1) := gauss_sum n

/-- **幾何級數**：`|r| < 1` ⇒ `Σ rⁿ = 1/(1 − r)`；**調和級數發散**。 -/
example (r : Minilib.Real) (hr : LinearOrderedField.abs r < 1) :
    HasSum (fun k => npow r k) (Field.inv (1 - r)) := hasSum_geom hr
example : ¬ ∃ S, HasSum harm S := harmonic_diverges

/-- 奇數和 `= n²`；平方和 `6·Σ k² = n(n + 1)(2n + 1)`。 -/
example (n : Nat) : partialSum (fun k => 2 * natCast k + 1) n = natCast n * natCast n := sum_odd n
example (n : Nat) : 6 * partialSum (fun k => natCast k * natCast k) (n + 1)
    = natCast n * (natCast n + 1) * (2 * natCast n + 1) := sum_sq n

/-- **n 維 Cauchy–Schwarz**：`(Σ aᵢbᵢ)² ≤ (Σ aᵢ²)(Σ bᵢ²)`。 -/
example (a b : Nat → Minilib.Real) (n : Nat) :
    partialSum (fun k => a k * b k) n * partialSum (fun k => a k * b k) n
      ≤ partialSum (fun k => a k * a k) n * partialSum (fun k => b k * b k) n :=
  cauchy_schwarz_sum a b n

/-- **交錯級數判別法（Leibniz）**。 -/
example (a : Nat → Minilib.Real) (h0 : ∀ n, 0 ≤ a n) (hdec : ∀ n, a (n + 1) ≤ a n)
    (hlim : LinearOrderedField.SeqTendsTo a 0) : ∃ S, HasSum (fun k => npow (-1) k * a k) S :=
  alternating_series h0 hdec hlim

/-- **壓縮映射定理**：迭代收斂到不動點，且不動點唯一。 -/
example (f : Minilib.Real → Minilib.Real) (k x0 : Minilib.Real) (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hlip : ∀ x y, LinearOrderedField.abs (f x - f y) ≤ k * LinearOrderedField.abs (x - y)) :
    ∃ L, LinearOrderedField.SeqTendsTo (Contraction.iter f x0) L ∧ f L = L :=
  Contraction.contraction_fixed hk0 hk1 hlip x0

/-- **`e` 是無理數**（v1.24）：`q·e ≠ p`。 -/
example (p q : Nat) (hq : 0 < q) : natCast q * Series.e ≠ natCast p := Series.e_irrational p q hq

/-- **`n` 階 Taylor 定理**（v1.30）：`e^x − Σ_{k ≤ n} xᵏ/k! = e^ξ xⁿ⁺¹/(n + 1)!`。 -/
example (x : Minilib.Real) (hx : 0 < x) (n : Nat) :
    ∃ ξ, 0 < ξ ∧ ξ < x ∧ exp x - partialSum (expTerm x) (n + 1) = exp ξ * expTerm x (n + 1) :=
  Exp.exp_taylor hx n

/-- **`n` 維三角不等式**（v1.35）。 -/
example (n : Nat) (a b : Nat → Minilib.Real) :
    normN n (fun k => a k + b k) ≤ normN n a + normN n b := norm_add_le n a b

/-- **`log y ≤ y − 1`**（v1.37）。 -/
example (y : Minilib.Real) (hy : 0 < y) : Minilib.Log.log y ≤ y - 1 := Minilib.Log.log_le_sub_one hy

/-- **`n` 元算幾不等式**（v1.38）。 -/
example (a : Nat → Minilib.Real) (h : ∀ k, 0 ≤ a k) (n : Nat) (hn : 0 < n) :
    Minilib.Log.prodR a n ≤ Minilib.npow (partialSum a n * Minilib.Field.inv (Minilib.natCast n)) n :=
  Minilib.Log.am_gm_n h hn

/-- **指數成長勝過多項式**（v1.41）。 -/
example (n : Nat) (ε : Minilib.Real) (hε : 0 < ε) :
    ∃ M, ∀ x, M ≤ x → Minilib.npow x n ≤ ε * exp x := Minilib.Log.npow_le_eps_exp n hε

/-- **`Σ 1/(k + 1)²` 收斂且和 `≤ 2`**（v1.44）。 -/
example : ∃ L, HasSum invSq L ∧ L ≤ 2 := invSq_summable

/-- **`(1 + x/n)ⁿ ≤ exp x`**（v1.46）。 -/
example (x : Minilib.Real) (n : Nat) (hn : 0 < n)
    (h : 0 ≤ 1 + x * Minilib.Field.inv (Minilib.natCast n)) :
    Minilib.npow (1 + x * Minilib.Field.inv (Minilib.natCast n)) n ≤ exp x :=
  Minilib.Log.compound_le_exp hn h

/-- **`(1 + 1/n)ⁿ → e`**（v1.50）。 -/
example : Minilib.LinearOrderedField.SeqTendsTo Minilib.Log.eSeq (exp 1) := Minilib.Log.tendsTo_e

/-- **`log x ≤ ε·x`（`x` 夠大）**（v1.54）。 -/
example (ε : Minilib.Real) (hε : 0 < ε) : ∃ M, ∀ x, M ≤ x → Minilib.Log.log x ≤ ε * x :=
  Minilib.Log.log_le_eps_mul hε

/-- **`(Σ aₖ)² ≤ n·Σ aₖ²`**（v1.55）。 -/
example (a : Nat → Minilib.Real) (n : Nat) :
    partialSum a n * partialSum a n ≤ Minilib.natCast n * partialSum (fun k => a k * a k) n :=
  sq_sum_le a n

/-- **Euler–Mascheroni 常數存在**（v1.59）。 -/
example : ∃ γ, Minilib.LinearOrderedField.SeqTendsTo Minilib.Log.gammaSeq γ ∧ 0 ≤ γ ∧ γ ≤ 1 :=
  Minilib.Log.euler_gamma

/-- **`n² ≤ (Σ aₖ)(Σ 1/aₖ)`**（v1.60）。 -/
example (a : Nat → Minilib.Real) (ha : ∀ k, 0 < a k) (n : Nat) :
    Minilib.natCast n * Minilib.natCast n ≤ partialSum a n * partialSum (fun k => Minilib.Field.inv (a k)) n :=
  am_hm ha n

/-- **`8/3 ≤ e ≤ 17/6`**（v1.61）。 -/
example : 8 ≤ 3 * Minilib.Series.e ∧ 6 * Minilib.Series.e ≤ 17 := e_bounds

/-- **`eⁿ·n! ≤ (n + 1)ⁿ⁺¹`**（v1.62）。 -/
example (n : Nat) : exp (Minilib.natCast n) * Minilib.natCast (Minilib.NumberTheory.fact n)
    ≤ Minilib.npow (Minilib.natCast n + 1) (n + 1) := Minilib.Log.exp_mul_fact_le n

/-- **Chebyshev 和不等式**（v1.67）。 -/
example (a b : Nat → Minilib.Real) (ha : ∀ i j, i ≤ j → a i ≤ a j) (hb : ∀ i j, i ≤ j → b i ≤ b j) (n : Nat) :
    partialSum a n * partialSum b n ≤ Minilib.natCast n * partialSum (fun k => a k * b k) n :=
  chebyshev_sum ha hb n

/-- **Cesàro 平均**（v1.68）。 -/
example (a : Nat → Minilib.Real) (L : Minilib.Real) (ha : Minilib.LinearOrderedField.SeqTendsTo a L) :
    Minilib.LinearOrderedField.SeqTendsTo (fun n => partialSum a (n + 1) * Minilib.Field.inv (Minilib.natCast n + 1)) L :=
  cesaro ha

/-- **`(1 + x/n)ⁿ → eˣ`**（v1.75）。 -/
example (x : Minilib.Real) : Minilib.LinearOrderedField.SeqTendsTo (Minilib.Log.compoundSeq x) (exp x) :=
  Minilib.Log.tendsTo_compound x

/-- **加權算幾不等式**（v1.82）。 -/
example (a w : Nat → Minilib.Real) (ha : ∀ k, 0 < a k) (hw : ∀ k, 0 < w k) (n : Nat)
    (h1 : partialSum w (n + 1) = 1) :
    exp (partialSum (fun k => w k * Minilib.Log.log (a k)) (n + 1)) ≤ partialSum (fun k => w k * a k) (n + 1) :=
  Minilib.Log.weighted_am_gm ha hw n h1

/-- **`(xʸ)ᶻ = x^{yz}`**（v1.85）。 -/
example (x y z : Minilib.Real) : Minilib.Log.rpow (Minilib.Log.rpow x y) z = Minilib.Log.rpow x (y * z) :=
  Minilib.Log.rpow_mul x y z

/-- **Young 不等式**（v1.86）。 -/
example (a b p q : Minilib.Real) (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q)
    (hpq : Minilib.Field.inv p + Minilib.Field.inv q = 1) :
    a * b ≤ Minilib.Field.inv p * Minilib.Log.rpow a p + Minilib.Field.inv q * Minilib.Log.rpow b q :=
  Minilib.Log.young ha hb hp hq hpq

/-- **Hölder 不等式**（v1.87）。 -/
example (a b : Nat → Minilib.Real) (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k) (p q : Minilib.Real)
    (hp : 0 < p) (hq : 0 < q) (hpq : Minilib.Field.inv p + Minilib.Field.inv q = 1) (n : Nat) :
    partialSum (fun k => a k * b k) (n + 1)
      ≤ Minilib.Log.rpow (partialSum (fun k => Minilib.Log.rpow (a k) p) (n + 1)) (Minilib.Field.inv p)
        * Minilib.Log.rpow (partialSum (fun k => Minilib.Log.rpow (b k) q) (n + 1)) (Minilib.Field.inv q) :=
  Minilib.Log.holder ha hb hp hq hpq n

/-- **對角線列舉是滿射**（v1.97）。 -/
example (i j : Nat) : enum (tri (i + j) + i) = (i, j) := enum_surj i j

/-- **`2t ≤ log(1+t) − log(1−t) ≤ 2t + t³`**（v1.106）。 -/
example (t : Minilib.Real) (h0 : 0 ≤ t) (h1 : t + t ≤ 1) :
    t + t ≤ Minilib.Log.logRatio t ∧ Minilib.Log.logRatio t ≤ t + t + t * t * t :=
  Minilib.Log.logRatio_bounds h0 h1

/-- **Stirling 數列收斂**（v1.107）。 -/
example : ∃ D, Minilib.LinearOrderedField.SeqTendsTo Minilib.Log.stirD D := Minilib.Log.stirling_converges

/-- **Stirling 公式**（v1.108）。 -/
example : Minilib.LinearOrderedField.SeqTendsTo (fun n => exp (Minilib.Log.stirD n)) (Minilib.Trig.pi + Minilib.Trig.pi) :=
  Minilib.Log.stirling_exp

/-- **`0 ≤ log(1+u) − u + u²/2 ≤ u³`**（v1.109）。 -/
example (u : Minilib.Real) (hu : 0 ≤ u) :
    0 ≤ (1 + 1) * (Minilib.Log.log (1 + u) - u) + u * u ∧
      (1 + 1) * (Minilib.Log.log (1 + u) - u) + u * u ≤ (1 + 1) * (u * u * u) :=
  Minilib.Log.log_one_add_taylor hu

end Examples.Series
