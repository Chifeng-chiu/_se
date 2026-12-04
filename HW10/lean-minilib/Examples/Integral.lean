/-
# Examples.Integral

Riemann 積分的範例（同時是迴歸測試：編譯通過即所有範例成立）。
-/

import Minilib

set_option autoImplicit false

namespace Examples.Integral

open Minilib Integral

/-- 左端點 Riemann 和：`f(0)·1 + f(1)·1`。 -/
example (f : Minilib.Real → Minilib.Real) : rsum f 0 [1, 2] = f 0 * (1 - 0) + (f 1 * (2 - 1) + 0) :=
  rfl

/-- **兩個細分割的 Riemann 和很接近**（一致連續 ⇒ 誤差 `≤ 2ε(b − a)`）。 -/
example (f : Minilib.Real → Minilib.Real) (a b ε δ : Minilib.Real) (hε : 0 ≤ ε)
    (hu : ∀ p q, a ≤ p → p ≤ b → a ≤ q → q ≤ b →
      LinearOrderedField.abs (p - q) < δ → LinearOrderedField.abs (f p - f q) ≤ ε)
    (ps qs : List Minilib.Real) (hp : List.Pairwise (· ≤ ·) (a :: ps))
    (hq : List.Pairwise (· ≤ ·) (a :: qs)) (hpf : Fine δ a ps) (hqf : Fine δ a qs)
    (hpl : lastPt a ps = b) (hql : lastPt a qs = b) :
    LinearOrderedField.abs (rsum f a ps - rsum f a qs) ≤ (ε + ε) * (b - a) :=
  rsum_close hε hu hp hq hpf hqf hpl hql

/-- **積分的性質**：常數、線性、對區間可加。 -/
example (c a b : Minilib.Real) : integral (fun _ => c) a b = c * (b - a) := integral_const c a b
example (f g : Minilib.Real → Minilib.Real) (a b : Minilib.Real) (hab : a ≤ b)
    (hf : LinearOrderedField.ContinuousOn f a b) (hg : LinearOrderedField.ContinuousOn g a b) :
    integral (fun x => f x + g x) a b = integral f a b + integral g a b := integral_add hab hf hg
example (f : Minilib.Real → Minilib.Real) (a b c : Minilib.Real) (hab : a ≤ b) (hbc : b ≤ c)
    (hf : LinearOrderedField.ContinuousOn f a c) :
    integral f a c = integral f a b + integral f b c := integral_add_interval hab hbc hf

/-! ## 微積分基本定理（`Minilib.FTC`） -/

/-- **FTC 第二部分**：`∫ₐᵇ exp = exp b − exp a`、`∫ₐᵇ cos = sin b − sin a`。 -/
example (a b : Minilib.Real) (hab : a ≤ b) : integral Series.exp a b = Series.exp b - Series.exp a :=
  FTC.ftc2 hab (fun t _ _ => LinearOrderedField.continuousAt_of_deriv (Exp.deriv_exp t))
    (fun t _ _ => Exp.deriv_exp t)
    (fun t _ _ => LinearOrderedField.continuousAt_of_deriv (Exp.deriv_exp t))
example (a b : Minilib.Real) (hab : a ≤ b) : integral Trig.cos a b = Trig.sin b - Trig.sin a :=
  FTC.ftc2 hab (fun t _ _ => LinearOrderedField.continuousAt_of_deriv (Trig.deriv_sin t))
    (fun t _ _ => Trig.deriv_sin t)
    (fun t _ _ => LinearOrderedField.continuousAt_of_deriv (Trig.deriv_cos t))

/-- **FTC 第一部分**：`(∫ₐˣ f)' = f(x)`。 -/
example (f : Minilib.Real → Minilib.Real) (a b x : Minilib.Real)
    (hf : LinearOrderedField.ContinuousOn f a b) (hax : a < x) (hxb : x < b) :
    LinearOrderedField.HasDerivAt (fun t => integral f a t) x (f x) := FTC.ftc1 hf hax hxb

/-- **Fubini 定理**（v1.19）：矩形上一致連續 ⇒ 累次積分可交換順序。 -/
example (f : Minilib.Real → Minilib.Real → Minilib.Real) (a b c d : Minilib.Real) (hab : a ≤ b) (hcd : c ≤ d)
    (hu : UnifOn2 f a b c d) :
    integral (fun x => integral (f x) c d) a b = integral (fun y => integral (fun x => f x y) a b) c d :=
  fubini hab hcd hu

/-- **Green 定理**（v1.20）的範例：矩形面積 `∬ 1 = (b − a)(d − c)`。 -/
example (a b c d : Minilib.Real) (hab : a ≤ b) (hcd : c ≤ d) :
    integral (fun _ => integral (fun _ => (1 : Minilib.Real) - 0) c d) a b = (b - a) * (d - c) :=
  green_area hab hcd

/-- **矩形上的極值定理**（v1.21）。 -/
example (g : Minilib.Real → Minilib.Real → Minilib.Real) (a b c d : Minilib.Real) (hab : a ≤ b) (hcd : c ≤ d)
    (hu : UnifOn2 g a b c d) : ∃ x y, a ≤ x ∧ x ≤ b ∧ c ≤ y ∧ y ≤ d ∧
      ∀ x' y', a ≤ x' → x' ≤ b → c ≤ y' → y' ≤ d → g x y ≤ g x' y' := exists_min_rect hab hcd hu

/-- **變數變換**（v1.27）：`∫₀^π sin = 2`。 -/
example : integral Trig.sin 0 Trig.pi = 2 := FTC.integral_sin_pi

/-- **積分均值定理**（v1.33）。 -/
example (f : Minilib.Real → Minilib.Real) (a b : Minilib.Real) (hab : a < b)
    (hf : LinearOrderedField.ContinuousOn f a b) :
    ∃ c, a ≤ c ∧ c ≤ b ∧ integral f a b = f c * (b - a) := FTC.integral_mvt hab hf

/-- **積分的 Cauchy–Schwarz**（v1.40）。 -/
example (f g : Minilib.Real → Minilib.Real) (a b : Minilib.Real) (hab : a ≤ b)
    (hf : Minilib.LinearOrderedField.ContinuousOn f a b) (hg : Minilib.LinearOrderedField.ContinuousOn g a b) :
    integral (fun x => f x * g x) a b * integral (fun x => f x * g x) a b
      ≤ integral (fun x => f x * f x) a b * integral (fun x => g x * g x) a b :=
  integral_cauchy_schwarz hab hf hg

/-- **`∫₁ˣ 1/t dt = log x`**（v1.51）。 -/
example (x : Minilib.Real) (hx : 1 ≤ x) :
    integral (fun t => Minilib.Field.inv t) 1 x = Minilib.Log.log x := Minilib.FTC.integral_inv_eq_log hx

/-- **`∫₀^π sin² = π/2`**（v1.52）。 -/
example : (1 + 1) * integral (fun x => Minilib.Trig.sin x * Minilib.Trig.sin x) 0 Minilib.Trig.pi = Minilib.Trig.pi :=
  Minilib.FTC.integral_sin_sq

/-- **`|∫ f| ≤ ∫ |f|`**（v1.53）。 -/
example (f : Minilib.Real → Minilib.Real) (a b : Minilib.Real) (hab : a ≤ b)
    (hf : Minilib.LinearOrderedField.ContinuousOn f a b) :
    Minilib.LinearOrderedField.abs (integral f a b)
      ≤ integral (fun x => Minilib.LinearOrderedField.abs (f x)) a b := abs_integral_le hab hf

/-- **`(n + 2)·Iₙ₊₂ = (n + 1)·Iₙ`**（v1.56）。 -/
example (n : Nat) :
    (Minilib.natCast n + 1 + 1) * integral (fun x => Minilib.npow (Minilib.Trig.sin x) (n + 2)) 0 Minilib.Trig.pi
      = (Minilib.natCast n + 1) * integral (fun x => Minilib.npow (Minilib.Trig.sin x) n) 0 Minilib.Trig.pi :=
  Minilib.FTC.sin_pow_reduction n

/-- **`I₂ₖ = π·Π (2j+1)/(2j+2)`**（v1.57）。 -/
example (k : Nat) : Minilib.FTC.sinI (2 * k) = Minilib.Trig.pi * Minilib.FTC.wP k := Minilib.FTC.sinI_even k

/-- **Wallis 乘積** `2·W_k → π`（v1.58）。 -/
example : Minilib.LinearOrderedField.SeqTendsTo (fun k => 2 * Minilib.FTC.wallis k) Minilib.Trig.pi :=
  Minilib.FTC.tendsTo_wallis

/-- **積分判別法的不等式**（v1.74）。 -/
example (f : Minilib.Real → Minilib.Real) (hc : ∀ b, Minilib.LinearOrderedField.ContinuousOn f 0 b)
    (hmono : ∀ x y, 0 ≤ x → x ≤ y → f y ≤ f x) (n : Nat) :
    Minilib.Series.partialSum (fun k => f (Minilib.natCast k + 1)) n ≤ integral f 0 (Minilib.natCast n) :=
  (integral_test hc hmono n).1

/-- **`∫₁ˣ log = x log x − x + 1`**（v1.79）。 -/
example (x : Minilib.Real) (hx : 1 ≤ x) :
    integral Minilib.Log.log 1 x = x * Minilib.Log.log x - x + 1 := Minilib.FTC.integral_log hx

/-- **格點 Riemann 和**（v1.112）。 -/
example (f : Minilib.Real → Minilib.Real) (hf : ∀ x, Minilib.LinearOrderedField.ContinuousAt f x)
    (a b : Minilib.Real) (hab : a < b) (ε : Minilib.Real) (hε : 0 < ε) :
    ∃ h0, 0 < h0 ∧ ∀ (h c : Minilib.Real) (k0 m : Nat), 0 < h → h ≤ h0 →
      a < lat c h k0 0 → lat c h k0 0 ≤ a + h → lat c h k0 m ≤ b → b < lat c h k0 (m + 1) →
      Minilib.LinearOrderedField.abs (Minilib.Series.partialSum (fun i => h * f (lat c h k0 i)) (m + 1)
        - integral f a b) ≤ ε :=
  lattice_riemann hf hab hε

/-- **三角函數系的正交性**（v1.120）。 -/
example (m n : Nat) (h : m ≠ n) :
    integral (fun t => Minilib.Trig.sin (Minilib.natCast m * t) * Minilib.Trig.sin (Minilib.natCast n * t)) 0
      (Minilib.Trig.pi + Minilib.Trig.pi) = 0 := Minilib.FTC.integral_sin_sin h

/-- **雙重積分零函數**（v1.122 的輔助）。 -/
example (a b c d : Minilib.Real) : integral (fun _ => integral (fun _ => (0 : Minilib.Real)) c d) a b = 0 :=
  double_zero a b c d

/-- **Leibniz 級數**（v1.143）：`Σ (−1)ᵏ/(2k + 1) → π/4`。 -/
example : Minilib.LinearOrderedField.SeqTendsTo
    (fun n => Minilib.Series.partialSum (fun k => Minilib.npow (-1 : Minilib.Real) k
      * Minilib.Field.inv (Minilib.natCast (k + k) + 1)) n) Minilib.Trig.qpi :=
  Minilib.Trig.leibniz

/-- **逐項積分**（v1.144）。 -/
example {Fn : Nat → Minilib.Real → Minilib.Real} {f : Minilib.Real → Minilib.Real} {a b : Minilib.Real} (hab : a ≤ b)
    (hc : ∀ n, Minilib.LinearOrderedField.ContinuousOn (Fn n) a b) (hf : Minilib.LinearOrderedField.ContinuousOn f a b)
    (hU : Minilib.RealAnalysis.UnifOnI Fn f a b) :
    Minilib.LinearOrderedField.SeqTendsTo (fun n => Minilib.Integral.integral (Fn n) a b) (Minilib.Integral.integral f a b) :=
  Minilib.RealAnalysis.integral_unif hab hc hf hU

/-- **Basel 問題**（v1.160）：`Σ 1/n² = π²/6`。 -/
example : Minilib.Series.HasSum (fun k => Minilib.Field.inv (Minilib.natCast (k + 1) * Minilib.natCast (k + 1)))
    (Minilib.Trig.pi * Minilib.Trig.pi * Minilib.Field.inv (1 + 1 + 1 + 1 + 1 + 1)) :=
  Minilib.FTC.basel

/-- **Dirichlet 核的閉式**（v1.161）。 -/
example (x : Minilib.Real) (n : Nat) :
    (1 + 1) * Minilib.Trig.sin (Minilib.FTC.hf * x) * Minilib.FTC.dirichlet n x
      = Minilib.Trig.sin ((Minilib.natCast n + Minilib.FTC.hf) * x) :=
  Minilib.FTC.dirichlet_closed x n

end Examples.Integral
