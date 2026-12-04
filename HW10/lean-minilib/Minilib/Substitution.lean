/-
# Minilib.Substitution

定積分的**變數變換**與幾個具體的積分。**本層零公理**（用到完備性），依賴 `FTC` 與 `Pi`。

- **以反導數表示的變數變換**（`integral_comp_mul_deriv`）：`F' = f`、`g' = g'` ⇒
  `∫ₐᵇ f(g x)·g'(x) dx = F(g b) − F(g a)`（鏈式法則＋微積分基本定理）。
- **變數變換公式**（`integral_subst`）：再加上 `f` 連續、`g a ≤ g b`，就是 `∫ₐᵇ f(g x) g'(x) dx = ∫_{g a}^{g b} f`。
- 例：`∫₀^π sin = 2`、`∫₀^{π/2} cos = 1`、`∫₀^{2π} sin = 0`、`∫₀ˣ 2t·e^{t²} dt = e^{x²} − 1`。
-/

import Minilib.FTC
import Minilib.Pi

set_option autoImplicit false

namespace Minilib

namespace FTC

open LinearOrderedField Ring CommRing Field Real RealAnalysis Integral Series Exp Trig

/-- **變數變換（反導數形式）**：`∫ₐᵇ f(g x)·g'(x) dx = F(g b) − F(g a)`。 -/
theorem integral_comp_mul_deriv {F f g g' : Real → Real} {a b : Real} (hab : a ≤ b)
    (hF : ∀ t, HasDerivAt F t (f t)) (hg : ∀ x, HasDerivAt g x (g' x))
    (hc : ContinuousOn (fun x => f (g x) * g' x) a b) :
    integral (fun x => f (g x) * g' x) a b = F (g b) - F (g a) := by
  have hd : ∀ x, HasDerivAt (fun x => F (g x)) x (f (g x) * g' x) := fun x =>
    deriv_comp (g := F) (hg x) (hF (g x))
  exact ftc2 (F := fun x => F (g x)) hab (fun x _ _ => continuousAt_of_deriv (hd x))
    (fun x _ _ => hd x) hc

/-- **變數變換公式**：`∫ₐᵇ f(g x) g'(x) dx = ∫_{g a}^{g b} f(u) du`。 -/
theorem integral_subst {F f g g' : Real → Real} {a b : Real} (hab : a ≤ b) (hgab : g a ≤ g b)
    (hF : ∀ t, HasDerivAt F t (f t)) (hf : ∀ t, ContinuousAt f t) (hg : ∀ x, HasDerivAt g x (g' x))
    (hc : ContinuousOn (fun x => f (g x) * g' x) a b) :
    integral (fun x => f (g x) * g' x) a b = integral f (g a) (g b) := by
  rw [integral_comp_mul_deriv hab hF hg hc,
    ftc2 hgab (fun t _ _ => continuousAt_of_deriv (hF t)) (fun t _ _ => hF t) (fun t _ _ => hf t)]

theorem deriv_neg_cos (t : Real) : HasDerivAt (fun x => -cos x) t (sin t) :=
  deriv_eq_of (deriv_neg (deriv_cos t)) (by grind)

/-- **`∫₀^π sin = 2`**。 -/
theorem integral_sin_pi : integral sin 0 pi = 2 := by
  rw [ftc2 (F := fun x => -cos x) (le_of_lt pi_pos)
    (fun t _ _ => continuousAt_of_deriv (deriv_neg_cos t)) (fun t _ _ => deriv_neg_cos t)
    (continuousOn_sin 0 pi)]
  show -cos pi - -cos 0 = 2
  rw [cos_pi, cos_zero]; grind

/-- **`∫₀^{π/2} cos = 1`**。 -/
theorem integral_cos_halfPi : integral cos 0 halfPi = 1 := by
  rw [ftc2 (le_of_lt halfPi_pos) (continuousOn_sin 0 halfPi) (fun t _ _ => deriv_sin t)
    (continuousOn_cos 0 halfPi), sin_halfPi, sin_zero]; grind

/-- **`∫₀^{2π} sin = 0`**。 -/
theorem integral_sin_two_pi : integral sin 0 (pi + pi) = 0 := by
  have := pi_pos
  rw [ftc2 (F := fun x => -cos x) (by grind)
    (fun t _ _ => continuousAt_of_deriv (deriv_neg_cos t)) (fun t _ _ => deriv_neg_cos t)
    (continuousOn_sin 0 (pi + pi))]
  show -cos (pi + pi) - -cos 0 = 0
  rw [cos_two_pi, cos_zero]; grind

/-- 變數變換的例子：`∫₀ˣ 2t·e^{t²} dt = e^{x²} − 1`（`u = t²`）。 -/
theorem integral_two_mul_exp_sq {x : Real} (hx : 0 ≤ x) :
    integral (fun t => exp (t * t) * (t + t)) 0 x = exp (x * x) - 1 := by
  have hg : ∀ t : Real, HasDerivAt (fun t => t * t) t (t + t) := fun t =>
    deriv_eq_of (deriv_mul (deriv_id t) (deriv_id t)) (by grind)
  rw [integral_comp_mul_deriv (F := exp) (g := fun t => t * t) hx deriv_exp hg
    (fun t _ _ => continuousAt_mul (continuousAt_comp (continuousAt_of_deriv (hg t))
      (continuousAt_of_deriv (deriv_exp _))) (continuousAt_of_deriv (deriv_add (deriv_id t) (deriv_id t))))]
  show exp (x * x) - exp (0 * 0) = _
  rw [show (0 : Real) * 0 = 0 by grind, exp_zero]

end FTC

end Minilib
