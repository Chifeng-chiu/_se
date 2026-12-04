/-
# Minilib.TrigIneq

三角函數的**基本不等式**。**本層零公理**（用到完備性：均值定理），依賴 `Polar`。

- `|sin x| ≤ 1`、`|cos x| ≤ 1`（由 `sin² + cos² = 1`）。
- **`|sin x| ≤ |x|`**（`abs_sin_le`）：`x ≥ 0` 時 `x ∓ sin x` 的導數 `1 ∓ cos x ≥ 0`；負的 `x` 用 `sin(−x) = −sin x`。
- **`2(1 − cos x) ≤ x²`**（`one_sub_cos_le`）：`x² − 2 + 2cos x` 的導數 `2(x − sin x)` 在 `x ≥ 0` 時 `≥ 0`；`cos` 是偶函數。
-/

import Minilib.Polar

set_option autoImplicit false

namespace Minilib

namespace Trig

open LinearOrderedField Ring CommRing Field Real RealAnalysis

theorem abs_sin_le_one (x : Real) : LinearOrderedField.abs (sin x) ≤ 1 := by
  refine le_of_mul_self_le zero_le_one ?_
  rw [← LinearOrderedField.abs_mul, abs_of_nonneg (sq_nonneg _)]
  have := sin_sq_add_cos_sq x; have := sq_nonneg (cos x); grind

theorem abs_cos_le_one (x : Real) : LinearOrderedField.abs (cos x) ≤ 1 := by
  refine le_of_mul_self_le zero_le_one ?_
  rw [← LinearOrderedField.abs_mul, abs_of_nonneg (sq_nonneg _)]
  have := sin_sq_add_cos_sq x; have := sq_nonneg (sin x); grind

theorem cos_le_one (x : Real) : cos x ≤ 1 := le_trans _ _ _ (le_abs_self _) (abs_cos_le_one x)

theorem neg_one_le_cos (x : Real) : -1 ≤ cos x := by have := neg_le_abs_self (cos x); have := abs_cos_le_one x; grind

/-- 導數非負 ⇒ `g(x) ≥ g(0)`（`x ≥ 0`）。 -/
theorem ge_of_deriv_nonneg {g g' : Real → Real} (hd : ∀ t, HasDerivAt g t (g' t)) (hp : ∀ t, 0 ≤ t → 0 ≤ g' t)
    {x : Real} (hx : 0 ≤ x) : g 0 ≤ g x :=
  monotone_of_deriv_nonneg (fun t _ _ => continuousAt_of_deriv (hd t)) (fun t _ _ => hd t)
    (fun t h1 _ => hp t (le_of_lt h1)) 0 x (le_refl 0) hx (le_refl x)

/-- `x ≥ 0` ⇒ `−x ≤ sin x ≤ x`。 -/
theorem sin_bounds {x : Real} (hx : 0 ≤ x) : -x ≤ sin x ∧ sin x ≤ x := by
  constructor
  · have := ge_of_deriv_nonneg (g := fun t => t + sin t) (g' := fun t => 1 + cos t)
      (fun t => deriv_add (deriv_id t) (deriv_sin t)) (fun t _ => by have := neg_one_le_cos t; grind) hx
    simp only [sin_zero] at this; grind
  · have := ge_of_deriv_nonneg (g := fun t => t - sin t) (g' := fun t => 1 - cos t)
      (fun t => deriv_sub (deriv_id t) (deriv_sin t)) (fun t _ => by have := cos_le_one t; grind) hx
    simp only [sin_zero] at this; grind

/-- **`|sin x| ≤ |x|`**。 -/
theorem abs_sin_le (x : Real) : LinearOrderedField.abs (sin x) ≤ LinearOrderedField.abs x := by
  rcases le_total 0 x with h | h
  · have := sin_bounds h; grind [LinearOrderedField.abs]
  · have := sin_bounds (x := -x) (by grind)
    rw [(cos_neg_sin_neg x).2] at this; grind [LinearOrderedField.abs]

/-- **`2(1 − cos x) ≤ x²`**。 -/
theorem one_sub_cos_le (x : Real) : (1 - cos x) + (1 - cos x) ≤ x * x := by
  have key : ∀ y : Real, 0 ≤ y → (1 - cos y) + (1 - cos y) ≤ y * y := fun y hy => by
    have := ge_of_deriv_nonneg (g := fun t => t * t - (1 + 1) + (cos t + cos t))
      (g' := fun t => (t + t) - (sin t + sin t))
      (fun t => deriv_eq_of (deriv_add (deriv_sub (deriv_mul (deriv_id t) (deriv_id t)) (deriv_const _ t))
        (deriv_add (deriv_cos t) (deriv_cos t))) (by grind))
      (fun t ht => by have := (sin_bounds ht).2; grind) hy
    simp only [cos_zero] at this; grind
  rcases le_total 0 x with h | h
  · exact key x h
  · have := key (-x) (by grind); rw [(cos_neg_sin_neg x).1] at this; grind

end Trig

end Minilib
