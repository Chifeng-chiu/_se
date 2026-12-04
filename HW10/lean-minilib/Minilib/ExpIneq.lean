/-
# Minilib.ExpIneq

指數與對數的**基本不等式**。**本層零公理**（用到完備性：均值定理），依賴 `Log`、`TrigIneq`。

- **`1 + x ≤ exp x`**（`add_one_le_exp`，對所有實數）：`x ≥ 0` 已有；`x < 0` 時令 `g(t) = exp(−t) − 1 + t`，
  `g' = 1 − exp(−t) ≥ 0`（`t ≥ 0`）。
- **`log y ≤ y − 1`**（`log_le_sub_one`）：把 `x = log y` 代入上式。
- **`1 − 1/y ≤ log y`**（`one_sub_inv_le_log`）：把上式用在 `1/y`。
-/

import Minilib.Log
import Minilib.TrigIneq

set_option autoImplicit false

namespace Minilib

namespace Log

open LinearOrderedField Ring CommRing Field Real RealAnalysis Series Exp

/-- **`1 + x ≤ exp x`**（對所有實數）。 -/
theorem add_one_le_exp (x : Real) : 1 + x ≤ exp x := by
  rcases le_total 0 x with h | h
  · exact one_add_le_exp h
  · have := Trig.ge_of_deriv_nonneg (g := fun t => exp (-1 * t) - 1 + t) (g' := fun t => -1 * exp (-1 * t) + 1)
      (fun t => deriv_eq_of (deriv_add (deriv_sub (deriv_exp_mul (-1) t) (deriv_const 1 t)) (deriv_id t))
        (by grind))
      (fun t ht => by
        have := exp_le_exp (x := -1 * t) (y := 0) (by grind); rw [exp_zero] at this; grind)
      (x := -x) (by grind)
    have e : -1 * -x = x := by grind
    simp only [e, mul_zero, exp_zero] at this; grind

/-- **`log y ≤ y − 1`**（`y > 0`）。 -/
theorem log_le_sub_one {y : Real} (hy : 0 < y) : log y ≤ y - 1 := by
  have := add_one_le_exp (log y); rw [exp_log hy] at this; grind

/-- **`1 − 1/y ≤ log y`**（`y > 0`）。 -/
theorem one_sub_inv_le_log {y : Real} (hy : 0 < y) : 1 - inv y ≤ log y := by
  have := log_le_sub_one (inv_pos hy); rw [log_inv hy] at this; grind

end Log

end Minilib
