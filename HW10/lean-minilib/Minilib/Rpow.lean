/-
# Minilib.Rpow

**實數次方** `xʸ = exp(y·log x)`（底數 `x > 0`）。**本層零公理**（用到完備性：`exp`、`log`），依賴 `ExpPowBound`。

- `rpow_pos`、`log_rpow`（`log xʸ = y log x`）、`rpow_zero`、`rpow_one`、`one_rpow`。
- **指數律**：`rpow_add`（`x^{y+z} = xʸxᶻ`）、`rpow_mul`（`(xʸ)ᶻ = x^{yz}`）、`mul_rpow`（`(xy)ᶻ = xᶻyᶻ`）。
- `rpow_natCast`：`x^{(n : ℝ)} = xⁿ`（與 `npow` 一致）。
- `rpow_le_rpow`：`0 < x ≤ y`、`z ≥ 0` ⇒ `xᶻ ≤ yᶻ`。
-/

import Minilib.ExpPowBound

set_option autoImplicit false

namespace Minilib

namespace Log

open LinearOrderedField Ring CommRing Field Real RealAnalysis Series Exp

/-- **實數次方** `xʸ = exp(y·log x)`（只在 `x > 0` 時有意義）。 -/
noncomputable def rpow (x y : Real) : Real := exp (y * log x)

theorem rpow_pos (x y : Real) : 0 < rpow x y := exp_pos _

theorem log_rpow (x y : Real) : log (rpow x y) = y * log x := log_exp _

theorem rpow_zero (x : Real) : rpow x 0 = 1 := by unfold rpow; rw [zero_mul, exp_zero]

theorem rpow_one {x : Real} (hx : 0 < x) : rpow x 1 = x := by unfold rpow; rw [one_mul, exp_log hx]

theorem one_rpow (y : Real) : rpow 1 y = 1 := by unfold rpow; rw [log_one, mul_zero, exp_zero]

/-- **`x^{y+z} = xʸ·xᶻ`**。 -/
theorem rpow_add (x y z : Real) : rpow x (y + z) = rpow x y * rpow x z := by
  unfold rpow; rw [← exp_add]; congr 1; grind

/-- **`(xʸ)ᶻ = x^{yz}`**。 -/
theorem rpow_mul (x y z : Real) : rpow (rpow x y) z = rpow x (y * z) := by
  unfold rpow; rw [log_exp]; congr 1; grind

/-- **`(xy)ᶻ = xᶻ·yᶻ`**。 -/
theorem mul_rpow {x y : Real} (hx : 0 < x) (hy : 0 < y) (z : Real) :
    rpow (x * y) z = rpow x z * rpow y z := by
  unfold rpow; rw [log_mul hx hy, ← exp_add]; congr 1; grind

/-- `x^{(n : ℝ)} = xⁿ`。 -/
theorem rpow_natCast {x : Real} (hx : 0 < x) (n : Nat) : rpow x (natCast n) = npow x n := by
  unfold rpow; rw [← npow_exp, exp_log hx]

/-- `0 < x ≤ y`、`z ≥ 0` ⇒ `xᶻ ≤ yᶻ`。 -/
theorem rpow_le_rpow {x y z : Real} (hx : 0 < x) (hxy : x ≤ y) (hz : 0 ≤ z) : rpow x z ≤ rpow y z := by
  unfold rpow; apply exp_le_exp
  have hl : log x ≤ log y := by
    by_cases e : x = y
    · rw [e]; exact le_refl _
    · exact le_of_lt (log_lt_log hx ⟨hxy, e⟩)
  have := mul_le_mul_right hl hz; grind

/-- `xᶻ` 與 `x^{-z}` 互為倒數。 -/
theorem rpow_neg_mul (x z : Real) : rpow x z * rpow x (-z) = 1 := by
  rw [← rpow_add, show z + -z = 0 by grind, rpow_zero]

end Log

end Minilib
