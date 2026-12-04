/-
# Minilib.EBounds

**`e` 的估計** `8/3 ≤ e ≤ 17/6`（故 `2 < e < 3`），以及 **`n! ≥ (n/e)ⁿ`**。
**本層零公理**（用到完備性：`exp`），依賴 `EIrrational`、`ExpGrowth`。

- `e_bounds`：`N = 2` 的尾項估計 `t₃ ≤ e − (1 + 1 + 1/2) ≤ 2t₃`（`t₃ = 1/6`）。
- **`npow_le_fact_mul_exp`**：`nⁿ ≤ n!·eⁿ`（指數級數的單項 `nⁿ/n! ≤ eⁿ`）。
-/

import Minilib.EIrrational
import Minilib.ExpGrowth

set_option autoImplicit false

namespace Minilib

namespace Series

open LinearOrderedField Ring CommRing Field Real RealAnalysis

/-- **`8/3 ≤ e ≤ 17/6`**（寫成 `8 ≤ 3e`、`6e ≤ 17`）。 -/
theorem e_bounds : 8 ≤ 3 * e ∧ 6 * e ≤ 17 := by
  obtain ⟨lo, hi⟩ := tail_bounds 2
  have i2 : (2 : Real) * inv 2 = 1 := mul_inv_cancel _ (fun e => (natCast_pos 2 (by decide)).2 e.symm)
  have i3 : (3 : Real) * inv 3 = 1 := mul_inv_cancel _ (fun e => (natCast_pos 3 (by decide)).2 e.symm)
  have c1 : natCast 1 + 1 = (2 : Real) := by show natCast 0 + 1 + 1 = natCast 2; rfl
  have c2 : natCast 2 + 1 = (3 : Real) := rfl
  have t1 : expTerm 1 1 = 1 := by
    show (1 : Real) * 1 * inv (natCast 0 + 1) = 1
    rw [show natCast 0 + 1 = (1 : Real) from zero_add 1, LinearOrderedField.inv_one, mul_one, mul_one]
  have t2 : expTerm 1 2 = inv 2 := by
    show expTerm 1 1 * 1 * inv (natCast 1 + 1) = inv 2; rw [t1, c1, one_mul, one_mul]
  have t3 : expTerm 1 3 = inv 2 * inv 3 := by
    show expTerm 1 2 * 1 * inv (natCast 2 + 1) = _; rw [t2, c2, mul_one]
  have p3 : partialSum (expTerm 1) 3 = 1 + 1 + inv 2 := by
    show (0 : Real) + expTerm 1 0 + expTerm 1 1 + expTerm 1 2 = _
    rw [t1, t2]; show (0 : Real) + 1 + 1 + inv 2 = _; grind
  have i6 : (2 : Real) * 3 * (inv 2 * inv 3) = 1 := by
    rw [show (2 : Real) * 3 * (inv 2 * inv 3) = (2 * inv 2) * (3 * inv 3) by grind, i2, i3, one_mul]
  rw [t3, p3] at lo hi
  constructor <;> grind

/-- **`nⁿ ≤ n!·eⁿ`**，即 `n! ≥ (n/e)ⁿ`。 -/
theorem npow_le_fact_mul_exp (n : Nat) :
    npow (natCast n) n ≤ natCast (NumberTheory.fact n) * exp (natCast n) := by
  have h := Log.expTerm_le_exp (natCast_nonneg n) n
  rw [Log.expTerm_eq] at h
  have hf := fact_mul_expTerm n
  have hpos : 0 ≤ natCast (NumberTheory.fact n) := natCast_nonneg _
  have := mul_le_mul_right h hpos
  have e : npow (natCast n) n * expTerm 1 n * natCast (NumberTheory.fact n) = npow (natCast n) n := by
    rw [mul_assoc, CommRing.mul_comm (expTerm 1 n), hf, mul_one]
  rw [e] at this; grind

end Series

end Minilib
