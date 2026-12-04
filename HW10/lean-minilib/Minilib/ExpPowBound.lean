/-
# Minilib.ExpPowBound

**`(1 + x/n)ⁿ ≤ exp x`**（`1 + x/n ≥ 0`）。**本層零公理**（用到完備性：`exp`），依賴 `ExpGrowth`。

- `npow_le_npow`：`0 ≤ a ≤ b` ⇒ `aⁿ ≤ bⁿ`。
- `npow_exp`：`(exp y)ⁿ = exp(n·y)`（`exp_add` 歸納）。
- **`one_add_npow_le_exp`**：`0 ≤ 1 + y` ⇒ `(1 + y)ⁿ ≤ exp(n·y)`（由 `1 + y ≤ exp y` 取 `n` 次方）。
- **`compound_le_exp`**：`(1 + x/n)ⁿ ≤ exp x`——「複利」永遠不超過連續複利。
-/

import Minilib.ExpGrowth

set_option autoImplicit false

namespace Minilib

namespace Log

open LinearOrderedField Ring CommRing Field Real RealAnalysis Series Exp

theorem npow_le_npow {a b : Real} (ha : 0 ≤ a) (hab : a ≤ b) : ∀ n : Nat, npow a n ≤ npow b n
  | 0 => le_refl _
  | n + 1 => by
    have ih := npow_le_npow ha hab n
    have h1 := mul_le_mul_right ih ha
    have h2 := mul_le_mul_right hab (npow_nonneg (le_trans _ _ _ ha hab) n)
    show npow a n * a ≤ npow b n * b; grind

theorem npow_exp (y : Real) : ∀ n : Nat, npow (exp y) n = exp (natCast n * y)
  | 0 => by show One.one = exp (0 * y); rw [zero_mul, exp_zero]; rfl
  | n + 1 => by
    show npow (exp y) n * exp y = exp ((natCast n + 1) * y)
    rw [npow_exp y n, ← exp_add]; congr 1; grind

/-- `0 ≤ 1 + y` ⇒ `(1 + y)ⁿ ≤ exp(n·y)`。 -/
theorem one_add_npow_le_exp {y : Real} (hy : 0 ≤ 1 + y) (n : Nat) : npow (1 + y) n ≤ exp (natCast n * y) := by
  rw [← npow_exp]; exact npow_le_npow hy (add_one_le_exp y) n

/-- **`(1 + x/n)ⁿ ≤ exp x`**。 -/
theorem compound_le_exp {x : Real} {n : Nat} (hn : 0 < n) (h : 0 ≤ 1 + x * inv (natCast n)) :
    npow (1 + x * inv (natCast n)) n ≤ exp x := by
  have e : natCast n * (x * inv (natCast n)) = x := by
    have := mul_inv_cancel (natCast n) (fun e => (natCast_pos n hn).2 e.symm)
    rw [CommRing.mul_comm x, ← mul_assoc, this, one_mul]
  have := one_add_npow_le_exp h n; rwa [e] at this

end Log

end Minilib
