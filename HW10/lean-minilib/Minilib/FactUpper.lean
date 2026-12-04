/-
# Minilib.FactUpper

**階乘的上界** `eⁿ·n! ≤ (n + 1)ⁿ⁺¹`；與 v1.61 合起來 `(n/e)ⁿ ≤ n! ≤ (n + 1)ⁿ⁺¹/eⁿ`。
**本層零公理**（用到完備性：`exp`、`log`），依賴 `EulerGamma`、`EBounds`、`ExpPowBound`。

- `e_le_one_add_pow`：`e ≤ (1 + 1/m)ᵐ⁺¹`（`m = n + 1`；`(m + 1)·log(1 + 1/m) ≥ 1` 由 v1.59 的 `log_succ_bounds`）。
- **`exp_mul_fact_le`**：對 `n` 歸納，一步用 `e·(n + 1)ⁿ⁺² ≤ (n + 2)ⁿ⁺²`。
-/

import Minilib.EulerGamma
import Minilib.EBounds
import Minilib.ExpPowBound

set_option autoImplicit false

namespace Minilib

namespace Log

open LinearOrderedField Ring CommRing Field Real RealAnalysis Series Exp

theorem npow_mul' (a b : Real) : ∀ k : Nat, npow (a * b) k = npow a k * npow b k
  | 0 => by show One.one = One.one * One.one; rw [show (One.one : Real) = 1 from rfl, one_mul]
  | k + 1 => by
    show npow (a * b) k * (a * b) = npow a k * a * (npow b k * b)
    rw [npow_mul' a b k]; grind

/-- `m > 0` ⇒ `e ≤ ((m + 1)/m)ᵐ⁺¹`，以 `m^{k}·e ≤ (m + 1)^{k}`（`k = m + 1`）的形式。 -/
theorem e_mul_npow_le (n : Nat) :
    exp 1 * npow (natCast n + 1) (n + 2) ≤ npow (natCast n + 1 + 1) (n + 2) := by
  obtain ⟨m, hm⟩ : ∃ m, m = natCast n + 1 := ⟨_, rfl⟩
  rw [← hm]
  have hm0 : 0 < m := by rw [hm]; exact natCast_succ_pos n
  have hm1 : 0 < m + 1 := by grind
  obtain ⟨y, hy⟩ : ∃ y, y = (m + 1) * inv m := ⟨_, rfl⟩
  have em : m * inv m = 1 := mul_inv_cancel m (fun e => hm0.2 e.symm)
  have hy0 : 0 < y := by rw [hy]; exact mul_pos hm1 (inv_pos hm0)
  have hmy : m * y = m + 1 := by rw [hy]; grind
  have hl : log y = log (m + 1) - log m := by
    have := log_mul hm0 hy0; rw [hmy] at this; grind
  have b := (log_succ_bounds hm0).1
  -- `(n + 2)·log y ≥ 1`
  have hk : natCast (n + 2) = m + 1 := by rw [hm]; rfl
  have h1 : 1 ≤ natCast (n + 2) * log y := by
    rw [hk, hl]
    have := mul_le_mul_right b (le_of_lt hm1)
    have e : inv (m + 1) * (m + 1) = 1 := inv_mul_cancel _ (fun e => hm1.2 e.symm)
    grind
  have hpow : npow y (n + 2) = exp (natCast (n + 2) * log y) := by
    rw [← npow_exp, exp_log hy0]
  have hey : exp 1 ≤ npow y (n + 2) := by rw [hpow]; exact exp_le_exp h1
  have := mul_le_mul_right hey (npow_nonneg (le_of_lt hm0) (n + 2))
  rw [← npow_mul', CommRing.mul_comm y, hmy] at this
  grind

/-- **`eⁿ·n! ≤ (n + 1)ⁿ⁺¹`**。 -/
theorem exp_mul_fact_le (n : Nat) :
    exp (natCast n) * natCast (NumberTheory.fact n) ≤ npow (natCast n + 1) (n + 1) := by
  induction n with
  | zero =>
    show exp 0 * natCast 1 ≤ One.one * (natCast 0 + 1)
    rw [exp_zero, show natCast 1 = (1 : Real) from zero_add 1, show natCast 0 + 1 = (1 : Real) from zero_add 1]
    show (1 : Real) * 1 ≤ 1 * 1; exact le_refl _
  | succ n ih =>
    have hf : natCast (NumberTheory.fact (n + 1)) = (natCast n + 1) * natCast (NumberTheory.fact n) := by
      show natCast ((n + 1) * NumberTheory.fact n) = _
      rw [natCast_mul]; rfl
    have he : exp (natCast (n + 1)) = exp (natCast n) * exp 1 := by rw [← exp_add]; rfl
    rw [hf, he]
    have h0 : 0 ≤ natCast n + 1 := le_of_lt (natCast_succ_pos n)
    have h1 := mul_le_mul_right ih (le_of_lt (mul_pos (exp_pos 1) (natCast_succ_pos n)))
    have h2 := e_mul_npow_le n
    have e : npow (natCast n + 1) (n + 1) * (exp 1 * (natCast n + 1)) = exp 1 * npow (natCast n + 1) (n + 2) := by
      show _ = exp 1 * (npow (natCast n + 1) (n + 1) * (natCast n + 1)); grind
    rw [e] at h1
    show _ ≤ npow (natCast n + 1 + 1) (n + 2)
    grind

end Log

end Minilib
