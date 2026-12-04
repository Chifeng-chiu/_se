/-
# Minilib.ExpGrowth

**指數成長勝過任何多項式**。**本層零公理**（用到完備性：`exp`），依賴 `AMGM`（`npow_pos`）。

- `expTerm_eq`：`xⁿ/n! = xⁿ · (1/n!)`（`expTerm x n = xⁿ · expTerm 1 n`）。
- `expTerm_le_exp`：`x ≥ 0` ⇒ `xⁿ/n! ≤ exp x`（單項 `≤` 部分和 `≤` 級數和）。
- **`npow_le_eps_exp`**：對每個 `n` 與 `ε > 0`，存在 `M` 使 `x ≥ M` 時 `xⁿ ≤ ε·exp x`
  （`ε·exp x ≥ ε·xⁿ⁺¹/(n + 1)! = xⁿ · (ε x/(n + 1)!)`，而 `x ≥ (n + 1)!/ε`）。
-/

import Minilib.AMGM

set_option autoImplicit false

namespace Minilib

namespace Log

open LinearOrderedField Ring CommRing Field Real RealAnalysis Series Exp

theorem expTerm_eq (x : Real) (n : Nat) : expTerm x n = npow x n * expTerm 1 n := by
  induction n with
  | zero => show (1 : Real) = One.one * 1; rw [show (One.one : Real) = 1 from rfl, one_mul]
  | succ n ih =>
    show expTerm x n * x * inv (natCast n + 1) = npow x n * x * (expTerm 1 n * 1 * inv (natCast n + 1))
    rw [ih]; grind

theorem expTerm_one_pos (n : Nat) : 0 < expTerm 1 n := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih => exact mul_pos (mul_pos ih zero_lt_one) (inv_pos (natCast_succ_pos n))

theorem expTerm_le_exp {x : Real} (hx : 0 ≤ x) (n : Nat) : expTerm x n ≤ exp x := by
  have h := le_lim_of_mono (partialSum_mono (expTerm_nonneg hx)) (hasSum_exp x) (n + 1)
  have := partialSum_nonneg (expTerm_nonneg hx) n
  have : partialSum (expTerm x) (n + 1) = partialSum (expTerm x) n + expTerm x n := rfl
  grind

/-- **指數成長勝過多項式**：`x` 夠大時 `xⁿ ≤ ε·exp x`。 -/
theorem npow_le_eps_exp (n : Nat) {ε : Real} (hε : 0 < ε) :
    ∃ M, ∀ x, M ≤ x → npow x n ≤ ε * exp x := by
  have hk := expTerm_one_pos (n + 1)
  have hek : 0 < ε * expTerm 1 (n + 1) := mul_pos hε hk
  refine ⟨inv (ε * expTerm 1 (n + 1)), fun x hx => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le (inv_pos hek) hx
  have hi : ε * expTerm 1 (n + 1) * inv (ε * expTerm 1 (n + 1)) = 1 := mul_inv_cancel _ (fun e => hek.2 e.symm)
  -- `ε k x ≥ 1`
  have h1 := mul_le_mul_right hx (le_of_lt hek)
  have h2 := expTerm_le_exp (le_of_lt hx0) (n + 1)
  rw [expTerm_eq] at h2
  have h3 := mul_le_mul_right h2 (le_of_lt hε)
  have hp := npow_pos hx0 n
  -- `xⁿ ≤ xⁿ · (ε k x)`
  have h4 := mul_le_mul_right (show 1 ≤ ε * expTerm 1 (n + 1) * x by grind) (le_of_lt hp)
  have e : npow x (n + 1) = npow x n * x := rfl
  rw [e] at h3; grind

end Log

end Minilib
