/-
# Minilib.GoldenRatio

**`Fₙ₊₁ / Fₙ → φ`**（黃金比）。**本層零公理**（用到完備性），依賴 `Binet`、`Series`。

- `fib_sub_phi`：`Fₙ₊₁ − φ·Fₙ = ψⁿ`（由 Binet 公式，`φ − ψ = √5`）。
- `abs_psi_lt_one`：`2 < √5 < 3` ⇒ `|ψ| < 1`。
- **`tendsTo_fib_ratio`**：`|Fₙ₊₂/Fₙ₊₁ − φ| = |ψ|ⁿ⁺¹ / Fₙ₊₁ ≤ |ψ|ⁿ⁺¹ → 0`。
-/

import Minilib.Binet
import Minilib.Series

set_option autoImplicit false

namespace Minilib

namespace Real

open LinearOrderedField Ring CommRing Field NumberTheory Series RealAnalysis

theorem sqrt5_bounds : 2 < sqrt5 ∧ sqrt5 < 3 := by
  have h := sqrt5_sq; have h0 := sqrt_nonneg (5 : Real)
  have h0' : 0 ≤ sqrt5 := h0
  constructor
  · by_cases hc : 2 < sqrt5
    · exact hc
    · have := mul_le_mul_right (show sqrt5 ≤ 2 by grind) h0'
      have := mul_le_mul_right (show sqrt5 ≤ 2 by grind) (show (0 : Real) ≤ 2 by grind); grind
  · by_cases hc : sqrt5 < 3
    · exact hc
    · have := mul_le_mul_right (show 3 ≤ sqrt5 by grind) h0'
      have := mul_le_mul_right (show 3 ≤ sqrt5 by grind) (show (0 : Real) ≤ 3 by grind); grind

theorem sqrt5_pos : 0 < sqrt5 := by have := sqrt5_bounds.1; grind

/-- **`Fₙ₊₁ − φ·Fₙ = ψⁿ`**。 -/
theorem fib_sub_phi (n : Nat) : natCast (fib (n + 1)) - phi * natCast (fib n) = npow psi n := by
  have h0 := binet n; have h1 := binet (n + 1)
  have hd := phi_sub_psi
  have e1 : npow phi (n + 1) = npow phi n * phi := rfl
  have e2 : npow psi (n + 1) = npow psi n * psi := rfl
  rw [e1, e2] at h1
  have key : sqrt5 * (natCast (fib (n + 1)) - phi * natCast (fib n)) = sqrt5 * npow psi n := by grind
  have hs := sqrt5_pos
  have hi : inv sqrt5 * sqrt5 = 1 := inv_mul_cancel _ (fun e => hs.2 e.symm)
  have := congrArg (fun t => inv sqrt5 * t) key
  simp only [← mul_assoc, hi, one_mul] at this; exact this

theorem abs_psi_lt_one : LinearOrderedField.abs psi < 1 := by
  have hb := sqrt5_bounds; have hi := two_inv
  have hp : psi * 2 = 1 - sqrt5 := by unfold psi; grind
  grind [LinearOrderedField.abs]

theorem abs_npow' (a : Real) : ∀ n : Nat, LinearOrderedField.abs (npow a n) = npow (LinearOrderedField.abs a) n
  | 0 => abs_of_nonneg (le_of_lt zero_lt_one)
  | n + 1 => by show LinearOrderedField.abs (npow a n * a) = npow _ n * _; rw [abs_mul, abs_npow' a n]

theorem fib_succ_pos (n : Nat) : 1 ≤ fib (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih => rw [fib_add_two]; omega

/-- **`Fₙ₊₂ / Fₙ₊₁ → φ`**。 -/
theorem tendsTo_fib_ratio :
    SeqTendsTo (fun n => natCast (fib (n + 2)) * inv (natCast (fib (n + 1)))) phi := by
  intro ε hε
  have ha := abs_psi_lt_one
  obtain ⟨N, hN⟩ := npow_tendsto_zero (abs_nonneg psi) ha ε hε
  refine ⟨N, fun n hn => ?_⟩
  have hN' := hN (n + 1) (by omega)
  rw [sub_zero, abs_of_nonneg (npow_nonneg (abs_nonneg psi) _)] at hN'
  obtain ⟨b, hb⟩ : ∃ b, b = natCast (fib (n + 1)) := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := by
    rw [hb]; have := natCast_le_natCast (fib_succ_pos n)
    rwa [show natCast 1 = (1 : Real) from zero_add 1] at this
  have hb0 : 0 < b := by grind
  have ib : b * inv b = 1 := mul_inv_cancel b (fun e => hb0.2 e.symm)
  have hf := fib_sub_phi (n + 1); rw [← hb] at hf
  -- `Fₙ₊₂/b − φ = ψⁿ⁺¹/b`
  have e : natCast (fib (n + 2)) * inv b - phi = npow psi (n + 1) * inv b := by
    have : phi = phi * b * inv b := by rw [mul_assoc, ib, mul_one]
    rw [← hf]; grind
  show LinearOrderedField.abs (natCast (fib (n + 2)) * inv (natCast (fib (n + 1))) - phi) < ε
  rw [← hb, e, abs_mul, abs_npow', abs_of_nonneg (le_of_lt (inv_pos hb0))]
  have hib : inv b ≤ 1 := by
    have := inv_le_inv zero_lt_one hb1; rwa [LinearOrderedField.inv_one] at this
  have := mul_le_mul_right hib (npow_nonneg (abs_nonneg psi) (n + 1)); grind

end Real

end Minilib
