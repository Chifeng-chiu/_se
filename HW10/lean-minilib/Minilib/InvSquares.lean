/-
# Minilib.InvSquares

**`Σ 1/(k + 1)²` 收斂，且和 `≤ 2`**。**本層零公理**（用到完備性：單調收斂定理），依賴 `Series`。

- `partialSum_invSq_le`：前 `m + 1` 項和 `≤ 2 − 1/(m + 1)`（每步用 `1/(m + 2)² ≤ 1/(m + 1) − 1/(m + 2)`，伸縮和）。
- **`invSq_summable`**：部分和遞增且有上界 2，由單調收斂定理收斂，極限 `≤ 2`。
-/

import Minilib.Series

set_option autoImplicit false

namespace Minilib

namespace Series

open LinearOrderedField Ring CommRing Field Real RealAnalysis

/-- `1/(k + 1)²`。 -/
noncomputable def invSq (k : Nat) : Real := inv (natCast k + 1) * inv (natCast k + 1)

theorem invSq_nonneg (k : Nat) : 0 ≤ invSq k := sq_nonneg _

theorem partialSum_invSq_le (m : Nat) : partialSum invSq (m + 1) ≤ 2 - inv (natCast m + 1) := by
  induction m with
  | zero =>
    show (0 : Real) + inv (natCast 0 + 1) * inv (natCast 0 + 1) ≤ 2 - inv (natCast 0 + 1)
    have e : natCast 0 + 1 = (1 : Real) := zero_add 1
    rw [e, LinearOrderedField.inv_one]; grind
  | succ m ih =>
    show partialSum invSq (m + 1) + inv (natCast (m + 1) + 1) * inv (natCast (m + 1) + 1)
      ≤ 2 - inv (natCast (m + 1) + 1)
    have hx := natCast_succ_pos m
    obtain ⟨x, hx'⟩ : ∃ x, x = natCast m + 1 := ⟨_, rfl⟩
    have ey : natCast (m + 1) + 1 = x + 1 := by rw [hx']; rfl
    rw [ey]; rw [← hx'] at ih hx
    have hy : 0 < x + 1 := by grind
    have hs : x * inv x = 1 := mul_inv_cancel x (fun e => hx.2 e.symm)
    have ht : (x + 1) * inv (x + 1) = 1 := mul_inv_cancel _ (fun e => hy.2 e.symm)
    have hle := inv_le_inv hx (show x ≤ x + 1 by grind)
    have ht0 := le_of_lt (inv_pos hy)
    have h1 := mul_le_mul_right hle ht0
    -- `1/x − 1/(x+1) = 1/x · 1/(x+1)`
    have e2 : inv x - inv (x + 1) = inv x * inv (x + 1) := by
      have : inv x - inv (x + 1) = inv x * inv (x + 1) * ((x + 1) - x) := by
        have a1 : inv x * inv (x + 1) * (x + 1) = inv x := by
          rw [mul_assoc, CommRing.mul_comm (inv (x + 1)), ht, mul_one]
        have a2 : inv x * inv (x + 1) * x = inv (x + 1) := by
          rw [CommRing.mul_comm (inv x), mul_assoc, CommRing.mul_comm (inv x), hs, mul_one]
        grind
      rw [this]; grind
    grind

/-- **`Σ 1/(k + 1)²` 收斂，且和 `≤ 2`**。 -/
theorem invSq_summable : ∃ L, HasSum invSq L ∧ L ≤ 2 := by
  have hb : ∀ n, partialSum invSq n ≤ 2 := fun n => by
    rcases n with _ | m
    · show (0 : Real) ≤ 2; have := natCast_succ_pos 1; grind
    · have := partialSum_invSq_le m; have := inv_pos (natCast_succ_pos m); grind
  obtain ⟨L, hL, _⟩ := monotone_convergence (partialSum_mono invSq_nonneg) ⟨2, hb⟩
  exact ⟨L, hL, lim_le_of_le hb hL⟩

end Series

end Minilib
