/-
# Minilib.EulerGamma

**Euler–Mascheroni 常數存在**：`Hₙ − log(n + 1)` 收斂（`Hₙ = 1 + 1/2 + ⋯ + 1/n`）。
**本層零公理**（用到完備性：單調收斂、`log`），依賴 `ExpIneq`。

- `log_succ_bounds`：`m > 0` ⇒ `1/(m + 1) ≤ log(m + 1) − log m ≤ 1/m`
  （`y = (m + 1)/m`；`1 − 1/y ≤ log y ≤ y − 1`，v1.37）。
- `harm_le_log`：`Hₙ₊₁ − 1 ≤ log(n + 1)`；`log_le_harm`：`log(n + 1) ≤ Hₙ`。
- **`euler_gamma`**：`γₙ = Hₙ − log(n + 1)` 遞增、`≤ 1`，由單調收斂定理收斂到某個 `γ ∈ [0, 1]`。
-/

import Minilib.ExpIneq

set_option autoImplicit false

namespace Minilib

namespace Log

open LinearOrderedField Ring CommRing Field Real RealAnalysis Series Exp

theorem log_succ_bounds {m : Real} (hm : 0 < m) :
    inv (m + 1) ≤ log (m + 1) - log m ∧ log (m + 1) - log m ≤ inv m := by
  have hm1 : 0 < m + 1 := by grind
  have em : m * inv m = 1 := mul_inv_cancel m (fun e => hm.2 e.symm)
  have em1 : (m + 1) * inv (m + 1) = 1 := mul_inv_cancel _ (fun e => hm1.2 e.symm)
  obtain ⟨y, hy⟩ : ∃ y, y = (m + 1) * inv m := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; exact mul_pos hm1 (inv_pos hm)
  have hmy : m * y = m + 1 := by rw [hy]; grind
  have hl : log (m + 1) = log m + log y := by rw [← hmy]; exact log_mul hm hy0
  have ey : y * inv y = 1 := mul_inv_cancel y (fun e => hy0.2 e.symm)
  have e1 : y * (m * inv (m + 1)) = 1 := by rw [← mul_assoc, CommRing.mul_comm y, hmy, em1]
  have e2 : inv y = m * inv (m + 1) := by
    have : inv y = inv y * (y * (m * inv (m + 1))) := by rw [e1, mul_one]
    rw [this, ← mul_assoc, CommRing.mul_comm (inv y), ey, one_mul]
  have up := log_le_sub_one hy0
  have lo := one_sub_inv_le_log hy0
  rw [e2] at lo
  constructor <;> grind

/-- `Hₙ = Σ_{k<n} 1/(k + 1)`；`Hₙ₊₁ − 1 ≤ log(n + 1)`。 -/
theorem harm_le_log (n : Nat) : partialSum harm (n + 1) - 1 ≤ log (natCast n + 1) := by
  induction n with
  | zero =>
    show (0 : Real) + inv (natCast 0 + 1) - 1 ≤ log (natCast 0 + 1)
    rw [show natCast 0 + 1 = (1 : Real) from zero_add 1, LinearOrderedField.inv_one, log_one]; grind
  | succ n ih =>
    have b := log_succ_bounds (natCast_succ_pos n)
    show partialSum harm (n + 1) + inv (natCast (n + 1) + 1) - 1 ≤ log (natCast (n + 1) + 1)
    show partialSum harm (n + 1) + inv (natCast n + 1 + 1) - 1 ≤ log (natCast n + 1 + 1)
    grind

/-- `log(n + 1) ≤ Hₙ`。 -/
theorem log_le_harm (n : Nat) : log (natCast n + 1) ≤ partialSum harm n := by
  induction n with
  | zero => show log (natCast 0 + 1) ≤ 0; rw [show natCast 0 + 1 = (1 : Real) from zero_add 1, log_one]; exact le_refl 0
  | succ n ih =>
    have b := log_succ_bounds (natCast_succ_pos n)
    show log (natCast n + 1 + 1) ≤ partialSum harm n + inv (natCast n + 1)
    grind

/-- `γₙ = Hₙ − log(n + 1)`。 -/
noncomputable def gammaSeq (n : Nat) : Real := partialSum harm n - log (natCast n + 1)

/-- **Euler–Mascheroni 常數存在**：`γₙ → γ`，且 `0 ≤ γ ≤ 1`。 -/
theorem euler_gamma : ∃ γ, SeqTendsTo gammaSeq γ ∧ 0 ≤ γ ∧ γ ≤ 1 := by
  have hmono : ∀ n, gammaSeq n ≤ gammaSeq (n + 1) := fun n => by
    have b := log_succ_bounds (natCast_succ_pos n)
    show partialSum harm n - log (natCast n + 1)
      ≤ partialSum harm n + inv (natCast n + 1) - log (natCast n + 1 + 1)
    grind
  have hbd : ∀ n, gammaSeq n ≤ 1 := fun n => by
    have h := harm_le_log n
    have := inv_pos (natCast_succ_pos n)
    show partialSum harm n - log (natCast n + 1) ≤ 1
    have : partialSum harm (n + 1) = partialSum harm n + inv (natCast n + 1) := rfl
    grind
  obtain ⟨γ, hγ, hle⟩ := monotone_convergence hmono ⟨1, hbd⟩
  have h0 : gammaSeq 0 = 0 := by
    show (0 : Real) - log (natCast 0 + 1) = 0
    rw [show natCast 0 + 1 = (1 : Real) from zero_add 1, log_one]; grind
  exact ⟨γ, hγ, h0 ▸ hle 0, lim_le_of_le hbd hγ⟩

end Log

end Minilib
