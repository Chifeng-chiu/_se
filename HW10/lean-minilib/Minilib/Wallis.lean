/-
# Minilib.Wallis

**Wallis 乘積** `Π_{j<k} (2j+2)² / ((2j+1)(2j+3)) → π/2`。**本層零公理**（用到完備性），依賴 `WallisPrep`。

- `wQ_eq`：`wQ k = wallis k · wP k`（逐項相乘，消去 `(2j+1)/(2j+1)`、`(2j+2)/(2j+2)`）。
- `wallis_bounds`：`I₂ₖ₊₂ ≤ I₂ₖ₊₁ ≤ I₂ₖ` 代入封閉形式、約去 `wP k > 0`：
  `π·(2k+1)/(2k+2) ≤ 2·wallis k ≤ π`。
- **`tendsTo_wallis`**：`|2·wallis k − π| ≤ π/(2k+2) → 0`（Archimedes 性質）。
-/

import Minilib.WallisPrep

set_option autoImplicit false

namespace Minilib

namespace FTC

open LinearOrderedField Ring CommRing Field Real RealAnalysis Integral Trig

/-- Wallis 部分乘積 `Π_{j<k} (2j+2)² / ((2j+1)(2j+3))`。 -/
noncomputable def wallis : Nat → Real
  | 0 => 1
  | k + 1 => wallis k * ((natCast k + natCast k + 1 + 1) * (natCast k + natCast k + 1 + 1))
      * inv (natCast k + natCast k + 1) * inv (natCast k + natCast k + 1 + 1 + 1)

theorem inv_cancel_pos {a : Real} (h : 0 < a) : a * inv a = 1 := mul_inv_cancel a (fun e => h.2 e.symm)

theorem wQ_eq (k : Nat) : wQ k = wallis k * wP k := by
  induction k with
  | zero => show (1 : Real) = 1 * 1; rw [one_mul]
  | succ k ih =>
    show wQ k * (natCast k + natCast k + 1 + 1) * inv (natCast k + natCast k + 1 + 1 + 1)
      = (wallis k * ((natCast k + natCast k + 1 + 1) * (natCast k + natCast k + 1 + 1))
          * inv (natCast k + natCast k + 1) * inv (natCast k + natCast k + 1 + 1 + 1))
        * (wP k * (natCast k + natCast k + 1) * inv (natCast k + natCast k + 1 + 1))
    have h1 := two_k_pos k
    have e1 := inv_cancel_pos h1
    have e2 := inv_cancel_pos (show (0 : Real) < natCast k + natCast k + 1 + 1 by grind)
    rw [ih]; grind

theorem le_of_mul_le_mul_pos {a b P : Real} (hP : 0 < P) (h : a * P ≤ b * P) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have := mul_lt_mul_right (show b < a by grind) hP; grind

/-- `π·(2k+1)/(2k+2) ≤ 2·wallis k ≤ π`。 -/
theorem wallis_bounds (k : Nat) :
    pi * ((natCast k + natCast k + 1) * inv (natCast k + natCast k + 1 + 1)) ≤ 2 * wallis k ∧
      2 * wallis k ≤ pi := by
  have hP := wP_pos k
  have h1 := sinI_succ_le (2 * k + 1)
  have h2 := sinI_succ_le (2 * k)
  rw [sinI_odd, wQ_eq] at h1 h2
  rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, sinI_even] at h1
  rw [sinI_even] at h2
  have h1' : pi * ((natCast k + natCast k + 1) * inv (natCast k + natCast k + 1 + 1)) * wP k
      ≤ 2 * wallis k * wP k := by
    have : pi * wP (k + 1) = pi * ((natCast k + natCast k + 1) * inv (natCast k + natCast k + 1 + 1)) * wP k := by
      show pi * (wP k * (natCast k + natCast k + 1) * inv (natCast k + natCast k + 1 + 1)) = _; grind
    grind
  exact ⟨le_of_mul_le_mul_pos hP h1', le_of_mul_le_mul_pos hP (by grind)⟩

/-- **Wallis 乘積** `2·Π_{j<k} (2j+2)²/((2j+1)(2j+3)) → π`。 -/
theorem tendsTo_wallis : SeqTendsTo (fun k => 2 * wallis k) pi := by
  intro ε hε
  have hpi := pi_pos
  obtain ⟨N, hN⟩ := archimedean (pi * inv ε)
  refine ⟨N, fun k hk => ?_⟩
  obtain ⟨lo, hi⟩ := wallis_bounds k
  obtain ⟨a, ha⟩ : ∃ a, a = natCast k + natCast k + 1 + 1 := ⟨_, rfl⟩
  rw [← ha, show natCast k + natCast k + 1 = a - 1 by grind] at lo
  have hkN := natCast_le_natCast hk
  have hk0 := natCast_nonneg k
  have ha0 : 0 < a := by grind
  have ea := inv_cancel_pos ha0
  have hie : inv ε * ε = 1 := inv_mul_cancel ε (fun e => hε.2 e.symm)
  have h1 := mul_lt_mul_right (show pi * inv ε < a by grind) hε
  rw [mul_assoc, hie, mul_one] at h1
  have h2 := mul_lt_mul_right h1 (inv_pos ha0)
  have e : a * ε * inv a = ε := by rw [mul_assoc, CommRing.mul_comm ε, ← mul_assoc, ea, one_mul]
  rw [e] at h2
  have e2 : pi * ((a - 1) * inv a) = pi - pi * inv a := by grind
  rw [e2] at lo
  show LinearOrderedField.abs (2 * wallis k - pi) < ε
  grind [LinearOrderedField.abs]

end FTC

end Minilib
