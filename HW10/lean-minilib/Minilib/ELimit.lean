/-
# Minilib.ELimit

**`(1 + 1/n)ⁿ → e`**。**本層零公理**（用到完備性：`exp`、`log`），依賴 `ExpPowBound`。

記 `m = n + 1`、`h = 1/(m + 1)`、`uₙ = (1 + 1/m)ᵐ`。

- 上界：`uₙ ≤ e`（v1.46 取 `x = 1`）。
- 下界：`uₙ = exp(m·log(1 + 1/m))`，而 `log y ≥ 1 − 1/y`（v1.37）給 `m·log(1 + 1/m) ≥ 1 − h`；
  再用 `exp(1 − h) = e·exp(−h) ≥ e(1 − h)`。
- **`tendsTo_e`**：`|uₙ − e| ≤ e·h`，由 Archimedes 性質 `→ 0`。
-/

import Minilib.ExpPowBound

set_option autoImplicit false

namespace Minilib

namespace Log

open LinearOrderedField Ring CommRing Field Real RealAnalysis Series Exp

/-- `(1 + 1/(n + 1))ⁿ⁺¹`。 -/
noncomputable def eSeq (n : Nat) : Real := npow (1 + inv (natCast n + 1)) (n + 1)

/-- `e·(1 − 1/(n + 2)) ≤ uₙ ≤ e`。 -/
theorem eSeq_bounds (n : Nat) :
    exp 1 - exp 1 * inv (natCast n + 1 + 1) ≤ eSeq n ∧ eSeq n ≤ exp 1 := by
  obtain ⟨m, hm⟩ : ∃ m, m = natCast n + 1 := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; exact natCast_succ_pos n
  have hm1 : 0 < m + 1 := by grind
  obtain ⟨s, hs⟩ : ∃ s, s = inv m := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = inv (m + 1) := ⟨_, rfl⟩
  have es : m * s = 1 := by rw [hs]; exact mul_inv_cancel m (fun e => hm0.2 e.symm)
  have eh : (m + 1) * h = 1 := by rw [hh]; exact mul_inv_cancel _ (fun e => hm1.2 e.symm)
  have hs0 : 0 < s := by rw [hs]; exact inv_pos hm0
  have hh0 : 0 < h := by rw [hh]; exact inv_pos hm1
  unfold eSeq; rw [← hm, ← hs, ← hh]
  constructor
  · -- 下界
    have hy : 0 < 1 + s := by grind
    have hlog := one_sub_inv_le_log hy
    obtain ⟨iy, hiy⟩ : ∃ iy, iy = inv (1 + s) := ⟨_, rfl⟩
    rw [← hiy] at hlog
    have eiy : (1 + s) * iy = 1 := by rw [hiy]; exact mul_inv_cancel _ (fun e => hy.2 e.symm)
    have e1 : (1 + s) * (m * h) = 1 := by grind
    have e2 : iy = m * h := by
      have : iy = iy * ((1 + s) * (m * h)) := by rw [e1, mul_one]
      rw [this, ← mul_assoc, CommRing.mul_comm iy, eiy, one_mul]
    have e3 : m * (1 - iy) = 1 - h := by rw [e2]; grind
    have hml := mul_le_mul_right hlog (le_of_lt hm0)
    have hpow : npow (1 + s) (n + 1) = exp (m * log (1 + s)) := by
      have := npow_exp (log (1 + s)) (n + 1); rw [exp_log hy] at this; rw [this, hm]; rfl
    rw [hpow]
    have hexp := exp_le_exp (x := 1 - h) (y := m * log (1 + s)) (by grind)
    have hsplit : exp (1 - h) = exp 1 * exp (-h) := by rw [← exp_add]; congr 1
    have hb := add_one_le_exp (-h)
    have := mul_le_mul_right hb (le_of_lt (exp_pos 1))
    grind
  · -- 上界
    have := compound_le_exp (x := 1) (n := n + 1) (by omega)
      (by show 0 ≤ 1 + 1 * inv (natCast n + 1); rw [← hm, ← hs]; grind)
    have e : natCast (n + 1) = m := hm.symm
    rw [e, one_mul, ← hs] at this; exact this

/-- **`(1 + 1/n)ⁿ → e`**。 -/
theorem tendsTo_e : SeqTendsTo eSeq (exp 1) := by
  intro ε hε
  have he := exp_pos 1
  obtain ⟨N, hN⟩ := archimedean (exp 1 * inv ε)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨lo, hi⟩ := eSeq_bounds n
  obtain ⟨m, hm⟩ : ∃ m, m = natCast n + 1 + 1 := ⟨_, rfl⟩
  rw [← hm] at lo
  have hm0 : 0 < m := by rw [hm]; have := natCast_succ_pos n; grind
  have hNn := natCast_le_natCast hn
  have hie : inv ε * ε = 1 := inv_mul_cancel ε (fun e => hε.2 e.symm)
  have h1 := mul_lt_mul_right (show exp 1 * inv ε < m by grind) hε
  rw [mul_assoc, hie, mul_one] at h1
  have hmi : m * inv m = 1 := mul_inv_cancel m (fun e => hm0.2 e.symm)
  have h2 := mul_lt_mul_right h1 (inv_pos hm0)
  have e : m * ε * inv m = ε := by rw [mul_assoc, CommRing.mul_comm ε, ← mul_assoc, hmi, one_mul]
  rw [e] at h2
  grind [LinearOrderedField.abs]

end Log

end Minilib
