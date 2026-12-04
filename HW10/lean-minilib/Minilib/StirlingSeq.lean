/-
# Minilib.StirlingSeq

**Stirling 數列收斂**。**本層零公理**（用到完備性），依賴 `LogBounds`、`InvSquares`、`EIrrational`。

記 `m = n + 1`，`Dₙ = 2·log(m!) − (2m + 1)·log m + 2m`（即 `log((m!)² e^{2m} / m^{2m+1})`）。

- `D_diff`：`Dₙ − Dₙ₊₁ = (2m + 1)·L(t) − 2`，`t = 1/(2m + 1)`（`(m + 1)/m = (1 + t)/(1 − t)`）。
- v1.106 ⇒ **`0 ≤ Dₙ − Dₙ₊₁ ≤ t² ≤ 1/m²`**；遞減、有下界 `D₀ − 2`。
- **`stirling_converges`**：`Dₙ` 收斂。
-/

import Minilib.LogBounds
import Minilib.InvSquares
import Minilib.EIrrational

set_option autoImplicit false

namespace Minilib

namespace Log

open LinearOrderedField Ring CommRing Field Real RealAnalysis Series Exp

/-- `Dₙ = 2 log(m!) − (2m + 1) log m + 2m`（`m = n + 1`）。 -/
noncomputable def stirD (n : Nat) : Real :=
  (1 + 1) * log (natCast (NumberTheory.fact (n + 1))) - ((natCast n + 1) + (natCast n + 1) + 1) * log (natCast n + 1)
    + ((natCast n + 1) + (natCast n + 1))

theorem fact_pos_real (n : Nat) : (0 : Real) < natCast (NumberTheory.fact n) :=
  natCast_pos _ (NumberTheory.fact_pos n)

/-- `log((m + 1)!) = log(m!) + log(m + 1)`。 -/
theorem log_fact_succ (n : Nat) :
    log (natCast (NumberTheory.fact (n + 2))) = log (natCast (NumberTheory.fact (n + 1))) + log (natCast n + 1 + 1) := by
  have e : natCast (NumberTheory.fact (n + 2)) = (natCast n + 1 + 1) * natCast (NumberTheory.fact (n + 1)) := by
    show natCast ((n + 2) * NumberTheory.fact (n + 1)) = _
    rw [natCast_mul]; rfl
  rw [e, log_mul (by have := natCast_succ_pos n; grind) (fact_pos_real (n + 1))]; grind

/-- **`0 ≤ Dₙ − Dₙ₊₁ ≤ 1/(n+1)²`**。 -/
theorem stirD_diff (n : Nat) : 0 ≤ stirD n - stirD (n + 1) ∧ stirD n - stirD (n + 1) ≤ invSq n := by
  obtain ⟨m, hm⟩ : ∃ m, m = natCast n + 1 := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; exact natCast_succ_pos n
  have h2m : 0 < m + m + 1 := by grind
  obtain ⟨t, ht⟩ : ∃ t, t = inv (m + m + 1) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; exact inv_pos h2m
  have htm : (m + m + 1) * t = 1 := by rw [ht]; exact mul_inv_cancel _ (fun e => h2m.2 e.symm)
  -- `1 + t = (m + 1)·2t`、`1 − t = m·2t`
  have e1 : 1 + t = (m + 1) * (t + t) := by grind
  have e2 : 1 - t = m * (t + t) := by grind
  have hL : logRatio t = log (m + 1) - log m := by
    unfold logRatio; rw [e1, e2, log_mul (by grind) (by grind), log_mul hm0 (by grind)]; grind
  have hdiff : stirD n - stirD (n + 1) = (m + m + 1) * logRatio t - (1 + 1) := by
    unfold stirD
    rw [log_fact_succ, show natCast (n + 1) = natCast n + (1 : Real) from rfl, ← hm, hL]; grind
  have htt : t + t ≤ 1 := by
    have : 1 ≤ m + m := by have := natCast_nonneg n; rw [hm]; grind
    have := mul_le_mul_right this (le_of_lt ht0); grind
  obtain ⟨b1, b2⟩ := logRatio_bounds (le_of_lt ht0) htt
  have c1 := mul_le_mul_right b1 (le_of_lt h2m)
  have c2 := mul_le_mul_right b2 (le_of_lt h2m)
  -- `t² ≤ 1/m²`
  have hi : invSq n = inv m * inv m := by unfold invSq; rw [hm]
  have htle : t ≤ inv m := by
    rw [ht]; exact inv_le_inv hm0 (by grind)
  have htsq : t * t ≤ inv m * inv m := by
    have a := mul_le_mul_right htle (le_of_lt ht0)
    have b := mul_le_mul_right htle (le_of_lt (inv_pos hm0)); grind
  have e3 : (t + t + t * t * t) * (m + m + 1) = (t + t) * (m + m + 1) + t * t * ((m + m + 1) * t) := by grind
  have e4 : (t + t) * (m + m + 1) = 1 + 1 := by grind
  rw [e3, e4, htm] at c2; rw [e4] at c1
  rw [hdiff, hi]; constructor <;> grind

/-- **Stirling 數列收斂**。 -/
theorem stirling_converges : ∃ D, SeqTendsTo stirD D := by
  obtain ⟨L, hL, hL2⟩ := invSq_summable
  -- `−Dₙ` 遞增、有上界 `−D₀ + 2`
  have hmono : ∀ n, -stirD n ≤ -stirD (n + 1) := fun n => by have := (stirD_diff n).1; grind
  have hb : ∀ n, stirD 0 - stirD n ≤ partialSum invSq n := fun n => by
    induction n with
    | zero => show stirD 0 - stirD 0 ≤ 0; grind
    | succ n ih => show _ ≤ partialSum invSq n + invSq n; have := (stirD_diff n).2; grind
  have hbd : ∀ n, -stirD n ≤ -stirD 0 + (1 + 1) := fun n => by
    have := hb n; have := le_lim_of_mono (partialSum_mono invSq_nonneg) hL n; grind
  obtain ⟨E, hE, _⟩ := monotone_convergence hmono ⟨_, hbd⟩
  refine ⟨-E, ?_⟩
  have := seq_neg hE
  have e : (fun n => -(-stirD n)) = stirD := funext fun n => neg_neg _
  rwa [e] at this

end Log

end Minilib
