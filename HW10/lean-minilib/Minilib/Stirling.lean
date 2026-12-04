/-
# Minilib.Stirling

**Stirling 公式**：`(m!)² e^{2m} / m^{2m+1} → 2π`（即 `m! ~ √(2πm)(m/e)ᵐ`）。
**本層零公理**（用到完備性），依賴 `StirlingSeq`、`Wallis`。

- `Dm m = 2 log(m!) − (2m + 1) log m + 2m`（v1.107 的 `stirD n = Dm (n + 1)`）。
- **`log_wallis`**：`k ≥ 1` 時 `log(2Wₖ) = 2 Dm k − Dm (2k) + log k − log(2k + 1)`（對 `k` 歸納，
  只用 `log(2x) = log 2 + log x`）。
- 取極限：`log π = 2D − D − log 2`，所以 **`D = log(2π)`**（`stirling`）。
-/

import Minilib.StirlingSeq
import Minilib.Wallis

set_option autoImplicit false

namespace Minilib

namespace Log

open LinearOrderedField Ring CommRing Field Real RealAnalysis Series Exp Trig FTC

/-- `Dm m = 2 log(m!) − (2m + 1) log m + 2m`。 -/
noncomputable def Dm (m : Nat) : Real :=
  (1 + 1) * log (natCast (NumberTheory.fact m)) - (natCast m + natCast m + 1) * log (natCast m)
    + (natCast m + natCast m)

theorem stirD_eq (n : Nat) : stirD n = Dm (n + 1) := rfl

theorem Dm_succ (m : Nat) : Dm (m + 1) = Dm m + (1 + 1)
    - (natCast m + natCast m + 1) * (log (natCast m + 1) - log (natCast m)) := by
  unfold Dm
  have e : natCast (NumberTheory.fact (m + 1)) = (natCast m + 1) * natCast (NumberTheory.fact m) := by
    show natCast ((m + 1) * NumberTheory.fact m) = _; rw [natCast_mul]; rfl
  rw [e, log_mul (natCast_succ_pos m) (fact_pos_real m), show natCast (m + 1) = natCast m + (1 : Real) from rfl]
  grind

theorem wallis_pos : ∀ k, 0 < wallis k
  | 0 => zero_lt_one
  | k + 1 => by
    have h := natCast_nonneg k
    exact mul_pos (mul_pos (mul_pos (wallis_pos k) (mul_pos (by grind) (by grind))) (inv_pos (by grind)))
      (inv_pos (by grind))

theorem log_two_mul {x : Real} (hx : 0 < x) : log (x + x) = log (1 + 1) + log x := by
  rw [show x + x = (1 + 1) * x by grind, log_mul (by grind) hx]

/-- `log(2W_{k+1}) = log(2Wₖ) + 2 log(2k + 2) − log(2k + 1) − log(2k + 3)`。 -/
theorem log_wallis_succ (k : Nat) : log ((1 + 1) * wallis (k + 1)) = log ((1 + 1) * wallis k)
    + (log (natCast k + natCast k + 1 + 1) + log (natCast k + natCast k + 1 + 1))
    - log (natCast k + natCast k + 1) - log (natCast k + natCast k + 1 + 1 + 1) := by
  have h := natCast_nonneg k
  have hw := wallis_pos k
  have a : (0 : Real) < natCast k + natCast k + 1 + 1 := by grind
  have b : (0 : Real) < natCast k + natCast k + 1 := by grind
  have c : (0 : Real) < natCast k + natCast k + 1 + 1 + 1 := by grind
  show log ((1 + 1) * (wallis k * ((natCast k + natCast k + 1 + 1) * (natCast k + natCast k + 1 + 1))
      * inv (natCast k + natCast k + 1) * inv (natCast k + natCast k + 1 + 1 + 1))) = _
  rw [show (1 + 1) * (wallis k * ((natCast k + natCast k + 1 + 1) * (natCast k + natCast k + 1 + 1))
      * inv (natCast k + natCast k + 1) * inv (natCast k + natCast k + 1 + 1 + 1))
      = ((1 + 1) * wallis k) * ((natCast k + natCast k + 1 + 1) * (natCast k + natCast k + 1 + 1))
        * inv (natCast k + natCast k + 1) * inv (natCast k + natCast k + 1 + 1 + 1) by grind]
  have p1 : 0 < (1 + 1) * wallis k := mul_pos (by grind) hw
  rw [log_mul (mul_pos (mul_pos p1 (mul_pos a a)) (inv_pos b)) (inv_pos c),
    log_mul (mul_pos p1 (mul_pos a a)) (inv_pos b), log_mul p1 (mul_pos a a), log_mul a a,
    log_inv b, log_inv c]
  grind

/-- **`log(2Wₖ) = 2 Dm k − Dm (2k) + log k − log(2k + 1)`**（`k ≥ 1`）。 -/
theorem log_wallis : ∀ j, log ((1 + 1) * wallis (j + 1))
    = (1 + 1) * Dm (j + 1) - Dm (j + 1 + (j + 1)) + log (natCast j + 1) - log (natCast j + 1 + (natCast j + 1) + 1)
  | 0 => by
    rw [log_wallis_succ]
    show log ((1 + 1) * 1) + _ - _ - _ = (1 + 1) * Dm 1 - Dm (1 + 1) + _ - _
    rw [Dm_succ 1, Dm_succ 0]
    unfold Dm
    show _ = (1 + 1) * ((1 + 1) * log (natCast 1) - (natCast 0 + natCast 0 + 1) * log (natCast 0) + (natCast 0 + natCast 0)
      + (1 + 1) - (natCast 0 + natCast 0 + 1) * (log (natCast 0 + 1) - log (natCast 0))) - _ + _ - _
    have z : natCast 0 = (0 : Real) := rfl
    have o : natCast 1 = (1 : Real) := zero_add 1
    have f0 : natCast (NumberTheory.fact 0) = (1 : Real) := o
    simp only [z, o, f0, add_zero, zero_add, log_one, mul_one] at *
    grind
  | j + 1 => by
    rw [log_wallis_succ, log_wallis j]
    have hj := natCast_nonneg j
    rw [show j + 1 + 1 + (j + 1 + 1) = (j + 1 + (j + 1)) + 1 + 1 by omega, Dm_succ (j + 1 + (j + 1) + 1),
      Dm_succ (j + 1 + (j + 1)), Dm_succ (j + 1)]
    have e1 : natCast (j + 1 + (j + 1)) = (natCast j + 1) + (natCast j + 1) := natCast_add _ _
    have e2 : natCast (j + 1) = natCast j + (1 : Real) := rfl
    rw [show natCast (j + 1 + (j + 1) + 1) = natCast (j + 1 + (j + 1)) + (1 : Real) from rfl, e1, e2]
    have l1 := log_two_mul (x := natCast j + 1) (by grind)
    have l2 := log_two_mul (x := natCast j + 1 + 1) (by grind)
    rw [show (natCast j + 1 + (natCast j + 1) : Real) = (natCast j + 1) + (natCast j + 1) from rfl] at *
    rw [show (natCast j + 1 + 1 + (natCast j + 1 + 1) : Real) = (natCast j + 1 + (natCast j + 1)) + 1 + 1 by grind] at l2
    grind

theorem two_eq : (2 : Real) = 1 + 1 := by
  show natCast 0 + 1 + 1 = 1 + 1; rw [show natCast 0 = (0 : Real) from rfl, zero_add]

/-- **Stirling 公式**：`Dₙ → log(2π)`。 -/
theorem stirling : SeqTendsTo stirD (log (pi + pi)) := by
  obtain ⟨D, hD⟩ := stirling_converges
  -- `Dm(2k)` 是 `stirD` 的子列
  have hsub : SeqTendsTo (fun n => Dm (n + 1 + (n + 1))) D := fun ε hε => by
    obtain ⟨N, hN⟩ := hD ε hε
    exact ⟨N, fun n hn => by
      have := hN (n + 1 + n) (by omega)
      rwa [stirD_eq, show n + 1 + n + 1 = n + 1 + (n + 1) by omega] at this⟩
  -- 左邊 → `log π`
  have hA : SeqTendsTo (fun n => log ((1 + 1) * wallis (n + 1))) (log pi) := by
    have hw := seq_shift tendsTo_wallis
    rw [two_eq] at hw
    exact continuousAt_seq (log_continuousAt pi_pos) hw
  -- `log(k) − log(2k + 1) → −log 2`
  have hB : SeqTendsTo (fun n => log (natCast n + 1) - log (natCast n + 1 + (natCast n + 1) + 1)) (-log (1 + 1)) := by
    have e : ∀ n : Nat, log (natCast n + 1) - log (natCast n + 1 + (natCast n + 1) + 1)
        = -log ((1 + 1) + inv (natCast n + 1)) := fun n => by
      have hm := natCast_succ_pos n
      have im : (natCast n + 1) * inv (natCast n + 1) = 1 := mul_inv_cancel _ (fun e => hm.2 e.symm)
      have : natCast n + 1 + (natCast n + 1) + 1 = (natCast n + 1) * ((1 + 1) + inv (natCast n + 1)) := by grind
      rw [this, log_mul hm (by have := inv_pos hm; grind)]; grind
    have h2 : SeqTendsTo (fun n => (1 + 1) + inv (natCast n + 1)) (1 + 1) := by
      have := seq_add (seq_const (1 + 1 : Real)) seq_inv_nat; rwa [add_zero] at this
    have h3 := seq_neg (continuousAt_seq (log_continuousAt (by grind : (0 : Real) < 1 + 1)) h2)
    exact (funext e : (fun n => _) = _) ▸ h3
  have hR := seq_add (seq_add (seq_const_mul (1 + 1) hD) (seq_neg hsub)) hB
  have hEq : (fun n => log ((1 + 1) * wallis (n + 1)))
      = fun n => (1 + 1) * stirD n + -Dm (n + 1 + (n + 1))
        + (log (natCast n + 1) - log (natCast n + 1 + (natCast n + 1) + 1)) := funext fun n => by
    rw [log_wallis n, stirD_eq]; grind
  rw [hEq] at hA
  have hu := seq_unique hA hR
  rw [log_two_mul pi_pos]; grind

/-- **Stirling 公式**（指數形式）：`(m!)² e^{2m} / m^{2m+1} = e^{Dₙ} → 2π`。 -/
theorem stirling_exp : SeqTendsTo (fun n => exp (stirD n)) (pi + pi) := by
  have := continuousAt_seq (continuousAt_of_deriv (deriv_exp (log (pi + pi)))) stirling
  rwa [exp_log (by have := pi_pos; grind)] at this

end Log

end Minilib
