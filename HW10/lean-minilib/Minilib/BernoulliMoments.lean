/-
# Minilib.BernoulliMoments

**二項分布的動差**。**本層零公理**，依賴 `BernoulliProc`。

- `E n g = Σ_{k≤n} g(k) P(Sₙ = k)`（離散期望）。
- **`E_succ`**：`E (n+1) g = E n (k ↦ (1 − p) g(k) + p g(k + 1))`（第 `n + 1` 次試驗獨立）。
- 線性、`E 1 = 1`；**均值** `E(Sₙ − np) = 0`、**變異數** `E(Sₙ − np)² = np(1 − p)`、
  **四階中心動差** `E(Sₙ − np)⁴ ≤ 3n²`。
-/

import Minilib.BernoulliProc

set_option autoImplicit false

namespace Minilib

namespace MeasureTheory

open Set LinearOrderedField Ring CommRing Field Real Series

variable {α : Type}

namespace BernoulliProc

variable {M : SigmaAlgebra α} {m : FiniteMeasure M} (B : BernoulliProc m)

/-- `P(Sₙ = k)`。 -/
noncomputable def P (n k : Nat) : Real := m.μ (B.Sev n k)

theorem P_succ_zero (n : Nat) : B.P (n + 1) 0 = B.P n 0 * (1 - B.p) := by
  unfold P; rw [Sev_succ_zero, B.indep_diff n (B.Sev_meas n 0) (B.Sev_determined n 0)]

theorem P_succ_succ (n k : Nat) : B.P (n + 1) (k + 1) = B.P n (k + 1) * (1 - B.p) + B.P n k * B.p := by
  unfold P
  rw [Sev_succ_succ, m.add_disjoint (M.diff_meas (B.Sev_meas n (k + 1)) (B.meas n))
    (M.inter_meas (B.Sev_meas n k) (B.meas n)) (fun a h1 h2 => h1.2 h2.2),
    B.indep_diff n (B.Sev_meas n (k + 1)) (B.Sev_determined n (k + 1)),
    B.indep n _ (B.Sev_meas n k) (B.Sev_determined n k)]

theorem P_gt (n : Nat) : B.P n (n + 1) = 0 := by
  unfold P; rw [B.prob_Sev, Binomial.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
  show (0 : Real) * _ * _ = 0; rw [zero_mul, zero_mul]

/-- **離散期望** `E g(Sₙ)`。 -/
noncomputable def E (n : Nat) (g : Nat → Real) : Real := partialSum (fun k => g k * B.P n k) (n + 1)

theorem partialSum_shift (u : Nat → Real) : ∀ n, partialSum u (n + 1) = u 0 + partialSum (fun k => u (k + 1)) n
  | 0 => by show (0 : Real) + u 0 = u 0 + 0; grind
  | n + 1 => by
    show partialSum u (n + 1) + u (n + 1) = u 0 + (partialSum (fun k => u (k + 1)) n + u (n + 1))
    rw [partialSum_shift u n]; grind

/-- **遞迴** `E (n+1) g = E n ((1 − p) g + p g(· + 1))`。 -/
theorem E_succ (n : Nat) (g : Nat → Real) :
    B.E (n + 1) g = B.E n (fun k => (1 - B.p) * g k + B.p * g (k + 1)) := by
  unfold E
  rw [partialSum_shift, B.P_succ_zero]
  have h1 : partialSum (fun k => g (k + 1) * B.P (n + 1) (k + 1)) (n + 1)
      = (1 - B.p) * partialSum (fun k => g (k + 1) * B.P n (k + 1)) (n + 1)
        + B.p * partialSum (fun k => g (k + 1) * B.P n k) (n + 1) := by
    rw [← partialSum_const_mul, ← partialSum_const_mul, ← partialSum_add]
    congr 1; funext k; rw [B.P_succ_succ]; grind
  have h2 : g 0 * B.P n 0 + partialSum (fun k => g (k + 1) * B.P n (k + 1)) (n + 1)
      = partialSum (fun k => g k * B.P n k) (n + 1) := by
    rw [← partialSum_shift (fun k => g k * B.P n k) (n + 1)]
    show partialSum (fun k => g k * B.P n k) (n + 1) + g (n + 1) * B.P n (n + 1) = _
    rw [B.P_gt, mul_zero, add_zero]
  have h3 : partialSum (fun k => ((1 - B.p) * g k + B.p * g (k + 1)) * B.P n k) (n + 1)
      = (1 - B.p) * partialSum (fun k => g k * B.P n k) (n + 1)
        + B.p * partialSum (fun k => g (k + 1) * B.P n k) (n + 1) := by
    rw [← partialSum_const_mul, ← partialSum_const_mul, ← partialSum_add]
    congr 1; funext k; grind
  rw [h1, h3, ← h2]; grind

theorem E_add (n : Nat) (f g : Nat → Real) : B.E n (fun k => f k + g k) = B.E n f + B.E n g := by
  unfold E; rw [← partialSum_add]; congr 1; funext k; grind

theorem E_smul (n : Nat) (c : Real) (f : Nat → Real) : B.E n (fun k => c * f k) = c * B.E n f := by
  unfold E; rw [← partialSum_const_mul]; congr 1; funext k; grind

theorem E_congr (n : Nat) {f g : Nat → Real} (h : ∀ k, f k = g k) : B.E n f = B.E n g := by
  have : f = g := funext h; rw [this]

/-- `E 1 = 1`（機率總和為 1）。 -/
theorem E_one : ∀ n, B.E n (fun _ => 1) = 1
  | 0 => by
    unfold E P; show (0 : Real) + 1 * m.μ (B.Sev 0 0) = 1; rw [B.Sev_zero_zero, B.isProb]; grind
  | n + 1 => by rw [B.E_succ, B.E_congr n (g := fun _ => 1) (fun k => by grind), E_one n]

theorem E_const (n : Nat) (c : Real) : B.E n (fun _ => c) = c := by
  have := B.E_smul n c (fun _ => 1); rw [B.E_one, mul_one] at this
  rw [← this]; exact B.E_congr n fun k => by grind

/-- **均值**：`E(Sₙ − np) = 0`。 -/
theorem E_dev : ∀ n, B.E n (fun k => natCast k - natCast n * B.p) = 0
  | 0 => by
    unfold E P; show (0 : Real) + (natCast 0 - natCast 0 * B.p) * _ = 0
    rw [show natCast 0 = (0 : Real) from rfl]; grind
  | n + 1 => by
    rw [B.E_succ, B.E_congr n (g := fun k => natCast k - natCast n * B.p) (fun k => by
      show (1 - B.p) * (natCast k - (natCast n + 1) * B.p) + B.p * ((natCast k + 1) - (natCast n + 1) * B.p) = _
      grind), E_dev n]

/-- **變異數** `E(Sₙ − np)² = np(1 − p)`。 -/
theorem E_dev_sq : ∀ n, B.E n (fun k => (natCast k - natCast n * B.p) * (natCast k - natCast n * B.p))
    = natCast n * (B.p * (1 - B.p))
  | 0 => by
    unfold E P; show (0 : Real) + (natCast 0 - natCast 0 * B.p) * _ * _ = natCast 0 * _
    rw [show natCast 0 = (0 : Real) from rfl]; grind
  | n + 1 => by
    rw [B.E_succ]
    rw [B.E_congr n (g := fun k => (natCast k - natCast n * B.p) * (natCast k - natCast n * B.p)
        + B.p * (1 - B.p)) (fun k => by
      show (1 - B.p) * ((natCast k - (natCast n + 1) * B.p) * (natCast k - (natCast n + 1) * B.p))
        + B.p * (((natCast k + 1) - (natCast n + 1) * B.p) * ((natCast k + 1) - (natCast n + 1) * B.p)) = _
      grind), B.E_add, E_dev_sq n, B.E_const]
    show _ = (natCast n + 1) * _; grind

theorem p_nonneg : 0 ≤ B.p := by rw [← B.prob 0]; exact m.nonneg _ (B.meas 0)

theorem p_le_one : B.p ≤ 1 := by rw [← B.prob 0, ← B.isProb]; exact m.le_univ (B.meas 0)

/-- 偏差 `k − np`。 -/
noncomputable def dev (n k : Nat) : Real := natCast k - natCast n * B.p

/-- **四階中心動差的遞迴**。 -/
theorem E_dev4_succ (n : Nat) :
    B.E (n + 1) (fun k => B.dev (n + 1) k * B.dev (n + 1) k * B.dev (n + 1) k * B.dev (n + 1) k)
      = B.E n (fun k => B.dev n k * B.dev n k * B.dev n k * B.dev n k)
        + (6 * B.p * (1 - B.p)) * (natCast n * (B.p * (1 - B.p)))
        + B.p * (1 - B.p) * (B.p * B.p * B.p + (1 - B.p) * (1 - B.p) * (1 - B.p)) := by
  rw [B.E_succ]
  have h := B.E_congr n (f := fun k => (1 - B.p) * (B.dev (n + 1) k * B.dev (n + 1) k * B.dev (n + 1) k * B.dev (n + 1) k)
      + B.p * (B.dev (n + 1) (k + 1) * B.dev (n + 1) (k + 1) * B.dev (n + 1) (k + 1) * B.dev (n + 1) (k + 1)))
    (g := fun k => (B.dev n k * B.dev n k * B.dev n k * B.dev n k
      + (6 * B.p * (1 - B.p)) * (B.dev n k * B.dev n k))
      + ((4 * B.p * (1 - B.p) * ((1 - B.p) - B.p)) * B.dev n k
      + B.p * (1 - B.p) * (B.p * B.p * B.p + (1 - B.p) * (1 - B.p) * (1 - B.p)))) (fun k => by
    unfold dev; show _ = _
    show (1 - B.p) * ((natCast k - (natCast n + 1) * B.p) * (natCast k - (natCast n + 1) * B.p)
        * (natCast k - (natCast n + 1) * B.p) * (natCast k - (natCast n + 1) * B.p))
      + B.p * (((natCast k + 1) - (natCast n + 1) * B.p) * ((natCast k + 1) - (natCast n + 1) * B.p)
        * ((natCast k + 1) - (natCast n + 1) * B.p) * ((natCast k + 1) - (natCast n + 1) * B.p)) = _
    grind)
  rw [h, B.E_add, B.E_add, B.E_add, B.E_smul, B.E_smul, B.E_const]
  have h1 := B.E_dev n; have h2 := B.E_dev_sq n
  unfold dev
  rw [h1, h2]; grind

/-- **`E(Sₙ − np)⁴ ≤ 3n²`**。 -/
theorem E_dev4_le : ∀ n, B.E n (fun k => B.dev n k * B.dev n k * B.dev n k * B.dev n k)
    ≤ 3 * (natCast n * natCast n)
  | 0 => by
    unfold E dev P; show (0 : Real) + (natCast 0 - natCast 0 * B.p) * _ * _ * _ * _ ≤ 3 * (natCast 0 * natCast 0)
    rw [show natCast 0 = (0 : Real) from rfl]; grind
  | n + 1 => by
    rw [B.E_dev4_succ, show natCast (n + 1) = natCast n + (1 : Real) from rfl]
    have ih := E_dev4_le n
    have hp0 := B.p_nonneg; have hp1 := B.p_le_one
    have hn := natCast_nonneg n
    obtain ⟨X, hX⟩ : ∃ X, X = B.p * (1 - B.p) := ⟨_, rfl⟩
    have hX0 : 0 ≤ X := by rw [hX]; exact mul_nonneg hp0 (by grind)
    have hX1 : X ≤ 1 := by
      rw [hX]; have := mul_le_mul_right hp1 (show 0 ≤ 1 - B.p by grind); grind
    have hXX : X * X ≤ 1 := by have := mul_le_mul_right hX1 hX0; grind
    have hc1 : B.p * B.p * B.p ≤ B.p := by
      have a := mul_le_mul_right hp1 hp0; have b := mul_le_mul_right a hp0; grind
    have hc2 : (1 - B.p) * (1 - B.p) * (1 - B.p) ≤ 1 - B.p := by
      have h0 : 0 ≤ 1 - B.p := by grind
      have h1 : 1 - B.p ≤ 1 := by grind
      have a := mul_le_mul_right h1 h0; have b := mul_le_mul_right a h0; grind
    have hc : B.p * B.p * B.p + (1 - B.p) * (1 - B.p) * (1 - B.p) ≤ 1 := by grind
    have hc0 : 0 ≤ B.p * B.p * B.p + (1 - B.p) * (1 - B.p) * (1 - B.p) := by
      have := mul_nonneg (mul_nonneg hp0 hp0) hp0
      have := mul_nonneg (mul_nonneg (show 0 ≤ 1 - B.p by grind) (show 0 ≤ 1 - B.p by grind)) (show 0 ≤ 1 - B.p by grind)
      grind
    have t1 : (6 * B.p * (1 - B.p)) * (natCast n * (B.p * (1 - B.p))) = 6 * (natCast n * (X * X)) := by
      rw [hX]; grind
    have t2 := mul_le_mul_right hXX hn
    have t3 : B.p * (1 - B.p) * (B.p * B.p * B.p + (1 - B.p) * (1 - B.p) * (1 - B.p)) ≤ 1 := by
      rw [← hX]; have := mul_le_mul_right hX1 hc0; have := mul_le_mul_right hc hX0; grind
    rw [t1]; grind

end BernoulliProc

end MeasureTheory

end Minilib
