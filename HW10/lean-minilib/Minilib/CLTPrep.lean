/-
# Minilib.CLTPrep

中央極限定理的準備：把二項機率寫成 **`P(Sₙ = k) = h·φ(xₖ)·e^{η/2}`**，
`σ = √(npq)`、`h = 1/σ`、`xₖ = (k − np)/σ`、`φ(x) = e^{−x²/2}/√(2π)`，`η` 為局部極限定理的誤差。
**本層零公理**（用到完備性），依賴 `LocalLimit`、`Sqrt`。
-/

import Minilib.LocalLimit
import Minilib.Sqrt
import Minilib.LatticeRiemann
import Minilib.GroupOrder
import Minilib.DoubleSeries

set_option autoImplicit false

namespace Minilib

namespace Log

open LinearOrderedField Ring CommRing Field Real RealAnalysis Series Exp Trig

/-- 標準常態密度 `φ(x) = e^{−x²/2}/√(2π)`。 -/
noncomputable def phi (x : Real) : Real := exp (-(x * x) * inv (1 + 1)) * inv (Real.sqrt (pi + pi))

theorem phi_pos (x : Real) : 0 < phi x := by
  have h2 : 0 < Real.sqrt (pi + pi) := sqrt_pos_of (by have := pi_pos; grind)
  exact mul_pos (exp_pos _) (inv_pos h2)
where
  sqrt_pos_of {X : Real} (hX : 0 < X) : 0 < Real.sqrt X := by
    have h0 := Real.sqrt_nonneg X
    refine ⟨h0, fun e => ?_⟩
    have := Real.mul_self_sqrt (le_of_lt hX); rw [← e, zero_mul] at this; exact hX.2 this

theorem log_sqrt {X : Real} (hX : 0 < X) : log (Real.sqrt X) + log (Real.sqrt X) = log X := by
  have hs := phi_pos.sqrt_pos_of hX
  rw [← log_mul hs hs, Real.mul_self_sqrt (le_of_lt hX)]

theorem two_inv_half (y : Real) : y * inv (1 + 1) + y * inv (1 + 1) = y := by
  have h2 : (0 : Real) < 1 + 1 := by grind
  have := mul_inv_cancel (1 + 1 : Real) (fun e => h2.2 e.symm)
  have e : y * inv (1 + 1) + y * inv (1 + 1) = y * ((1 + 1) * inv (1 + 1)) := by grind
  rw [e, this, mul_one]

/-- **`P = h·φ(x)·e^{η/2}`**：`η = 2 log P + log(2π) + log N + log p + log q + x²` 時的恆等式。 -/
theorem binom_eq_phi {P N p q x : Real} (hP : 0 < P) (hN : 0 < N) (hp : 0 < p) (hq : 0 < q) :
    P = inv (Real.sqrt (N * p * q)) * phi x
      * exp (((1 + 1) * log P + log (pi + pi) + log N + log p + log q + x * x) * inv (1 + 1)) := by
  have hpi : 0 < pi + pi := by have := pi_pos; grind
  have hNpq : 0 < N * p * q := mul_pos (mul_pos hN hp) hq
  have s1 := phi_pos.sqrt_pos_of hNpq
  have s2 := phi_pos.sqrt_pos_of hpi
  have l1 := log_sqrt hNpq; have l2 := log_sqrt hpi
  have lN : log (N * p * q) = log N + log p + log q := by rw [log_mul (mul_pos hN hp) hq, log_mul hN hp]
  have hR : 0 < inv (Real.sqrt (N * p * q)) * phi x
      * exp (((1 + 1) * log P + log (pi + pi) + log N + log p + log q + x * x) * inv (1 + 1)) :=
    mul_pos (mul_pos (inv_pos s1) (phi_pos x)) (exp_pos _)
  have key : log P = log (inv (Real.sqrt (N * p * q)) * phi x
      * exp (((1 + 1) * log P + log (pi + pi) + log N + log p + log q + x * x) * inv (1 + 1))) := by
    unfold phi
    rw [log_mul (mul_pos (inv_pos s1) (mul_pos (exp_pos _) (inv_pos s2))) (exp_pos _),
      log_mul (inv_pos s1) (mul_pos (exp_pos _) (inv_pos s2)), log_mul (exp_pos _) (inv_pos s2),
      log_inv s1, log_inv s2, log_exp, log_exp]
    have h1 := two_inv_half (log (Real.sqrt (N * p * q)))
    have h3 := two_inv_half ((1 + 1) * log P + log (pi + pi) + log N + log p + log q + x * x)
    have h4 := two_inv_half (-(x * x))
    grind
  have := congrArg exp key
  rw [exp_log hP, exp_log hR] at this
  exact this

/-- `d(d/(Np) + d/(Nq)) = x²`（`x = d/√(Npq)`，`p + q = 1`）。 -/
theorem llt_xsq {N p d : Real} (hN : 0 < N) (hp : 0 < p) (hq : 0 < 1 - p) :
    d * (d * inv (N * p) + d * inv (N * (1 - p)))
      = (d * inv (Real.sqrt (N * p * (1 - p)))) * (d * inv (Real.sqrt (N * p * (1 - p)))) := by
  have hNpq : 0 < N * p * (1 - p) := mul_pos (mul_pos hN hp) hq
  have s1 := phi_pos.sqrt_pos_of hNpq
  have ss := Real.mul_self_sqrt (le_of_lt hNpq)
  generalize Real.sqrt (N * p * (1 - p)) = σ at s1 ss ⊢
  have i1 : inv σ * inv σ = inv (N * p * (1 - p)) := by
    apply eq_inv_of_mul hNpq
    rw [← ss]
    have : inv σ * inv σ * (σ * σ) = (σ * inv σ) * (σ * inv σ) := by grind
    rw [this, mul_inv_cancel _ (fun e => s1.2 e.symm), one_mul]
  have iP := mul_inv_cancel (N * p * (1 - p)) (fun e => hNpq.2 e.symm)
  have a1 : inv (N * p) = (1 - p) * inv (N * p * (1 - p)) := by
    symm; apply eq_inv_of_mul (mul_pos hN hp); rw [← iP]; grind
  have a2 : inv (N * (1 - p)) = p * inv (N * p * (1 - p)) := by
    symm; apply eq_inv_of_mul (mul_pos hN hq); rw [← iP]; grind
  rw [a1, a2]
  have : d * inv σ * (d * inv σ) = d * d * (inv σ * inv σ) := by grind
  rw [this, i1]; grind

attribute [local instance] Classical.propDecidable

theorem lin_mono {c h : Real} (hh : 0 ≤ h) {k l : Nat} (hkl : k ≤ l) : c + natCast k * h ≤ c + natCast l * h := by
  have := mul_le_mul_right (natCast_le_natCast hkl) hh; grind

/-- **格點區塊**：`xₖ = c + kh` 中落在 `(a, b]` 的 `k` 恰為一段連續的 `k₀, …, k₀ + m`。 -/
theorem lattice_block {c h a b : Real} (hh : 0 < h) (hab : h ≤ b - a) {n : Nat} (h0 : c ≤ a)
    (hn : b < c + natCast n * h) :
    ∃ k0 m, k0 + m + 1 ≤ n ∧ a < Integral.lat c h k0 0 ∧ Integral.lat c h k0 0 ≤ a + h ∧
      Integral.lat c h k0 m ≤ b ∧ b < Integral.lat c h k0 (m + 1) ∧
      ∀ k, (a < c + natCast k * h ∧ c + natCast k * h ≤ b) ↔ (k0 ≤ k ∧ k ≤ k0 + m) := by
  have hh0 := le_of_lt hh
  obtain ⟨k0, hk0, hk0min⟩ := FiniteGroup.exists_least (P := fun k => a < c + natCast k * h) n (by grind)
  obtain ⟨j1, hj1, hj1min⟩ := FiniteGroup.exists_least (P := fun k => b < c + natCast k * h) n hn
  have hk0pos : k0 ≠ 0 := by
    intro e; rw [e] at hk0
    have : c + natCast 0 * h = c := by rw [show natCast 0 = (0 : Real) from rfl, zero_mul, add_zero]
    grind
  obtain ⟨k1, rfl⟩ : ∃ k1, k0 = k1 + 1 := ⟨k0 - 1, by omega⟩
  have hprev : c + natCast k1 * h ≤ a := Classical.byContradiction fun h' => hk0min k1 (by omega) (lt_of_not_ge h')
  have hx0 : c + natCast (k1 + 1) * h = c + natCast k1 * h + h := by
    rw [show natCast (k1 + 1) = natCast k1 + (1 : Real) from rfl]; grind
  have hj1n : j1 ≤ n := Classical.byContradiction fun h' => hj1min n (by omega) hn
  have hkj : k1 + 1 < j1 := Classical.byContradiction fun h' => by
    have := lin_mono (c := c) hh0 (show j1 ≤ k1 + 1 by omega); grind
  obtain ⟨m, hm⟩ : ∃ m, j1 = k1 + 1 + m + 1 := ⟨j1 - (k1 + 1) - 1, by omega⟩
  have hlat : ∀ i, Integral.lat c h (k1 + 1) i = c + natCast (k1 + 1 + i) * h := fun i => rfl
  refine ⟨k1 + 1, m, by omega, ?_, ?_, ?_, ?_, fun k => ⟨fun ⟨h1, h2⟩ => ⟨?_, ?_⟩, fun ⟨h1, h2⟩ => ⟨?_, ?_⟩⟩⟩
  · rw [hlat, Nat.add_zero]; exact hk0
  · rw [hlat, Nat.add_zero, hx0]; grind
  · rw [hlat]; exact Classical.byContradiction fun h' => hj1min (k1 + 1 + m) (by omega) (lt_of_not_ge h')
  · rw [hlat, show k1 + 1 + (m + 1) = j1 by omega]; exact hj1
  · exact Classical.byContradiction fun h' => hk0min k (by omega) h1
  · exact Classical.byContradiction fun h' => by
      have := lin_mono (c := c) hh0 (show j1 ≤ k by omega); grind
  · have := lin_mono (c := c) hh0 h1; grind
  · exact Classical.byContradiction fun h' => hj1min k (by omega) (lt_of_not_ge h')

theorem zero_sum : ∀ n, partialSum (fun _ => (0 : Real)) n = 0
  | 0 => rfl
  | n + 1 => by show partialSum (fun _ => (0 : Real)) n + 0 = 0; rw [zero_sum n, add_zero]

/-- 指標和化為區塊和。 -/
theorem indicator_sum {cond : Nat → Prop} {g : Nat → Real} {k0 m n : Nat}
    (hchar : ∀ k, cond k ↔ (k0 ≤ k ∧ k ≤ k0 + m)) (hle : k0 + m + 1 ≤ n) :
    partialSum (fun k => (if cond k then 1 else 0) * g k) (n + 1) = partialSum (fun i => g (k0 + i)) (m + 1) := by
  obtain ⟨r, hr⟩ : ∃ r, n + 1 = k0 + ((m + 1) + r) := ⟨n + 1 - (k0 + (m + 1)), by omega⟩
  rw [hr, partialSum_split, partialSum_split]
  have z1 : partialSum (fun k => (if cond k then 1 else 0) * g k) k0 = 0 := by
    rw [partialSum_congr' (v := fun _ => 0) fun k hk => by
      rw [ite_eq_right (fun h => by have := (hchar k).mp h; omega), zero_mul]]
    exact zero_sum k0
  have z2 : partialSum (fun i => (if cond (k0 + (m + 1) + i) then 1 else 0) * g (k0 + (m + 1) + i)) r = 0 := by
    rw [partialSum_congr' (v := fun _ => 0) fun k hk => by
      rw [ite_eq_right (fun h => by have := (hchar _).mp h; omega), zero_mul]]
    exact zero_sum r
  have mid : partialSum (fun i => (if cond (k0 + i) then 1 else 0) * g (k0 + i)) (m + 1)
      = partialSum (fun i => g (k0 + i)) (m + 1) :=
    partialSum_congr' fun i hi => by rw [ite_eq_left ((hchar _).mpr ⟨by omega, by omega⟩), one_mul]
  rw [show (fun i => (fun k => (if cond k then 1 else 0) * g k) (k0 + i)) = fun i => (if cond (k0 + i) then 1 else 0) * g (k0 + i) from rfl]
  have z2' : partialSum (fun i => (if cond (k0 + (m + 1 + i)) then 1 else 0) * g (k0 + (m + 1 + i))) r = 0 := by
    have : (fun i => (if cond (k0 + (m + 1 + i)) then 1 else 0) * g (k0 + (m + 1 + i)))
        = fun i => (if cond (k0 + (m + 1) + i) then 1 else 0) * g (k0 + (m + 1) + i) := by
      funext i; rw [show k0 + (m + 1 + i) = k0 + (m + 1) + i by omega]
    rw [this, z2]
  rw [z1, mid, z2', zero_add, add_zero]

end Log

end Minilib
