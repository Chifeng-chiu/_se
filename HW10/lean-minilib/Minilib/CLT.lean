/-
# Minilib.CLT

**中央極限定理**（de Moivre–Laplace）：Bernoulli 過程（`0 < p < 1`），`σₙ = √(npq)`，
**`P(a < (Sₙ − np)/σₙ ≤ b) → ∫ₐᵇ φ`**，`φ(x) = e^{−x²/2}/√(2π)`。
**本層零公理**（用到完備性），依賴 `CLTPrep`、`BernoulliMarkov`。

1. 事件機率 = 格點區塊上的和 `Σᵢ P(Sₙ = k₀ + i)`（`lattice_block`、`indicator_sum`）。
2. 每項 `= h φ(yᵢ) e^{ηᵢ/2}`，`|ηᵢ|` 由局部極限定理一致地小。
3. `Σ h φ(yᵢ) → ∫ₐᵇ φ`（`lattice_riemann`），`|e^{η/2} − 1|` 小。
-/

import Minilib.CLTPrep
import Minilib.BernoulliMarkov

set_option autoImplicit false

namespace Minilib

namespace MeasureTheory

open Set LinearOrderedField Ring CommRing Field Real RealAnalysis Series Exp Trig Log Integral

attribute [local instance] Classical.propDecidable

variable {α : Type}

namespace BernoulliProc

variable {M : SigmaAlgebra α} {m : FiniteMeasure M} (B : BernoulliProc m)

/-- 標準化 `xₙₖ = (k − np)/√(npq)`。 -/
noncomputable def xnk (n k : Nat) : Real := (natCast k - natCast n * B.p) * inv (Real.sqrt (natCast n * B.p * (1 - B.p)))

theorem xnk_lin (n k : Nat) : B.xnk n k = -(natCast n * B.p) * inv (Real.sqrt (natCast n * B.p * (1 - B.p)))
    + natCast k * inv (Real.sqrt (natCast n * B.p * (1 - B.p))) := by unfold xnk; grind

/-- **步驟 1**：事件機率 = 區塊和。 -/
theorem clt_block {a b : Real} {n : Nat}
    (hh : 0 < inv (Real.sqrt (natCast n * B.p * (1 - B.p))))
    (hab : inv (Real.sqrt (natCast n * B.p * (1 - B.p))) ≤ b - a)
    (h0 : -(natCast n * B.p) * inv (Real.sqrt (natCast n * B.p * (1 - B.p))) ≤ a)
    (hn : b < -(natCast n * B.p) * inv (Real.sqrt (natCast n * B.p * (1 - B.p)))
      + natCast n * inv (Real.sqrt (natCast n * B.p * (1 - B.p)))) :
    ∃ k0 mm, k0 + mm + 1 ≤ n ∧
      a < Integral.lat (-(natCast n * B.p) * inv (Real.sqrt (natCast n * B.p * (1 - B.p))))
        (inv (Real.sqrt (natCast n * B.p * (1 - B.p)))) k0 0 ∧
      Integral.lat (-(natCast n * B.p) * inv (Real.sqrt (natCast n * B.p * (1 - B.p))))
        (inv (Real.sqrt (natCast n * B.p * (1 - B.p)))) k0 0 ≤ a + inv (Real.sqrt (natCast n * B.p * (1 - B.p))) ∧
      Integral.lat (-(natCast n * B.p) * inv (Real.sqrt (natCast n * B.p * (1 - B.p))))
        (inv (Real.sqrt (natCast n * B.p * (1 - B.p)))) k0 mm ≤ b ∧
      b < Integral.lat (-(natCast n * B.p) * inv (Real.sqrt (natCast n * B.p * (1 - B.p))))
        (inv (Real.sqrt (natCast n * B.p * (1 - B.p)))) k0 (mm + 1) ∧
      (∀ i, i < mm + 1 → a < B.xnk n (k0 + i) ∧ B.xnk n (k0 + i) ≤ b) ∧
      m.μ (B.Ev n fun k => a < B.xnk n k ∧ B.xnk n k ≤ b)
        = partialSum (fun i => binomP B.p n (k0 + i)) (mm + 1) := by
  obtain ⟨k0, mm, hle, h1, h2, h3, h4, hchar⟩ := lattice_block hh hab h0 hn
  refine ⟨k0, mm, hle, h1, h2, h3, h4, fun i hi => ?_, ?_⟩
  · rw [B.xnk_lin]; exact (hchar (k0 + i)).mpr ⟨by omega, by omega⟩
  · rw [B.prob_Ev]
    unfold E
    obtain ⟨c2, hc2⟩ : ∃ c2 : Nat → Prop, c2 = fun k =>
        a < -(natCast n * B.p) * inv (Real.sqrt (natCast n * B.p * (1 - B.p)))
          + natCast k * inv (Real.sqrt (natCast n * B.p * (1 - B.p))) ∧
        -(natCast n * B.p) * inv (Real.sqrt (natCast n * B.p * (1 - B.p)))
          + natCast k * inv (Real.sqrt (natCast n * B.p * (1 - B.p))) ≤ b := ⟨_, rfl⟩
    have hchar2 : ∀ k, c2 k ↔ (k0 ≤ k ∧ k ≤ k0 + mm) := fun k => by rw [hc2]; exact hchar k
    rw [← indicator_sum hchar2 hle]
    refine partialSum_congr' fun k _ => ?_
    unfold P binomP; rw [B.prob_Sev]
    by_cases hk : c2 k
    · have hk' : a < B.xnk n k ∧ B.xnk n k ≤ b := by rw [B.xnk_lin]; rw [hc2] at hk; exact hk
      simp [hk, hk'.1, hk'.2]
    · have hk' : ¬ (a < B.xnk n k ∧ B.xnk n k ≤ b) := by rw [B.xnk_lin]; rw [hc2] at hk; exact hk
      simp only [hk, hk', ite_false]

end BernoulliProc

theorem phi_continuous (x : Real) : ContinuousAt phi x := by
  unfold phi
  have hg : HasDerivAt (fun t => -(t * t) * inv (1 + 1 : Real)) x (-(1 * x + x * 1) * inv (1 + 1) + -(x * x) * 0) :=
    deriv_mul (deriv_neg (deriv_mul (deriv_id x) (deriv_id x))) (deriv_const _ x)
  have := deriv_mul (deriv_comp (g := exp) hg (deriv_exp _)) (deriv_const (inv (Real.sqrt (pi + pi))) x)
  exact continuousAt_of_deriv this

/-- `tᵢ ≥ 0`、`|eᵢ − 1| ≤ ρ` ⇒ `|Σ tᵢeᵢ − Σ tᵢ| ≤ ρ Σ tᵢ`（兩側形式）。 -/
theorem sum_mult_close {t e : Nat → Real} {ρ : Real} : ∀ n, (∀ i, i < n → 0 ≤ t i) →
    (∀ i, i < n → -ρ ≤ e i - 1 ∧ e i - 1 ≤ ρ) →
    -(ρ * partialSum t n) ≤ partialSum (fun i => t i * e i) n - partialSum t n ∧
      partialSum (fun i => t i * e i) n - partialSum t n ≤ ρ * partialSum t n
  | 0, _, _ => by show -(ρ * 0) ≤ (0 : Real) - 0 ∧ (0 : Real) - 0 ≤ ρ * 0; constructor <;> grind
  | n + 1, ht, he => by
    have ih := sum_mult_close n (fun i hi => ht i (by omega)) (fun i hi => he i (by omega))
    have h1 := mul_le_mul_right (he n (by omega)).2 (ht n (by omega))
    have h2 := mul_le_mul_right (he n (by omega)).1 (ht n (by omega))
    show -(ρ * (partialSum t n + t n)) ≤ (partialSum (fun i => t i * e i) n + t n * e n) - (partialSum t n + t n)
      ∧ (partialSum (fun i => t i * e i) n + t n * e n) - (partialSum t n + t n) ≤ ρ * (partialSum t n + t n)
    constructor <;> grind

/-- `x, y ≥ 0`、`y² ≤ x²` ⇒ `y ≤ x`。 -/
theorem le_of_sq_le {x y : Real} (hx : 0 ≤ x) (_hy : 0 ≤ y) (h : y * y ≤ x * x) : y ≤ x := by
  refine Classical.byContradiction fun hc => ?_
  have hl : x < y := lt_of_not_ge hc
  have := mul_lt_mul_right hl (lt_of_le_of_lt hx hl)
  have := mul_le_mul_right (le_of_lt hl) hx
  grind

/-- `x, y ≥ 0`、`y² < x²` ⇒ `y < x`。 -/
theorem lt_of_sq_lt {x y : Real} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : y * y < x * x) : y < x := by
  refine Classical.byContradiction fun hc => ?_
  have hl : x ≤ y := Classical.byContradiction fun h' => hc (lt_of_not_ge h')
  have a := mul_le_mul_right hl hx
  have b := mul_le_mul_right hl hy
  grind

theorem binomP_pos {p : Real} (hp : 0 < p) (hq : 0 < 1 - p) {n k : Nat} (hk : k ≤ n) : 0 < binomP p n k := by
  unfold binomP
  have hc := choose_mul_fact n k hk
  have hC : (0 : Real) < natCast (Binomial.choose n k) := by
    refine natCast_pos _ (Nat.pos_of_ne_zero fun e => ?_)
    rw [e] at hc; have := NumberTheory.fact_pos n; simp at hc; omega
  exact mul_pos (mul_pos hC (two_log_binom.npow_pos' hp k)) (two_log_binom.npow_pos' hq (n - k))

theorem final_eps {X ρ Φ ε2 ε : Real} (key : X ≤ ρ * (Φ + ε2) + ε2) (h1 : ρ * (Φ + ε2) ≤ ρ * (Φ + 1))
    (h2 : ρ * (Φ + 1) * 4 = ε) (h3 : ε2 ≤ ε * inv 4) (h4 : (4 : Real) * inv 4 = 1) (hε : 0 < ε) : X < ε := by
  have : ε * inv 4 * 4 = ε := by rw [mul_assoc, CommRing.mul_comm (inv 4), h4, mul_one]
  grind

/-- `n` 夠大時的三個條件（`σ = √(npq)`）。 -/
theorem clt_thresholds {N p a b t : Real} (hN : 0 < N) (hp : 0 < p) (hq : 0 < 1 - p) (ht : 0 < t)
    (h1 : inv t * inv t * inv (p * (1 - p)) ≤ N) (h2 : a * a * (1 - p) * inv p ≤ N)
    (h3 : b * b * p * inv (1 - p) < N) :
    inv (Real.sqrt (N * p * (1 - p))) ≤ t ∧ -(N * p) * inv (Real.sqrt (N * p * (1 - p))) ≤ a ∧
      b < -(N * p) * inv (Real.sqrt (N * p * (1 - p))) + N * inv (Real.sqrt (N * p * (1 - p))) := by
  have hNpq : 0 < N * p * (1 - p) := mul_pos (mul_pos hN hp) hq
  have hσσ := Real.mul_self_sqrt (le_of_lt hNpq)
  have hσ0 := phi_pos.sqrt_pos_of hNpq
  generalize Real.sqrt (N * p * (1 - p)) = σ at hσσ hσ0 ⊢
  have iσ : σ * inv σ = 1 := mul_inv_cancel σ (fun e => hσ0.2 e.symm)
  have hpq : 0 < p * (1 - p) := mul_pos hp hq
  -- 把 `x·(1/c) ≤ N` 化成 `x ≤ N c`
  have conv : ∀ {x c : Real}, 0 < c → x * inv c ≤ N → x ≤ N * c := fun {x c} hc h => by
    have := mul_le_mul_right h (le_of_lt hc)
    rwa [mul_assoc, CommRing.mul_comm (inv c), mul_inv_cancel c (fun e => hc.2 e.symm), mul_one] at this
  refine ⟨?_, ?_, ?_⟩
  · have a1 := conv hpq h1
    have it : inv t * inv t ≤ σ * σ := by rw [hσσ]; grind
    have := le_of_sq_le (le_of_lt hσ0) (le_of_lt (inv_pos ht)) it
    have := inv_le_inv (inv_pos ht) this
    rwa [Field.inv_inv t (fun e => ht.2 e.symm)] at this
  · -- `|a|σ ≤ Np`
    have a2 := conv hp h2
    have hsq : (LinearOrderedField.abs a * σ) * (LinearOrderedField.abs a * σ) ≤ (N * p) * (N * p) := by
      have e : (LinearOrderedField.abs a * σ) * (LinearOrderedField.abs a * σ) = (a * a) * (σ * σ) := by
        rw [show LinearOrderedField.abs a * σ * (LinearOrderedField.abs a * σ)
          = (LinearOrderedField.abs a * LinearOrderedField.abs a) * (σ * σ) by grind,
          ← LinearOrderedField.abs_mul, abs_of_nonneg (sq_nonneg a)]
      rw [e, hσσ]
      have := mul_le_mul_right a2 (le_of_lt (mul_pos hN hp)); grind
    have := le_of_sq_le (le_of_lt (mul_pos hN hp)) (mul_nonneg (abs_nonneg a) (le_of_lt hσ0)) hsq
    have := mul_le_mul_right this (le_of_lt (inv_pos hσ0))
    rw [mul_assoc, iσ, mul_one] at this
    have := neg_le_abs_self a; grind
  · -- `|b|σ < Nq`
    have a3 : b * b * p < N * (1 - p) := by
      have := mul_lt_mul_right h3 hq
      rwa [mul_assoc (b * b * p), CommRing.mul_comm (inv (1 - p)), mul_inv_cancel _ (fun e => hq.2 e.symm),
        mul_one] at this
    have hsq : (LinearOrderedField.abs b * σ) * (LinearOrderedField.abs b * σ) < (N * (1 - p)) * (N * (1 - p)) := by
      have e : (LinearOrderedField.abs b * σ) * (LinearOrderedField.abs b * σ) = (b * b) * (σ * σ) := by
        rw [show LinearOrderedField.abs b * σ * (LinearOrderedField.abs b * σ)
          = (LinearOrderedField.abs b * LinearOrderedField.abs b) * (σ * σ) by grind,
          ← LinearOrderedField.abs_mul, abs_of_nonneg (sq_nonneg b)]
      rw [e, hσσ]
      have := mul_lt_mul_right a3 (mul_pos hN hq); grind
    have := lt_of_sq_lt (le_of_lt (mul_pos hN hq)) (mul_nonneg (abs_nonneg b) (le_of_lt hσ0)) hsq
    have := mul_lt_mul_right this (inv_pos hσ0)
    rw [mul_assoc, iσ, mul_one] at this
    have := le_abs_self b; grind

namespace BernoulliProc

variable {M : SigmaAlgebra α} {m : FiniteMeasure M} (B : BernoulliProc m)

/-- **固定 `n` 的估計**：所有「`n` 夠大」的條件都列為假設。 -/
theorem clt_at {a b : Real} {n : Nat} (hp : 0 < B.p) (hq : 0 < 1 - B.p) (hN : (0 : Real) < natCast n)
    {ρ δ ε2 : Real}
    (hh : 0 < inv (Real.sqrt (natCast n * B.p * (1 - B.p))))
    (hab : inv (Real.sqrt (natCast n * B.p * (1 - B.p))) ≤ b - a)
    (h0 : -(natCast n * B.p) * inv (Real.sqrt (natCast n * B.p * (1 - B.p))) ≤ a)
    (hn : b < -(natCast n * B.p) * inv (Real.sqrt (natCast n * B.p * (1 - B.p)))
      + natCast n * inv (Real.sqrt (natCast n * B.p * (1 - B.p))))
    (hR : ∀ k0 mm : Nat,
      a < Integral.lat (-(natCast n * B.p) * inv (Real.sqrt (natCast n * B.p * (1 - B.p))))
        (inv (Real.sqrt (natCast n * B.p * (1 - B.p)))) k0 0 →
      Integral.lat (-(natCast n * B.p) * inv (Real.sqrt (natCast n * B.p * (1 - B.p))))
        (inv (Real.sqrt (natCast n * B.p * (1 - B.p)))) k0 0 ≤ a + inv (Real.sqrt (natCast n * B.p * (1 - B.p))) →
      Integral.lat (-(natCast n * B.p) * inv (Real.sqrt (natCast n * B.p * (1 - B.p))))
        (inv (Real.sqrt (natCast n * B.p * (1 - B.p)))) k0 mm ≤ b →
      b < Integral.lat (-(natCast n * B.p) * inv (Real.sqrt (natCast n * B.p * (1 - B.p))))
        (inv (Real.sqrt (natCast n * B.p * (1 - B.p)))) k0 (mm + 1) →
      LinearOrderedField.abs (partialSum (fun i => inv (Real.sqrt (natCast n * B.p * (1 - B.p)))
        * phi (Integral.lat (-(natCast n * B.p) * inv (Real.sqrt (natCast n * B.p * (1 - B.p))))
          (inv (Real.sqrt (natCast n * B.p * (1 - B.p)))) k0 i)) (mm + 1) - integral phi a b) ≤ ε2)
    (hL : ∀ k, k ≤ n →
      (natCast k - natCast n * B.p) * (natCast k - natCast n * B.p)
        ≤ (LinearOrderedField.abs a + LinearOrderedField.abs b) * (LinearOrderedField.abs a + LinearOrderedField.abs b)
          * (B.p * (1 - B.p)) * natCast n →
      LinearOrderedField.abs ((1 + 1) * log (binomP B.p n k) + (log (pi + pi) + log (natCast n) + log B.p + log (1 - B.p))
        + (natCast k - natCast n * B.p) * ((natCast k - natCast n * B.p) * inv (natCast n * B.p)
          + (natCast k - natCast n * B.p) * inv (natCast n * (1 - B.p)))) ≤ δ)
    (hexp : ∀ y, LinearOrderedField.abs y ≤ δ → -ρ ≤ exp y - 1 ∧ exp y - 1 ≤ ρ) (hρ : 0 ≤ ρ) :
    LinearOrderedField.abs (m.μ (B.Ev n fun k => a < B.xnk n k ∧ B.xnk n k ≤ b) - integral phi a b)
      ≤ ρ * (LinearOrderedField.abs (integral phi a b) + ε2) + ε2 := by
  obtain ⟨k0, mm, hle, l1, l2, l3, l4, hin, hμ⟩ := B.clt_block hh hab h0 hn
  rw [hμ]
  have hRm := hR k0 mm l1 l2 l3 l4
  generalize hσ : Real.sqrt (natCast n * B.p * (1 - B.p)) = σ at *
  have hNpq : 0 < natCast n * B.p * (1 - B.p) := mul_pos (mul_pos hN hp) hq
  have hσσ : σ * σ = natCast n * B.p * (1 - B.p) := by rw [← hσ]; exact Real.mul_self_sqrt (le_of_lt hNpq)
  have hσ0 : 0 < σ := by rw [← hσ]; exact phi_pos.sqrt_pos_of hNpq
  have iσ : σ * inv σ = 1 := mul_inv_cancel σ (fun e => hσ0.2 e.symm)
  -- 每一項 `P = h φ(y) e`
  have hterm : ∀ i, i < mm + 1 → binomP B.p n (k0 + i)
      = inv σ * phi (Integral.lat (-(natCast n * B.p) * inv σ) (inv σ) k0 i)
        * exp (((1 + 1) * log (binomP B.p n (k0 + i)) + log (pi + pi) + log (natCast n) + log B.p + log (1 - B.p)
          + Integral.lat (-(natCast n * B.p) * inv σ) (inv σ) k0 i * Integral.lat (-(natCast n * B.p) * inv σ) (inv σ) k0 i)
          * inv (1 + 1)) := fun i hi => by
    have := binom_eq_phi (P := binomP B.p n (k0 + i)) (x := Integral.lat (-(natCast n * B.p) * inv σ) (inv σ) k0 i)
      (binomP_pos hp hq (by omega)) hN hp hq
    rwa [hσ] at this
  -- 誤差 `|e − 1| ≤ ρ`
  have herr : ∀ i, i < mm + 1 → -ρ ≤ exp (((1 + 1) * log (binomP B.p n (k0 + i)) + log (pi + pi) + log (natCast n)
      + log B.p + log (1 - B.p) + Integral.lat (-(natCast n * B.p) * inv σ) (inv σ) k0 i
        * Integral.lat (-(natCast n * B.p) * inv σ) (inv σ) k0 i) * inv (1 + 1)) - 1 ∧
      exp (((1 + 1) * log (binomP B.p n (k0 + i)) + log (pi + pi) + log (natCast n)
      + log B.p + log (1 - B.p) + Integral.lat (-(natCast n * B.p) * inv σ) (inv σ) k0 i
        * Integral.lat (-(natCast n * B.p) * inv σ) (inv σ) k0 i) * inv (1 + 1)) - 1 ≤ ρ := fun i hi => by
    have hy : Integral.lat (-(natCast n * B.p) * inv σ) (inv σ) k0 i
        = (natCast (k0 + i) - natCast n * B.p) * inv σ := by unfold Integral.lat; grind
    obtain ⟨ya, yb⟩ := hin i hi
    unfold xnk at ya yb; rw [hσ] at ya yb
    have hxsq := llt_xsq (N := natCast n) (p := B.p) (d := natCast (k0 + i) - natCast n * B.p) hN hp hq
    rw [hσ] at hxsq
    -- `(k − np)² ≤ R² pq n`
    have hd : (natCast (k0 + i) - natCast n * B.p) * (natCast (k0 + i) - natCast n * B.p)
        ≤ (LinearOrderedField.abs a + LinearOrderedField.abs b) * (LinearOrderedField.abs a + LinearOrderedField.abs b)
          * (B.p * (1 - B.p)) * natCast n := by
      obtain ⟨y, hyy⟩ : ∃ y, y = (natCast (k0 + i) - natCast n * B.p) * inv σ := ⟨_, rfl⟩
      have hdy : natCast (k0 + i) - natCast n * B.p = y * σ := by
        rw [hyy, mul_assoc, CommRing.mul_comm (inv σ), iσ, mul_one]
      rw [← hyy] at ya yb
      have hR0 : 0 ≤ LinearOrderedField.abs a + LinearOrderedField.abs b := by
        have := abs_nonneg a; have := abs_nonneg b; grind
      have hyR : y * y ≤ (LinearOrderedField.abs a + LinearOrderedField.abs b)
          * (LinearOrderedField.abs a + LinearOrderedField.abs b) := by
        have h1 : LinearOrderedField.abs y ≤ LinearOrderedField.abs a + LinearOrderedField.abs b := by
          have := le_abs_self a; have := neg_le_abs_self a; have := le_abs_self b; have := neg_le_abs_self b
          grind [LinearOrderedField.abs]
        have := mul_le_mul_right h1 (abs_nonneg y)
        have := mul_le_mul_right h1 hR0
        rw [← LinearOrderedField.abs_mul, abs_of_nonneg (sq_nonneg y)] at *
        grind
      have := mul_le_mul_right hyR (le_of_lt hNpq)
      rw [hdy, show y * σ * (y * σ) = y * y * (σ * σ) by grind, hσσ]; grind
    have hl := hL (k0 + i) (by omega) hd
    rw [hxsq] at hl
    rw [hy]
    apply hexp
    have hi2 : 0 < inv (1 + 1 : Real) := inv_pos (by grind)
    have hi21 : inv (1 + 1 : Real) ≤ 1 := by
      have := inv_le_inv zero_lt_one (show (1 : Real) ≤ 1 + 1 by grind); rwa [LinearOrderedField.inv_one] at this
    rw [LinearOrderedField.abs_mul, abs_of_nonneg (le_of_lt hi2)]
    have := mul_le_mul_right hi21 (abs_nonneg ((1 + 1) * log (binomP B.p n (k0 + i)) + log (pi + pi)
      + log (natCast n) + log B.p + log (1 - B.p) + (natCast (k0 + i) - natCast n * B.p) * inv σ
        * ((natCast (k0 + i) - natCast n * B.p) * inv σ)))
    have e : (1 + 1) * log (binomP B.p n (k0 + i)) + log (pi + pi) + log (natCast n) + log B.p + log (1 - B.p)
        + (natCast (k0 + i) - natCast n * B.p) * inv σ * ((natCast (k0 + i) - natCast n * B.p) * inv σ)
        = (1 + 1) * log (binomP B.p n (k0 + i)) + (log (pi + pi) + log (natCast n) + log B.p + log (1 - B.p))
          + (natCast (k0 + i) - natCast n * B.p) * inv σ * ((natCast (k0 + i) - natCast n * B.p) * inv σ) := by grind
    rw [e] at this ⊢
    grind
  have hsum := partialSum_congr' (v := fun i => (inv σ * phi (Integral.lat (-(natCast n * B.p) * inv σ) (inv σ) k0 i))
      * exp (((1 + 1) * log (binomP B.p n (k0 + i)) + log (pi + pi) + log (natCast n) + log B.p + log (1 - B.p)
        + Integral.lat (-(natCast n * B.p) * inv σ) (inv σ) k0 i * Integral.lat (-(natCast n * B.p) * inv σ) (inv σ) k0 i)
        * inv (1 + 1))) (n := mm + 1) hterm
  rw [hsum]
  have hc := sum_mult_close (t := fun i => inv σ * phi (Integral.lat (-(natCast n * B.p) * inv σ) (inv σ) k0 i))
    (mm + 1) (fun i _ => le_of_lt (mul_pos (inv_pos hσ0) (phi_pos _))) herr
  generalize partialSum (fun i => inv σ * phi (Integral.lat (-(natCast n * B.p) * inv σ) (inv σ) k0 i)) (mm + 1) = T
    at hc hRm
  have := mul_le_mul_right (show T ≤ LinearOrderedField.abs (integral phi a b) + ε2 by
    have := le_abs_self (integral phi a b); grind [LinearOrderedField.abs]) hρ
  grind [LinearOrderedField.abs]

/-- **中央極限定理**（de Moivre–Laplace）：`P(a < (Sₙ − np)/√(npq) ≤ b) → ∫ₐᵇ φ`。 -/
theorem clt (hp : 0 < B.p) (hq : 0 < 1 - B.p) {a b : Real} (hab : a < b) :
    SeqTendsTo (fun n => m.μ (B.Ev n fun k => a < B.xnk n k ∧ B.xnk n k ≤ b)) (integral phi a b) := by
  intro ε hε
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = LinearOrderedField.abs (integral phi a b) := ⟨_, rfl⟩
  have hΦ0 : 0 ≤ Φ := by rw [hΦ]; exact abs_nonneg _
  have h4 : (0 : Real) < 4 := natCast_pos 4 (by decide)
  have i4 := mul_inv_cancel (4 : Real) (fun e => h4.2 e.symm)
  obtain ⟨ε2, hε20, hε21, hε2e, _⟩ := exists_small zero_lt_one (mul_pos hε (inv_pos h4)) (mul_pos hε (inv_pos h4))
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ε * inv (4 * (Φ + 1)) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; exact mul_pos hε (inv_pos (by grind))
  have hρΦ : ρ * (Φ + 1) * 4 = ε := by
    rw [hρ]; have := mul_inv_cancel (4 * (Φ + 1)) (fun e => (show (0 : Real) < 4 * (Φ + 1) by grind).2 e.symm)
    grind
  -- `exp` 在 0 連續
  obtain ⟨δ, hδ0, hδ⟩ := continuousAt_of_deriv (deriv_exp 0) ρ hρ0
  have hexp : ∀ y, LinearOrderedField.abs y ≤ δ * inv (1 + 1) → -ρ ≤ exp y - 1 ∧ exp y - 1 ≤ ρ := fun y hy => by
    have hδ2 : δ * inv (1 + 1) < δ := by have := two_inv_half δ; have := mul_pos hδ0 (inv_pos (show (0 : Real) < 1 + 1 by grind)); grind
    by_cases hy0 : y = 0
    · rw [hy0, exp_zero]; constructor <;> grind
    · have := hδ y hy0 (by rw [dist_eq_abs, sub_zero]; grind)
      rw [exp_zero] at this; constructor <;> grind [LinearOrderedField.abs]
  have hδ' : 0 < δ * inv (1 + 1) := mul_pos hδ0 (inv_pos (by grind))
  obtain ⟨N1, hN1⟩ := local_limit hp hq (B := (LinearOrderedField.abs a + LinearOrderedField.abs b)
    * (LinearOrderedField.abs a + LinearOrderedField.abs b) * (B.p * (1 - B.p)))
    (mul_nonneg (sq_nonneg _) (le_of_lt (mul_pos hp hq))) hδ'
  obtain ⟨h0, hh00, hRiem⟩ := lattice_riemann phi_continuous hab hε20
  obtain ⟨t, ht0, ht1, ht2, _⟩ := exists_small hh00 (show 0 < b - a by grind) zero_lt_one
  obtain ⟨N0, hN0⟩ := archimedean (inv t * inv t * inv (B.p * (1 - B.p)) + a * a * (1 - B.p) * inv B.p
    + b * b * B.p * inv (1 - B.p) + 1)
  refine ⟨N0 + N1 + 1, fun n hn => ?_⟩
  have hNn := natCast_le_natCast (show N0 ≤ n by omega)
  have g1 := mul_nonneg (mul_nonneg (le_of_lt (inv_pos ht0)) (le_of_lt (inv_pos ht0))) (le_of_lt (inv_pos (mul_pos hp hq)))
  have g2 := mul_nonneg (mul_nonneg (sq_nonneg a) (le_of_lt hq)) (le_of_lt (inv_pos hp))
  have g3 := mul_nonneg (mul_nonneg (sq_nonneg b) (le_of_lt hp)) (le_of_lt (inv_pos hq))
  have hN : (0 : Real) < natCast n := by grind
  obtain ⟨c1, c2, c3⟩ := clt_thresholds (N := natCast n) (a := a) (b := b) hN hp hq ht0 (by grind) (by grind) (by grind)
  have hNpq : 0 < natCast n * B.p * (1 - B.p) := mul_pos (mul_pos hN hp) hq
  have key := B.clt_at (a := a) (b := b) (n := n) (ρ := ρ) (δ := δ * inv (1 + 1)) (ε2 := ε2) hp hq hN
    (inv_pos (phi_pos.sqrt_pos_of hNpq)) (le_trans _ _ _ c1 ht2) c2 c3
    (fun k0 mm l1 l2 l3 l4 => hRiem _ _ k0 mm (inv_pos (phi_pos.sqrt_pos_of hNpq)) (le_trans _ _ _ c1 ht1) l1 l2 l3 l4)
    (fun k hk hd => hN1 n k (by omega) hk hd) hexp (le_of_lt hρ0)
  rw [← hΦ] at key
  have := mul_le_mul_right (show Φ + ε2 ≤ Φ + 1 by grind) (le_of_lt hρ0)
  exact final_eps key (by rw [CommRing.mul_comm ρ, CommRing.mul_comm ρ]; exact this) hρΦ hε2e i4 hε

end BernoulliProc

end MeasureTheory

end Minilib
