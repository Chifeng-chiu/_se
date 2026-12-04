/-
# Minilib.LogTaylor

**`log(1 + u)` 的三階估計**（局部極限定理用）。**本層零公理**（用到完備性：均值定理），依賴 `LogBounds`。

- `u ≥ 0`：`0 ≤ log(1 + u) − u + u²/2 ≤ u³`（導數 `u²/(1+u) ∈ [0, u²]`）。
- `0 ≤ s ≤ 1/2`：`−s³ ≤ log(1 − s) + s + s²/2 ≤ 0`（導數 `−s²/(1−s) ∈ [−2s², 0]`）。
-/

import Minilib.LogBounds

set_option autoImplicit false

namespace Minilib

namespace Log

open LinearOrderedField Ring CommRing Field Real RealAnalysis Series Exp

theorem deriv_log_one_add {u : Real} (hu : -1 < u) : HasDerivAt (fun s => log (1 + s)) u (inv (1 + u)) :=
  deriv_eq_of (deriv_comp (g := log) (deriv_add (deriv_const 1 u) (deriv_id u)) (deriv_log (by grind))) (by grind)

theorem deriv_log_one_sub {s : Real} (hs : s < 1) : HasDerivAt (fun t => log (1 - t)) s (-inv (1 - s)) :=
  deriv_eq_of (deriv_comp (g := log) (deriv_sub (deriv_const 1 s) (deriv_id s)) (deriv_log (by grind))) (by grind)

/-- `u ≥ 0`：`0 ≤ log(1+u) − u + u²/2 ≤ u³`（寫成乘 2 的形式）。 -/
theorem log_one_add_taylor {u : Real} (hu : 0 ≤ u) :
    0 ≤ (1 + 1) * (log (1 + u) - u) + u * u ∧ (1 + 1) * (log (1 + u) - u) + u * u ≤ (1 + 1) * (u * u * u) := by
  have hd : ∀ t, 0 < t → t < u → HasDerivAt (fun s => log (1 + s)) t (inv (1 + t)) :=
    fun t h1 _ => deriv_log_one_add (by grind)
  have hc : ∀ t, 0 ≤ t → t ≤ u → ContinuousAt (fun s => log (1 + s)) t :=
    fun t h1 _ => continuousAt_of_deriv (deriv_log_one_add (by grind))
  have key : ∀ t : Real, 0 < t → (1 + t) * inv (1 + t) = 1 := fun t ht =>
    mul_inv_cancel _ (fun e => (show (0 : Real) < 1 + t by grind).2 e.symm)
  have z : log (1 + 0) = 0 := by rw [show (1 : Real) + 0 = 1 by grind, log_one]
  constructor
  · have := monotone_of_deriv_nonneg (f := fun s => (1 + 1) * (log (1 + s) - s) + s * s)
      (f' := fun s => (1 + 1) * (inv (1 + s) - 1) + (s + s)) (a := 0) (b := u)
      (fun t h1 h2 => continuousAt_add (continuousAt_const_mul _ (continuousAt_sub (hc t h1 h2) (continuousAt_id t)))
        (continuousAt_mul (continuousAt_id t) (continuousAt_id t)))
      (fun t h1 h2 => deriv_eq_of (deriv_add (deriv_const_mul _ (deriv_sub (hd t h1 h2) (deriv_id t)))
        (deriv_mul (deriv_id t) (deriv_id t))) (by grind))
      (fun t h1 _ => by
        -- `2(1/(1+t) − 1) + 2t = 2t²/(1+t) ≥ 0`
        have k := key t h1
        have hi : 0 < inv (1 + t) := inv_pos (by grind)
        have e : (1 + 1) * (inv (1 + t) - 1) + (t + t) = (1 + 1) * (t * t * inv (1 + t)) := by
          have : inv (1 + t) - 1 + t = t * t * inv (1 + t) := by
            have : t * t * inv (1 + t) = (t * t) * inv (1 + t) := rfl
            have h' : inv (1 + t) - 1 + t = inv (1 + t) * (1 - (1 + t) + t * (1 + t)) := by
              rw [show inv (1 + t) * (1 - (1 + t) + t * (1 + t)) = inv (1 + t) - (1 + t) * inv (1 + t)
                + t * ((1 + t) * inv (1 + t)) by grind, k]; grind
            rw [h']; grind
          grind
        rw [e]; exact mul_nonneg (by grind) (mul_nonneg (sq_nonneg t) (le_of_lt hi)))
      0 u (le_refl 0) hu (le_refl u)
    simp only [z] at this; grind
  · have := monotone_of_deriv_nonneg (f := fun s => (1 + 1) * (s * s * s) - ((1 + 1) * (log (1 + s) - s) + s * s))
      (f' := fun s => (1 + 1) * (s * s + s * s + s * s) - ((1 + 1) * (inv (1 + s) - 1) + (s + s))) (a := 0) (b := u)
      (fun t h1 h2 => continuousAt_sub (continuousAt_const_mul _ (continuousAt_mul (continuousAt_mul
        (continuousAt_id t) (continuousAt_id t)) (continuousAt_id t)))
        (continuousAt_add (continuousAt_const_mul _ (continuousAt_sub (hc t h1 h2) (continuousAt_id t)))
          (continuousAt_mul (continuousAt_id t) (continuousAt_id t))))
      (fun t h1 h2 => deriv_sub (deriv_eq_of (deriv_const_mul _ (deriv_mul (deriv_mul (deriv_id t) (deriv_id t))
        (deriv_id t))) (by grind))
        (deriv_eq_of (deriv_add (deriv_const_mul _ (deriv_sub (hd t h1 h2) (deriv_id t)))
          (deriv_mul (deriv_id t) (deriv_id t))) (by grind)))
      (fun t h1 _ => by
        have k := key t h1
        have hi : 0 < inv (1 + t) := inv_pos (by grind)
        have hi1 : inv (1 + t) ≤ 1 := by
          have := inv_le_inv zero_lt_one (show (1 : Real) ≤ 1 + t by grind); rwa [LinearOrderedField.inv_one] at this
        -- `2(1/(1+t) − 1) + 2t = 2t²/(1+t) ≤ 2t² ≤ 6t²`
        have e : inv (1 + t) - 1 + t = t * t * inv (1 + t) := by
          have h' : inv (1 + t) - 1 + t = inv (1 + t) * (1 - (1 + t) + t * (1 + t)) := by
            rw [show inv (1 + t) * (1 - (1 + t) + t * (1 + t)) = inv (1 + t) - (1 + t) * inv (1 + t)
              + t * ((1 + t) * inv (1 + t)) by grind, k]; grind
          rw [h']; grind
        have h3 := mul_le_mul_right hi1 (sq_nonneg t)
        have e2 : (1 + 1) * (inv (1 + t) - 1) + (t + t) = (1 + 1) * (t * t * inv (1 + t)) := by
          rw [← e]; grind
        rw [e2]
        have h4 : t * t * inv (1 + t) ≤ t * t := by grind
        have h5 := sq_nonneg t
        clear hd hc key z
        grind)
      0 u (le_refl 0) hu (le_refl u)
    simp only [z] at this; grind

/-- `0 ≤ s ≤ 1/2`：`−s³ ≤ log(1 − s) + s + s²/2 ≤ 0`（寫成乘 2 的形式）。 -/
theorem log_one_sub_taylor {s : Real} (hs : 0 ≤ s) (hs2 : s + s ≤ 1) :
    -((1 + 1) * (s * s * s)) ≤ (1 + 1) * (log (1 - s) + s) + s * s ∧ (1 + 1) * (log (1 - s) + s) + s * s ≤ 0 := by
  have hd : ∀ t, 0 < t → t < s → HasDerivAt (fun r => log (1 - r)) t (-inv (1 - t)) :=
    fun t _ h2 => deriv_log_one_sub (by grind)
  have hc : ∀ t, 0 ≤ t → t ≤ s → ContinuousAt (fun r => log (1 - r)) t :=
    fun t _ h2 => continuousAt_of_deriv (deriv_log_one_sub (by grind))
  have z : log (1 - 0) = 0 := by rw [show (1 : Real) - 0 = 1 by grind, log_one]
  -- `2(1 − 1/(1−t) + t) = −2t²/(1−t)`
  have eD : ∀ t : Real, t + t ≤ 1 → (1 + 1) * (-inv (1 - t) + 1) + (t + t) = -((1 + 1) * (t * t * inv (1 - t))) :=
    fun t ht => by
      have k : (1 - t) * inv (1 - t) = 1 := mul_inv_cancel _ (fun e => (show (0 : Real) < 1 - t by grind).2 e.symm)
      have : -inv (1 - t) + 1 + t = -(t * t * inv (1 - t)) := by
        have h' : -inv (1 - t) + 1 + t = inv (1 - t) * (-1 + (1 - t) + t * (1 - t)) := by
          rw [show inv (1 - t) * (-1 + (1 - t) + t * (1 - t)) = -inv (1 - t) + (1 - t) * inv (1 - t)
            + t * ((1 - t) * inv (1 - t)) by grind, k]; grind
        rw [h']; grind
      grind
  have hcg : ∀ t, 0 ≤ t → t ≤ s → ContinuousAt (fun r => (1 + 1) * (log (1 - r) + r) + r * r) t :=
    fun t h1 h2 => continuousAt_add (continuousAt_const_mul _ (continuousAt_add (hc t h1 h2) (continuousAt_id t)))
      (continuousAt_mul (continuousAt_id t) (continuousAt_id t))
  have hdg : ∀ t, 0 < t → t < s → HasDerivAt (fun r => (1 + 1) * (log (1 - r) + r) + r * r) t
      ((1 + 1) * (-inv (1 - t) + 1) + (t + t)) :=
    fun t h1 h2 => deriv_eq_of (deriv_add (deriv_const_mul _ (deriv_add (hd t h1 h2) (deriv_id t)))
      (deriv_mul (deriv_id t) (deriv_id t))) (by grind)
  have hinv : ∀ t : Real, 0 ≤ t → t + t ≤ 1 → 0 ≤ inv (1 - t) ∧ inv (1 - t) ≤ 1 + 1 := fun t h0 ht => by
    have hp : (0 : Real) < 1 - t := by grind
    refine ⟨le_of_lt (inv_pos hp), Classical.byContradiction fun h => ?_⟩
    have k : (1 - t) * inv (1 - t) = 1 := mul_inv_cancel _ (fun e => hp.2 e.symm)
    have := mul_lt_mul_right (lt_of_not_ge h) hp
    grind
  constructor
  · have := monotone_of_deriv_nonneg (f := fun r => (1 + 1) * (log (1 - r) + r) + r * r + (1 + 1) * (r * r * r))
      (f' := fun t => (1 + 1) * (-inv (1 - t) + 1) + (t + t) + (1 + 1) * (t * t + t * t + t * t)) (a := 0) (b := s)
      (fun t h1 h2 => continuousAt_add (hcg t h1 h2) (continuousAt_const_mul _ (continuousAt_mul (continuousAt_mul
        (continuousAt_id t) (continuousAt_id t)) (continuousAt_id t))))
      (fun t h1 h2 => deriv_add (hdg t h1 h2) (deriv_eq_of (deriv_const_mul _ (deriv_mul (deriv_mul (deriv_id t)
        (deriv_id t)) (deriv_id t))) (by grind)))
      (fun t h1 h2 => by
        rw [eD t (by grind)]
        obtain ⟨i0, i2⟩ := hinv t (le_of_lt h1) (by grind)
        have := mul_le_mul_right i2 (sq_nonneg t)
        have := sq_nonneg t
        clear hd hc hcg hdg eD hinv
        grind)
      0 s (le_refl 0) hs (le_refl s)
    simp only [z] at this; grind
  · have := monotone_of_deriv_nonneg (f := fun r => -((1 + 1) * (log (1 - r) + r) + r * r))
      (f' := fun t => -((1 + 1) * (-inv (1 - t) + 1) + (t + t))) (a := 0) (b := s)
      (fun t h1 h2 => continuousAt_neg (hcg t h1 h2))
      (fun t h1 h2 => deriv_neg (hdg t h1 h2))
      (fun t h1 h2 => by
        rw [eD t (by grind)]
        obtain ⟨i0, _⟩ := hinv t (le_of_lt h1) (by grind)
        have := mul_nonneg (sq_nonneg t) i0
        clear hd hc hcg hdg eD hinv
        grind)
      0 s (le_refl 0) hs (le_refl s)
    simp only [z] at this; grind

end Log

end Minilib
