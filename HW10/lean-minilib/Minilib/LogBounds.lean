/-
# Minilib.LogBounds

**`log` 的二階估計**（Stirling 公式用）：`0 ≤ t ≤ 1/2` 時
`2t ≤ log(1 + t) − log(1 − t) ≤ 2t + t³`。**本層零公理**（用到完備性：均值定理），依賴 `ExpIneq`。

- `L(t) = log(1 + t) − log(1 − t)`，`L'(t) = 1/(1 + t) + 1/(1 − t) = 2/(1 − t²)`。
- `1 ≤ 1/(1 − t²) ≤ 1 + (3/2)t²`（`t² ≤ 1/4`），所以 `L − 2t` 與 `2t + t³ − L` 都遞增、在 0 為 0。
-/

import Minilib.ExpIneq

set_option autoImplicit false

namespace Minilib

namespace Log

open LinearOrderedField Ring CommRing Field Real RealAnalysis Series Exp

/-- `L(t) = log(1 + t) − log(1 − t)`。 -/
noncomputable def logRatio (t : Real) : Real := log (1 + t) - log (1 - t)

theorem deriv_logRatio {t : Real} (h1 : -1 < t) (h2 : t < 1) :
    HasDerivAt logRatio t (inv (1 + t) + inv (1 - t)) := by
  have a : HasDerivAt (fun s => log (1 + s)) t (inv (1 + t)) :=
    deriv_eq_of (deriv_comp (g := log) (deriv_add (deriv_const 1 t) (deriv_id t)) (deriv_log (by grind)))
      (by grind)
  have b : HasDerivAt (fun s => log (1 - s)) t (-inv (1 - t)) :=
    deriv_eq_of (deriv_comp (g := log) (deriv_sub (deriv_const 1 t) (deriv_id t)) (deriv_log (by grind)))
      (by grind)
  exact deriv_eq_of (deriv_sub a b) (by grind)

theorem logRatio_zero : logRatio 0 = 0 := by
  unfold logRatio; rw [show (1 : Real) + 0 = 1 by grind, show (1 : Real) - 0 = 1 by grind, log_one]; grind

/-- `u = 1/(1+t)`、`v = 1/(1−t)` 時 `u + v = 2uv`、`uv(1 − t²) = 1`。 -/
theorem uv_facts {t : Real} (h1 : -1 < t) (h2 : t < 1) :
    inv (1 + t) + inv (1 - t) = 2 * (inv (1 + t) * inv (1 - t)) ∧
      inv (1 + t) * inv (1 - t) * (1 - t * t) = 1 := by
  have hu : (1 + t) * inv (1 + t) = 1 := mul_inv_cancel _ (fun e => (show (0 : Real) < 1 + t by grind).2 e.symm)
  have hv : (1 - t) * inv (1 - t) = 1 := mul_inv_cancel _ (fun e => (show (0 : Real) < 1 - t by grind).2 e.symm)
  constructor
  · have : inv (1 + t) + inv (1 - t)
        = inv (1 + t) * ((1 - t) * inv (1 - t)) + inv (1 - t) * ((1 + t) * inv (1 + t)) := by rw [hu, hv]; grind
    rw [this]; grind
  · have : inv (1 + t) * inv (1 - t) * (1 - t * t) = ((1 + t) * inv (1 + t)) * ((1 - t) * inv (1 - t)) := by grind
    rw [this, hu, hv, one_mul]

/-- **`2t ≤ L(t) ≤ 2t + t³`**（`0 ≤ t ≤ 1/2`）。 -/
theorem logRatio_bounds {t : Real} (h0 : 0 ≤ t) (h1 : t + t ≤ 1) :
    t + t ≤ logRatio t ∧ logRatio t ≤ t + t + t * t * t := by
  have hd : ∀ s, 0 < s → s < t → HasDerivAt logRatio s (inv (1 + s) + inv (1 - s)) :=
    fun s hs1 hs2 => deriv_logRatio (by grind) (by grind)
  have hc : ∀ s, 0 ≤ s → s ≤ t → ContinuousAt logRatio s :=
    fun s hs1 hs2 => continuousAt_of_deriv (deriv_logRatio (by grind) (by grind))
  constructor
  · have := monotone_of_deriv_nonneg (f := fun s => logRatio s - (s + s))
      (f' := fun s => inv (1 + s) + inv (1 - s) - (1 + 1)) (a := 0) (b := t)
      (fun s h1' h2' => continuousAt_sub' (hc s h1' h2'))
      (fun s h1' h2' => deriv_sub (hd s h1' h2') (deriv_eq_of (deriv_add (deriv_id s) (deriv_id s)) rfl))
      (fun s h1' h2' => by
        obtain ⟨e1, e2⟩ := uv_facts (t := s) (by grind) (by grind)
        have hss : 0 ≤ s * s := sq_nonneg s
        have huv : 0 ≤ inv (1 + s) * inv (1 - s) :=
          mul_nonneg (le_of_lt (inv_pos (by grind))) (le_of_lt (inv_pos (by grind)))
        have := mul_le_mul_right hss huv
        grind) 0 t (le_refl 0) h0 (le_refl t)
    simp only [logRatio_zero] at this; grind
  · have := monotone_of_deriv_nonneg (f := fun s => s + s + s * s * s - logRatio s)
      (f' := fun s => (1 + 1) + (s * s + s * s + s * s) - (inv (1 + s) + inv (1 - s))) (a := 0) (b := t)
      (fun s h1' h2' => continuousAt_sub'' (hc s h1' h2'))
      (fun s h1' h2' => deriv_sub (deriv_eq_of (deriv_add (deriv_add (deriv_id s) (deriv_id s))
        (deriv_mul (deriv_mul (deriv_id s) (deriv_id s)) (deriv_id s))) (by grind)) (hd s h1' h2'))
      (fun s h1' h2' => by
        obtain ⟨e1, e2⟩ := uv_facts (t := s) (by grind) (by grind)
        -- `uv = 1 + s²·uv ≤ 1 + (4/3)s²`
        have hss : 0 ≤ s * s := sq_nonneg s
        have hs4 : s * s + s * s + s * s + s * s ≤ 1 := by
          have := mul_le_mul_right (show s + s ≤ 1 by grind) (show 0 ≤ s + s by grind); grind
        obtain ⟨w, hw⟩ : ∃ w, w = inv (1 + s) * inv (1 - s) := ⟨_, rfl⟩
        rw [← hw] at e1 e2
        have hw0 : 0 ≤ w := by
          rw [hw]; exact mul_nonneg (le_of_lt (inv_pos (by grind))) (le_of_lt (inv_pos (by grind)))
        -- `w(1 − s²) = 1`，`1 − s² ≥ 3/4` ⇒ `w ≤ 4/3`
        have hw43 : w + w + w ≤ 1 + 1 + 1 + 1 := by
          have := mul_le_mul_right hs4 hw0; grind
        have := mul_le_mul_right hw43 hss
        grind) 0 t (le_refl 0) h0 (le_refl t)
    simp only [logRatio_zero] at this; grind
where
  continuousAt_sub' {s : Real} (h : ContinuousAt logRatio s) : ContinuousAt (fun s => logRatio s - (s + s)) s :=
    continuousAt_sub h (continuousAt_add (continuousAt_id s) (continuousAt_id s))
  continuousAt_sub'' {s : Real} (h : ContinuousAt logRatio s) :
      ContinuousAt (fun s => s + s + s * s * s - logRatio s) s :=
    continuousAt_sub (continuousAt_add (continuousAt_add (continuousAt_id s) (continuousAt_id s))
      (continuousAt_mul (continuousAt_mul (continuousAt_id s) (continuousAt_id s)) (continuousAt_id s))) h

end Log

end Minilib
