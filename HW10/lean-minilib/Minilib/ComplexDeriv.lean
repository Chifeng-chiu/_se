/-
# Minilib.ComplexDeriv

**複可微與 Cauchy–Riemann 方程**（複變函數入門）。**本層零公理**（用到完備性：平方根），依賴 `Complex`。

- `HasCDerivAt f z f'`：`|f(w) − f(z) − f'(w − z)| ≤ ε|w − z|`（`|w − z| < δ`），不用除法的定義。
- 例子：常數、`z`、**`z²`（導數 `2z`）**。
- **Cauchy–Riemann 方程**：`f = u + iv` 在 `z` 複可微、`f'(z) = a + ib` ⇒
  `uₓ = a = v_y`、`u_y = −b = −vₓ`（沿實軸、虛軸方向的實導數）。
-/

import Minilib.Complex

set_option autoImplicit false

namespace Minilib

namespace RealAnalysis

open LinearOrderedField Ring CommRing Field Real

/-- 以「`|g(x+t) − g(x) − ct| ≤ ε|t|`」刻劃實導數。 -/
theorem hasDerivAt_of_bound {g : Real → Real} {x c : Real}
    (h : ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ t, LinearOrderedField.abs t < δ →
      LinearOrderedField.abs (g (x + t) - g x - c * t) ≤ ε * LinearOrderedField.abs t) :
    HasDerivAt g x c := by
  intro ε hε
  have h2 : (0 : Real) < 1 + 1 := by grind
  obtain ⟨δ, hδ, hb⟩ := h (ε * inv (1 + 1)) (mul_pos hε (inv_pos h2))
  refine ⟨δ, hδ, fun y hy hd => ?_⟩
  rw [dist_eq_abs] at hd
  have ht : y - x ≠ 0 := fun e => hy (by grind)
  have hb' := hb (y - x) hd
  rw [show x + (y - x) = y by grind] at hb'
  have it : (y - x) * inv (y - x) = 1 := mul_inv_cancel _ ht
  have e : (g y - g x) / (y - x) - c = (g y - g x - c * (y - x)) * inv (y - x) := by
    show (g y - g x) * inv (y - x) - c = _
    have : c = c * ((y - x) * inv (y - x)) := by rw [it, mul_one]
    grind
  rw [e, LinearOrderedField.abs_mul]
  have hti : LinearOrderedField.abs (y - x) * LinearOrderedField.abs (inv (y - x)) = 1 := by
    rw [← LinearOrderedField.abs_mul, it, abs_of_nonneg (le_of_lt zero_lt_one)]
  have := mul_le_mul_right hb' (abs_nonneg (inv (y - x)))
  have i2 := mul_inv_cancel (1 + 1 : Real) (fun e => h2.2 e.symm)
  have hε2 : ε * inv (1 + 1) < ε := by
    have : ε * inv (1 + 1) + ε * inv (1 + 1) = ε := by
      have : ε * inv (1 + 1) + ε * inv (1 + 1) = ε * ((1 + 1) * inv (1 + 1)) := by grind
      rw [this, i2, mul_one]
    have := mul_pos hε (inv_pos h2); grind
  have e2 : ε * inv (1 + 1) * LinearOrderedField.abs (y - x) * LinearOrderedField.abs (inv (y - x))
      = ε * inv (1 + 1) := by rw [mul_assoc, hti, mul_one]
  grind

end RealAnalysis

namespace Complex

open LinearOrderedField Ring CommRing Field Real RealAnalysis

theorem abs_im_le_abs (z : Complex) : LinearOrderedField.abs z.im ≤ abs z := by
  have h := abs_re_le ⟨z.im, z.re⟩
  have e : abs ⟨z.im, z.re⟩ = abs z := by unfold abs normSq; congr 1; show _ = _; grind
  rwa [e] at h

/-- **複可微**。 -/
def HasCDerivAt (f : Complex → Complex) (z f' : Complex) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ w, abs (w - z) < δ → abs (f w - f z - f' * (w - z)) ≤ ε * abs (w - z)

theorem hasCDerivAt_const (c z : Complex) : HasCDerivAt (fun _ => c) z 0 := fun ε hε =>
  ⟨1, zero_lt_one, fun w _ => by
    rw [show c - c - 0 * (w - z) = 0 by grind, abs_zero]; exact mul_nonneg (le_of_lt hε) (abs_nonneg _)⟩

theorem hasCDerivAt_id (z : Complex) : HasCDerivAt (fun w => w) z 1 := fun ε hε =>
  ⟨1, zero_lt_one, fun w _ => by
    rw [show w - z - 1 * (w - z) = 0 by grind, abs_zero]; exact mul_nonneg (le_of_lt hε) (abs_nonneg _)⟩

/-- **`(z²)' = 2z`**。 -/
theorem hasCDerivAt_sq (z : Complex) : HasCDerivAt (fun w => w * w) z (z + z) := fun ε hε =>
  ⟨ε, hε, fun w hw => by
    rw [show w * w - z * z - (z + z) * (w - z) = (w - z) * (w - z) by grind, abs_mul]
    exact mul_le_mul_right (le_of_lt hw) (abs_nonneg _)⟩

/-- **Cauchy–Riemann 方程**。 -/
theorem cauchy_riemann {f : Complex → Complex} {z f' : Complex} (hf : HasCDerivAt f z f') :
    HasDerivAt (fun s => (f ⟨s, z.im⟩).re) z.re f'.re ∧ HasDerivAt (fun s => (f ⟨s, z.im⟩).im) z.re f'.im ∧
    HasDerivAt (fun s => (f ⟨z.re, s⟩).re) z.im (-f'.im) ∧ HasDerivAt (fun s => (f ⟨z.re, s⟩).im) z.im f'.re := by
  have hz : (⟨z.re, z.im⟩ : Complex) = z := rfl
  -- 沿實軸
  have hx : ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ t, LinearOrderedField.abs t < δ →
      LinearOrderedField.abs ((f ⟨z.re + t, z.im⟩).re - (f ⟨z.re, z.im⟩).re - f'.re * t) ≤ ε * LinearOrderedField.abs t ∧
      LinearOrderedField.abs ((f ⟨z.re + t, z.im⟩).im - (f ⟨z.re, z.im⟩).im - f'.im * t) ≤ ε * LinearOrderedField.abs t :=
    fun ε hε => by
      obtain ⟨δ, hδ, hb⟩ := hf ε hε
      refine ⟨δ, hδ, fun t ht => ?_⟩
      have hw : (⟨z.re + t, z.im⟩ : Complex) - z = ofReal t := ext (by show z.re + t + -z.re = t; grind)
        (by show z.im + -z.im = 0; grind)
      have hb' := hb ⟨z.re + t, z.im⟩ (by rw [hw, abs_ofReal]; exact ht)
      rw [hw, abs_ofReal] at hb'
      have h1 := abs_re_le (f ⟨z.re + t, z.im⟩ - f z - f' * ofReal t)
      have h2 := abs_im_le_abs (f ⟨z.re + t, z.im⟩ - f z - f' * ofReal t)
      have er : (f ⟨z.re + t, z.im⟩ - f z - f' * ofReal t).re = (f ⟨z.re + t, z.im⟩).re - (f z).re - f'.re * t := by
        show (f ⟨z.re + t, z.im⟩).re + -(f z).re + -(f'.re * t - f'.im * 0) = _; grind
      have ei : (f ⟨z.re + t, z.im⟩ - f z - f' * ofReal t).im = (f ⟨z.re + t, z.im⟩).im - (f z).im - f'.im * t := by
        show (f ⟨z.re + t, z.im⟩).im + -(f z).im + -(f'.re * 0 + f'.im * t) = _; grind
      rw [er] at h1; rw [ei] at h2; rw [hz]
      exact ⟨le_trans _ _ _ h1 hb', le_trans _ _ _ h2 hb'⟩
  -- 沿虛軸
  have hy : ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ t, LinearOrderedField.abs t < δ →
      LinearOrderedField.abs ((f ⟨z.re, z.im + t⟩).re - (f ⟨z.re, z.im⟩).re - (-f'.im) * t) ≤ ε * LinearOrderedField.abs t ∧
      LinearOrderedField.abs ((f ⟨z.re, z.im + t⟩).im - (f ⟨z.re, z.im⟩).im - f'.re * t) ≤ ε * LinearOrderedField.abs t :=
    fun ε hε => by
      obtain ⟨δ, hδ, hb⟩ := hf ε hε
      refine ⟨δ, hδ, fun t ht => ?_⟩
      have hw : (⟨z.re, z.im + t⟩ : Complex) - z = ofReal t * I := ext (by show z.re + -z.re = t * 0 - 0 * 1; grind)
        (by show z.im + t + -z.im = t * 1 + 0 * 0; grind)
      have hab : abs (ofReal t * I) = LinearOrderedField.abs t := by rw [abs_mul, abs_ofReal, abs_I, mul_one]
      have hb' := hb ⟨z.re, z.im + t⟩ (by rw [hw, hab]; exact ht)
      rw [hw, hab] at hb'
      have h1 := abs_re_le (f ⟨z.re, z.im + t⟩ - f z - f' * (ofReal t * I))
      have h2 := abs_im_le_abs (f ⟨z.re, z.im + t⟩ - f z - f' * (ofReal t * I))
      have er : (f ⟨z.re, z.im + t⟩ - f z - f' * (ofReal t * I)).re = (f ⟨z.re, z.im + t⟩).re - (f z).re - (-f'.im) * t := by
        show (f ⟨z.re, z.im + t⟩).re + -(f z).re + -(f'.re * (t * 0 - 0 * 1) - f'.im * (t * 1 + 0 * 0)) = _; grind
      have ei : (f ⟨z.re, z.im + t⟩ - f z - f' * (ofReal t * I)).im = (f ⟨z.re, z.im + t⟩).im - (f z).im - f'.re * t := by
        show (f ⟨z.re, z.im + t⟩).im + -(f z).im + -(f'.re * (t * 1 + 0 * 0) + f'.im * (t * 0 - 0 * 1)) = _; grind
      rw [er] at h1; rw [ei] at h2; rw [hz]
      exact ⟨le_trans _ _ _ h1 hb', le_trans _ _ _ h2 hb'⟩
  refine ⟨hasDerivAt_of_bound fun ε hε => ?_, hasDerivAt_of_bound fun ε hε => ?_,
    hasDerivAt_of_bound fun ε hε => ?_, hasDerivAt_of_bound fun ε hε => ?_⟩
  · obtain ⟨δ, hδ, hb⟩ := hx ε hε; exact ⟨δ, hδ, fun t ht => (hb t ht).1⟩
  · obtain ⟨δ, hδ, hb⟩ := hx ε hε; exact ⟨δ, hδ, fun t ht => (hb t ht).2⟩
  · obtain ⟨δ, hδ, hb⟩ := hy ε hε; exact ⟨δ, hδ, fun t ht => (hb t ht).1⟩
  · obtain ⟨δ, hδ, hb⟩ := hy ε hε; exact ⟨δ, hδ, fun t ht => (hb t ht).2⟩

end Complex

end Minilib
