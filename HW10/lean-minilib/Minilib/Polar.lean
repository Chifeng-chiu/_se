/-
# Minilib.Polar

複數的**極座標**。**本層零公理**，只依賴 `Pi`。

- `cos (−x) = cos x`、`sin (−x) = −sin x`（由加法公式與 `sin² + cos² = 1`）。
- `[0, π]` 上 `sin ≥ 0`（`[0, π/2]` 上 `sin` 遞增；`[π/2, π]` 上 `sin (π/2 + u) = cos u`）。
- **單位複數都是 `cis θ`**（`polar_unit`，`θ ∈ [0, 2π)`）：中間值定理在 `[0, π]` 上找 `cos θ₀ = Re z`，
  再依 `Im z` 的正負取 `θ₀` 或 `2π − θ₀`。
- **極座標** `z = |z| · cis θ`（`polar`，`z ≠ 0`）。

刻意不做：`θ` 的唯一性（輻角函數 `arg`）。
-/

import Minilib.Pi

set_option autoImplicit false

namespace Minilib

namespace Trig

open LinearOrderedField Ring CommRing Field Real RealAnalysis

/-- `cos (−x) = cos x`、`sin (−x) = −sin x`。 -/
theorem cos_neg_sin_neg (x : Real) : cos (-x) = cos x ∧ sin (-x) = -sin x := by
  have h := sin_add_cos_add x (-x)
  rw [show x + -x = 0 by grind, sin_zero, cos_zero] at h
  have h2 := sin_sq_add_cos_sq x
  obtain ⟨h3, h4⟩ := h
  constructor <;> grind

/-- `[0, π]` 上 `sin ≥ 0`。 -/
theorem sin_nonneg_of_le_pi {x : Real} (h0 : 0 ≤ x) (hx : x ≤ pi) : 0 ≤ sin x := by
  have hmono := sin_strictMono (X := halfPi) (fun t ht h => cos_pos_of_lt_halfPi (le_of_lt ht) h)
  by_cases h1 : x ≤ halfPi
  · by_cases h2 : x = 0
    · rw [h2, sin_zero]; exact le_refl 0
    · have := hmono 0 x (le_refl 0) ⟨h0, Ne.symm h2⟩ h1; rw [sin_zero] at this; exact le_of_lt this
  · -- `x = π/2 + u`，`sin x = cos u ≥ 0`
    obtain ⟨u, hu⟩ : ∃ u, u = x - halfPi := ⟨_, rfl⟩
    have hs : sin x = cos u := by
      rw [show x = halfPi + u by grind, (sin_add_cos_add halfPi u).1, sin_halfPi, cos_halfPi]; grind
    rw [hs]
    have hu0 : 0 ≤ u := by grind
    have hu1 : u ≤ halfPi := by unfold pi at hx; grind
    by_cases h3 : u = halfPi
    · rw [h3, cos_halfPi]; exact le_refl 0
    · exact le_of_lt (cos_pos_of_lt_halfPi hu0 ⟨hu1, h3⟩)

end Trig

namespace Complex

open LinearOrderedField Ring CommRing Field Real RealAnalysis Trig

/-- **單位複數都是 `cis θ`**，`0 ≤ θ < 2π`。 -/
theorem polar_unit {z : Complex} (h : normSq z = 1) :
    ∃ θ, 0 ≤ θ ∧ θ < pi + pi ∧ z = cis θ := by
  have hn : z.re * z.re + z.im * z.im = 1 := h
  have hre1 : z.re ≤ 1 := le_of_mul_self_le zero_le_one (by have := sq_nonneg z.im; grind)
  have hre2 : -z.re ≤ 1 := le_of_mul_self_le zero_le_one (by have := sq_nonneg z.im; grind)
  have hpi := pi_pos
  -- 中間值定理：`[0, π]` 上有 `cos θ₀ = Re z`
  obtain ⟨θ0, h0, hπ, hc⟩ := IVT (f := fun t => -cos t) (c := -z.re) (le_of_lt hpi)
    (fun t _ _ => continuousAt_neg (continuousAt_of_deriv (deriv_cos t)))
    (by show -cos 0 ≤ -z.re; rw [cos_zero]; grind) (by show -z.re ≤ -cos pi; rw [cos_pi]; grind)
  have hc' : cos θ0 = z.re := by have : -cos θ0 = -z.re := hc; grind
  have hsn := sin_nonneg_of_le_pi h0 hπ
  have hss : sin θ0 * sin θ0 = z.im * z.im := by have := sin_sq_add_cos_sq θ0; rw [hc'] at this; grind
  by_cases him : 0 ≤ z.im
  · refine ⟨θ0, h0, by grind, ext ?_ ?_⟩
    · exact hc'.symm
    · exact (eq_of_mul_self_eq hsn him hss).symm
  · -- `Im z < 0`：取 `2π − θ₀`
    have hs : sin θ0 = -z.im := eq_of_mul_self_eq hsn (by grind) (by grind)
    have hθ0 : θ0 ≠ 0 := fun e => by rw [e, sin_zero] at hs; grind
    obtain ⟨hcn, hsn'⟩ := cos_neg_sin_neg θ0
    refine ⟨pi + pi - θ0, by grind, ⟨by grind, by grind⟩, ext ?_ ?_⟩
    · show z.re = cos (pi + pi - θ0)
      rw [show pi + pi - θ0 = -θ0 + (pi + pi) by grind, cos_add_two_pi, hcn, hc']
    · show z.im = sin (pi + pi - θ0)
      rw [show pi + pi - θ0 = -θ0 + (pi + pi) by grind, sin_add_two_pi, hsn', hs]; grind

/-- **極座標** `z = |z| · cis θ`（`z ≠ 0`，`0 ≤ θ < 2π`）。 -/
theorem polar {z : Complex} (hz : z ≠ 0) :
    ∃ θ, 0 ≤ θ ∧ θ < pi + pi ∧ z = ofReal (abs z) * cis θ := by
  have ha : 0 < abs z := ⟨abs_nonneg z, fun e => hz (abs_eq_zero e.symm)⟩
  have hk := Field.mul_inv_cancel (abs z) (Ne.symm ha.right)
  obtain ⟨θ, h0, h1, hw⟩ := polar_unit (z := z * ofReal (Field.inv (abs z))) (by
    rw [normSq_mul, normSq_ofReal, ← mul_self_abs]; grind)
  refine ⟨θ, h0, h1, ?_⟩
  rw [← hw]
  apply ext
  · simp; grind
  · simp; grind

end Complex

end Minilib
