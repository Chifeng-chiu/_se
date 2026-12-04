/-
# Minilib.PiBounds

**`π` 的估計 `3 < π < 3.2`**。**本層零公理**（用到完備性：均值定理），依賴 `TrigIneq`。

反覆用「導數非負 ⇒ 遞增」（`x ≥ 0`），從 `2(1 − cos x) ≤ x²` 出發一路往上（都乘去分母）：

- `6 sin x ≥ 6x − x³`、`24 cos x ≤ 24 − 12x² + x⁴`、
- `120 sin x ≤ 120x − 20x³ + x⁵`、`720 cos x ≥ 720 − 360x² + 30x⁴ − x⁶`。

於是 `cos 1.5 > 0`、`cos 1.6 < 0`。`cos` 在 `[0, π/2)` 上為正，而 `π/2 ≤ y ≤ π/2 + π` 時
`cos y = −sin(y − π/2) ≤ 0`，所以 `1.5 < π/2 < 1.6`。
-/

import Minilib.TrigIneq

set_option autoImplicit false

namespace Minilib

namespace Trig

open LinearOrderedField Ring CommRing Field Real RealAnalysis

/-- 乘上 `t` 的導數（單項式的導數一層一層堆）。 -/
theorem deriv_mul_id {f : Real → Real} {t f' : Real} (h : HasDerivAt f t f') :
    HasDerivAt (fun s => f s * s) t (f' * t + f t) :=
  deriv_eq_of (deriv_mul h (deriv_id t)) (by grind)

/-- `6 sin x ≥ 6x − x³`（`x ≥ 0`）。 -/
theorem sin_ge3 {x : Real} (hx : 0 ≤ x) : 6 * x - x * x * x ≤ 6 * sin x := by
  have := ge_of_deriv_nonneg (g := fun t => 6 * sin t - 6 * t + t * t * t)
    (fun t => deriv_add (deriv_sub (deriv_const_mul 6 (deriv_sin t)) (deriv_const_mul 6 (deriv_id t)))
      (deriv_mul_id (deriv_mul_id (deriv_id t))))
    (fun t _ => by have := one_sub_cos_le t; grind) hx
  simp only [sin_zero, mul_zero] at this; grind

/-- `24 cos x ≤ 24 − 12x² + x⁴`（`x ≥ 0`）。 -/
theorem cos_le4 {x : Real} (hx : 0 ≤ x) : 24 * cos x ≤ 24 - 12 * (x * x) + x * x * x * x := by
  have := ge_of_deriv_nonneg (g := fun t => 24 - 12 * (t * t) + t * t * t * t - 24 * cos t)
    (fun t => deriv_sub (deriv_add (deriv_sub (deriv_const 24 t) (deriv_const_mul 12 (deriv_mul_id (deriv_id t))))
      (deriv_mul_id (deriv_mul_id (deriv_mul_id (deriv_id t))))) (deriv_const_mul 24 (deriv_cos t)))
    (fun t ht => by have := sin_ge3 ht; grind) hx
  simp only [cos_zero, mul_zero] at this; grind

/-- `120 sin x ≤ 120x − 20x³ + x⁵`（`x ≥ 0`）。 -/
theorem sin_le5 {x : Real} (hx : 0 ≤ x) :
    120 * sin x ≤ 120 * x - 20 * (x * x * x) + x * x * x * x * x := by
  have := ge_of_deriv_nonneg (g := fun t => 120 * t - 20 * (t * t * t) + t * t * t * t * t - 120 * sin t)
    (fun t => deriv_sub (deriv_add (deriv_sub (deriv_const_mul 120 (deriv_id t))
      (deriv_const_mul 20 (deriv_mul_id (deriv_mul_id (deriv_id t)))))
      (deriv_mul_id (deriv_mul_id (deriv_mul_id (deriv_mul_id (deriv_id t))))))
      (deriv_const_mul 120 (deriv_sin t)))
    (fun t ht => by have := cos_le4 ht; grind) hx
  simp only [sin_zero, mul_zero] at this; grind

/-- `720 cos x ≥ 720 − 360x² + 30x⁴ − x⁶`（`x ≥ 0`）。 -/
theorem cos_ge6 {x : Real} (hx : 0 ≤ x) :
    720 - 360 * (x * x) + 30 * (x * x * x * x) - x * x * x * x * x * x ≤ 720 * cos x := by
  have := ge_of_deriv_nonneg
    (g := fun t => 720 * cos t - 720 + 360 * (t * t) - 30 * (t * t * t * t) + t * t * t * t * t * t)
    (fun t => deriv_add (deriv_sub (deriv_add (deriv_sub (deriv_const_mul 720 (deriv_cos t)) (deriv_const 720 t))
      (deriv_const_mul 360 (deriv_mul_id (deriv_id t))))
      (deriv_const_mul 30 (deriv_mul_id (deriv_mul_id (deriv_mul_id (deriv_id t))))))
      (deriv_mul_id (deriv_mul_id (deriv_mul_id (deriv_mul_id (deriv_mul_id (deriv_id t)))))))
    (fun t ht => by have := sin_le5 ht; grind) hx
  simp only [cos_zero, mul_zero] at this; grind

theorem one_lt_halfPi : 1 < halfPi := by
  by_cases h : 1 < halfPi
  · exact h
  · have h1 : halfPi ≤ 1 := by grind
    have := one_sub_cos_le halfPi; rw [cos_halfPi] at this
    have := mul_le_mul_right h1 (le_of_lt halfPi_pos); have := halfPi_pos; grind

/-- `π/2 ≤ y ≤ π/2 + π` ⇒ `cos y ≤ 0`。 -/
theorem cos_nonpos_of {y : Real} (h1 : halfPi ≤ y) (h2 : y ≤ halfPi + pi) : cos y ≤ 0 := by
  have e : y = halfPi + (y - halfPi) := by grind
  have hs := sin_nonneg_of_le_pi (x := y - halfPi) (by grind) (by grind)
  rw [e, (sin_add_cos_add _ _).2, cos_halfPi, sin_halfPi]; grind

/-- **`3 < π`**。 -/
theorem three_lt_pi : 3 < pi := by
  obtain ⟨y, hy⟩ : ∃ y : Real, 2 * y = 3 :=
    ⟨3 * inv 2, by rw [CommRing.mul_comm, mul_assoc, inv_mul_cancel (2 : Real) (fun e => (natCast_pos 2 (by decide)).2 e.symm), mul_one]⟩
  have hy0 : 0 ≤ y := by grind
  have p2 : (2 * y) * (2 * y) = 3 * 3 := by rw [hy]
  have p4 : (2 * y) * (2 * y) * (2 * y) * (2 * y) = 3 * 3 * 3 * 3 := by rw [hy]
  have p6 : (2 * y) * (2 * y) * (2 * y) * (2 * y) * (2 * y) * (2 * y) = 3 * 3 * 3 * 3 * 3 * 3 := by rw [hy]
  have hc := cos_ge6 hy0
  have hlt : y < halfPi := by
    by_cases h : y < halfPi
    · exact h
    · have := cos_nonpos_of (y := y) (by grind) (by have := one_lt_halfPi; unfold pi; grind); grind
  unfold pi; grind

/-- **`π < 3.2`**（`5π < 16`）。 -/
theorem pi_lt : 5 * pi < 16 := by
  obtain ⟨x, hx⟩ : ∃ x : Real, 5 * x = 8 :=
    ⟨8 * inv 5, by rw [CommRing.mul_comm, mul_assoc, inv_mul_cancel (5 : Real) (fun e => (natCast_pos 5 (by decide)).2 e.symm), mul_one]⟩
  have hx0 : 0 ≤ x := by grind
  have p2 : (5 * x) * (5 * x) = 8 * 8 := by rw [hx]
  have p4 : (5 * x) * (5 * x) * (5 * x) * (5 * x) = 8 * 8 * 8 * 8 := by rw [hx]
  have hc := cos_le4 hx0
  have hlt : halfPi < x := by
    by_cases h : halfPi < x
    · exact h
    · by_cases e : halfPi = x
      · have := cos_halfPi; rw [e] at this; grind
      · have := cos_pos_of_lt_halfPi hx0 ⟨by grind, fun h' => e h'.symm⟩; grind
  unfold pi; grind

end Trig

end Minilib
