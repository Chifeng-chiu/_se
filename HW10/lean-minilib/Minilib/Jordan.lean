/-
# Minilib.Jordan

**Jordan 不等式** `sin x ≥ (2/π)·x`（`0 ≤ x ≤ π/2`）。**本層零公理**（用到完備性），依賴 `TrigIneq`、`Convex`。

- `−sin` 在 `[0, π/2]` 上凸（`(−sin)'' = sin ≥ 0`，`convex_of_deriv2_nonneg`）。
- **`jordan`**：`x = s·0 + (1 − s)·(π/2)`，`1 − s = x/(π/2)`；凸性給 `−sin x ≤ −(1 − s)`，即 `x ≤ (π/2)·sin x`。
-/

import Minilib.TrigIneq
import Minilib.Convex

set_option autoImplicit false

namespace Minilib

namespace Trig

open LinearOrderedField Ring CommRing Field Real RealAnalysis

theorem neg_sin_convex : ConvexOn (fun t => -sin t) 0 halfPi :=
  convex_of_deriv2_nonneg (f' := fun t => -cos t) (f'' := sin)
    (fun t _ _ => continuousAt_of_deriv (deriv_neg (deriv_sin t)))
    (fun t _ _ => deriv_neg (deriv_sin t))
    (fun t _ _ => deriv_eq_of (deriv_neg (deriv_cos t)) (by grind))
    (fun t h1 h2 => sin_nonneg_of_le_pi (le_of_lt h1) (by unfold pi; have := halfPi_pos; grind))

/-- **Jordan 不等式** `x ≤ (π/2)·sin x`（`0 ≤ x ≤ π/2`）。 -/
theorem jordan {x : Real} (h0 : 0 ≤ x) (h1 : x ≤ halfPi) : x ≤ halfPi * sin x := by
  have hp := halfPi_pos
  by_cases hx0 : x = 0
  · subst hx0; rw [sin_zero, mul_zero]; exact le_refl 0
  by_cases hx1 : x = halfPi
  · subst hx1; rw [sin_halfPi, mul_one]; exact le_refl _
  have ip : halfPi * inv halfPi = 1 := mul_inv_cancel _ (fun e => hp.2 e.symm)
  obtain ⟨u, hu⟩ : ∃ u, u = x * inv halfPi := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; exact mul_pos ⟨h0, fun e => hx0 e.symm⟩ (inv_pos hp)
  have hxu : u * halfPi = x := by rw [hu, mul_assoc, CommRing.mul_comm (inv halfPi), ip, mul_one]
  have hu1 : u < 1 := by
    by_cases h : u < 1
    · exact h
    · have := mul_le_mul_right (show 1 ≤ u by grind) (le_of_lt hp); grind
  have hc := neg_sin_convex 0 halfPi (1 - u) (le_refl 0) hp (le_refl _) (by grind) (by grind)
  rw [show (1 - u) * 0 + (1 - (1 - u)) * halfPi = x by grind] at hc
  simp only [sin_zero, sin_halfPi] at hc
  have := mul_le_mul_right (show u ≤ sin x by grind) (le_of_lt hp)
  grind

end Trig

end Minilib
