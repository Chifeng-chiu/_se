/-
# Minilib.Convex

凸函數與兩點 Jensen 不等式。**本層零公理**。

- 凸性 `ConvexOn f a b`：`[a, b]` 內任兩點 `x < y`、`0 < t < 1`，
  `f(t·x + (1 − t)·y) ≤ t·f(x) + (1 − t)·f(y)`（這就是兩點 Jensen 不等式）。
- **導數遞增 ⇒ 凸**（`convex_of_deriv_mono`）：在 `[x, z]` 與 `[z, y]` 各用一次均值定理。
- **二階導數非負 ⇒ 凸**（`convex_of_deriv2_nonneg`）。
- 中點形式：`f((x + y)/2) ≤ (f(x) + f(y))/2`（`jensen_midpoint`）。
-/

import Minilib.RealAnalysis

set_option autoImplicit false

namespace Minilib

namespace RealAnalysis

open LinearOrderedField Ring CommRing Field Real

/-- 在 `[a, b]` 上**凸**（兩點 Jensen 不等式）。 -/
def ConvexOn (f : Real → Real) (a b : Real) : Prop :=
  ∀ x y t, a ≤ x → x < y → y ≤ b → 0 < t → t < 1 →
    f (t * x + (1 - t) * y) ≤ t * f x + (1 - t) * f y

/-- 均值定理（保留 `c` 在子區間 `(x, y)` 內的資訊）。 -/
theorem mvt_between' {f f' : Real → Real} {a b x y : Real} (hcont : ContinuousOn f a b)
    (hdiff : ∀ t, a < t → t < b → HasDerivAt f t (f' t)) (hax : a ≤ x) (hxy : x < y)
    (hyb : y ≤ b) : ∃ c, x < c ∧ c < y ∧ f y - f x = f' c * (y - x) := by
  obtain ⟨c, hxc, hcy, hc⟩ := MVT hxy (continuousOn_sub hcont hax hyb)
    (fun t h1 h2 => hdiff t (lt_of_le_of_lt hax h1) (lt_of_lt_of_le h2 hyb))
  refine ⟨c, hxc, hcy, ?_⟩
  rw [hc, div_mul_cancel _ _ (Ne.symm (sub_pos hxy).right)]

/-- **導數遞增 ⇒ 凸**：設 `z = t·x + (1 − t)·y`，在 `[x, z]`、`[z, y]` 各用一次均值定理得 `c₁ < z < c₂`，
    於是 `t·f(x) + (1 − t)·f(y) − f(z) = t(1 − t)(y − x)(f'(c₂) − f'(c₁)) ≥ 0`。 -/
theorem convex_of_deriv_mono {f f' : Real → Real} {a b : Real} (hcont : ContinuousOn f a b)
    (hdiff : ∀ t, a < t → t < b → HasDerivAt f t (f' t))
    (hmono : ∀ u v, a < u → u ≤ v → v < b → f' u ≤ f' v) : ConvexOn f a b := by
  intro x y t hax hxy hyb ht0 ht1
  have h1t : 0 < 1 - t := sub_pos ht1
  have hD : 0 < y - x := sub_pos hxy
  have hxz : x < t * x + (1 - t) * y := lt_of_sub_pos (by have := mul_pos h1t hD; grind)
  have hzy : t * x + (1 - t) * y < y := lt_of_sub_pos (by have := mul_pos ht0 hD; grind)
  obtain ⟨c1, hxc1, hc1z, e1⟩ := mvt_between' hcont hdiff hax hxz (le_of_lt (lt_of_lt_of_le hzy hyb))
  obtain ⟨c2, hzc2, hc2y, e2⟩ :=
    mvt_between' hcont hdiff (le_trans _ _ _ hax (le_of_lt hxz)) hzy hyb
  have hc : f' c1 ≤ f' c2 :=
    hmono c1 c2 (lt_of_le_of_lt hax hxc1) (le_of_lt (lt_trans hc1z hzc2)) (lt_of_lt_of_le hc2y hyb)
  generalize hz : t * x + (1 - t) * y = z at *
  have hdiff' : t * f x + (1 - t) * f y - f z = t * (1 - t) * (y - x) * (f' c2 - f' c1) := by
    grind
  refine le_of_sub_nonneg' ?_
  rw [hdiff']
  exact mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt ht0) (le_of_lt h1t)) (le_of_lt hD))
    (sub_nonneg hc)

/-- **二階導數非負 ⇒ 凸**：`f'' ≥ 0` 使 `f'` 遞增，再用 `convex_of_deriv_mono`。 -/
theorem convex_of_deriv2_nonneg {f f' f'' : Real → Real} {a b : Real} (hcont : ContinuousOn f a b)
    (hdiff : ∀ t, a < t → t < b → HasDerivAt f t (f' t))
    (hdiff2 : ∀ t, a < t → t < b → HasDerivAt f' t (f'' t))
    (hpos : ∀ t, a < t → t < b → 0 ≤ f'' t) : ConvexOn f a b := by
  refine convex_of_deriv_mono hcont hdiff fun u v hau huv hvb => ?_
  have hin : ∀ t, u ≤ t → t ≤ v → a < t ∧ t < b := fun t h1 h2 =>
    ⟨lt_of_lt_of_le hau h1, lt_of_le_of_lt h2 hvb⟩
  exact monotone_of_deriv_nonneg (f := f') (f' := f'')
    (fun t h1 h2 => continuousAt_of_deriv (hdiff2 t (hin t h1 h2).left (hin t h1 h2).right))
    (fun t h1 h2 => hdiff2 t (hin t (le_of_lt h1) (le_of_lt h2)).left
      (hin t (le_of_lt h1) (le_of_lt h2)).right)
    (fun t h1 h2 => hpos t (hin t (le_of_lt h1) (le_of_lt h2)).left
      (hin t (le_of_lt h1) (le_of_lt h2)).right)
    u v (le_refl u) huv (le_refl v)

/-- **Jensen（中點形式）**：凸函數滿足 `f((x + y)/2) ≤ (f(x) + f(y))/2`。 -/
theorem jensen_midpoint {f : Real → Real} {a b x y : Real} (hc : ConvexOn f a b)
    (hax : a ≤ x) (hxy : x < y) (hyb : y ≤ b) :
    f ((x + y) * inv 2) ≤ (f x + f y) * inv 2 := by
  have hk : inv (2 : Real) + inv 2 = 1 := inv_natCast_pair
  have hpos : (0 : Real) < inv 2 := inv_pos two_pos
  have h := hc x y (inv 2) hax hxy hyb hpos (by grind)
  have e1 : inv (2 : Real) * x + (1 - inv 2) * y = (x + y) * inv 2 := by grind
  rw [e1] at h; grind

end RealAnalysis

end Minilib
