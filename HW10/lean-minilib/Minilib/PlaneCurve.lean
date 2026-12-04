/-
# Minilib.PlaneCurve

**平面曲線的微分幾何**（入門）。**本層零公理**（用到完備性：平方根、積分），依賴 `Substitution`、`Sqrt`。

曲線 `γ(t) = (x(t), y(t))`，一、二階導數 `x', y', x'', y''` 以函數給出。

- 速度平方 `|γ'|² = x'² + y'²`、速率 `|γ'| = √(x'² + y'²)`、弧長 `∫ₐᵇ |γ'|`。
- **曲率** `κ = (x'y'' − y'x'')/|γ'|³`。
- **圓** `(r cos t, r sin t)`：`|γ'| = r`、**`κ = 1/r`**、弧長 `∫₀^θ |γ'| = rθ`。
- **直線**曲率為 0；**函數圖形** `(t, f(t))` 的曲率分子為 `f''`。
-/

import Minilib.Substitution
import Minilib.Sqrt

set_option autoImplicit false

namespace Minilib

namespace Curve

open LinearOrderedField Ring CommRing Field Real RealAnalysis Trig Integral

/-- 曲率的分子 `x'y'' − y'x''`。 -/
noncomputable def curvNum (x' y' x'' y'' : Real → Real) (t : Real) : Real := x' t * y'' t - y' t * x'' t

/-- 速度平方 `x'² + y'²`。 -/
noncomputable def speedSq (x' y' : Real → Real) (t : Real) : Real := x' t * x' t + y' t * y' t

/-- 速率 `|γ'|`。 -/
noncomputable def speed (x' y' : Real → Real) (t : Real) : Real := Real.sqrt (speedSq x' y' t)

/-- **曲率** `κ = (x'y'' − y'x'')/|γ'|³`。 -/
noncomputable def curvature (x' y' x'' y'' : Real → Real) (t : Real) : Real :=
  curvNum x' y' x'' y'' t * inv (speed x' y' t * speed x' y' t * speed x' y' t)

/-- 弧長 `∫ₐᵇ |γ'|`。 -/
noncomputable def arcLength (x' y' : Real → Real) (a b : Real) : Real := integral (speed x' y') a b

section Circle

variable (r : Real)

/-- 圓 `(r cos t, r sin t)` 的一、二階導數：`x' = −r sin`、`y' = r cos`、`x'' = −r cos`、`y'' = −r sin`。 -/
theorem circle_deriv (t : Real) :
    HasDerivAt (fun s => r * cos s) t (-(r * sin t)) ∧ HasDerivAt (fun s => r * sin s) t (r * cos t) ∧
    HasDerivAt (fun s => -(r * sin s)) t (-(r * cos t)) ∧ HasDerivAt (fun s => r * cos s) t (-(r * sin t)) :=
  ⟨deriv_eq_of (deriv_const_mul r (deriv_cos t)) (by grind), deriv_const_mul r (deriv_sin t),
   deriv_neg (deriv_const_mul r (deriv_sin t)),
   deriv_eq_of (deriv_const_mul r (deriv_cos t)) (by grind)⟩

theorem circle_speedSq (t : Real) :
    speedSq (fun s => -(r * sin s)) (fun s => r * cos s) t = r * r := by
  unfold speedSq; have := sin_sq_add_cos_sq t; grind

theorem circle_curvNum (t : Real) :
    curvNum (fun s => -(r * sin s)) (fun s => r * cos s) (fun s => -(r * cos s)) (fun s => -(r * sin s)) t = r * r := by
  unfold curvNum; have := sin_sq_add_cos_sq t; grind

theorem circle_speed {r : Real} (hr : 0 < r) (t : Real) : speed (fun s => -(r * sin s)) (fun s => r * cos s) t = r := by
  unfold speed; rw [circle_speedSq]; exact Real.sqrt_mul_self (le_of_lt hr)

/-- **圓的曲率是 `1/r`**。 -/
theorem circle_curvature {r : Real} (hr : 0 < r) (t : Real) :
    curvature (fun s => -(r * sin s)) (fun s => r * cos s) (fun s => -(r * cos s)) (fun s => -(r * sin s)) t
      = inv r := by
  unfold curvature; rw [circle_curvNum, circle_speed hr]
  have i := mul_inv_cancel r (fun e => hr.2 e.symm)
  have h3 : r * r * r ≠ 0 := fun e => (mul_pos (mul_pos hr hr) hr).2 e.symm
  have i3 := mul_inv_cancel (r * r * r) h3
  -- `x·r = 1` ⇒ `x = 1/r`
  have key : r * r * inv (r * r * r) * r = 1 := by rw [← i3]; grind
  calc r * r * inv (r * r * r) = r * r * inv (r * r * r) * (r * inv r) := by rw [i, mul_one]
    _ = (r * r * inv (r * r * r) * r) * inv r := by grind
    _ = inv r := by rw [key, one_mul]

/-- **圓的弧長** `∫₀^θ |γ'| = rθ`。 -/
theorem circle_arcLength {r : Real} (hr : 0 < r) (θ : Real) :
    arcLength (fun s => -(r * sin s)) (fun s => r * cos s) 0 θ = r * θ := by
  unfold arcLength
  rw [show speed (fun s => -(r * sin s)) (fun s => r * cos s) = fun _ => r from funext (circle_speed hr),
    integral_const]; grind

end Circle

/-- **直線** `(a + ut, b + vt)` 的曲率為 0。 -/
theorem line_curvNum (u v t : Real) :
    curvNum (fun _ => u) (fun _ => v) (fun _ => 0) (fun _ => 0) t = 0 := by unfold curvNum; grind

/-- **函數圖形** `(t, f(t))` 的曲率分子是 `f''`。 -/
theorem graph_curvNum (f' f'' : Real → Real) (t : Real) :
    curvNum (fun _ => 1) f' (fun _ => 0) f'' t = f'' t := by unfold curvNum; grind

end Curve

end Minilib
