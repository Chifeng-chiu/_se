/-
# Minilib.CurveRigid

**曲率在剛體運動下不變**；函數圖形的曲率公式。**本層零公理**（用到完備性：平方根），依賴 `PlaneCurve`。

- 旋轉 `(x, y) ↦ (cx − sy, sx + cy)`（`c² + s² = 1`）加平移：一、二階導數同樣被旋轉，
  **`x'y'' − y'x''` 與 `x'² + y'²` 都不變**，所以**曲率不變**。
- 函數圖形 `(t, f(t))`：**`κ = f''/(1 + f'²)^{3/2}`**。
-/

import Minilib.PlaneCurve

set_option autoImplicit false

namespace Minilib

namespace Curve

open LinearOrderedField Ring CommRing Field Real

/-- 旋轉後的向量場 `(cu − sv, su + cv)`。 -/
noncomputable def rotX (c s : Real) (u v : Real → Real) : Real → Real := fun t => c * u t - s * v t
noncomputable def rotY (c s : Real) (u v : Real → Real) : Real → Real := fun t => s * u t + c * v t

/-- 旋轉保持曲率分子。 -/
theorem curvNum_rot {c s : Real} (hcs : c * c + s * s = 1) (x' y' x'' y'' : Real → Real) (t : Real) :
    curvNum (rotX c s x' y') (rotY c s x' y') (rotX c s x'' y'') (rotY c s x'' y'') t = curvNum x' y' x'' y'' t := by
  unfold curvNum rotX rotY
  have : curvNum x' y' x'' y'' t = (x' t * y'' t - y' t * x'' t) * (c * c + s * s) := by
    unfold curvNum; rw [hcs, mul_one]
  grind

/-- 旋轉保持速率。 -/
theorem speedSq_rot {c s : Real} (hcs : c * c + s * s = 1) (x' y' : Real → Real) (t : Real) :
    speedSq (rotX c s x' y') (rotY c s x' y') t = speedSq x' y' t := by
  unfold speedSq rotX rotY
  have : x' t * x' t + y' t * y' t = (x' t * x' t + y' t * y' t) * (c * c + s * s) := by rw [hcs, mul_one]
  grind

/-- **曲率在剛體運動下不變**（平移不改變導數，旋轉見上）。 -/
theorem curvature_rot {c s : Real} (hcs : c * c + s * s = 1) (x' y' x'' y'' : Real → Real) (t : Real) :
    curvature (rotX c s x' y') (rotY c s x' y') (rotX c s x'' y'') (rotY c s x'' y'') t
      = curvature x' y' x'' y'' t := by
  unfold curvature speed; rw [curvNum_rot hcs, speedSq_rot hcs]

/-- 剛體運動後的曲線 `(cx − sy + p, sx + cy + q)` 的導數就是旋轉後的導數。 -/
theorem deriv_rigid {c s p q : Real} {x y x' y' : Real → Real} {t : Real}
    (hx : HasDerivAt x t (x' t)) (hy : HasDerivAt y t (y' t)) :
    HasDerivAt (fun r => c * x r - s * y r + p) t (rotX c s x' y' t) ∧
      HasDerivAt (fun r => s * x r + c * y r + q) t (rotY c s x' y' t) :=
  ⟨deriv_eq_of (deriv_add (deriv_sub (deriv_const_mul c hx) (deriv_const_mul s hy)) (deriv_const p t))
      (by unfold rotX; grind),
   deriv_eq_of (deriv_add (deriv_add (deriv_const_mul s hx) (deriv_const_mul c hy)) (deriv_const q t))
      (by unfold rotY; grind)⟩

/-- **函數圖形的曲率** `κ = f''/(1 + f'²)^{3/2}`。 -/
theorem graph_curvature (f' f'' : Real → Real) (t : Real) :
    curvature (fun _ => 1) f' (fun _ => 0) f'' t
      = f'' t * inv (Real.sqrt (1 + f' t * f' t) * Real.sqrt (1 + f' t * f' t) * Real.sqrt (1 + f' t * f' t)) := by
  unfold curvature speed speedSq; rw [graph_curvNum, one_mul]

end Curve

end Minilib
