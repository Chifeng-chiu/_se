/-
# Examples.FDeriv

全微分的範例（同時是迴歸測試：編譯通過即所有範例成立）。
-/

import Minilib

set_option autoImplicit false

/-! ## 12. 全微分（`Minilib.FDeriv`） -/

namespace Examples.FDeriv

open Minilib Point

/-- `xy` 的全微分是 `(y, x)`（C¹ 判準）。 -/
example (p : Point) : HasFDerivAt (fun q => q.1 * q.2) p (p.2, p.1) := fderiv_xy p

/-- 全微分 ⇒ 梯度存在。 -/
example (f : Point → Minilib.Real) (p g : Point) (hf : HasFDerivAt f p g) : HasGrad f p g :=
  fderiv_grad hf

/-- **曲線上的鏈式法則**：沿直線 `s ↦ p + s·v` 走，`xy` 的變化率是 `∇(xy) · v`。 -/
example (p v : Point) (t : Minilib.Real) :
    LinearOrderedField.HasDerivAt (fun s => (p + scale s v).1 * (p + scale s v).2) t
      (dot ((p + scale t v).2, (p + scale t v).1) v) :=
  fderiv_comp_curve (f := fun q => q.1 * q.2) (fderiv_xy _) (curve_line p v t)

/-- **梯度定理**（v1.16）：`(y, x) = ∇(xy)` 沿任何可微曲線的線積分只看端點。 -/
example {γ γ' : Minilib.Real → Point} {a b : Minilib.Real} (hab : a ≤ b)
    (hγ : ∀ t, a ≤ t → t ≤ b → HasCurveDeriv γ t (γ' t))
    (hc : LinearOrderedField.ContinuousOn (fun t => dot (((γ t).2, (γ t).1) : Point) (γ' t)) a b) :
    lineIntegral (fun p => (p.2, p.1)) γ γ' a b = (γ b).1 * (γ b).2 - (γ a).1 * (γ a).2 :=
  line_integral_xy hab hγ hc

end Examples.FDeriv
