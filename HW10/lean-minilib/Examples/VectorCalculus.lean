/-
# Examples.VectorCalculus

向量微積分的範例（同時是迴歸測試：編譯通過即所有範例成立）。
-/

import Minilib

set_option autoImplicit false

/-! ## 11. 向量微積分（`Minilib.VectorCalculus`） -/

namespace Examples.VectorCalculus

open Minilib Point

/-- 直線 `s ↦ p + s·v` 的速度是 `v`。 -/
example (p v : Point) (t : Minilib.Real) : HasCurveDeriv (fun s => p + scale s v) t v :=
  curve_line p v t

/-- **圓上的切向量垂直於半徑**。 -/
example (γ : Minilib.Real → Point) (t R : Minilib.Real) (v : Point)
    (hR : ∀ s, dot (γ s) (γ s) = R) (hγ : HasCurveDeriv γ t v) : dot (γ t) v = 0 :=
  tangent_perp_radius hR hγ

/-- `∇(xy) = (y, x)`；旋轉場 `(−y, x)` 的旋度是 2。 -/
example (p : Point) : HasGrad (fun q => q.1 * q.2) p (p.2, p.1) := grad_xy p
example (p : Point) : HasCurl (fun q => (-q.2, q.1)) p (1 + 1) := curl_rot p

/-- **Schwarz 定理**：混合偏導可交換。 -/
example (f fx fy fxy fyx : Point → Minilib.Real) (p : Point) (r : Minilib.Real) (hr : 0 < r)
    (hfx : ∀ q, boxDist q p < r → HasPartialX f q (fx q))
    (hfy : ∀ q, boxDist q p < r → HasPartialY f q (fy q))
    (hfxy : ∀ q, boxDist q p < r → HasPartialY fx q (fxy q))
    (hfyx : ∀ q, boxDist q p < r → HasPartialX fy q (fyx q))
    (hc1 : LinearOrderedField.ContinuousAt fxy p) (hc2 : LinearOrderedField.ContinuousAt fyx p) : fxy p = fyx p :=
  schwarz hr hfx hfy hfxy hfyx hc1 hc2

end Examples.VectorCalculus
