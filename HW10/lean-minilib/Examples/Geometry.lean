/-
# Examples.Geometry

幾何的範例（同時是迴歸測試：編譯通過即所有範例成立）。
-/

import Minilib

set_option autoImplicit false

/-! ## 5. 幾何（`Minilib.Geometry`） -/

namespace Examples.Geometry

open Minilib Point Ring Field

/-- 距離平方的對稱性。 -/
example : distSq (0, 0) (1, 1) = distSq (1, 1) (0, 0) := distSq_comm _ _

/-- 距離平方的自反性。 -/
example (p : Point) : distSq p p = 0 := distSq_self p

/-- 退化情形的共線。 -/
example (p q : Point) : collinear p p q := collinear_self p q

/-- 共線的另兩個退化情形。 -/
example (p q : Point) : collinear p q p := collinear_left p q

example (p q : Point) : collinear p q q := collinear_right p q

/-- 距離平方為零等價於兩點相同。 -/
example (p : Point) : distSq p p = 0 ↔ p = p := distSq_eq_zero_iff p p

/-- 距離平方即差向量與自己的內積。 -/
example (p q : Point) : distSq p q = dot (subP p q) (subP p q) :=
  distSq_eq_dot_self p q

/-- 距離平方非負。 -/
example (p q : Point) : 0 ≤ distSq p q := distSq_nonneg p q

/-- 內積交換。 -/
example (u v : Point) : dot u v = dot v u := dot_comm u v

/-- 畢氏定理。 -/
example (p q r : Point) (h : dot (subP p q) (subP r q) = 0) :
    distSq p r = distSq p q + distSq q r := pythagoras p q r h

/-- 平行四邊形定律。 -/
example (u w : Point) :
    dot (u + w) (u + w) + dot (u + pneg w) (u + pneg w)
      = (dot u u + dot u u) + (dot w w + dot w w) :=
  parallelogram u w

/-- 縮放不破壞共線性。 -/
example (c : Real) (p q r : Point) (h : collinear p q r) :
    collinear (scale c p) (scale c q) (scale c r) := collinear_scale c p q r h

/-- 中點的差向量是半個差向量。 -/
example (p q : Point) : subP p (midpoint p q) = scale (inv 2) (subP p q) :=
  subP_midpoint_left p q

/-- 逆畢氏定理。 -/
example (p q r : Point) (h : distSq p r = distSq p q + distSq q r) :
    dot (subP p q) (subP r q) = 0 := pythagoras_converse p q r h

/-- 庫存定理：零向量在左邊的外積為零。 -/
example (u : Point) : cross zero u = 0 := cross_zero_left u

/-- 用本庫自己證一個新定理：零向量在右邊的外積也是零。 -/
example (u : Point) : cross u zero = 0 := by
  simp only [cross, zero]
  rw [mul_zero, mul_zero, sub_self]

/-- **Thales 定理**：直徑所對的圓周角是直角。 -/
example (A B C : Point) (h : distSq C (midpoint A B) = distSq A (midpoint A B)) :
    dot (subP A C) (subP B C) = 0 := thales A B C h

/-- **中線長公式（Apollonius）**：`|PA|² + |PB|² = 2|PM|² + 2|AM|²`。 -/
example (P A B : Point) :
    distSq P A + distSq P B = 2 * distSq P (midpoint A B) + 2 * distSq A (midpoint A B) :=
  apollonius P A B

/-- **餘弦定理（向量形式）**。 -/
example (p q r : Point) :
    distSq p r = distSq p q + distSq r q - 2 * dot (subP p q) (subP r q) := law_of_cosines p q r

/-- **外心存在**：不共線的三點有一點到三頂點等距。 -/
example (A B C : Point) (h : ¬ collinear A B C) :
    ∃ O : Point, distSq O A = distSq O B ∧ distSq O A = distSq O C :=
  circumcenter_exists A B C h

/-- **圓的曲率是 `1/r`**（v1.115）。 -/
example (r t : Minilib.Real) (hr : 0 < r) :
    Minilib.Curve.curvature (fun s => -(r * Minilib.Trig.sin s)) (fun s => r * Minilib.Trig.cos s)
      (fun s => -(r * Minilib.Trig.cos s)) (fun s => -(r * Minilib.Trig.sin s)) t = inv r :=
  Minilib.Curve.circle_curvature hr t

/-- **反演保持雙曲不變量**（v1.116）。 -/
example : Minilib.Hyperbolic.Invariant Minilib.Hyperbolic.invert := Minilib.Hyperbolic.invert_invariant

/-- **曲率在旋轉下不變**（v1.124）。 -/
example (c s : Minilib.Real) (hcs : c * c + s * s = 1) (x' y' x'' y'' : Minilib.Real → Minilib.Real) (t : Minilib.Real) :
    Minilib.Curve.curvature (Minilib.Curve.rotX c s x' y') (Minilib.Curve.rotY c s x' y')
      (Minilib.Curve.rotX c s x'' y'') (Minilib.Curve.rotY c s x'' y'') t = Minilib.Curve.curvature x' y' x'' y'' t :=
  Minilib.Curve.curvature_rot hcs x' y' x'' y'' t

/-- **Möbius 變換保持雙曲不變量**（v1.125）。 -/
example (a b c d : Minilib.Real) (h : a * d - b * c = 1) :
    Minilib.Hyperbolic.Invariant (Minilib.Hyperbolic.mobius a b c d) := Minilib.Hyperbolic.mobius_invariant h

end Examples.Geometry
