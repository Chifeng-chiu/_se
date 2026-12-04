/-
# Examples.Grind

`grind` 橋接（`Minilib.Grind`）的範例（同時是迴歸測試：編譯通過即所有範例成立）。
-/

import Minilib

set_option autoImplicit false

/-! ## `grind`：環恆等式與線性不等式 -/

namespace Examples.Grind

open Minilib Ring CommRing LinearOrderedField

/-- 任意交換環上的環恆等式（含減法與消去）。 -/
example {R : Type} [CommRing R] (a b : R) :
    (a + b) * (a - b) = a * a - b * b := by grind

/-- `ring_ac` 不會消去；`grind` 會。 -/
example {R : Type} [CommRing R] (a b c : R) :
    (a + b) * c - b * c = a * c := by grind

/-- 有序域上的線性不等式（`linarith` 型）。 -/
example {F : Type} [LinearOrderedField F] (a b c d : F)
    (h1 : a ≤ b) (h2 : c < d) : a + c < b + d := by grind

/-- 實數字面值。 -/
example (x : Minilib.Real) : x + x = 2 * x := by grind
example (x y : Minilib.Real) (h : 0 < x) (h2 : x < y) : 0 < 3 * y := by grind

/-- 非線性的符號事實要當提示餵給 `grind`（它的不等式推理是線性的）。 -/
example (a b c : Minilib.Real) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : c ≤ 0) : c ≤ a * b := by
  grind [mul_nonneg ha hb]

/-- 2×2 行列式乘法性：展開後一行。 -/
example {R : Type} [CommRing R] (a b c d e f g h : R) :
    (a * d - b * c) * (e * h - f * g) =
      (a * e + b * g) * (c * f + d * h) - (a * f + b * h) * (c * e + d * g) := by grind

end Examples.Grind
