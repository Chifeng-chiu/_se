/-
# Minilib.Hyperbolic

**非歐幾何：Poincaré 上半平面**（入門）。**本層零公理**，依賴 `Geometry`。

點 `z = (x, y)`，`y > 0`。雙曲距離由不變量 `Δ(z, w) = |z − w|² / (Im z · Im w)` 決定
（`cosh d = 1 + Δ/2`）。以交叉相乘的形式 `|z − w|²·(Im z' Im w') = |z' − w'|²·(Im z Im w)` 陳述「不變」。

- 平移 `z ↦ z + b`、伸縮 `z ↦ az`（`a > 0`）、**反演 `z ↦ −1/z`** 都保持上半平面與 `Δ`。
- 這三種變換生成 `SL₂(ℝ)` 作用的所有 Möbius 變換，所以 `Δ` 是 Möbius 不變量。
-/

import Minilib.Geometry

set_option autoImplicit false

namespace Minilib

namespace Hyperbolic

open LinearOrderedField Ring CommRing Field Real

/-- `|z − w|²`。 -/
noncomputable def dsq (z w : Real × Real) : Real := (z.1 - w.1) * (z.1 - w.1) + (z.2 - w.2) * (z.2 - w.2)

/-- `Δ` 在變換 `T` 下不變（交叉相乘形式）。 -/
def Invariant (T : Real × Real → Real × Real) : Prop :=
  ∀ z w : Real × Real, 0 < z.2 → 0 < w.2 → dsq (T z) (T w) * (z.2 * w.2) = dsq z w * ((T z).2 * (T w).2)

/-- 平移 `z ↦ z + b`。 -/
noncomputable def translate (b : Real) (z : Real × Real) : Real × Real := (z.1 + b, z.2)

/-- 伸縮 `z ↦ az`。 -/
noncomputable def dilate (a : Real) (z : Real × Real) : Real × Real := (a * z.1, a * z.2)

/-- 反演 `z ↦ −1/z = (−x, y)/(x² + y²)`。 -/
noncomputable def invert (z : Real × Real) : Real × Real :=
  (-z.1 * inv (z.1 * z.1 + z.2 * z.2), z.2 * inv (z.1 * z.1 + z.2 * z.2))

theorem translate_invariant (b : Real) : Invariant (translate b) := fun z w _ _ => by
  unfold dsq translate; grind

theorem dilate_invariant (a : Real) : Invariant (dilate a) := fun z w _ _ => by
  unfold dsq dilate; grind

theorem dilate_upper {a : Real} (ha : 0 < a) {z : Real × Real} (hz : 0 < z.2) : 0 < (dilate a z).2 := mul_pos ha hz

theorem invert_upper {z : Real × Real} (hz : 0 < z.2) : 0 < (invert z).2 := by
  have hn : 0 < z.1 * z.1 + z.2 * z.2 := by have := sq_nonneg z.1; have := mul_pos hz hz; grind
  exact mul_pos hz (inv_pos hn)

/-- **反演保持 `Δ`**：`|1/z − 1/w|² = |z − w|²/(|z|²|w|²)`、`Im(−1/z) = Im z/|z|²`。 -/
theorem invert_invariant : Invariant invert := fun z w hz hw => by
  have hn1 : 0 < z.1 * z.1 + z.2 * z.2 := by have := sq_nonneg z.1; have := mul_pos hz hz; grind
  have hn2 : 0 < w.1 * w.1 + w.2 * w.2 := by have := sq_nonneg w.1; have := mul_pos hw hw; grind
  have i1 := mul_inv_cancel _ (fun e => hn1.2 e.symm)
  have i2 := mul_inv_cancel _ (fun e => hn2.2 e.symm)
  unfold dsq invert
  generalize inv (z.1 * z.1 + z.2 * z.2) = u at i1
  generalize inv (w.1 * w.1 + w.2 * w.2) = v at i2
  -- `|1/z − 1/w|² = |z − w|² u v`
  have key : (-z.1 * u - -w.1 * v) * (-z.1 * u - -w.1 * v) + (z.2 * u - w.2 * v) * (z.2 * u - w.2 * v)
      = ((z.1 - w.1) * (z.1 - w.1) + (z.2 - w.2) * (z.2 - w.2)) * (u * v) := by
    have e1 : (z.1 * z.1 + z.2 * z.2) * u * u = u := by rw [i1, one_mul]
    have e2 : (w.1 * w.1 + w.2 * w.2) * v * v = v := by rw [i2, one_mul]
    have e3 : u = u * ((w.1 * w.1 + w.2 * w.2) * v) := by rw [i2, mul_one]
    have e4 : v = v * ((z.1 * z.1 + z.2 * z.2) * u) := by rw [i1, mul_one]
    grind
  show ((-z.1 * u - -w.1 * v) * (-z.1 * u - -w.1 * v) + (z.2 * u - w.2 * v) * (z.2 * u - w.2 * v)) * (z.2 * w.2)
    = ((z.1 - w.1) * (z.1 - w.1) + (z.2 - w.2) * (z.2 - w.2)) * (z.2 * u * (w.2 * v))
  rw [key]; grind

end Hyperbolic

end Minilib
