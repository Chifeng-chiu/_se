/-
# Minilib.Mobius

**一般 Möbius 變換保持雙曲幾何**。**本層零公理**，依賴 `Hyperbolic`。

`z ↦ (az + b)/(cz + d)`（實係數、`ad − bc = 1`）：
- `c = 0`：`= (a/d)z + b/d`，先伸縮（`a/d = a² > 0`）再平移。
- `c ≠ 0`：`= a/c − 1/(c²(z + d/c))`，即「平移 `d/c` → 反演 `−1/z` → 伸縮 `1/c²` → 平移 `a/c`」。

**`invariant_comp`**：保持上半平面的不變變換合成仍不變。於是 **Möbius 變換保持上半平面與雙曲不變量**；
並驗證虛部公式 `Im M(z) = Im z/|cz + d|²`。
-/

import Minilib.Hyperbolic

set_option autoImplicit false

namespace Minilib

namespace Hyperbolic

open LinearOrderedField Ring CommRing Field Real

attribute [local instance] Classical.propDecidable

/-- 保持上半平面。 -/
def Upper (T : Real × Real → Real × Real) : Prop := ∀ z : Real × Real, 0 < z.2 → 0 < (T z).2

/-- **不變變換的合成仍不變**。 -/
theorem invariant_comp {T S : Real × Real → Real × Real} (hT : Invariant T) (hS : Invariant S) (hSu : Upper S) :
    Invariant (fun z => T (S z)) := fun z w hz hw => by
  have h1 := hS z w hz hw
  have h2 := hT (S z) (S w) (hSu z hz) (hSu w hw)
  have hp : 0 < (S z).2 * (S w).2 := mul_pos (hSu z hz) (hSu w hw)
  apply FTCbridge.cancel hp
  show dsq (T (S z)) (T (S w)) * (z.2 * w.2) * ((S z).2 * (S w).2)
    = dsq z w * ((T (S z)).2 * (T (S w)).2) * ((S z).2 * (S w).2)
  have : dsq (T (S z)) (T (S w)) * (z.2 * w.2) * ((S z).2 * (S w).2)
      = (dsq (T (S z)) (T (S w)) * ((S z).2 * (S w).2)) * (z.2 * w.2) := by grind
  rw [this, h2]
  have : dsq (S z) (S w) * ((T (S z)).2 * (T (S w)).2) * (z.2 * w.2)
      = (dsq (S z) (S w) * (z.2 * w.2)) * ((T (S z)).2 * (T (S w)).2) := by grind
  rw [this, h1]; grind
where
  FTCbridge.cancel {x y P : Real} (hP : 0 < P) (h : x * P = y * P) : x = y := by
    have := mul_inv_cancel P (fun e => hP.2 e.symm)
    calc x = x * P * inv P := by rw [mul_assoc, this, mul_one]
      _ = y * P * inv P := by rw [h]
      _ = y := by rw [mul_assoc, this, mul_one]

theorem upper_comp {T S : Real × Real → Real × Real} (hT : Upper T) (hS : Upper S) : Upper (fun z => T (S z)) :=
  fun z hz => hT _ (hS z hz)

theorem translate_upper (b : Real) : Upper (translate b) := fun _ h => h

/-- **Möbius 變換**（實係數，`ad − bc = 1`）。 -/
noncomputable def mobius (a b c d : Real) (z : Real × Real) : Real × Real :=
  if c = 0 then translate (b * inv d) (dilate (a * inv d) z)
  else translate (a * inv c) (dilate (inv (c * c)) (invert (translate (d * inv c) z)))

theorem cancel_pos {x y P : Real} (hP : 0 < P) (h : x * P = y * P) : x = y :=
  invariant_comp.FTCbridge.cancel hP h

theorem sq_pos_of_mul {c e : Real} (h : c * e = 1) : 0 < c * c := by
  refine ⟨sq_nonneg c, fun h0 => ?_⟩
  have : (c * e) * (c * e) = (c * c) * (e * e) := by grind
  rw [h, ← h0] at this; grind

theorem dilate_upper' {k : Real} (hk : 0 < k) : Upper (dilate k) := fun _ hz => dilate_upper hk hz

/-- `c = 0` 時的伸縮係數 `a/d > 0`。 -/
theorem scale_pos {a b c d : Real} (h : a * d - b * c = 1) (hc : c = 0) : 0 < a * inv d := by
  rw [hc] at h
  have had : a * d = 1 := by grind
  have hd : d ≠ 0 := fun e => by rw [e] at had; grind
  have i := mul_inv_cancel d hd
  have e : a * inv d = a * a := by
    have : inv d = a := by
      calc inv d = (a * d) * inv d := by rw [had, one_mul]
        _ = a * (d * inv d) := by grind
        _ = a := by rw [i, mul_one]
    rw [this]
  rw [e]; exact sq_pos_of_mul had

theorem cc_pos {c : Real} (hc : c ≠ 0) : 0 < c * c := sq_pos_of_mul (mul_inv_cancel c hc)

/-- **Möbius 變換保持上半平面**。 -/
theorem mobius_upper {a b c d : Real} (h : a * d - b * c = 1) : Upper (mobius a b c d) := fun z hz => by
  unfold mobius; split
  · rename_i hc; exact translate_upper _ _ (dilate_upper (scale_pos h hc) hz)
  · rename_i hc
    exact translate_upper _ _ (dilate_upper (inv_pos (cc_pos hc)) (invert_upper (translate_upper _ z hz)))

/-- **Möbius 變換保持雙曲不變量**。 -/
theorem mobius_invariant {a b c d : Real} (h : a * d - b * c = 1) : Invariant (mobius a b c d) := by
  by_cases hc : c = 0
  · have e : mobius a b c d = fun z => translate (b * inv d) (dilate (a * inv d) z) := by
      funext z; unfold mobius; rw [ite_eq_left hc]
    rw [e]; exact invariant_comp (translate_invariant _) (dilate_invariant _) (dilate_upper' (scale_pos h hc))
  · have e : mobius a b c d
        = fun z => translate (a * inv c) ((fun w => dilate (inv (c * c)) (invert (translate (d * inv c) w))) z) := by
      funext z; unfold mobius; rw [ite_eq_right hc]
    rw [e]
    refine invariant_comp (translate_invariant _) ?_ ?_
    · refine invariant_comp (dilate_invariant _) ?_ ?_
      · exact invariant_comp invert_invariant (translate_invariant _) (translate_upper _)
      · exact upper_comp (fun _ hz => invert_upper hz) (translate_upper _)
    · exact upper_comp (dilate_upper' (inv_pos (cc_pos hc))) (upper_comp (fun _ hz => invert_upper hz) (translate_upper _))

theorem inv_mul_inv' {x y : Real} (hx : 0 < x) (hy : 0 < y) : inv x * inv y = inv (x * y) := by
  have hxy := mul_pos hx hy
  have i1 := mul_inv_cancel x (fun e => hx.2 e.symm)
  have i2 := mul_inv_cancel y (fun e => hy.2 e.symm)
  have i3 := mul_inv_cancel (x * y) (fun e => hxy.2 e.symm)
  apply cancel_pos hxy
  rw [CommRing.mul_comm (inv (x * y)), i3]
  calc inv x * inv y * (x * y) = (x * inv x) * (y * inv y) := by grind
    _ = 1 := by rw [i1, i2, one_mul]

/-- **虛部公式** `Im M(z) = Im z / |cz + d|²`（`c ≠ 0`）。 -/
theorem mobius_im {a b c d : Real} (hc : c ≠ 0) (z : Real × Real) (hz : 0 < z.2) :
    (mobius a b c d z).2 = z.2 * inv ((c * z.1 + d) * (c * z.1 + d) + (c * z.2) * (c * z.2)) := by
  unfold mobius; rw [ite_eq_right hc]
  show inv (c * c) * (z.2 * inv ((z.1 + d * inv c) * (z.1 + d * inv c) + z.2 * z.2)) = _
  have hn : 0 < (z.1 + d * inv c) * (z.1 + d * inv c) + z.2 * z.2 := by
    have := sq_nonneg (z.1 + d * inv c); have := mul_pos hz hz; grind
  have ic := mul_inv_cancel c hc
  have e : c * c * ((z.1 + d * inv c) * (z.1 + d * inv c) + z.2 * z.2)
      = (c * z.1 + d) * (c * z.1 + d) + (c * z.2) * (c * z.2) := by
    have : c * (z.1 + d * inv c) = c * z.1 + d := by
      rw [left_distrib, show c * (d * inv c) = d * (c * inv c) by grind, ic, mul_one]
    grind
  rw [← e, ← inv_mul_inv' (cc_pos hc) hn]; grind

end Hyperbolic

end Minilib
