/-
# Minilib.SinLimit

**`lim_{x→0} sin x / x = 1`**。**本層零公理**（用到完備性：均值定理），依賴 `PiBounds`。

- `sin_div_bound`：`x ≠ 0` ⇒ `|sin x / x − 1| ≤ x²`（`6x − x³ ≤ 6 sin x ≤ 6x`，`x > 0`；負的 `x` 用 `sin(−x) = −sin x`，
  兩邊乘上 `1/x` 或 `−1/x ≥ 0`）。
- **`tendsTo_sin_div`**：取 `δ = min(1, ε)`，`|x| < δ` ⇒ `x² ≤ |x| < ε`。
-/

import Minilib.PiBounds

set_option autoImplicit false

namespace Minilib

namespace Trig

open LinearOrderedField Ring CommRing Field Real RealAnalysis

/-- `x ≠ 0` ⇒ `|sin x / x − 1| ≤ x²`。 -/
theorem sin_div_bound {x : Real} (hx : x ≠ 0) :
    LinearOrderedField.abs (sin x * inv x - 1) ≤ x * x := by
  have hs : x * inv x = 1 := mul_inv_cancel x hx
  rcases le_total 0 x with h | h
  · have hpos : 0 < x := ⟨h, fun e => hx e.symm⟩
    have hi := le_of_lt (inv_pos hpos)
    have a1 := mul_le_mul_right (sin_ge3 h) hi
    have a2 := mul_le_mul_right (show 6 * sin x ≤ 6 * x by have := (sin_bounds h).2; grind) hi
    have e1 : (6 * x - x * x * x) * inv x = 6 - x * x := by grind
    have e2 : 6 * x * inv x = 6 := by grind
    rw [e1] at a1; rw [e2] at a2
    have := sq_nonneg x
    grind [LinearOrderedField.abs]
  · have ht : 0 ≤ -x := by grind
    have hneg : 0 ≤ -inv x := by
      by_cases hi : 0 ≤ inv x
      · have := mul_le_mul_right h hi; grind
      · grind
    have hsin := (cos_neg_sin_neg x).2
    have a1 := mul_le_mul_right (sin_ge3 ht) hneg
    have a2 := mul_le_mul_right (show 6 * sin (-x) ≤ 6 * -x by have := (sin_bounds ht).2; grind) hneg
    rw [hsin] at a1 a2
    have e1 : (6 * -x - -x * -x * -x) * -inv x = 6 - x * x := by grind
    have e2 : 6 * -x * -inv x = 6 := by grind
    have e3 : 6 * -sin x * -inv x = 6 * (sin x * inv x) := by grind
    rw [e1, e3] at a1; rw [e2, e3] at a2
    have := sq_nonneg x
    grind [LinearOrderedField.abs]

/-- **`lim_{x→0} sin x / x = 1`**。 -/
theorem tendsTo_sin_div : TendsTo (fun x => sin x * inv x) 0 1 := by
  intro ε hε
  have key : ∀ δ : Real, 0 < δ → δ ≤ 1 → δ ≤ ε →
      ∀ x, x ≠ 0 → LinearOrderedField.abs x < δ → LinearOrderedField.abs (sin x * inv x - 1) < ε := by
    intro δ _ h1 h2 x hx hd
    have hb := sin_div_bound hx
    have ha := abs_nonneg x
    have hsq : x * x = LinearOrderedField.abs x * LinearOrderedField.abs x := by
      rw [← LinearOrderedField.abs_mul, abs_of_nonneg (sq_nonneg x)]
    have := mul_le_mul_right (show LinearOrderedField.abs x ≤ 1 by grind) ha
    grind
  by_cases h : ε ≤ 1
  · exact ⟨ε, hε, fun x hx hd => key ε hε h (le_refl ε) x hx (by rw [dist_eq_abs, sub_zero] at hd; exact hd)⟩
  · exact ⟨1, zero_lt_one, fun x hx hd => key 1 zero_lt_one (le_refl 1) (by grind) x hx (by rw [dist_eq_abs, sub_zero] at hd; exact hd)⟩

end Trig

end Minilib
