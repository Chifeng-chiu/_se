/-
# Minilib.IntegralMVT

**積分均值定理**與**冪函數的積分**。**本層零公理**（用到完備性），依賴 `FTC`。

- **積分均值定理**（`integral_mvt`）：`f` 在 `[a, b]` 上連續、`a < b` ⇒ 有 `c ∈ [a, b]` 使 `∫ₐᵇ f = f(c)(b − a)`。
  由極值定理取最小值 `m`、最大值 `M`，`m(b − a) ≤ ∫ f ≤ M(b − a)`，再用中間值定理。
- **`∫ₐᵇ xⁿ = (bⁿ⁺¹ − aⁿ⁺¹)/(n + 1)`**（`integral_npow`）。
-/

import Minilib.FTC

set_option autoImplicit false

namespace Minilib

namespace FTC

open LinearOrderedField Ring CommRing Field Real RealAnalysis Integral

/-- **積分均值定理**。 -/
theorem integral_mvt {f : Real → Real} {a b : Real} (hab : a < b) (hf : ContinuousOn f a b) :
    ∃ c, a ≤ c ∧ c ≤ b ∧ integral f a b = f c * (b - a) := by
  obtain ⟨x2, h21, h22, hmax⟩ := EVT (le_of_lt hab) hf
  obtain ⟨x1, h11, h12, hmin⟩ := EVT_min (le_of_lt hab) hf
  obtain ⟨h1, h2⟩ := integral_bounds (le_of_lt hab) hf hmin hmax
  have hba : 0 < b - a := sub_pos hab
  have hk := Field.mul_inv_cancel _ (Ne.symm hba.right)
  obtain ⟨y, hy⟩ : ∃ y, y = integral f a b * Field.inv (b - a) := ⟨_, rfl⟩
  have hyI : y * (b - a) = integral f a b := by rw [hy]; grind
  -- `m ≤ y ≤ M`
  have hmy : f x1 ≤ y := le_of_not_lt fun hlt => by
    have := mul_lt_mul_right hlt hba; grind
  have hyM : y ≤ f x2 := le_of_not_lt fun hlt => by
    have := mul_lt_mul_right hlt hba; grind
  -- 中間值定理（在 `x₁`、`x₂` 之間）
  rcases le_total x1 x2 with h | h
  · obtain ⟨c, hc1, hc2, hc⟩ := IVT h (continuousOn_sub hf h11 h22) hmy hyM
    exact ⟨c, by grind, by grind, by rw [hc, hyI]⟩
  · obtain ⟨c, hc1, hc2, hc⟩ := IVT (f := fun x => -f x) (c := -y) h
      (fun x h1 h2 => continuousAt_neg (continuousOn_sub hf h21 h12 x h1 h2))
      (by show -f x2 ≤ -y; grind) (by show -y ≤ -f x1; grind)
    exact ⟨c, by grind, by grind, by
      have : f c = y := by have : -f c = -y := hc; grind
      rw [this, hyI]⟩

/-- **`∫ₐᵇ xⁿ = (bⁿ⁺¹ − aⁿ⁺¹)/(n + 1)`**。 -/
theorem integral_npow {a b : Real} (hab : a ≤ b) (n : Nat) :
    integral (fun x => npow x n) a b = (npow b (n + 1) - npow a (n + 1)) * Field.inv (natCast n + 1) := by
  have hk := Field.mul_inv_cancel _ (Ne.symm (Series.natCast_succ_pos n).right)
  have hd : ∀ t, HasDerivAt (fun x => npow x (n + 1) * Field.inv (natCast n + 1)) t (npow t n) := fun t =>
    deriv_eq_of (deriv_mul (deriv_npow (n + 1) t) (deriv_const _ t)) (by
      show (natCast n + 1) * npow t n * Field.inv (natCast n + 1) + npow t (n + 1) * 0 = npow t n
      grind)
  rw [ftc2 hab (fun t _ _ => continuousAt_of_deriv (hd t)) (fun t _ _ => hd t)
    (fun t _ _ => continuousAt_of_deriv (deriv_npow n t))]
  grind

end FTC

end Minilib
