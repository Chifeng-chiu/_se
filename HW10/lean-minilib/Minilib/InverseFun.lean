/-
# Minilib.InverseFun

**實數的反函數定理**。**本層零公理**（用到完備性：IVT），依賴 `RealAnalysis`。

`f` 在 `[a, b]` 上連續且嚴格遞增 ⇒ 存在反函數 `g : [f a, f b] → [a, b]`：

- `f(g y) = y`、`g(f x) = x`（IVT 給存在，嚴格單調給唯一）；
- **`g` 在內點連續**（單調性直接給 `δ`）；
- **`g'(f x) = 1/f'(x)`**（`f'(x) ≠ 0`，用 `deriv_inverse_local`）。
-/

import Minilib.RealAnalysis

set_option autoImplicit false

namespace Minilib

namespace RealAnalysis

open LinearOrderedField Ring CommRing Field Real

attribute [local instance] Classical.propDecidable

/-- **實數的反函數定理**。 -/
theorem inverse_function {f : Real → Real} {a b : Real} (hab : a < b) (hc : ContinuousOn f a b)
    (hmono : ∀ x y, a ≤ x → x < y → y ≤ b → f x < f y) :
    ∃ g : Real → Real, (∀ y, f a ≤ y → y ≤ f b → a ≤ g y ∧ g y ≤ b ∧ f (g y) = y) ∧
      (∀ x, a ≤ x → x ≤ b → g (f x) = x) ∧ (∀ x, a < x → x < b → ContinuousAt g (f x)) ∧
      (∀ x d, a < x → x < b → HasDerivAt f x d → d ≠ 0 → HasDerivAt g (f x) (inv d)) := by
  have hex : ∀ y, f a ≤ y → y ≤ f b → ∃ x, a ≤ x ∧ x ≤ b ∧ f x = y := fun y h1 h2 => IVT (le_of_lt hab) hc h1 h2
  -- 嚴格單調 ⇒ 單射
  have hinj : ∀ x y, a ≤ x → x ≤ b → a ≤ y → y ≤ b → f x = f y → x = y := fun x y h1 h2 h3 h4 e => by
    rcases le_total x y with h | h
    · rcases em (x = y) with e' | e'
      · exact e'
      · exact absurd e (hmono x y h1 ⟨h, e'⟩ h4).2
    · rcases em (y = x) with e' | e'
      · exact e'.symm
      · exact absurd e.symm (hmono y x h3 ⟨h, e'⟩ h2).2
  have hml : ∀ x y, a ≤ x → x ≤ y → y ≤ b → f x ≤ f y := fun x y h1 h2 h3 => by
    rcases em (x = y) with e | e
    · rw [e]; exact LinearOrderedField.le_refl _
    · exact (hmono x y h1 ⟨h2, e⟩ h3).1
  obtain ⟨g, hg⟩ : ∃ g : Real → Real,
      g = fun y => if h : (f a ≤ y ∧ y ≤ f b) then Classical.choose (hex y h.1 h.2) else a := ⟨_, rfl⟩
  have spec : ∀ y, f a ≤ y → y ≤ f b → a ≤ g y ∧ g y ≤ b ∧ f (g y) = y := fun y h1 h2 => by
    rw [hg]; dsimp only; rw [dite_eq_left (show f a ≤ y ∧ y ≤ f b from ⟨h1, h2⟩)]
    exact Classical.choose_spec (hex y h1 h2)
  have left : ∀ x, a ≤ x → x ≤ b → g (f x) = x := fun x h1 h2 => by
    obtain ⟨s1, s2, s3⟩ := spec (f x) (hml a x (LinearOrderedField.le_refl _) h1 h2) (hml x b h1 h2 (LinearOrderedField.le_refl _))
    exact hinj _ _ s1 s2 h1 h2 s3
  have cont : ∀ x0, a < x0 → x0 < b → ContinuousAt g (f x0) := by
    intro x0 hx1 hx2 ε hε
    obtain ⟨η, hη, hηa, hηb, hηε⟩ : ∃ η, 0 < η ∧ a ≤ x0 - η ∧ x0 + η ≤ b ∧ η < ε := by
      refine ⟨LinearOrderedField.min (LinearOrderedField.min (x0 - a) (b - x0)) ε * Field.inv (1 + 1),
        mul_pos (lt_min (lt_min (by grind) (by grind)) hε) (inv_pos (by grind)), ?_, ?_, ?_⟩ <;>
      · have i2 := Field.mul_inv_cancel (1 + 1 : Real) (fun e => (show (0 : Real) < 1 + 1 by grind).2 e.symm)
        have m1 := min_le_left (LinearOrderedField.min (x0 - a) (b - x0)) ε
        have m2 := min_le_right (LinearOrderedField.min (x0 - a) (b - x0)) ε
        have m3 := min_le_left (x0 - a) (b - x0); have m4 := min_le_right (x0 - a) (b - x0)
        have hp := lt_min (lt_min (show 0 < x0 - a by grind) (show 0 < b - x0 by grind)) hε
        have : LinearOrderedField.min (LinearOrderedField.min (x0 - a) (b - x0)) ε * Field.inv (1 + 1)
            + LinearOrderedField.min (LinearOrderedField.min (x0 - a) (b - x0)) ε * Field.inv (1 + 1)
            = LinearOrderedField.min (LinearOrderedField.min (x0 - a) (b - x0)) ε := by grind
        have := mul_pos hp (inv_pos (show (0 : Real) < 1 + 1 by grind))
        grind
    have hlo := hmono (x0 - η) x0 hηa (by grind) (le_of_lt hx2)
    have hhi := hmono x0 (x0 + η) (le_of_lt hx1) (by grind) hηb
    refine ⟨LinearOrderedField.min (f x0 - f (x0 - η)) (f (x0 + η) - f x0), lt_min (by grind) (by grind),
      fun y _ hd => ?_⟩
    rw [dist_eq_abs] at hd
    have d1 := lt_of_lt_of_le hd (min_le_left _ _); have d2 := lt_of_lt_of_le hd (min_le_right _ _)
    have ya : f (x0 - η) < y := by grind [LinearOrderedField.abs]
    have yb : y < f (x0 + η) := by grind [LinearOrderedField.abs]
    have fa := hml a (x0 - η) (LinearOrderedField.le_refl _) hηa (by grind)
    have fb := hml (x0 + η) b (by grind) hηb (LinearOrderedField.le_refl _)
    obtain ⟨s1, s2, s3⟩ := spec y (by grind) (by grind)
    have g1 : x0 - η < g y := by
      rcases le_total (g y) (x0 - η) with h | h
      · exfalso; have := hml (g y) (x0 - η) s1 h (by grind); grind
      · rcases em (x0 - η = g y) with e | e
        · exfalso; rw [← e] at s3; grind
        · exact ⟨h, e⟩
    have g2 : g y < x0 + η := by
      rcases le_total (x0 + η) (g y) with h | h
      · exfalso; have := hml (x0 + η) (g y) (by grind) h s2; grind
      · rcases em (g y = x0 + η) with e | e
        · exfalso; rw [e] at s3; grind
        · exact ⟨h, e⟩
    rw [left x0 (le_of_lt hx1) (le_of_lt hx2)]
    grind [LinearOrderedField.abs]
  refine ⟨g, spec, left, cont, fun x0 d hx1 hx2 hd hd0 => ?_⟩
  have h1 := hmono a x0 (LinearOrderedField.le_refl _) hx1 (le_of_lt hx2)
  have h2 := hmono x0 b (le_of_lt hx1) hx2 (LinearOrderedField.le_refl _)
  exact deriv_inverse_local hd hd0 (r := LinearOrderedField.min (f x0 - f a) (f b - f x0)) (lt_min (by grind) (by grind))
    (fun y hy => by
      have d1 := lt_of_lt_of_le hy (min_le_left _ _); have d2 := lt_of_lt_of_le hy (min_le_right _ _)
      exact (spec y (by grind [LinearOrderedField.abs]) (by grind [LinearOrderedField.abs])).2.2)
    (left x0 (le_of_lt hx1) (le_of_lt hx2)) (cont x0 hx1 hx2)

end RealAnalysis

end Minilib
