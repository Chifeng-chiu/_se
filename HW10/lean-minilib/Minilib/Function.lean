/-
# Minilib.Function

函數的基本性質：單射、滿射、雙射、合成、反函數。**本層零公理**。

- `Function.Injective`、`Function.Surjective`、`Function.LeftInverse`、`Function.RightInverse`
  **沿用 Lean core 的定義**（與 Mathlib 相容）；本檔補上 `Bijective` 與其定理。
- 合成保持單射／滿射／雙射；`g ∘ f` 單射 ⇒ `f` 單射，`g ∘ f` 滿射 ⇒ `g` 滿射。
- 左（右）反函數 ⇒ 單射（滿射）；**雙射 ⇔ 有雙邊反函數**（`bijective_iff_has_inverse`）。
- 與 `Set` 的關係：單射時 `f⁻¹(f(s)) = s`、`f(s ∩ t) = f(s) ∩ f(t)`；滿射時 `f(f⁻¹(t)) = t`。
- **Cantor 定理**（`cantor`）：不存在 `α → Set α` 的滿射。
-/

import Minilib.Set

set_option autoImplicit false

namespace Minilib

namespace Fn

universe u v w

variable {α : Type u} {β : Type v} {γ : Type w}

open Set

/-- **雙射**：既單射又滿射。 -/
def Bijective (f : α → β) : Prop := Function.Injective f ∧ Function.Surjective f

/-! ## 恆等與合成 -/

theorem injective_id : Function.Injective (fun x : α => x) := fun _ _ h => h

theorem surjective_id : Function.Surjective (fun x : α => x) := fun b => ⟨b, rfl⟩

theorem bijective_id : Bijective (fun x : α => x) := ⟨injective_id, surjective_id⟩

/-- 單射的合成是單射。 -/
theorem injective_comp {g : β → γ} {f : α → β} (hg : Function.Injective g)
    (hf : Function.Injective f) : Function.Injective (fun x => g (f x)) :=
  fun _ _ h => hf (hg h)

/-- 滿射的合成是滿射。 -/
theorem surjective_comp {g : β → γ} {f : α → β} (hg : Function.Surjective g)
    (hf : Function.Surjective f) : Function.Surjective (fun x => g (f x)) := by
  intro c
  obtain ⟨b, hb⟩ := hg c
  obtain ⟨a, ha⟩ := hf b
  exact ⟨a, by show g (f a) = c; rw [ha, hb]⟩

/-- 雙射的合成是雙射。 -/
theorem bijective_comp {g : β → γ} {f : α → β} (hg : Bijective g) (hf : Bijective f) :
    Bijective (fun x => g (f x)) :=
  ⟨injective_comp hg.left hf.left, surjective_comp hg.right hf.right⟩

/-- `g ∘ f` 單射 ⇒ `f` 單射。 -/
theorem injective_of_comp {g : β → γ} {f : α → β}
    (h : Function.Injective (fun x => g (f x))) : Function.Injective f :=
  fun a b hab => h (by show g (f a) = g (f b); rw [hab])

/-- `g ∘ f` 滿射 ⇒ `g` 滿射。 -/
theorem surjective_of_comp {g : β → γ} {f : α → β}
    (h : Function.Surjective (fun x => g (f x))) : Function.Surjective g := by
  intro c
  obtain ⟨a, ha⟩ := h c
  exact ⟨f a, ha⟩

/-! ## 反函數 -/

/-- 有左反函數（`g (f x) = x`）⇒ 單射。 -/
theorem injective_of_leftInverse {f : α → β} {g : β → α} (h : Function.LeftInverse g f) :
    Function.Injective f := fun a b hab => by rw [← h a, ← h b, hab]

/-- 有右反函數（`f (g y) = y`）⇒ 滿射。 -/
theorem surjective_of_rightInverse {f : α → β} {g : β → α} (h : Function.RightInverse g f) :
    Function.Surjective f := fun b => ⟨g b, h b⟩

/-- **雙射 ⇔ 有雙邊反函數**（`⇒` 用選擇：對每個 `y` 取一個原像）。 -/
theorem bijective_iff_has_inverse {f : α → β} :
    Bijective f ↔ ∃ g : β → α, Function.LeftInverse g f ∧ Function.RightInverse g f := by
  constructor
  · intro ⟨hinj, hsurj⟩
    let g : β → α := fun b => Classical.choose (hsurj b)
    have hg : ∀ b, f (g b) = b := fun b => Classical.choose_spec (hsurj b)
    exact ⟨g, fun a => hinj (hg (f a)), hg⟩
  · intro ⟨g, hl, hr⟩
    exact ⟨injective_of_leftInverse hl, surjective_of_rightInverse hr⟩

/-- 反函數唯一：兩個雙邊反函數相等。 -/
theorem inverse_unique {f : α → β} {g h : β → α} (hg : Function.RightInverse g f)
    (hh : Function.LeftInverse h f) : ∀ b, g b = h b := fun b =>
  calc g b = h (f (g b)) := (hh (g b)).symm
    _ = h b := by rw [hg b]

/-! ## 與集合的關係 -/

/-- 單射 ⇒ `f⁻¹(f(s)) = s`。 -/
theorem preimage_image_of_injective {f : α → β} (hf : Function.Injective f) (s : Set α) :
    preimage f (image f s) = s := by
  apply Set.ext
  intro a
  constructor
  · intro ⟨x, hx, hfx⟩
    rw [← hf hfx]; exact hx
  · intro ha
    exact ⟨a, ha, rfl⟩

/-- 滿射 ⇒ `f(f⁻¹(t)) = t`。 -/
theorem image_preimage_of_surjective {f : α → β} (hf : Function.Surjective f) (t : Set β) :
    image f (preimage f t) = t := by
  apply Set.ext
  intro b
  constructor
  · intro ⟨a, ha, hab⟩
    rw [← hab]; exact ha
  · intro hb
    obtain ⟨a, ha⟩ := hf b
    exact ⟨a, by show f a ∈ t; rw [ha]; exact hb, ha⟩

/-- 單射 ⇒ `f(s ∩ t) = f(s) ∩ f(t)`。 -/
theorem image_inter_of_injective {f : α → β} (hf : Function.Injective f) (s t : Set α) :
    image f (s ∩ t) = image f s ∩ image f t := by
  apply Set.ext
  intro b
  constructor
  · intro ⟨a, ⟨has, hat⟩, hab⟩
    exact ⟨⟨a, has, hab⟩, ⟨a, hat, hab⟩⟩
  · intro ⟨⟨a, has, hab⟩, ⟨a', hat, hab'⟩⟩
    have he : a = a' := hf (by rw [hab, hab'])
    exact ⟨a, ⟨has, by rw [he]; exact hat⟩, hab⟩

/-! ## Cantor 定理 -/

/-- **Cantor 定理**：沒有從 `α` 到 `Set α` 的滿射（對角論證：`{x | x ∉ f x}` 不在值域中）。 -/
theorem cantor (f : α → Set α) : ¬ Function.Surjective f := by
  intro hsurj
  obtain ⟨a, ha⟩ := hsurj (fun x => ¬ x ∈ f x)
  have h : a ∈ f a ↔ ¬ a ∈ f a := by
    constructor
    · intro hmem; have := hmem; rw [ha] at this; exact this
    · intro hn; rw [ha]; exact hn
  cases em (a ∈ f a) with
  | inl hin => exact (h.mp hin) hin
  | inr hout => exact hout (h.mpr hout)

end Fn

end Minilib
