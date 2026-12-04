/-
# Minilib.Caratheodory

**Carathéodory 可測集**構成代數。**本層零公理**，依賴 `OuterMeasure`。

- `IsCara m s`：對所有 `t`，`μ*(t) = μ*(t ∩ s) + μ*(t \\ s)`（`s` 把每個集合「乾淨地」切開）。
- `isCara_of_le`：只需檢查 `μ*(t ∩ s) + μ*(t \\ s) ≤ μ*(t)`（另一邊是次可加）。
- 空集、全集、**補集**、**聯集**、交集、差集都可測。
- **`add_inter`**：`s₁` 可測、`s₁ ∩ s₂ = ∅` ⇒ `μ*(t ∩ (s₁ ∪ s₂)) = μ*(t ∩ s₁) + μ*(t ∩ s₂)`。
-/

import Minilib.OuterMeasure

set_option autoImplicit false

namespace Minilib

namespace MeasureTheory

open Set LinearOrderedField Ring CommRing Field Real Series

variable {α : Type}

namespace OuterMeasure

variable (m : OuterMeasure α)

/-- **Carathéodory 可測**。 -/
def IsCara (s : Set α) : Prop := ∀ t, m.μ t = m.μ (t ∩ s) + m.μ (t \ s)

theorem inter_union_diff (t s : Set α) : (t ∩ s) ∪ (t \ s) = t := Set.ext fun a =>
  ⟨fun h => h.elim (fun h => h.1) (fun h => h.1),
   fun h => Classical.byCases (fun hs : a ∈ s => Or.inl ⟨h, hs⟩) (fun hs => Or.inr ⟨h, hs⟩)⟩

theorem isCara_of_le {s : Set α} (h : ∀ t, m.μ (t ∩ s) + m.μ (t \ s) ≤ m.μ t) : m.IsCara s := fun t => by
  have := m.union_le (t ∩ s) (t \ s); rw [inter_union_diff] at this
  have := h t; grind

theorem isCara_empty : m.IsCara ∅ := fun t => by
  have e1 : t ∩ ∅ = (∅ : Set α) := Set.ext fun _ => ⟨fun h => h.2, fun h => absurd h id⟩
  have e2 : t \ ∅ = t := Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, id⟩⟩
  rw [e1, e2, m.empty, zero_add]

theorem isCara_compl {s : Set α} (hs : m.IsCara s) : m.IsCara (compl s) := fun t => by
  have e1 : t ∩ compl s = t \ s := rfl
  have e2 : t \ compl s = t ∩ s := Set.ext fun _ =>
    ⟨fun h => ⟨h.1, Classical.byContradiction h.2⟩, fun h => ⟨h.1, fun h' => h' h.2⟩⟩
  rw [e1, e2, hs t]; grind

theorem isCara_univ : m.IsCara univ := by
  have := m.isCara_compl m.isCara_empty
  have e : compl (∅ : Set α) = univ := Set.ext fun a => ⟨fun _ => mem_univ a, fun _ h => h⟩
  rwa [e] at this

/-- **聯集**可測。 -/
theorem isCara_union {s₁ s₂ : Set α} (h1 : m.IsCara s₁) (h2 : m.IsCara s₂) : m.IsCara (s₁ ∪ s₂) :=
  m.isCara_of_le fun t => by
    have a1 := h1 t
    have a2 := h2 (t \ s₁)
    have e1 : (t ∩ s₁) ∪ ((t \ s₁) ∩ s₂) = t ∩ (s₁ ∪ s₂) := Set.ext fun a =>
      ⟨fun h => h.elim (fun h => ⟨h.1, Or.inl h.2⟩) (fun h => ⟨h.1.1, Or.inr h.2⟩),
       fun h => Classical.byCases (fun hs : a ∈ s₁ => Or.inl ⟨h.1, hs⟩)
         (fun hs => Or.inr ⟨⟨h.1, hs⟩, h.2.elim (fun h' => absurd h' hs) id⟩)⟩
    have e2 : (t \ s₁) \ s₂ = t \ (s₁ ∪ s₂) := Set.ext fun _ =>
      ⟨fun h => ⟨h.1.1, fun h' => h'.elim h.1.2 h.2⟩, fun h => ⟨⟨h.1, fun h' => h.2 (Or.inl h')⟩, fun h' => h.2 (Or.inr h')⟩⟩
    have b := m.union_le (t ∩ s₁) ((t \ s₁) ∩ s₂)
    rw [e1] at b; rw [e2] at a2
    grind

theorem isCara_inter {s₁ s₂ : Set α} (h1 : m.IsCara s₁) (h2 : m.IsCara s₂) : m.IsCara (s₁ ∩ s₂) := by
  have := m.isCara_compl (m.isCara_union (m.isCara_compl h1) (m.isCara_compl h2))
  have e : compl (compl s₁ ∪ compl s₂) = s₁ ∩ s₂ := Set.ext fun _ =>
    ⟨fun h => ⟨Classical.byContradiction fun h1 => h (Or.inl h1), Classical.byContradiction fun h2 => h (Or.inr h2)⟩,
     fun ⟨h1, h2⟩ h' => h'.elim (fun h => h h1) (fun h => h h2)⟩
  rwa [e] at this

theorem isCara_diff {s₁ s₂ : Set α} (h1 : m.IsCara s₁) (h2 : m.IsCara s₂) : m.IsCara (s₁ \ s₂) := by
  have := m.isCara_inter h1 (m.isCara_compl h2); exact this

/-- **在可測集上可加**：`s₁` 可測、`s₁ ∩ s₂ = ∅` ⇒ `μ*(t ∩ (s₁ ∪ s₂)) = μ*(t ∩ s₁) + μ*(t ∩ s₂)`。 -/
theorem add_inter {s₁ s₂ : Set α} (h1 : m.IsCara s₁) (hd : ∀ a, a ∈ s₁ → a ∈ s₂ → False) (t : Set α) :
    m.μ (t ∩ (s₁ ∪ s₂)) = m.μ (t ∩ s₁) + m.μ (t ∩ s₂) := by
  have := h1 (t ∩ (s₁ ∪ s₂))
  have e1 : t ∩ (s₁ ∪ s₂) ∩ s₁ = t ∩ s₁ := Set.ext fun _ => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Or.inl h.2⟩, h.2⟩⟩
  have e2 : (t ∩ (s₁ ∪ s₂)) \ s₁ = t ∩ s₂ := Set.ext fun a =>
    ⟨fun h => ⟨h.1.1, h.1.2.elim (fun h' => absurd h' h.2) id⟩, fun h => ⟨⟨h.1, Or.inr h.2⟩, fun h' => hd a h' h.2⟩⟩
  rw [e1, e2] at this; exact this

end OuterMeasure

end MeasureTheory

end Minilib
