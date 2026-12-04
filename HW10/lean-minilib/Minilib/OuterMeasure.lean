/-
# Minilib.OuterMeasure

**外測度**（實數值）。**本層零公理**（用到完備性：級數），依賴 `MeasureExamples`。

- `OuterMeasure α`：`μ*(∅) = 0`、**單調**、**可數次可加**（`Σ μ*(Aₙ) = S` ⇒ `μ*(⋃ Aₙ) ≤ S`）；定義在**所有**集合上。
- 推論：`μ* ≥ 0`、**有限次可加** `μ*(s ∪ t) ≤ μ*(s) + μ*(t)`。
- `FiniteMeasure` 在 `SigmaAlgebra.top` 上就是外測度（`toOuter`）。
-/

import Minilib.MeasureExamples

set_option autoImplicit false

namespace Minilib

namespace MeasureTheory

open Set LinearOrderedField Ring CommRing Field Real Series

variable {α : Type}

/-- **外測度**。 -/
structure OuterMeasure (α : Type) where
  μ : Set α → Real
  empty : μ ∅ = 0
  mono : ∀ {s t : Set α}, s ⊆ t → μ s ≤ μ t
  iUnion_le : ∀ (A : Nat → Set α) (S : Real), HasSum (fun n => μ (A n)) S → μ (iUnion A) ≤ S

namespace OuterMeasure

variable (m : OuterMeasure α)

theorem nonneg (s : Set α) : 0 ≤ m.μ s := by
  have := m.mono (fun a (h : a ∈ (∅ : Set α)) => absurd h id : (∅ : Set α) ⊆ s); rwa [m.empty] at this

/-- **有限次可加** `μ*(s ∪ t) ≤ μ*(s) + μ*(t)`。 -/
theorem union_le (s t : Set α) : m.μ (s ∪ t) ≤ m.μ s + m.μ t := by
  have h := m.iUnion_le (FiniteMeasure.pairSeq s t) (m.μ s + m.μ t) (by
    have h2 := FiniteMeasure.eventually_const_hasSum (u := fun n => m.μ (FiniteMeasure.pairSeq s t n))
      (N := 2) (fun n hn => by
        show m.μ (FiniteMeasure.pairSeq s t n) = 0
        unfold FiniteMeasure.pairSeq; simp only [show n ≠ 0 by omega, show n ≠ 1 by omega, ite_false]; exact m.empty)
    have e : partialSum (fun n => m.μ (FiniteMeasure.pairSeq s t n)) 2 = m.μ s + m.μ t := by
      show (0 : Real) + m.μ (FiniteMeasure.pairSeq s t 0) + m.μ (FiniteMeasure.pairSeq s t 1) = _
      unfold FiniteMeasure.pairSeq; simp only [show (1 : Nat) ≠ 0 by decide, ite_true, ite_false]; rw [zero_add]
    rwa [e] at h2)
  have hU : iUnion (FiniteMeasure.pairSeq s t) = s ∪ t := Set.ext fun a => by
    constructor
    · rintro ⟨n, hn⟩; unfold FiniteMeasure.pairSeq at hn
      by_cases e0 : n = 0
      · simp only [e0, ite_true] at hn; exact Or.inl hn
      · by_cases e1 : n = 1
        · simp only [e1] at hn; exact Or.inr hn
        · simp only [e0, e1, ite_false] at hn; exact absurd hn id
    · rintro (h | h)
      · exact ⟨0, by unfold FiniteMeasure.pairSeq; simp only [ite_true]; exact h⟩
      · exact ⟨1, by unfold FiniteMeasure.pairSeq; simp only [show (1 : Nat) ≠ 0 by decide, ite_false, ite_true]; exact h⟩
  rwa [hU] at h

end OuterMeasure

/-- 定義在所有集合上的有限測度就是外測度。 -/
def FiniteMeasure.toOuter (m : FiniteMeasure (SigmaAlgebra.top α)) : OuterMeasure α where
  μ := m.μ
  empty := m.empty
  mono h := m.mono trivial trivial h
  iUnion_le _ _ hS := m.iUnion_le (fun _ => trivial) hS

end MeasureTheory

end Minilib
