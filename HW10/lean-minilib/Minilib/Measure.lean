/-
# Minilib.Measure

**有限測度**。**本層零公理**（用到完備性：級數），依賴 `SigmaAlgebra`、`Series`。

- `Pairwise A`：集合列兩兩不交。
- `FiniteMeasure M`：`μ : Set α → ℝ`，可測集上非負、`μ ∅ = 0`、**可數可加**
  （兩兩不交的可測列 ⇒ `Σ μ(Aₙ) = μ(⋃ Aₙ)`）。
- 推論：**有限可加** `μ(A ∪ B) = μA + μB`（不交）、**單調**、`μ(B \\ A) = μB − μA`（`A ⊆ B`）、
  **次可加** `μ(A ∪ B) ≤ μA + μB`、`μ A ≤ μ(univ)`。
-/

import Minilib.SigmaAlgebra
import Minilib.Series

set_option autoImplicit false

namespace Minilib

namespace MeasureTheory

open Set LinearOrderedField Ring CommRing Field Real Series Classical

variable {α : Type}

/-- 集合列兩兩不交。 -/
def Pairwise (A : Nat → Set α) : Prop := ∀ i j, i ≠ j → ∀ a, a ∈ A i → a ∈ A j → False

/-- **有限測度**（實數值）。 -/
structure FiniteMeasure (M : SigmaAlgebra α) where
  μ : Set α → Real
  nonneg : ∀ s, M.meas s → 0 ≤ μ s
  empty : μ ∅ = 0
  countable_add : ∀ A : Nat → Set α, (∀ n, M.meas (A n)) → Pairwise A →
    HasSum (fun n => μ (A n)) (μ (iUnion A))

namespace FiniteMeasure

variable {M : SigmaAlgebra α} (m : FiniteMeasure M)

/-- 兩個集合接上空集的集合列 `s, t, ∅, ∅, …`。 -/
def pairSeq (s t : Set α) : Nat → Set α := fun n => if n = 0 then s else if n = 1 then t else ∅

theorem eventually_const_hasSum {u : Nat → Real} {N : Nat} (h : ∀ n, N ≤ n → u n = 0) :
    HasSum u (partialSum u N) := by
  have hc : ∀ k, partialSum u (N + k) = partialSum u N := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => show partialSum u (N + k) + u (N + k) = _; rw [ih, h (N + k) (by omega), add_zero]
  intro ε hε
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = N + k := ⟨n - N, by omega⟩
  rw [hc, sub_self, abs_of_nonneg (le_refl 0)]; exact hε

/-- **有限可加**：`A ∩ B = ∅` ⇒ `μ(A ∪ B) = μA + μB`。 -/
theorem add_disjoint {s t : Set α} (hs : M.meas s) (ht : M.meas t) (hd : ∀ a, a ∈ s → a ∈ t → False) :
    m.μ (s ∪ t) = m.μ s + m.μ t := by
  have hm : ∀ n, M.meas (pairSeq s t n) := fun n => by
    unfold pairSeq; by_cases e0 : n = 0
    · simp only [e0, ite_true]; exact hs
    · by_cases e1 : n = 1
      · simp only [e1]; exact ht
      · simp only [e0, e1, ite_false]; exact M.empty_meas
  have hp : Pairwise (pairSeq s t) := fun i j hij a hi hj => by
    unfold pairSeq at hi hj
    by_cases i0 : i = 0 <;> by_cases i1 : i = 1 <;> by_cases j0 : j = 0 <;> by_cases j1 : j = 1 <;>
      simp only [i0, i1, j0, j1, ite_true, ite_false] at hi hj <;> first | omega | exact hd a hi hj | exact hd a hj hi | exact hi | exact hj
  have hU : iUnion (pairSeq s t) = s ∪ t := Set.ext fun a => by
    constructor
    · rintro ⟨n, hn⟩; unfold pairSeq at hn
      by_cases e0 : n = 0
      · simp only [e0, ite_true] at hn; exact Or.inl hn
      · by_cases e1 : n = 1
        · simp only [e1] at hn; exact Or.inr hn
        · simp only [e0, e1, ite_false] at hn; exact absurd hn id
    · rintro (h | h)
      · exact ⟨0, by unfold pairSeq; simp only [ite_true]; exact h⟩
      · exact ⟨1, by unfold pairSeq; simp only [show (1 : Nat) ≠ 0 by decide, ite_false, ite_true]; exact h⟩
  have h1 := m.countable_add _ hm hp
  rw [hU] at h1
  have h2 := eventually_const_hasSum (u := fun n => m.μ (pairSeq s t n)) (N := 2) (fun n hn => by
    show m.μ (pairSeq s t n) = 0
    unfold pairSeq; simp only [show n ≠ 0 by omega, show n ≠ 1 by omega, ite_false]; exact m.empty)
  have e : partialSum (fun n => m.μ (pairSeq s t n)) 2 = m.μ s + m.μ t := by
    show (0 : Real) + m.μ (pairSeq s t 0) + m.μ (pairSeq s t 1) = _
    unfold pairSeq; simp only [show (1 : Nat) ≠ 0 by decide, ite_true, ite_false]; rw [zero_add]
  rw [e] at h2
  exact hasSum_unique h1 h2

theorem union_diff_eq {s t : Set α} (h : s ⊆ t) : s ∪ (t \ s) = t := Set.ext fun a =>
  ⟨fun h' => h'.elim (fun h1 => h h1) (fun h2 => h2.1),
   fun h' => if hs : a ∈ s then Or.inl hs else Or.inr ⟨h', hs⟩⟩

/-- **`A ⊆ B` ⇒ `μ(B \\ A) = μB − μA`**。 -/
theorem measure_diff {s t : Set α} (hs : M.meas s) (ht : M.meas t) (h : s ⊆ t) :
    m.μ (t \ s) = m.μ t - m.μ s := by
  have := m.add_disjoint hs (M.diff_meas ht hs) (fun a h1 h2 => h2.2 h1)
  rw [union_diff_eq h] at this; grind

/-- **單調**。 -/
theorem mono {s t : Set α} (hs : M.meas s) (ht : M.meas t) (h : s ⊆ t) : m.μ s ≤ m.μ t := by
  have := m.measure_diff hs ht h; have := m.nonneg _ (M.diff_meas ht hs); grind

theorem le_univ {s : Set α} (hs : M.meas s) : m.μ s ≤ m.μ univ := m.mono hs M.univ_meas (fun a _ => mem_univ a)

/-- **次可加** `μ(A ∪ B) ≤ μA + μB`。 -/
theorem union_le {s t : Set α} (hs : M.meas s) (ht : M.meas t) : m.μ (s ∪ t) ≤ m.μ s + m.μ t := by
  have e : s ∪ t = s ∪ (t \ s) := Set.ext fun a =>
    ⟨fun h' => h'.elim Or.inl (fun h2 => if hs' : a ∈ s then Or.inl hs' else Or.inr ⟨h2, hs'⟩),
     fun h' => h'.elim Or.inl (fun h2 => Or.inr h2.1)⟩
  rw [e, m.add_disjoint hs (M.diff_meas ht hs) (fun a h1 h2 => h2.2 h1)]
  have := m.mono (M.diff_meas ht hs) ht (diff_subset t s); grind

end FiniteMeasure

end MeasureTheory

end Minilib
