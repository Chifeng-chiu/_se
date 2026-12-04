/-
# Minilib.SigmaAlgebra

**σ-代數**（測度論的第一步）。**本層零公理**，依賴 `Set`。

- `iUnion A`、`iInter A`：`ℕ` 索引的可數聯集／交集。
- `SigmaAlgebra α`：一族「可測集」，含全集、對補集與可數聯集封閉。
- 推論：空集、兩個集合的聯集與交集、差集、可數交集都可測。
-/

import Minilib.Set

set_option autoImplicit false

namespace Minilib

namespace MeasureTheory

open Set

variable {α : Type}

/-- 可數聯集 `⋃ₙ Aₙ`。 -/
def iUnion (A : Nat → Set α) : Set α := fun a => ∃ n, a ∈ A n

/-- 可數交集 `⋂ₙ Aₙ`。 -/
def iInter (A : Nat → Set α) : Set α := fun a => ∀ n, a ∈ A n

theorem mem_iUnion {A : Nat → Set α} {a : α} : a ∈ iUnion A ↔ ∃ n, a ∈ A n := Iff.rfl

theorem mem_iInter {A : Nat → Set α} {a : α} : a ∈ iInter A ↔ ∀ n, a ∈ A n := Iff.rfl

theorem subset_iUnion (A : Nat → Set α) (n : Nat) : A n ⊆ iUnion A := fun _ h => ⟨n, h⟩

/-- **σ-代數**。 -/
structure SigmaAlgebra (α : Type) where
  /-- 可測集。 -/
  meas : Set α → Prop
  univ_meas : meas univ
  compl_meas : ∀ s, meas s → meas (compl s)
  iUnion_meas : ∀ A : Nat → Set α, (∀ n, meas (A n)) → meas (iUnion A)

namespace SigmaAlgebra

variable (M : SigmaAlgebra α)

theorem empty_meas : M.meas ∅ := by
  have h := M.compl_meas _ M.univ_meas
  have e : compl (univ : Set α) = ∅ := Set.ext fun a => ⟨fun h => h (mem_univ a), fun h => absurd h id⟩
  rwa [e] at h

/-- 兩個集合的聯集（取 `A₀ = s`，其餘 `= t`）。 -/
theorem union_meas {s t : Set α} (hs : M.meas s) (ht : M.meas t) : M.meas (s ∪ t) := by
  have h := M.iUnion_meas (fun n => if n = 0 then s else t) (fun n => by by_cases e : n = 0 <;> simp [e, hs, ht])
  have e : iUnion (fun n => if n = 0 then s else t) = s ∪ t := Set.ext fun a => by
    constructor
    · rintro ⟨n, hn⟩
      by_cases e : n = 0
      · simp only [e, ite_true] at hn; exact Or.inl hn
      · simp only [e, ite_false] at hn; exact Or.inr hn
    · rintro (h | h)
      · exact ⟨0, by simp only [ite_true]; exact h⟩
      · exact ⟨1, by simp only [show (1 : Nat) ≠ 0 by decide, ite_false]; exact h⟩
  rwa [e] at h

theorem compl_compl_eq (s : Set α) : compl (compl s) = s :=
  Set.ext fun _ => ⟨fun h => Classical.byContradiction h, fun h h' => h' h⟩

theorem inter_meas {s t : Set α} (hs : M.meas s) (ht : M.meas t) : M.meas (s ∩ t) := by
  have h := M.compl_meas _ (M.union_meas (M.compl_meas s hs) (M.compl_meas t ht))
  have e : compl (compl s ∪ compl t) = s ∩ t := Set.ext fun a =>
    ⟨fun h => ⟨Classical.byContradiction fun h1 => h (Or.inl h1), Classical.byContradiction fun h2 => h (Or.inr h2)⟩,
     fun ⟨h1, h2⟩ h' => h'.elim (fun h => h h1) (fun h => h h2)⟩
  rwa [e] at h

theorem diff_meas {s t : Set α} (hs : M.meas s) (ht : M.meas t) : M.meas (s \ t) := by
  have h := M.inter_meas hs (M.compl_meas t ht)
  have e : s ∩ compl t = s \ t := rfl
  rwa [e] at h

theorem iInter_meas (A : Nat → Set α) (hA : ∀ n, M.meas (A n)) : M.meas (iInter A) := by
  have h := M.compl_meas _ (M.iUnion_meas (fun n => compl (A n)) (fun n => M.compl_meas _ (hA n)))
  have e : compl (iUnion fun n => compl (A n)) = iInter A := Set.ext fun a =>
    ⟨fun h n => Classical.byContradiction fun h' => h ⟨n, h'⟩, fun h ⟨n, hn⟩ => hn (h n)⟩
  rwa [e] at h

end SigmaAlgebra

/-- 最大的 σ-代數：所有集合都可測。 -/
def SigmaAlgebra.top (α : Type) : SigmaAlgebra α where
  meas _ := True
  univ_meas := trivial
  compl_meas _ _ := trivial
  iUnion_meas _ _ := trivial

end MeasureTheory

end Minilib
