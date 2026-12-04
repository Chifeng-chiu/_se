/-
# Minilib.CaraTheorem

**Carathéodory 定理**：外測度的 Carathéodory 可測集構成 σ-代數，外測度限制在上面是（有限）測度。
**本層零公理**（用到完備性：單調收斂），依賴 `Caratheodory`、`MeasureCont`。

- `finU A n = A₀ ∪ ⋯ ∪ Aₙ₋₁`；兩兩不交、可測時 `μ*(t ∩ finU A n) = Σ_{k<n} μ*(t ∩ Aₖ)`。
- `cara_key`：兩兩不交的可測列，`U = ⋃ Aₙ`：`Σ μ*(t ∩ Aₖ)` 收斂到某個 `L`，且
  `L + μ*(t \\ U) ≤ μ*(t)`、`μ*(t ∩ U) ≤ L`。
- **`isCara_iUnion`**：可數聯集可測（先化成兩兩不交）；**`cara_countable_add`**：可數可加。
- **`caraSigma`**、**`toMeasure`**：得到 σ-代數與其上的測度。
-/

import Minilib.Caratheodory
import Minilib.MeasureCont

set_option autoImplicit false

namespace Minilib

namespace MeasureTheory

open Set LinearOrderedField Ring CommRing Field Real Series RealAnalysis

variable {α : Type}

/-- 前 `n` 個集合的聯集 `A₀ ∪ ⋯ ∪ Aₙ₋₁`。 -/
def finU (A : Nat → Set α) : Nat → Set α
  | 0 => ∅
  | n + 1 => finU A n ∪ A n

theorem mem_finU {A : Nat → Set α} {a : α} : ∀ {n}, a ∈ finU A n → ∃ k, k < n ∧ a ∈ A k
  | 0, h => absurd h id
  | n + 1, h => h.elim (fun h => let ⟨k, hk, hk'⟩ := mem_finU h; ⟨k, by omega, hk'⟩) (fun h => ⟨n, by omega, h⟩)

theorem mem_finU_of_lt {A : Nat → Set α} {a : α} {k : Nat} (ha : a ∈ A k) : ∀ {n}, k < n → a ∈ finU A n
  | 0, h => absurd h (by omega)
  | n + 1, h => by
    rcases Nat.lt_or_ge k n with h' | h'
    · exact Or.inl (mem_finU_of_lt ha h')
    · rw [show k = n by omega] at ha; exact Or.inr ha

theorem finU_subset_iUnion (A : Nat → Set α) (n : Nat) : finU A n ⊆ iUnion A := fun _ h =>
  let ⟨k, _, hk⟩ := mem_finU h; ⟨k, hk⟩

namespace OuterMeasure

variable (m : OuterMeasure α)

theorem isCara_finU {A : Nat → Set α} (hA : ∀ n, m.IsCara (A n)) : ∀ n, m.IsCara (finU A n)
  | 0 => m.isCara_empty
  | n + 1 => m.isCara_union (isCara_finU hA n) (hA n)

theorem measure_inter_finU {A : Nat → Set α} (hA : ∀ n, m.IsCara (A n)) (hp : Pairwise A) (t : Set α) :
    ∀ n, m.μ (t ∩ finU A n) = partialSum (fun k => m.μ (t ∩ A k)) n
  | 0 => by
    show m.μ (t ∩ ∅) = 0
    rw [show t ∩ (∅ : Set α) = ∅ from Set.ext fun _ => ⟨fun h => h.2, fun h => absurd h id⟩, m.empty]
  | n + 1 => by
    show m.μ (t ∩ (finU A n ∪ A n)) = partialSum (fun k => m.μ (t ∩ A k)) n + m.μ (t ∩ A n)
    rw [m.add_inter (m.isCara_finU hA n) (fun a h1 h2 => by
      obtain ⟨k, hk, hk'⟩ := mem_finU h1; exact hp k n (by omega) a hk' h2), measure_inter_finU hA hp t n]

theorem inter_iUnion (t : Set α) (A : Nat → Set α) : t ∩ iUnion A = iUnion (fun k => t ∩ A k) :=
  Set.ext fun _ => ⟨fun ⟨h1, k, h2⟩ => ⟨k, h1, h2⟩, fun ⟨k, h1, h2⟩ => ⟨h1, k, h2⟩⟩

/-- 關鍵估計。 -/
theorem cara_key {A : Nat → Set α} (hA : ∀ n, m.IsCara (A n)) (hp : Pairwise A) (t : Set α) :
    ∃ L, HasSum (fun k => m.μ (t ∩ A k)) L ∧ L + m.μ (t \ iUnion A) ≤ m.μ t ∧ m.μ (t ∩ iUnion A) ≤ L := by
  have hb : ∀ n, partialSum (fun k => m.μ (t ∩ A k)) n ≤ m.μ t - m.μ (t \ iUnion A) := fun n => by
    have h1 := m.isCara_finU hA n t
    rw [m.measure_inter_finU hA hp t n] at h1
    have h2 : m.μ (t \ iUnion A) ≤ m.μ (t \ finU A n) :=
      m.mono (fun _ h => ⟨h.1, fun h' => h.2 (finU_subset_iUnion A n h')⟩)
    grind
  obtain ⟨L, hL, _⟩ := monotone_convergence (partialSum_mono fun k => m.nonneg _) ⟨_, hb⟩
  refine ⟨L, hL, ?_, ?_⟩
  · have := lim_le_of_le hb hL; grind
  · rw [inter_iUnion]; exact m.iUnion_le _ L hL

/-- 兩兩不交的可測列，聯集可測。 -/
theorem isCara_iUnion_pairwise {A : Nat → Set α} (hA : ∀ n, m.IsCara (A n)) (hp : Pairwise A) :
    m.IsCara (iUnion A) := m.isCara_of_le fun t => by
  obtain ⟨L, _, h1, h2⟩ := m.cara_key hA hp t; grind

/-- **可數聯集可測**。 -/
theorem isCara_iUnion {A : Nat → Set α} (hA : ∀ n, m.IsCara (A n)) : m.IsCara (iUnion A) := by
  have hD : ∀ n, m.IsCara (A n \ finU A n) := fun n => m.isCara_diff (hA n) (m.isCara_finU hA n)
  have hp : Pairwise (fun n => A n \ finU A n) := fun i j hij a hi hj => by
    rcases Nat.lt_or_ge i j with h | h
    · exact hj.2 (mem_finU_of_lt hi.1 h)
    · exact hi.2 (mem_finU_of_lt hj.1 (by omega))
  have hU : iUnion (fun n => A n \ finU A n) = iUnion A := Set.ext fun a => by
    constructor
    · rintro ⟨n, hn⟩; exact ⟨n, hn.1⟩
    · rintro ⟨n, hn⟩
      induction n using Nat.strongRecOn with
      | _ n ih =>
        exact Classical.byCases (fun h : a ∈ finU A n => let ⟨k, hk, hk'⟩ := mem_finU h; ih k hk hk')
          (fun h => ⟨n, hn, h⟩)
  have := m.isCara_iUnion_pairwise hD hp; rwa [hU] at this

/-- **可數可加**。 -/
theorem cara_countable_add {A : Nat → Set α} (hA : ∀ n, m.IsCara (A n)) (hp : Pairwise A) :
    HasSum (fun n => m.μ (A n)) (m.μ (iUnion A)) := by
  obtain ⟨L, hL, h1, h2⟩ := m.cara_key hA hp (iUnion A)
  have e1 : ∀ k, iUnion A ∩ A k = A k := fun k => Set.ext fun a => ⟨fun h => h.2, fun h => ⟨⟨k, h⟩, h⟩⟩
  have e2 : iUnion A \ iUnion A = (∅ : Set α) := Set.ext fun _ => ⟨fun h => h.2 h.1, fun h => absurd h id⟩
  have e3 : iUnion A ∩ iUnion A = iUnion A := Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
  simp only [e1] at hL; rw [e2, m.empty] at h1; rw [e3] at h2
  have : L = m.μ (iUnion A) := by grind
  rwa [this] at hL

/-- **Carathéodory 的 σ-代數**。 -/
def caraSigma : SigmaAlgebra α where
  meas := m.IsCara
  univ_meas := m.isCara_univ
  compl_meas _ h := m.isCara_compl h
  iUnion_meas _ h := m.isCara_iUnion h

/-- **Carathéodory 定理**：外測度限制在可測集上是測度。 -/
def toMeasure : FiniteMeasure m.caraSigma where
  μ := m.μ
  nonneg s _ := m.nonneg s
  empty := m.empty
  countable_add _ hA hp := m.cara_countable_add hA hp

end OuterMeasure

end MeasureTheory

end Minilib
