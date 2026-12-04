/-
# Minilib.MeasureCont

**測度的連續性**與**可數次可加**。**本層零公理**（用到完備性：級數），依賴 `Measure`。

- `disjointed A`：`D₀ = A₀`、`Dₙ₊₁ = Aₙ₊₁ \\ Aₙ`；遞增列時兩兩不交、聯集不變，`Σ_{k≤n} μ(Dₖ) = μ(Aₙ)`。
- **`tendsTo_mono`**（由下連續）：`Aₙ` 遞增 ⇒ `μ(Aₙ) → μ(⋃ Aₙ)`。
- **`tendsTo_anti`**（由上連續）：`Aₙ` 遞減 ⇒ `μ(Aₙ) → μ(⋂ Aₙ)`（取補集）。
- **`iUnion_le`**（可數次可加）：`Σ μ(Aₙ) = S` ⇒ `μ(⋃ Aₙ) ≤ S`。
-/

import Minilib.Measure

set_option autoImplicit false

namespace Minilib

namespace MeasureTheory

open Set LinearOrderedField Ring CommRing Field Real Series Classical

variable {α : Type}

/-- 把遞增列切成兩兩不交的「新增部分」。 -/
def disjointed (A : Nat → Set α) : Nat → Set α
  | 0 => A 0
  | n + 1 => A (n + 1) \ A n

theorem mono_of_succ {A : Nat → Set α} (h : ∀ n, A n ⊆ A (n + 1)) {i j : Nat} (hij : i ≤ j) : A i ⊆ A j := by
  induction j with
  | zero => rw [show i = 0 by omega]; exact subset_refl _
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · exact subset_trans (ih (by omega)) (h j)
    · rw [show i = j + 1 by omega]; exact subset_refl _

theorem disjointed_subset (A : Nat → Set α) (n : Nat) : disjointed A n ⊆ A n := by
  cases n with
  | zero => exact subset_refl _
  | succ n => exact diff_subset _ _

theorem pairwise_disjointed {A : Nat → Set α} (h : ∀ n, A n ⊆ A (n + 1)) : Pairwise (disjointed A) := by
  have key : ∀ i j, i < j → ∀ a, a ∈ disjointed A i → a ∈ disjointed A j → False := fun i j hij a hi hj => by
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact hj.2 (mono_of_succ h (by omega : i ≤ k) (disjointed_subset A i hi))
  intro i j hij a hi hj
  rcases Nat.lt_or_ge i j with h' | h'
  · exact key i j h' a hi hj
  · exact key j i (by omega) a hj hi

theorem iUnion_disjointed {A : Nat → Set α} (_h : ∀ n, A n ⊆ A (n + 1)) :
    iUnion (disjointed A) = iUnion A := Set.ext fun a => by
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n, disjointed_subset A n hn⟩
  · rintro ⟨n, hn⟩
    -- 取最小的 `k` 使 `a ∈ A k`
    induction n with
    | zero => exact ⟨0, hn⟩
    | succ n ih => exact if h' : a ∈ A n then ih h' else ⟨n + 1, hn, h'⟩

namespace FiniteMeasure

variable {M : SigmaAlgebra α} (m : FiniteMeasure M)

theorem disjointed_meas {A : Nat → Set α} (hA : ∀ n, M.meas (A n)) (n : Nat) : M.meas (disjointed A n) := by
  cases n with
  | zero => exact hA 0
  | succ n => exact M.diff_meas (hA (n + 1)) (hA n)

theorem partialSum_disjointed {A : Nat → Set α} (hA : ∀ n, M.meas (A n)) (h : ∀ n, A n ⊆ A (n + 1)) :
    ∀ n, partialSum (fun k => m.μ (disjointed A k)) (n + 1) = m.μ (A n)
  | 0 => by show (0 : Real) + m.μ (A 0) = m.μ (A 0); rw [zero_add]
  | n + 1 => by
    show partialSum (fun k => m.μ (disjointed A k)) (n + 1) + m.μ (A (n + 1) \ A n) = m.μ (A (n + 1))
    rw [partialSum_disjointed hA h n, m.measure_diff (hA n) (hA (n + 1)) (h n)]; grind

/-- **由下連續**：遞增列 `μ(Aₙ) → μ(⋃ Aₙ)`。 -/
theorem tendsTo_mono {A : Nat → Set α} (hA : ∀ n, M.meas (A n)) (h : ∀ n, A n ⊆ A (n + 1)) :
    SeqTendsTo (fun n => m.μ (A n)) (m.μ (iUnion A)) := by
  have hs := m.countable_add _ (disjointed_meas hA) (pairwise_disjointed h)
  rw [iUnion_disjointed h] at hs
  intro ε hε
  obtain ⟨N, hN⟩ := hs ε hε
  exact ⟨N, fun n hn => by
    have := hN (n + 1) (by omega); rw [m.partialSum_disjointed hA h n] at this; exact this⟩

theorem compl_iInter (A : Nat → Set α) : compl (iInter A) = iUnion (fun n => compl (A n)) :=
  Set.ext fun _ => ⟨fun h => Classical.byContradiction fun h' => h fun n =>
    Classical.byContradiction fun hn => h' ⟨n, hn⟩, fun ⟨n, hn⟩ h' => hn (h' n)⟩

theorem measure_compl {s : Set α} (hs : M.meas s) : m.μ (compl s) = m.μ univ - m.μ s := by
  have e : univ \ s = compl s := Set.ext fun a => ⟨fun h => h.2, fun h => ⟨mem_univ a, h⟩⟩
  rw [← e, m.measure_diff hs M.univ_meas (fun a _ => mem_univ a)]

/-- **由上連續**：遞減列 `μ(Aₙ) → μ(⋂ Aₙ)`。 -/
theorem tendsTo_anti {A : Nat → Set α} (hA : ∀ n, M.meas (A n)) (h : ∀ n, A (n + 1) ⊆ A n) :
    SeqTendsTo (fun n => m.μ (A n)) (m.μ (iInter A)) := by
  have hc := m.tendsTo_mono (A := fun n => compl (A n)) (fun n => M.compl_meas _ (hA n))
    (fun n a ha ha' => ha (h n ha'))
  rw [← compl_iInter, m.measure_compl (M.iInter_meas A hA)] at hc
  have h2 := seq_add (seq_const (m.μ univ)) (seq_neg hc)
  have e : (fun n => m.μ univ + -m.μ (compl (A n))) = fun n => m.μ (A n) := funext fun n => by
    rw [m.measure_compl (hA n)]; grind
  rw [e, show m.μ univ + -(m.μ univ - m.μ (iInter A)) = m.μ (iInter A) by grind] at h2
  exact h2

/-- 前 `n + 1` 個集合的聯集。 -/
def accum (A : Nat → Set α) : Nat → Set α
  | 0 => A 0
  | n + 1 => accum A n ∪ A (n + 1)

/-- **可數次可加**：`Σ μ(Aₙ) = S` ⇒ `μ(⋃ Aₙ) ≤ S`。 -/
theorem iUnion_le {A : Nat → Set α} (hA : ∀ n, M.meas (A n)) {S : Real}
    (hS : HasSum (fun n => m.μ (A n)) S) : m.μ (iUnion A) ≤ S := by
  have hB : ∀ n, M.meas (accum A n) := fun n => by
    induction n with
    | zero => exact hA 0
    | succ n ih => exact M.union_meas ih (hA (n + 1))
  have hmono : ∀ n, accum A n ⊆ accum A (n + 1) := fun n => subset_union_left _ _
  have hU : iUnion (accum A) = iUnion A := Set.ext fun a => by
    constructor
    · rintro ⟨n, hn⟩
      induction n with
      | zero => exact ⟨0, hn⟩
      | succ n ih => exact hn.elim ih (fun h => ⟨n + 1, h⟩)
    · rintro ⟨n, hn⟩
      cases n with
      | zero => exact ⟨0, hn⟩
      | succ n => exact ⟨n + 1, Or.inr hn⟩
  have h0 : ∀ n, 0 ≤ m.μ (A n) := fun n => m.nonneg _ (hA n)
  have hle : ∀ n, m.μ (accum A n) ≤ S := fun n => by
    have hb : m.μ (accum A n) ≤ partialSum (fun k => m.μ (A k)) (n + 1) := by
      induction n with
      | zero => show m.μ (A 0) ≤ 0 + m.μ (A 0); rw [zero_add]; exact le_refl _
      | succ n ih =>
        have := m.union_le (hB n) (hA (n + 1))
        show m.μ (accum A n ∪ A (n + 1)) ≤ partialSum (fun k => m.μ (A k)) (n + 1) + m.μ (A (n + 1))
        grind
    exact le_trans _ _ _ hb (le_lim_of_mono (partialSum_mono h0) hS (n + 1))
  have := lim_le_of_le hle (m.tendsTo_mono hB hmono)
  rwa [hU] at this

end FiniteMeasure

end MeasureTheory

end Minilib
