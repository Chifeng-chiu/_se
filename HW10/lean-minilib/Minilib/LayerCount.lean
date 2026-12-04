/-
# Minilib.LayerCount

**分層計數恆等式**：`Σ_{k<K} μ(Aₖ) = Σ_{j<K} μ{N > j}`，`N(x) = #{k < K : x ∈ Aₖ}`
（離散版的 layer-cake 公式；Lebesgue 積分加法性的組合核心）。**本層零公理**，依賴 `LebesgueInt`。

- `cnt A K x`：`x` 落在 `A₀, …, A_{K−1}` 中幾個集合。
- `gtS A K j = {cnt > j}`、`eqS A K j = {cnt = j}` 都可測。
- **`layer_count`**：上面的恆等式（對 `K` 歸納，`{cnt_{K+1} > j} = {cnt_K > j} ⊔ (A_K ∩ {cnt_K = j})`）。
-/

import Minilib.LebesgueInt

set_option autoImplicit false

namespace Minilib

namespace MeasureTheory

open Set LinearOrderedField Ring CommRing Field Real Series

attribute [local instance] Classical.propDecidable

variable {α : Type} {M : SigmaAlgebra α} (m : FiniteMeasure M)

/-- 計數函數。 -/
noncomputable def cnt (A : Nat → Set α) : Nat → α → Nat
  | 0, _ => 0
  | K + 1, x => cnt A K x + (if x ∈ A K then 1 else 0)

/-- `{cnt > j}`。 -/
def gtS (A : Nat → Set α) (K j : Nat) : Set α := fun x => j < cnt A K x

/-- `{cnt = j}`。 -/
def eqS (A : Nat → Set α) (K j : Nat) : Set α := fun x => cnt A K x = j

theorem cnt_le (A : Nat → Set α) : ∀ K x, cnt A K x ≤ K
  | 0, _ => Nat.le_refl 0
  | K + 1, x => by
    show cnt A K x + (if x ∈ A K then 1 else 0) ≤ K + 1
    have := cnt_le A K x; split <;> omega

theorem gtS_meas {A : Nat → Set α} (hA : ∀ k, M.meas (A k)) : ∀ K j, M.meas (gtS A K j)
  | 0, j => (show gtS A 0 j = ∅ from Set.ext fun x => ⟨fun h => absurd h (by show ¬ j < 0; omega),
      fun h => absurd h (not_mem_empty x)⟩) ▸ M.empty_meas
  | K + 1, 0 => by
    have e : gtS A (K + 1) 0 = gtS A K 0 ∪ A K := Set.ext fun x => by
      show 0 < cnt A K x + (if x ∈ A K then 1 else 0) ↔ 0 < cnt A K x ∨ x ∈ A K
      by_cases h : x ∈ A K
      · rw [ite_eq_left h]; constructor <;> intro _ <;> first | omega | exact Or.inr h
      · rw [ite_eq_right h]; constructor
        · intro h'; exact Or.inl (by omega)
        · rintro (h' | h'); · omega
          · exact absurd h' h
    rw [e]; exact M.union_meas (gtS_meas hA K 0) (hA K)
  | K + 1, i + 1 => by
    have e : gtS A (K + 1) (i + 1) = gtS A K (i + 1) ∪ (A K ∩ gtS A K i) := Set.ext fun x => by
      show i + 1 < cnt A K x + (if x ∈ A K then 1 else 0) ↔ i + 1 < cnt A K x ∨ (x ∈ A K ∧ i < cnt A K x)
      by_cases h : x ∈ A K
      · rw [ite_eq_left h]; constructor
        · intro h'; by_cases h2 : i + 1 < cnt A K x
          · exact Or.inl h2
          · exact Or.inr ⟨h, by omega⟩
        · rintro (h' | ⟨_, h'⟩) <;> omega
      · rw [ite_eq_right h]; constructor
        · intro h'; exact Or.inl (by omega)
        · rintro (h' | ⟨h', _⟩); · omega
          · exact absurd h' h
    rw [e]; exact M.union_meas (gtS_meas hA K (i + 1)) (M.inter_meas (hA K) (gtS_meas hA K i))

theorem eqS_meas {A : Nat → Set α} (hA : ∀ k, M.meas (A k)) (K j : Nat) : M.meas (eqS A K j) := by
  cases j with
  | zero =>
    have e : eqS A K 0 = compl (gtS A K 0) := Set.ext fun x => by
      show cnt A K x = 0 ↔ ¬ 0 < cnt A K x; omega
    rw [e]; exact M.compl_meas _ (gtS_meas hA K 0)
  | succ i =>
    have e : eqS A K (i + 1) = gtS A K i \ gtS A K (i + 1) := Set.ext fun x => by
      show cnt A K x = i + 1 ↔ i < cnt A K x ∧ ¬ i + 1 < cnt A K x; omega
    rw [e]; exact M.diff_meas (gtS_meas hA K i) (gtS_meas hA K (i + 1))

/-- `Σ_{j<J} μ(B ∩ {cnt = j}) = μ(B ∩ {cnt < J})`。 -/
theorem partition_sum {A : Nat → Set α} (hA : ∀ k, M.meas (A k)) {B : Set α} (hB : M.meas B) (K : Nat) :
    ∀ J, partialSum (fun j => m.μ (B ∩ eqS A K j)) J = m.μ (B ∩ (fun x => cnt A K x < J))
  | 0 => by
    rw [show B ∩ (fun x => cnt A K x < 0) = ∅ from Set.ext fun x => ⟨fun h => absurd h.2 (by show ¬ cnt A K x < 0; omega),
      fun h => absurd h (not_mem_empty x)⟩, m.empty]; rfl
  | J + 1 => by
    show partialSum (fun j => m.μ (B ∩ eqS A K j)) J + m.μ (B ∩ eqS A K J) = _
    rw [partition_sum hA hB K J]
    have hJ : M.meas (fun x => cnt A K x < J) := by
      cases J with
      | zero => exact (show (fun x => cnt A K x < 0) = ∅ from Set.ext fun x => ⟨fun h => absurd h (by
          show ¬ cnt A K x < 0; omega), fun h => absurd h (not_mem_empty x)⟩) ▸ M.empty_meas
      | succ i => exact (show (fun x => cnt A K x < i + 1) = compl (gtS A K i) from Set.ext fun x => by
          show cnt A K x < i + 1 ↔ ¬ i < cnt A K x; omega) ▸ M.compl_meas _ (gtS_meas hA K i)
    rw [← m.add_disjoint (M.inter_meas hB hJ) (M.inter_meas hB (eqS_meas hA K J))
      (fun x h1 h2 => by have a : cnt A K x < J := h1.2; have b : cnt A K x = J := h2.2; omega)]
    congr 1; apply Set.ext; intro x
    show (x ∈ B ∧ cnt A K x < J) ∨ (x ∈ B ∧ cnt A K x = J) ↔ x ∈ B ∧ cnt A K x < J + 1
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩; by_cases h3 : cnt A K x < J
      · exact Or.inl ⟨h1, h3⟩
      · exact Or.inr ⟨h1, by omega⟩

/-- **分層計數恆等式**。 -/
theorem layer_count {A : Nat → Set α} (hA : ∀ k, M.meas (A k)) :
    ∀ K, partialSum (fun k => m.μ (A k)) K = partialSum (fun j => m.μ (gtS A K j)) K
  | 0 => rfl
  | K + 1 => by
    -- `{cnt_{K+1} > j} = {cnt_K > j} ⊔ (A_K ∩ {cnt_K = j})`
    have split : ∀ j, m.μ (gtS A (K + 1) j) = m.μ (gtS A K j) + m.μ (A K ∩ eqS A K j) := fun j => by
      rw [← m.add_disjoint (gtS_meas hA K j) (M.inter_meas (hA K) (eqS_meas hA K j))
        (fun x h1 h2 => by have a : j < cnt A K x := h1; have b : cnt A K x = j := h2.2; omega)]
      congr 1; apply Set.ext; intro x
      show j < cnt A K x + (if x ∈ A K then 1 else 0) ↔ j < cnt A K x ∨ (x ∈ A K ∧ cnt A K x = j)
      by_cases h : x ∈ A K
      · rw [ite_eq_left h]; constructor
        · intro h'; by_cases h2 : j < cnt A K x
          · exact Or.inl h2
          · exact Or.inr ⟨h, by omega⟩
        · rintro (h' | ⟨_, h'⟩) <;> omega
      · rw [ite_eq_right h]; constructor
        · intro h'; exact Or.inl (by omega)
        · rintro (h' | ⟨h', _⟩); · omega
          · exact absurd h' h
    have hsplit : partialSum (fun j => m.μ (gtS A (K + 1) j)) (K + 1)
        = partialSum (fun j => m.μ (gtS A K j)) (K + 1) + partialSum (fun j => m.μ (A K ∩ eqS A K j)) (K + 1) := by
      rw [show (fun j => m.μ (gtS A (K + 1) j)) = fun j => m.μ (gtS A K j) + m.μ (A K ∩ eqS A K j) from funext split]
      exact partialSum_add _ _ _
    rw [hsplit, partition_sum m hA (hA K) K (K + 1)]
    have e1 : A K ∩ (fun x => cnt A K x < K + 1) = A K := Set.ext fun x =>
      ⟨fun h => h.1, fun h => ⟨h, by have := cnt_le A K x; show cnt A K x < K + 1; omega⟩⟩
    have e2 : gtS A K K = ∅ := Set.ext fun x => ⟨fun h => by
      have a : K < cnt A K x := h; have := cnt_le A K x; omega, fun h => absurd h (not_mem_empty x)⟩
    rw [e1]
    show partialSum (fun k => m.μ (A k)) K + m.μ (A K)
      = (partialSum (fun j => m.μ (gtS A K j)) K + m.μ (gtS A K K)) + m.μ (A K)
    rw [layer_count hA K, e2, m.empty]; grind

end MeasureTheory

end Minilib
