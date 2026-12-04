/-
# Minilib.BorelCantelli

**Borel–Cantelli 第一引理**：`Σ μ(Aₙ)` 收斂 ⇒ `μ(limsup Aₙ) = 0`（幾乎每一點只落在有限多個 `Aₙ` 中）。
**本層零公理**（用到完備性：級數），依賴 `MeasureCont`。

- `limsupSet A = ⋂ₙ ⋃_{k} A_{n+k}`（屬於無限多個 `Aₙ` 的點）。
- `hasSum_tail`：`Σ uₖ = S` ⇒ `Σ_k u_{n+k} = S − Σ_{k<n} uₖ`。
- **`borel_cantelli`**：`μ(limsup) ≤ μ(⋃_k A_{n+k}) ≤ S − Σ_{k<n} μ(Aₖ) → 0`。
-/

import Minilib.MeasureCont

set_option autoImplicit false

namespace Minilib

namespace MeasureTheory

open Set LinearOrderedField Ring CommRing Field Real Series Classical

variable {α : Type}

/-- `limsup Aₙ = ⋂ₙ ⋃ₖ A_{n+k}`。 -/
def limsupSet (A : Nat → Set α) : Set α := iInter fun n => iUnion fun k => A (n + k)

theorem mem_limsupSet {A : Nat → Set α} {a : α} : a ∈ limsupSet A ↔ ∀ n, ∃ k, a ∈ A (n + k) := Iff.rfl

/-- 尾部級數 `Σ_k u_{n+k} = S − Σ_{k<n} uₖ`。 -/
theorem hasSum_tail {u : Nat → Real} {S : Real} (h : HasSum u S) (n : Nat) :
    HasSum (fun k => u (n + k)) (S - partialSum u n) := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun m hm => ?_⟩
  have := hN (n + m) (by omega)
  rw [partialSum_split] at this
  show LinearOrderedField.abs (partialSum (fun k => u (n + k)) m - (S - partialSum u n)) < ε
  rw [show partialSum (fun k => u (n + k)) m - (S - partialSum u n)
      = partialSum u n + partialSum (fun i => u (n + i)) m - S by grind]
  exact this

namespace FiniteMeasure

variable {M : SigmaAlgebra α} (m : FiniteMeasure M)

/-- **Borel–Cantelli 第一引理**。 -/
theorem borel_cantelli {A : Nat → Set α} (hA : ∀ n, M.meas (A n)) {S : Real}
    (hS : HasSum (fun n => m.μ (A n)) S) : m.μ (limsupSet A) = 0 := by
  have hT : ∀ n, M.meas (iUnion fun k => A (n + k)) := fun n => M.iUnion_meas _ (fun k => hA (n + k))
  have hL : M.meas (limsupSet A) := M.iInter_meas _ hT
  -- `μ(limsup) ≤ S − Σ_{k<n} μ(Aₖ)`
  have hle : ∀ n, m.μ (limsupSet A) ≤ S - partialSum (fun k => m.μ (A k)) n := fun n => by
    have h1 := m.mono hL (hT n) (fun a ha => ha n)
    have h2 := m.iUnion_le (fun k => hA (n + k)) (hasSum_tail hS n)
    exact le_trans _ _ _ h1 h2
  have h0 := m.nonneg _ hL
  -- 右邊 → 0
  refine le_antisymm _ _ (Classical.byContradiction fun hpos => ?_) h0
  have hp : 0 < m.μ (limsupSet A) := lt_of_not_ge hpos
  obtain ⟨N, hN⟩ := hS _ hp
  have := hN N (Nat.le_refl N); have := hle N
  grind [LinearOrderedField.abs]

end FiniteMeasure

end MeasureTheory

end Minilib
