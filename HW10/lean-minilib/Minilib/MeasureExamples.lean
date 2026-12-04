/-
# Minilib.MeasureExamples

**測度的例子與構造**。**本層零公理**（用到完備性：級數），依賴`BorelCantelli`。

- **`dirac x`**：`δₓ(s) = 1`（`x ∈ s`）或 `0`；可數可加因為 `x` 至多落在一個 `Aₙ`。
- **`add`**：兩個測度的和 `μ + ν`；**`smul`**：非負倍數 `c·μ`。
- `IsProb m`：機率測度 `μ(univ) = 1`；`dirac` 是機率測度，`P(Aᶜ) = 1 − P(A)`。
-/

import Minilib.BorelCantelli

set_option autoImplicit false

namespace Minilib

namespace MeasureTheory

open Set LinearOrderedField Ring CommRing Field Real Series

attribute [local instance] Classical.propDecidable

variable {α : Type}

/-- 指標序列的部分和：`Σ_{i<n} [i = k] = [k < n]`。 -/
theorem partialSum_indicator (k : Nat) : ∀ n,
    partialSum (fun i => if i = k then (1 : Real) else 0) n = if k < n then 1 else 0
  | 0 => by simp [partialSum]
  | n + 1 => by
    show partialSum (fun i => if i = k then (1 : Real) else 0) n + (if n = k then 1 else 0) = _
    rw [partialSum_indicator k n]
    by_cases h1 : k < n
    · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_left (by omega), add_zero]
    · by_cases h2 : n = k
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (by omega), zero_add]
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by omega), add_zero]

/-- **Dirac 測度** `δₓ`。 -/
noncomputable def dirac (x : α) : FiniteMeasure (SigmaAlgebra.top α) where
  μ s := if x ∈ s then 1 else 0
  nonneg s _ := by by_cases h : x ∈ s <;> simp [h]; exact le_of_lt zero_lt_one
  empty := by simp only [show ¬ x ∈ (∅ : Set α) from id, ite_false]
  countable_add A _ hp := by
    by_cases hx : ∃ k, x ∈ A k
    · obtain ⟨k, hk⟩ := hx
      have e : (fun n => if x ∈ A n then (1 : Real) else 0) = fun n => if n = k then 1 else 0 := funext fun n => by
        by_cases hn : n = k
        · rw [hn, ite_eq_left hk, ite_eq_left rfl]
        · rw [ite_eq_right hn, ite_eq_right (fun h => hp n k hn x h hk)]
      show HasSum (fun n => if x ∈ A n then (1 : Real) else 0) (if x ∈ iUnion A then 1 else 0)
      rw [e, ite_eq_left ⟨k, hk⟩]
      have := FiniteMeasure.eventually_const_hasSum (u := fun n => if n = k then (1 : Real) else 0)
        (N := k + 1) (fun n hn => ite_eq_right (by omega))
      rwa [partialSum_indicator, ite_eq_left (by omega)] at this
    · have e : (fun n => if x ∈ A n then (1 : Real) else 0) = fun _ => 0 := funext fun n =>
        ite_eq_right (fun h => hx ⟨n, h⟩)
      show HasSum (fun n => if x ∈ A n then (1 : Real) else 0) (if x ∈ iUnion A then 1 else 0)
      rw [e, ite_eq_right (fun ⟨n, h⟩ => hx ⟨n, h⟩)]
      exact FiniteMeasure.eventually_const_hasSum (u := fun _ => (0 : Real)) (N := 0) (fun _ _ => rfl)

namespace FiniteMeasure

variable {M : SigmaAlgebra α}

/-- 兩個測度的和。 -/
noncomputable def add (m₁ m₂ : FiniteMeasure M) : FiniteMeasure M where
  μ s := m₁.μ s + m₂.μ s
  nonneg s hs := by have := m₁.nonneg s hs; have := m₂.nonneg s hs; grind
  empty := by rw [m₁.empty, m₂.empty, add_zero]
  countable_add A hA hp := by
    have := seq_add (m₁.countable_add A hA hp) (m₂.countable_add A hA hp)
    intro ε hε
    obtain ⟨N, hN⟩ := this ε hε
    exact ⟨N, fun n hn => by rw [partialSum_add]; exact hN n hn⟩

/-- 非負倍數 `c·μ`。 -/
noncomputable def smul (c : Real) (hc : 0 ≤ c) (m : FiniteMeasure M) : FiniteMeasure M where
  μ s := c * m.μ s
  nonneg s hs := mul_nonneg hc (m.nonneg s hs)
  empty := by rw [m.empty, mul_zero]
  countable_add A hA hp := by
    have := seq_const_mul c (m.countable_add A hA hp)
    intro ε hε
    obtain ⟨N, hN⟩ := this ε hε
    exact ⟨N, fun n hn => by rw [partialSum_const_mul]; exact hN n hn⟩

/-- **機率測度**：`μ(univ) = 1`。 -/
def IsProb (m : FiniteMeasure M) : Prop := m.μ univ = 1

/-- `P(Aᶜ) = 1 − P(A)`。 -/
theorem prob_compl {m : FiniteMeasure M} (hp : IsProb m) {s : Set α} (hs : M.meas s) :
    m.μ (compl s) = 1 - m.μ s := by rw [m.measure_compl hs, hp]

end FiniteMeasure

theorem dirac_isProb (x : α) : (dirac x).IsProb := ite_eq_left (mem_univ x)

end MeasureTheory

end Minilib
