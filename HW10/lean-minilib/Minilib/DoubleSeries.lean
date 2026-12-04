/-
# Minilib.DoubleSeries

**非負二重級數**。**本層零公理**（用到完備性：單調收斂），依賴 `Series`。

- `tri d = 0 + 1 + ⋯ + d`（對角線 `i + j < d` 上的格點數）。
- `enum : ℕ → ℕ × ℕ` 沿對角線走：`(i, j) ↦ (i + 1, j − 1)`，`j = 0` 時跳到 `(0, i + 1)`。
  `enum (tri d + i) = (i, d − i)`（`i ≤ d`），因此**每一對都被列到**（`enum_surj`）。
- `partialSum_enum_tri`：前 `tri D` 項的和 `= Σ_{i<D} Σ_{j<D−i} uᵢⱼ`。
- **`hasSum_enum_le`**：`uᵢⱼ ≥ 0`、`Σⱼ uᵢⱼ = sᵢ`、`Σᵢ sᵢ = S` ⇒ `Σₘ u(enum m)` 收斂且和 `≤ S`。
-/

import Minilib.Series

set_option autoImplicit false

namespace Minilib

namespace Series

open LinearOrderedField Ring CommRing Field Real RealAnalysis

/-- `tri d = 0 + 1 + ⋯ + (d − 1) + d` 的前一項：`tri (d + 1) = tri d + (d + 1)`。 -/
def tri : Nat → Nat
  | 0 => 0
  | d + 1 => tri d + (d + 1)

theorem le_tri (n : Nat) : n ≤ tri n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => show n + 1 ≤ tri n + (n + 1); omega

/-- 沿對角線的下一個格點。 -/
def step (p : Nat × Nat) : Nat × Nat := if p.2 = 0 then (0, p.1 + 1) else (p.1 + 1, p.2 - 1)

/-- **對角線列舉** `ℕ → ℕ × ℕ`。 -/
def enum : Nat → Nat × Nat
  | 0 => (0, 0)
  | m + 1 => step (enum m)

theorem enum_diag : ∀ d i, i ≤ d → enum (tri d + i) = (i, d - i)
  | 0, 0, _ => rfl
  | 0, _ + 1, h => absurd h (by omega)
  | d + 1, 0, _ => by
    show enum (tri d + d + 1) = (0, d + 1 - 0)
    show step (enum (tri d + d)) = _
    rw [enum_diag d d (Nat.le_refl d), Nat.sub_self]; rfl
  | d, i + 1, h => by
    show step (enum (tri d + i)) = _
    rw [enum_diag d i (by omega)]
    unfold step; simp only [show d - i ≠ 0 by omega, ite_false]
    rfl

/-- **每一對都被列到**。 -/
theorem enum_surj (i j : Nat) : enum (tri (i + j) + i) = (i, j) := by
  rw [enum_diag (i + j) i (by omega)]; congr 1; omega

theorem partialSum_congr' {u v : Nat → Real} {n : Nat} (h : ∀ k, k < n → u k = v k) :
    partialSum u n = partialSum v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show partialSum u n + u n = partialSum v n + v n
    rw [ih (fun k hk => h k (by omega)), h n (by omega)]

variable (u : Nat → Nat → Real)

/-- 第 `d` 條對角線的和 `Σ_{i≤d} u_{i, d−i}`。 -/
noncomputable def diag (d : Nat) : Real := partialSum (fun i => u i (d - i)) (d + 1)

theorem partialSum_enum_tri : ∀ D,
    partialSum (fun m => u (enum m).1 (enum m).2) (tri D) = partialSum (diag u) D
  | 0 => rfl
  | D + 1 => by
    show partialSum (fun m => u (enum m).1 (enum m).2) (tri D + (D + 1)) = partialSum (diag u) D + diag u D
    rw [partialSum_split, partialSum_enum_tri D]
    congr 1
    exact partialSum_congr' fun i hi => by simp only [enum_diag D i (by omega)]

/-- 三角形 = 「按列」的和：`Σ_{d<D} diag d = Σ_{i<D} Σ_{j<D−i} uᵢⱼ`。 -/
theorem diag_sum_eq : ∀ D, partialSum (diag u) D = partialSum (fun i => partialSum (u i) (D - i)) D
  | 0 => rfl
  | D + 1 => by
    show partialSum (diag u) D + diag u D = partialSum (fun i => partialSum (u i) (D + 1 - i)) D
      + partialSum (u D) (D + 1 - D)
    rw [diag_sum_eq D]
    have e1 : partialSum (fun i => partialSum (u i) (D + 1 - i)) D
        = partialSum (fun i => partialSum (u i) (D - i) + u i (D - i)) D :=
      partialSum_congr' fun i hi => by rw [show D + 1 - i = (D - i) + 1 by omega]; rfl
    rw [e1, partialSum_add, show D + 1 - D = 1 by omega]
    show _ = _ + _ + ((0 : Real) + u D 0)
    unfold diag
    show _ + (partialSum (fun i => u i (D - i)) D + u D (D - D)) = _
    rw [Nat.sub_self, zero_add]; grind

theorem partialSum_le_termwise {u v : Nat → Real} (h : ∀ k, u k ≤ v k) (n : Nat) :
    partialSum u n ≤ partialSum v n := by
  induction n with
  | zero => exact le_refl _
  | succ n ih => exact add_le_add ih (h n)

theorem partialSum_le_of_le_index {v : Nat → Real} (hv : ∀ k, 0 ≤ v k) {a b : Nat} (h : a ≤ b) :
    partialSum v a ≤ partialSum v b := by
  obtain ⟨c, rfl⟩ : ∃ c, b = a + c := ⟨b - a, by omega⟩
  rw [partialSum_split]; have := partialSum_nonneg (fun k => hv (a + k)) c; grind

/-- **非負二重級數**：列舉後的級數收斂，和 `≤ Σᵢ Σⱼ uᵢⱼ`。 -/
theorem hasSum_enum_le (hu : ∀ i j, 0 ≤ u i j) {s : Nat → Real} (hs : ∀ i, HasSum (u i) (s i))
    {S : Real} (hS : HasSum s S) : ∃ T, HasSum (fun m => u (enum m).1 (enum m).2) T ∧ T ≤ S := by
  have hv : ∀ m, 0 ≤ u (enum m).1 (enum m).2 := fun m => hu _ _
  have hs0 : ∀ i, 0 ≤ s i := fun i => le_trans _ _ _ (partialSum_nonneg (hu i) 0)
    (le_lim_of_mono (partialSum_mono (hu i)) (hs i) 0)
  have hbd : ∀ M, partialSum (fun m => u (enum m).1 (enum m).2) M ≤ S := fun M => by
    have h1 := partialSum_le_of_le_index hv (le_tri M)
    rw [partialSum_enum_tri, diag_sum_eq] at h1
    have h2 : partialSum (fun i => partialSum (u i) (M - i)) M ≤ partialSum s M :=
      partialSum_le_termwise (fun i => le_lim_of_mono (partialSum_mono (hu i)) (hs i) (M - i)) M
    have h3 := le_lim_of_mono (partialSum_mono hs0) hS M
    exact le_trans _ _ _ h1 (le_trans _ _ _ h2 h3)
  obtain ⟨T, hT, _⟩ := monotone_convergence (partialSum_mono hv) ⟨S, hbd⟩
  exact ⟨T, hT, lim_le_of_le hbd hT⟩

end Series

end Minilib
