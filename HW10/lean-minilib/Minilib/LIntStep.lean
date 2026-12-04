/-
# Minilib.LIntStep

**階梯函數的 Lebesgue 積分**。**本層零公理**（用到完備性），依賴 `DCT`。

- `indC A c = c·1_A`（`c ≥ 0`）；**`hasLInt_indC`**：`∫ c·1_A dμ = c·μ(A)`
  （分層和恰為 `#{k : (k+1)2⁻ⁿ < c}·2⁻ⁿ·μ(A) → c·μ(A)`）。
- `stepF I c N = Σ_{k<N} c_k·1_{I_k}`；**`hasLInt_step`**：`∫ stepF = Σ c_k μ(I_k)`（加法性）。
-/

import Minilib.DCT

set_option autoImplicit false

namespace Minilib

namespace MeasureTheory

open Set LinearOrderedField Ring CommRing Field Real Series RealAnalysis

attribute [local instance] Classical.propDecidable

variable {α : Type} {M : SigmaAlgebra α} (m : FiniteMeasure M)

/-- `c·1_A`。 -/
noncomputable def indC (A : Set α) (c : Real) (x : α) : Real := if x ∈ A then c else 0

theorem indC_nonneg {A : Set α} {c : Real} (hc : 0 ≤ c) (x : α) : 0 ≤ indC A c x := by
  unfold indC; split <;> grind

theorem above_indC {A : Set α} {c t : Real} (ht : 0 < t) : above (indC A c) t = if t < c then A else ∅ := by
  apply Set.ext; intro x
  show t < indC A c x ↔ x ∈ (if t < c then A else ∅)
  unfold indC
  by_cases h1 : x ∈ A
  · rw [ite_eq_left h1]; by_cases h2 : t < c
    · rw [ite_eq_left h2]; exact ⟨fun _ => h1, fun _ => h2⟩
    · rw [ite_eq_right h2]; exact ⟨fun h => absurd h h2, fun h => absurd h (not_mem_empty x)⟩
  · rw [ite_eq_right h1]; by_cases h2 : t < c
    · rw [ite_eq_left h2]; exact ⟨fun h => absurd h (by grind), fun h => absurd h h1⟩
    · rw [ite_eq_right h2]; exact ⟨fun h => absurd h (by grind), fun h => absurd h (not_mem_empty x)⟩

theorem meas_indC {A : Set α} (hA : M.meas A) (c : Real) : Measurable M (indC A c) := fun t => by
  by_cases h0 : t < 0
  · by_cases h2 : t < c
    · exact (show (fun x => t < indC A c x) = univ from Set.ext fun x => ⟨fun _ => mem_univ x, fun _ => by
        show t < indC A c x; unfold indC; split <;> grind⟩) ▸ M.univ_meas
    · exact (show (fun x => t < indC A c x) = compl A from Set.ext fun x => ⟨fun h hx => by
        have h' : t < indC A c x := h; unfold indC at h'; rw [ite_eq_left hx] at h'; exact h2 h', fun h => by
        show t < indC A c x; unfold indC; rw [ite_eq_right h]; exact h0⟩) ▸ M.compl_meas _ hA
  · by_cases h2 : t < c
    · have e : (fun x => t < indC A c x) = A := Set.ext fun x => ⟨fun h => by
        have h' : t < indC A c x := h; unfold indC at h'
        by_cases hx : x ∈ A
        · exact hx
        · rw [ite_eq_right hx] at h'; exact absurd h' h0, fun h => by
        show t < indC A c x; unfold indC; rw [ite_eq_left h]; exact h2⟩
      rw [e]; exact hA
    · exact (show (fun x => t < indC A c x) = ∅ from Set.ext fun x => ⟨fun h => by
        have h' : t < indC A c x := h; unfold indC at h'
        by_cases hx : x ∈ A
        · rw [ite_eq_left hx] at h'; exact absurd h' h2
        · rw [ite_eq_right hx] at h'; exact absurd h' h0, fun h => absurd h (not_mem_empty x)⟩) ▸ M.empty_meas

/-- 分層和的封閉形式。 -/
theorem L_indC_partial {A : Set α} (hA : M.meas A) (c : Real) (n : Nat) : ∀ K,
    partialSum (fun k => dy n * m.μ (above (indC A c) (natCast (k + 1) * dy n))) K
      = natCast (lev c (dy n) K) * dy n * m.μ A
  | 0 => by show (0 : Real) = natCast 0 * _ * _; rw [show (natCast 0 : Real) = 0 from rfl]; grind
  | K + 1 => by
    have ht : 0 < natCast (K + 1) * dy n := mul_pos (natCast_pos _ (by omega)) (dy_pos n)
    show partialSum _ K + dy n * m.μ (above (indC A c) (natCast (K + 1) * dy n))
      = natCast (lev c (dy n) K + (if natCast (K + 1) * dy n < c then 1 else 0)) * dy n * m.μ A
    rw [L_indC_partial hA c n K, above_indC ht]
    by_cases h : natCast (K + 1) * dy n < c
    · rw [ite_eq_left h, ite_eq_left h, natCast_add, natCast_one']; grind
    · rw [ite_eq_right h, ite_eq_right h, m.empty, Nat.add_zero]; grind

/-- **`∫ c·1_A dμ = c·μ(A)`**。 -/
theorem hasLInt_indC {A : Set α} (hA : M.meas A) {c : Real} (hc : 0 ≤ c) : HasLInt m (indC A c) (c * m.μ A) := by
  have hμ := m.nonneg A hA
  -- `lev·dy → c`
  have key : SeqTendsTo (fun n => natCast (lev c (dy n) (4 ^ n)) * dy n) c := fun ε hε => by
    obtain ⟨N1, hN1⟩ := archimedean c
    obtain ⟨N2, hN2⟩ := dy_tendsTo ε hε
    refine ⟨N1 + N2, fun n hn => ?_⟩
    have hdy := hN2 n (by omega)
    rw [show dy n - 0 = dy n by grind, abs_of_nonneg (le_of_lt (dy_pos n))] at hdy
    -- `2ⁿ > c`
    have hp : c < p2 n := by
      have := succ_le_pow2 n
      have h1 := natCast_le_natCast (show N1 ≤ 2 ^ n by omega); rw [natCast_pow2] at h1; grind
    have hlt : lev c (dy n) (4 ^ n) < 4 ^ n := by
      rcases Nat.lt_or_ge (lev c (dy n) (4 ^ n)) (4 ^ n) with h | h
      · exact h
      · exfalso
        have he : lev c (dy n) (4 ^ n) = 4 ^ n := by have := lev_le c (dy n) (4 ^ n); omega
        have := (lev_spec (dy_pos n) (4 ^ n) (v := c)).1 (by have := Nat.one_le_pow n 4 (by omega); omega)
        rw [he, four_dy] at this; grind
    have u := (lev_spec (dy_pos n) (4 ^ n) (v := c)).2 hlt
    have l := lev_lower (dy_pos n) hc (4 ^ n)
    grind [LinearOrderedField.abs]
  intro ε hε
  obtain ⟨N, hN⟩ := key (ε * inv (m.μ A + 1)) (mul_pos hε (inv_pos (by grind)))
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  show abs (L m n (indC A c) - c * m.μ A) < ε
  unfold L; rw [L_indC_partial m hA c n]
  rw [show natCast (lev c (dy n) (4 ^ n)) * dy n * m.μ A - c * m.μ A
    = (natCast (lev c (dy n) (4 ^ n)) * dy n - c) * m.μ A by grind, LinearOrderedField.abs_mul, abs_of_nonneg hμ]
  have i1 := mul_inv_cancel (m.μ A + 1) (fun e => (show 0 < m.μ A + 1 by grind).2 e.symm)
  have m1 := mul_le_mul_left (show m.μ A ≤ m.μ A + 1 by grind) _ (LinearOrderedField.abs_nonneg
    (natCast (lev c (dy n) (4 ^ n)) * dy n - c))
  have m2 := mul_lt_mul_right h1 (show 0 < m.μ A + 1 by grind)
  rw [show ε * inv (m.μ A + 1) * (m.μ A + 1) = ε * ((m.μ A + 1) * inv (m.μ A + 1)) by grind, i1, mul_one] at m2
  grind

/-! ## 階梯函數 -/

/-- 階梯函數 `Σ_{k<N} c_k·1_{I_k}`。 -/
noncomputable def stepF (I : Nat → Set α) (c : Nat → Real) (N : Nat) (x : α) : Real :=
  partialSum (fun k => indC (I k) (c k) x) N

theorem stepF_nonneg {I : Nat → Set α} {c : Nat → Real} (hc : ∀ k, 0 ≤ c k) (N : Nat) (x : α) : 0 ≤ stepF I c N x :=
  partialSum_nonneg (fun k => indC_nonneg (hc k) x) N

theorem meas_stepF {I : Nat → Set α} (hI : ∀ k, M.meas (I k)) (c : Nat → Real) : ∀ N, Measurable M (stepF I c N)
  | 0 => meas_const M 0
  | N + 1 => meas_add (meas_stepF hI c N) (meas_indC (hI N) (c N))

theorem hasLInt_zero : HasLInt m (fun _ : α => (0 : Real)) 0 := by
  have : ∀ n, L m n (fun _ : α => (0 : Real)) = 0 := fun n => by
    unfold L
    rw [show (fun k => dy n * m.μ (above (fun _ : α => (0 : Real)) (natCast (k + 1) * dy n))) = fun _ => (0 : Real) from
      funext fun k => by
        rw [show above (fun _ : α => (0 : Real)) (natCast (k + 1) * dy n) = ∅ from Set.ext fun x => ⟨fun h => by
          have h' : natCast (k + 1) * dy n < 0 := h
          have := mul_pos (natCast_pos (k + 1) (by omega)) (dy_pos n); grind, fun h => absurd h (not_mem_empty x)⟩,
          m.empty, mul_zero]]
    exact partialSum_zero' _
  intro ε hε; exact ⟨0, fun n _ => by
    show abs (L m n (fun _ : α => (0 : Real)) - 0) < ε
    rw [this n, show (0 : Real) - 0 = 0 by grind, abs_of_nonneg (le_refl _)]; exact hε⟩

/-- **階梯函數的積分**。 -/
theorem hasLInt_step {I : Nat → Set α} (hI : ∀ k, M.meas (I k)) {c : Nat → Real} (hc : ∀ k, 0 ≤ c k) :
    ∀ N, HasLInt m (stepF I c N) (partialSum (fun k => c k * m.μ (I k)) N)
  | 0 => hasLInt_zero m
  | N + 1 => hasLInt_add m (meas_stepF hI c N) (meas_indC (hI N) (c N)) (meas_stepF hI c (N + 1))
      (stepF_nonneg hc N) (indC_nonneg (hc N)) (hasLInt_step hI hc N) (hasLInt_indC m (hI N) (hc N))

end MeasureTheory

end Minilib
