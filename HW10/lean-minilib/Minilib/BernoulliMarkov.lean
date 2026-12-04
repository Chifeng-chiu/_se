/-
# Minilib.BernoulliMarkov

**四階 Markov 不等式**：`t⁴·P(|Sₙ − np| ≥ t) ≤ E(Sₙ − np)⁴ ≤ 3n²`。**本層零公理**，依賴 `BernoulliMoments`。

- `Ev n c = {x | c(Sₙ(x))}`（由成功數決定的事件）；`EvBelow` 逐個 `k` 加入，**可測**，
  且 **`P(Ev n c) = Σ_{k≤n} [c k]·P(Sₙ = k)`**（`Sₙ ≤ n`）。
- **`markov4`**：`[|k − np| ≥ t]·t⁴ ≤ (k − np)⁴`，對 `k` 加總。
-/

import Minilib.BernoulliMoments

set_option autoImplicit false

namespace Minilib

namespace MeasureTheory

open Set LinearOrderedField Ring CommRing Field Real Series

attribute [local instance] Classical.propDecidable

variable {α : Type}

namespace BernoulliProc

variable {M : SigmaAlgebra α} {m : FiniteMeasure M} (B : BernoulliProc m)

theorem cnt_le (x : α) : ∀ n, B.cnt n x ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    show B.cnt n x + (if x ∈ B.A n then 1 else 0) ≤ n + 1
    have := cnt_le x n; split <;> omega

/-- 由成功數決定的事件 `{c(Sₙ)}`。 -/
def Ev (n : Nat) (c : Nat → Prop) : Set α := fun x => c (B.cnt n x)

/-- 只看 `Sₙ < K` 的部分。 -/
def EvBelow (n : Nat) (c : Nat → Prop) (K : Nat) : Set α := fun x => B.cnt n x < K ∧ c (B.cnt n x)

theorem EvBelow_succ (n : Nat) (c : Nat → Prop) (K : Nat) :
    B.EvBelow n c (K + 1) = B.EvBelow n c K ∪ (if c K then B.Sev n K else ∅) := Set.ext fun x => by
  show (B.cnt n x < K + 1 ∧ c (B.cnt n x)) ↔ (B.cnt n x < K ∧ c (B.cnt n x)) ∨ x ∈ (if c K then B.Sev n K else ∅)
  by_cases hK : c K
  · rw [ite_eq_left hK]; show _ ↔ _ ∨ B.cnt n x = K
    constructor
    · rintro ⟨h1, h2⟩; rcases Nat.lt_or_ge (B.cnt n x) K with h | h
      · exact Or.inl ⟨h, h2⟩
      · exact Or.inr (by omega)
    · rintro (⟨h1, h2⟩ | h); exact ⟨by omega, h2⟩; exact ⟨by omega, h ▸ hK⟩
  · rw [ite_eq_right hK]
    constructor
    · rintro ⟨h1, h2⟩; refine Or.inl ⟨?_, h2⟩
      rcases Nat.lt_or_ge (B.cnt n x) K with h | h
      · exact h
      · exact absurd (show B.cnt n x = K by omega ▸ h2) hK
    · rintro (⟨h1, h2⟩ | h); exact ⟨by omega, h2⟩; exact absurd h id

theorem EvBelow_meas (n : Nat) (c : Nat → Prop) : ∀ K, M.meas (B.EvBelow n c K)
  | 0 => by
    have e : B.EvBelow n c 0 = (∅ : Set α) := Set.ext fun _ => ⟨fun h => absurd h.1 (by omega), fun h => absurd h id⟩
    rw [e]; exact M.empty_meas
  | K + 1 => by
    rw [EvBelow_succ]
    refine M.union_meas (EvBelow_meas n c K) ?_
    by_cases hK : c K
    · rw [ite_eq_left hK]; exact B.Sev_meas n K
    · rw [ite_eq_right hK]; exact M.empty_meas

theorem prob_EvBelow (n : Nat) (c : Nat → Prop) : ∀ K,
    m.μ (B.EvBelow n c K) = partialSum (fun k => (if c k then 1 else 0) * B.P n k) K
  | 0 => by
    have e : B.EvBelow n c 0 = (∅ : Set α) := Set.ext fun _ => ⟨fun h => absurd h.1 (by omega), fun h => absurd h id⟩
    rw [e, m.empty]; rfl
  | K + 1 => by
    rw [EvBelow_succ]
    have hs : M.meas (if c K then B.Sev n K else ∅) := by
      by_cases hK : c K
      · rw [ite_eq_left hK]; exact B.Sev_meas n K
      · rw [ite_eq_right hK]; exact M.empty_meas
    rw [m.add_disjoint (B.EvBelow_meas n c K) hs (fun a h1 h2 => by
      by_cases hK : c K
      · rw [ite_eq_left hK] at h2; have : B.cnt n a = K := h2; have := h1.1; omega
      · rw [ite_eq_right hK] at h2; exact h2), prob_EvBelow n c K]
    show _ = _ + (if c K then 1 else 0) * B.P n K
    by_cases hK : c K
    · rw [ite_eq_left hK, ite_eq_left hK, one_mul]; rfl
    · rw [ite_eq_right hK, ite_eq_right hK, m.empty, zero_mul]

theorem Ev_eq (n : Nat) (c : Nat → Prop) : B.Ev n c = B.EvBelow n c (n + 1) :=
  Set.ext fun x => ⟨fun h => ⟨Nat.lt_succ_of_le (B.cnt_le x n), h⟩, fun h => h.2⟩

/-- **`P(c(Sₙ)) = Σ_{k≤n} [c k] P(Sₙ = k)`**。 -/
theorem prob_Ev (n : Nat) (c : Nat → Prop) :
    m.μ (B.Ev n c) = B.E n (fun k => if c k then 1 else 0) := by
  rw [Ev_eq, prob_EvBelow]; rfl

theorem Ev_meas (n : Nat) (c : Nat → Prop) : M.meas (B.Ev n c) := by
  rw [Ev_eq]; exact B.EvBelow_meas n c (n + 1)

theorem E_mono (n : Nat) {f g : Nat → Real} (h : ∀ k, f k ≤ g k) : B.E n f ≤ B.E n g := by
  unfold E
  exact partialSum_le_termwise' (fun k => mul_le_mul_right (h k)
    (m.nonneg _ (B.Sev_meas n k))) (n + 1)
where
  partialSum_le_termwise' {u v : Nat → Real} (h : ∀ k, u k ≤ v k) : ∀ n, partialSum u n ≤ partialSum v n
    | 0 => le_refl _
    | n + 1 => add_le_add (partialSum_le_termwise' h n) (h n)

/-- **四階 Markov 不等式** `t⁴·P(|Sₙ − np| ≥ t) ≤ 3n²`（`t ≥ 0`）。 -/
theorem markov4 (n : Nat) {t : Real} (ht : 0 ≤ t) :
    t * t * t * t * m.μ (B.Ev n fun k => t ≤ LinearOrderedField.abs (B.dev n k)) ≤ 3 * (natCast n * natCast n) := by
  rw [B.prob_Ev, ← B.E_smul]
  refine le_trans _ _ _ (B.E_mono n fun k => ?_) (B.E_dev4_le n)
  by_cases hk : t ≤ LinearOrderedField.abs (B.dev n k)
  · rw [ite_eq_left hk, mul_one]
    have h0 := abs_nonneg (B.dev n k)
    have hsq : B.dev n k * B.dev n k = LinearOrderedField.abs (B.dev n k) * LinearOrderedField.abs (B.dev n k) := by
      rw [← LinearOrderedField.abs_mul, abs_of_nonneg (sq_nonneg _)]
    have a1 := mul_le_mul_right hk ht
    have a2 := mul_le_mul_right hk h0
    have h2 : t * t ≤ B.dev n k * B.dev n k := by grind
    have b1 := mul_le_mul_right h2 (mul_nonneg ht ht)
    have b2 := mul_le_mul_right h2 (sq_nonneg (B.dev n k))
    grind
  · rw [ite_eq_right hk, mul_zero]
    have := sq_nonneg (B.dev n k * B.dev n k); grind

end BernoulliProc

end MeasureTheory

end Minilib
