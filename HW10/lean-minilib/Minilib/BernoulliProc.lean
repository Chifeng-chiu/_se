/-
# Minilib.BernoulliProc

**Bernoulli 過程**與**二項分布**。**本層零公理**，依賴 `MeasureExamples`、`Binomial`。

- `Determined A n E`：事件 `E` 只由 `A₀, …, Aₙ₋₁` 是否發生決定。
- `BernoulliProc`：機率空間上的事件列 `Aₙ`，`P(Aₙ) = p`，且 **`Aₙ` 與任何由前 `n` 個決定的可測事件獨立**。
- `cnt n x = #{i < n | x ∈ Aᵢ}`（前 `n` 次試驗的成功數）；`Sev n k = {Sₙ = k}` 可測、由前 `n` 個決定。
- **`prob_Sev`**：**`P(Sₙ = k) = C(n, k) pᵏ (1 − p)ⁿ⁻ᵏ`**。
-/

import Minilib.MeasureExamples
import Minilib.Binomial

set_option autoImplicit false

namespace Minilib

namespace MeasureTheory

open Set LinearOrderedField Ring CommRing Field Real Series

attribute [local instance] Classical.propDecidable

variable {α : Type}

/-- `E` 只由 `A₀, …, Aₙ₋₁` 決定。 -/
def Determined (A : Nat → Set α) (n : Nat) (E : Set α) : Prop :=
  ∀ x y, (∀ i, i < n → (x ∈ A i ↔ y ∈ A i)) → (x ∈ E ↔ y ∈ E)

/-- **Bernoulli 過程**。 -/
structure BernoulliProc {M : SigmaAlgebra α} (m : FiniteMeasure M) where
  A : Nat → Set α
  p : Real
  isProb : m.IsProb
  meas : ∀ n, M.meas (A n)
  prob : ∀ n, m.μ (A n) = p
  indep : ∀ n E, M.meas E → Determined A n E → m.μ (E ∩ A n) = m.μ E * p

namespace BernoulliProc

variable {M : SigmaAlgebra α} {m : FiniteMeasure M} (B : BernoulliProc m)

/-- 前 `n` 次的成功數。 -/
noncomputable def cnt (n : Nat) (x : α) : Nat :=
  match n with
  | 0 => 0
  | n + 1 => cnt n x + (if x ∈ B.A n then 1 else 0)

theorem cnt_congr {x y : α} : ∀ n, (∀ i, i < n → (x ∈ B.A i ↔ y ∈ B.A i)) → B.cnt n x = B.cnt n y
  | 0, _ => rfl
  | n + 1, h => by
    show B.cnt n x + _ = B.cnt n y + _
    rw [cnt_congr n (fun i hi => h i (by omega))]
    by_cases hx : x ∈ B.A n
    · rw [ite_eq_left hx, ite_eq_left ((h n (by omega)).mp hx)]
    · rw [ite_eq_right hx, ite_eq_right (fun hy => hx ((h n (by omega)).mpr hy))]

/-- 事件 `{Sₙ = k}`。 -/
def Sev (n k : Nat) : Set α := fun x => B.cnt n x = k

theorem Sev_determined (n k : Nat) : Determined B.A n (B.Sev n k) := fun x y h => by
  show B.cnt n x = k ↔ B.cnt n y = k; rw [B.cnt_congr n h]

theorem Sev_zero_zero : B.Sev 0 0 = univ := Set.ext fun _ => ⟨fun _ => trivial, fun _ => rfl⟩

theorem Sev_zero_succ (k : Nat) : B.Sev 0 (k + 1) = ∅ :=
  Set.ext fun _ => ⟨fun h => by have h' : (0 : Nat) = k + 1 := h; omega, fun h => absurd h id⟩

theorem Sev_succ_zero (n : Nat) : B.Sev (n + 1) 0 = B.Sev n 0 \ B.A n := Set.ext fun x => by
  show B.cnt n x + (if x ∈ B.A n then 1 else 0) = 0 ↔ B.cnt n x = 0 ∧ ¬ x ∈ B.A n
  by_cases hx : x ∈ B.A n
  · rw [ite_eq_left hx]; constructor
    · intro h; omega
    · intro h; exact absurd hx h.2
  · rw [ite_eq_right hx]; constructor
    · intro h; exact ⟨by omega, hx⟩
    · intro h; omega

theorem Sev_succ_succ (n k : Nat) :
    B.Sev (n + 1) (k + 1) = (B.Sev n (k + 1) \ B.A n) ∪ (B.Sev n k ∩ B.A n) := Set.ext fun x => by
  show B.cnt n x + (if x ∈ B.A n then 1 else 0) = k + 1 ↔
    (B.cnt n x = k + 1 ∧ ¬ x ∈ B.A n) ∨ (B.cnt n x = k ∧ x ∈ B.A n)
  by_cases hx : x ∈ B.A n
  · rw [ite_eq_left hx]; constructor
    · intro h; exact Or.inr ⟨by omega, hx⟩
    · rintro (h | h); exact absurd hx h.2; omega
  · rw [ite_eq_right hx]; constructor
    · intro h; exact Or.inl ⟨by omega, hx⟩
    · rintro (h | h); omega; exact absurd h.2 hx

theorem Sev_meas : ∀ n k, M.meas (B.Sev n k)
  | 0, 0 => by rw [Sev_zero_zero]; exact M.univ_meas
  | 0, k + 1 => by rw [Sev_zero_succ]; exact M.empty_meas
  | n + 1, 0 => by rw [Sev_succ_zero]; exact M.diff_meas (Sev_meas n 0) (B.meas n)
  | n + 1, k + 1 => by
    rw [Sev_succ_succ]
    exact M.union_meas (M.diff_meas (Sev_meas n (k + 1)) (B.meas n)) (M.inter_meas (Sev_meas n k) (B.meas n))

/-- 與 `Aₙ` 的補集也獨立：`P(E \\ Aₙ) = P(E)(1 − p)`。 -/
theorem indep_diff (n : Nat) {E : Set α} (hE : M.meas E) (hd : Determined B.A n E) :
    m.μ (E \ B.A n) = m.μ E * (1 - B.p) := by
  have h1 := m.add_disjoint (M.inter_meas hE (B.meas n)) (M.diff_meas hE (B.meas n))
    (fun a h1 h2 => h2.2 h1.2)
  have e : (E ∩ B.A n) ∪ (E \ B.A n) = E := Set.ext fun a =>
    ⟨fun h => h.elim (fun h => h.1) (fun h => h.1),
     fun h => Classical.byCases (fun ha : a ∈ B.A n => Or.inl ⟨h, ha⟩) (fun ha => Or.inr ⟨h, ha⟩)⟩
  rw [e, B.indep n E hE hd] at h1; grind

/-- **二項分布** `P(Sₙ = k) = C(n, k) pᵏ (1 − p)ⁿ⁻ᵏ`。 -/
theorem prob_Sev : ∀ n k, m.μ (B.Sev n k)
    = natCast (Binomial.choose n k) * npow B.p k * npow (1 - B.p) (n - k)
  | 0, 0 => by
    rw [Sev_zero_zero, B.isProb]
    show (1 : Real) = natCast 1 * One.one * One.one
    rw [show natCast 1 = (1 : Real) from zero_add 1, show (One.one : Real) = 1 from rfl, one_mul, one_mul]
  | 0, k + 1 => by
    rw [Sev_zero_succ, m.empty, show Binomial.choose 0 (k + 1) = 0 from rfl]
    show (0 : Real) = 0 * _ * _; rw [zero_mul, zero_mul]
  | n + 1, 0 => by
    rw [Sev_succ_zero, B.indep_diff n (B.Sev_meas n 0) (B.Sev_determined n 0), prob_Sev n 0,
      Binomial.choose_zero_right, Binomial.choose_zero_right, Nat.sub_zero, Nat.sub_zero]
    show _ = _ * _ * (npow (1 - B.p) n * (1 - B.p)); grind
  | n + 1, k + 1 => by
    rw [Sev_succ_succ, m.add_disjoint (M.diff_meas (B.Sev_meas n (k + 1)) (B.meas n))
      (M.inter_meas (B.Sev_meas n k) (B.meas n)) (fun a h1 h2 => h1.2 h2.2),
      B.indep_diff n (B.Sev_meas n (k + 1)) (B.Sev_determined n (k + 1)),
      B.indep n _ (B.Sev_meas n k) (B.Sev_determined n k), prob_Sev n (k + 1), prob_Sev n k,
      Binomial.choose_succ_succ, natCast_add, show n + 1 - (k + 1) = n - k by omega]
    rcases Nat.lt_or_ge n (k + 1) with h | h
    · rw [Binomial.choose_eq_zero_of_lt h]
      show (0 : Real) * _ * _ * _ + _ = _
      show _ = (natCast (Binomial.choose n k) + 0) * (npow B.p k * B.p) * _
      grind
    · have e : npow (1 - B.p) (n - k) = npow (1 - B.p) (n - (k + 1)) * (1 - B.p) := by
        rw [show n - k = (n - (k + 1)) + 1 by omega]; rfl
      have e2 : npow B.p (k + 1) = npow B.p k * B.p := rfl
      rw [e, e2]; show _ = _ * (npow B.p k * B.p) * _; grind

end BernoulliProc

end MeasureTheory

end Minilib
