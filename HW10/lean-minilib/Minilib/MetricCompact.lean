/-
# Minilib.MetricCompact

**一般拓樸 (5)：度量空間的序列緊緻**。**本層零公理**（用到完備性），依賴 `ProdTop`。

- `MetricSp X`：度量空間（`d(x,x) = 0`、對稱、三角不等式）。
- `SeqCompact K`：`K` 中每個序列都有子序列收斂到 `K` 中的點。
- **`seqCompact_totBdd`**：序列緊緻 ⇒ **完全有界**（否則可貪婪地取出兩兩距離 `≥ ε` 的序列，沒有收斂子序列）。
- **`seqCompact_complete`**：序列緊緻 ⇒ **完備**（Cauchy 序列有收斂子序列 ⇒ 本身收斂）。
-/

import Minilib.ProdTop

set_option autoImplicit false

namespace Minilib

namespace TopSp

open Set LinearOrderedField Ring CommRing Field Real RealAnalysis

attribute [local instance] Classical.propDecidable

/-- **度量空間**。 -/
class MetricSp (X : Type) where
  d : X → X → Real
  d_self : ∀ x, d x x = 0
  d_comm : ∀ x y, d x y = d y x
  d_tri : ∀ x y z, d x z ≤ d x y + d y z

namespace MetricSp

variable {X : Type} [MetricSp X]

theorem d_nonneg (x y : X) : 0 ≤ d x y := by
  have := d_tri x y x; rw [d_self, d_comm y x] at this; grind

/-- 收斂。 -/
def Conv (u : Nat → X) (L : X) : Prop := ∀ ε, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → d (u n) L < ε

/-- Cauchy。 -/
def CauchyM (u : Nat → X) : Prop := ∀ ε, 0 < ε → ∃ N : Nat, ∀ m n, N ≤ m → N ≤ n → d (u m) (u n) < ε

/-- **序列緊緻**。 -/
def SeqCompact (K : Set X) : Prop :=
  ∀ u : Nat → X, (∀ n, u n ∈ K) → ∃ φ : Nat → Nat, (∀ n, φ n < φ (n + 1)) ∧ ∃ L, L ∈ K ∧ Conv (fun n => u (φ n)) L

/-- **完全有界**：對每個 `ε`，`K` 被有限多個 `ε`-球覆蓋（球心在 `K` 中）。 -/
def TotBdd (K : Set X) : Prop :=
  ∀ ε, 0 < ε → ∃ L : List X, (∀ c, c ∈ L → c ∈ K) ∧ ∀ x, x ∈ K → ∃ c, c ∈ L ∧ d x c < ε

theorem phi_ge {φ : Nat → Nat} (h : ∀ n, φ n < φ (n + 1)) : ∀ n, n ≤ φ n
  | 0 => Nat.zero_le _
  | n + 1 => by have := phi_ge h n; have := h n; omega

/-- **序列緊緻 ⇒ 完全有界**。 -/
theorem seqCompact_totBdd {K : Set X} (hK : SeqCompact K) : TotBdd K := by
  intro ε hε
  refine Classical.byContradiction fun hno => ?_
  -- 貪婪地取 `x₀, x₁, …`，每個離之前的點都 `≥ ε`
  have step : ∀ L : List X, (∀ c, c ∈ L → c ∈ K) → ∃ x, x ∈ K ∧ ∀ c, c ∈ L → ε ≤ d x c := fun L hL => by
    refine Classical.byContradiction fun h => hno ⟨L, hL, fun x hx => ?_⟩
    refine Classical.byContradiction fun h' => h ⟨x, hx, fun c hc => ?_⟩
    exact le_of_not_lt fun hlt => h' ⟨c, hc, hlt⟩
  -- 以前綴清單遞迴
  let pts : Nat → List X := fun n => Nat.rec [] (fun _ L => if h : (∀ c, c ∈ L → c ∈ K) then
    Classical.choose (step L h) :: L else L) n
  have hK' : ∀ n, ∀ c, c ∈ pts n → c ∈ K := by
    intro n; induction n with
    | zero => intro c hc; exact absurd (show c ∈ ([] : List X) from hc) (by intro h; cases h)
    | succ n ih =>
      intro c hc
      have : pts (n + 1) = Classical.choose (step (pts n) ih) :: pts n := by
        show (if h : (∀ c, c ∈ pts n → c ∈ K) then _ else _) = _; rw [dite_eq_left ih]
      rw [this] at hc
      rcases List.mem_cons.mp hc with e | e
      · rw [e]; exact (Classical.choose_spec (step (pts n) ih)).1
      · exact ih c e
  let u : Nat → X := fun n => Classical.choose (step (pts n) (hK' n))
  have hu : ∀ n, u n ∈ K ∧ ∀ c, c ∈ pts n → ε ≤ d (u n) c := fun n => Classical.choose_spec (step (pts n) (hK' n))
  have hpts : ∀ n m, m < n → u m ∈ pts n := by
    intro n; induction n with
    | zero => intro m h; omega
    | succ n ih =>
      intro m hm
      have : pts (n + 1) = u n :: pts n := by
        show (if h : (∀ c, c ∈ pts n → c ∈ K) then _ else _) = _; rw [dite_eq_left (hK' n)]
      rw [this]
      rcases Nat.lt_or_ge m n with h | h
      · exact List.mem_cons_of_mem _ (ih m h)
      · rw [show m = n by omega]; exact List.mem_cons_self
  have sep : ∀ m n, m < n → ε ≤ d (u n) (u m) := fun m n h => (hu n).2 _ (hpts n m h)
  obtain ⟨φ, hφ, L, _, hL⟩ := hK u (fun n => (hu n).1)
  obtain ⟨N, hN⟩ := hL (ε * inv (1 + 1)) (mul_pos hε (inv_pos (by grind)))
  have a := hN N (Nat.le_refl N); have b := hN (N + 1) (by omega)
  have t := d_tri (u (φ (N + 1))) L (u (φ N))
  rw [d_comm L] at t
  have := sep (φ N) (φ (N + 1)) (hφ N)
  have : ε * inv (1 + 1) + ε * inv (1 + 1) = ε := by
    have := mul_inv_cancel (1 + 1 : Real) (fun e => (show (0 : Real) < 1 + 1 by grind).2 e.symm)
    rw [show ε * inv (1 + 1) + ε * inv (1 + 1) = ε * ((1 + 1) * inv (1 + 1)) by grind, this, mul_one]
  grind

/-- **序列緊緻 ⇒ 完備**。 -/
theorem seqCompact_complete {K : Set X} (hK : SeqCompact K) {u : Nat → X} (hu : ∀ n, u n ∈ K) (hc : CauchyM u) :
    ∃ L, L ∈ K ∧ Conv u L := by
  obtain ⟨φ, hφ, L, hLK, hL⟩ := hK u hu
  refine ⟨L, hLK, fun ε hε => ?_⟩
  have h2 : 0 < ε * inv (1 + 1) := mul_pos hε (inv_pos (by grind))
  obtain ⟨N1, hN1⟩ := hc _ h2
  obtain ⟨N2, hN2⟩ := hL _ h2
  refine ⟨N1 + N2, fun n hn => ?_⟩
  have hφn := phi_ge hφ (N1 + N2)
  have a := hN1 n (φ (N1 + N2)) (by omega) (by omega)
  have b := hN2 (N1 + N2) (by omega)
  have t := d_tri (u n) (u (φ (N1 + N2))) L
  have : ε * inv (1 + 1) + ε * inv (1 + 1) = ε := by
    have := mul_inv_cancel (1 + 1 : Real) (fun e => (show (0 : Real) < 1 + 1 by grind).2 e.symm)
    rw [show ε * inv (1 + 1) + ε * inv (1 + 1) = ε * ((1 + 1) * inv (1 + 1)) by grind, this, mul_one]
  grind

end MetricSp

end TopSp

end Minilib
