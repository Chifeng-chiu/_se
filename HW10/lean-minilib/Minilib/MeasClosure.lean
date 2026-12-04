/-
# Minilib.MeasClosure

**可測函數的封閉性**。**本層零公理**（用到完備性），依賴`LebesgueAdd`。

- 可數稠密的二進位格點 `q n k = k·2⁻ⁿ − n`（`dense_q`：任何區間 `(x, x + ε)` 都含有一個）。
- **`meas_add`**：`{f + g > c} = ⋃_{n,k} ({f > q} ∩ {g > c − q})`。
- `meas_ge`：`{f ≥ d} = ⋂ⱼ {f > d − 2⁻ʲ}`；**`meas_neg`**、`meas_sub`、`meas_const`、**`meas_smul`**（`c ≥ 0`）、
  **`meas_abs`**、`meas_max`。
- **`meas_sup`**：有上界的可數族 `Fₖ` 的逐點上確界可測（`{sup > c} = ⋃ₖ {Fₖ > c}`）。
-/

import Minilib.LebesgueAdd

set_option autoImplicit false

namespace Minilib

namespace MeasureTheory

open Set LinearOrderedField Ring CommRing Field Real Series RealAnalysis

attribute [local instance] Classical.propDecidable

variable {α : Type} {M : SigmaAlgebra α}

/-- 二進位格點 `k·2⁻ⁿ − n`。 -/
noncomputable def qd (n k : Nat) : Real := natCast k * dy n - natCast n

theorem least_nat {P : Nat → Prop} : ∀ n, P n → ∃ d, P d ∧ ∀ k, k < d → ¬ P k := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    by_cases h : ∃ k, k < n ∧ P k
    · obtain ⟨k, hk, hpk⟩ := h; exact ih k hk hpk
    · exact ⟨n, hn, fun k hk hpk => h ⟨k, hk, hpk⟩⟩

/-- **格點稠密**。 -/
theorem dense_q (x : Real) {ε : Real} (hε : 0 < ε) : ∃ n k, x < qd n k ∧ qd n k < x + ε := by
  obtain ⟨N1, hN1⟩ := archimedean (-x)
  obtain ⟨N2, hN2⟩ := dy_tendsTo ε hε
  obtain ⟨n, hn⟩ : ∃ n, N1 ≤ n ∧ N2 ≤ n := ⟨N1 + N2, by omega, by omega⟩
  have hdy := hN2 n hn.2
  rw [show dy n - 0 = dy n by grind, abs_of_nonneg (le_of_lt (dy_pos n))] at hdy
  have hxn : 0 < x + natCast n := by have := natCast_le_natCast hn.1; grind
  have hex : ∃ k, x + natCast n < natCast k * dy n := by
    obtain ⟨k, hk⟩ := archimedean ((x + natCast n) * p2 n)
    refine ⟨k, ?_⟩
    have := mul_lt_mul_right hk (dy_pos n)
    rw [show (x + natCast n) * p2 n * dy n = (x + natCast n) * (dy n * p2 n) by grind, dy_p2, mul_one] at this; exact this
  obtain ⟨k0, hk0'⟩ := hex
  obtain ⟨k, hk, hmin⟩ := least_nat (P := fun k => x + natCast n < natCast k * dy n) k0 hk0'
  have hk0 : k ≠ 0 := fun e => by
    rw [e, show (natCast 0 : Real) = 0 from rfl, zero_mul] at hk; grind
  have hprev : ¬ (x + natCast n < natCast (k - 1) * dy n) := hmin (k - 1) (by omega)
  refine ⟨n, k, ?_, ?_⟩
  · unfold qd; grind
  · unfold qd
    have e : (natCast k : Real) = natCast (k - 1) + 1 := by
      rw [show (natCast (k - 1) : Real) + 1 = natCast (k - 1 + 1) from rfl, show k - 1 + 1 = k by omega]
    rw [e]; have := le_of_not_lt hprev; grind

/-- **和可測**。 -/
theorem meas_add {f g : α → Real} (hf : Measurable M f) (hg : Measurable M g) : Measurable M (fun x => f x + g x) :=
  fun c => by
    have e : (fun x => c < f x + g x)
        = iUnion (fun n => iUnion (fun k => (fun x => qd n k < f x) ∩ (fun x => c - qd n k < g x))) := by
      apply Set.ext; intro x; constructor
      · intro hx
        have hx' : c < f x + g x := hx
        obtain ⟨n, k, h1, h2⟩ := dense_q (f x - (f x + g x - c)) (ε := f x + g x - c) (by grind)
        exact ⟨n, k, show qd n k < f x by grind, show c - qd n k < g x by grind⟩
      · rintro ⟨n, k, h1, h2⟩
        have a : qd n k < f x := h1; have b : c - qd n k < g x := h2
        show c < f x + g x; grind
    rw [e]
    exact M.iUnion_meas _ (fun n => M.iUnion_meas _ (fun k => M.inter_meas (hf _) (hg _)))

/-- `{f ≥ d}` 可測。 -/
theorem meas_ge {f : α → Real} (hf : Measurable M f) (d : Real) : M.meas (fun x => d ≤ f x) := by
  have e : (fun x => d ≤ f x) = iInter (fun j => (fun x => d - dy j < f x)) := by
    apply Set.ext; intro x; constructor
    · intro hx j; have a : d ≤ f x := hx; have := dy_pos j; show d - dy j < f x; grind
    · intro hx; show d ≤ f x
      rcases le_total d (f x) with h | h
      · exact h
      · rcases em (f x = d) with e | e
        · rw [e]; exact LinearOrderedField.le_refl _
        · exfalso
          obtain ⟨N, hN⟩ := dy_tendsTo (d - f x) (by grind)
          have := hN N (Nat.le_refl N)
          rw [show dy N - 0 = dy N by grind, abs_of_nonneg (le_of_lt (dy_pos N))] at this
          have h2 : d - dy N < f x := hx N
          grind
  rw [e]; exact M.iInter_meas _ (fun j => hf _)

theorem meas_neg {f : α → Real} (hf : Measurable M f) : Measurable M (fun x => -f x) := fun c => by
  have e : (fun x => c < -f x) = compl (fun x => -c ≤ f x) := Set.ext fun x => by
    show c < -f x ↔ ¬ -c ≤ f x
    constructor
    · intro h h'; grind
    · intro h; have := lt_of_not_ge h; grind
  rw [e]; exact M.compl_meas _ (meas_ge hf _)

theorem meas_sub {f g : α → Real} (hf : Measurable M f) (hg : Measurable M g) : Measurable M (fun x => f x - g x) :=
  meas_add hf (meas_neg hg)

theorem meas_const (M : SigmaAlgebra α) (a : Real) : Measurable M (fun _ => a) := fun c => by
  by_cases h : c < a
  · exact (show (fun _ : α => c < a) = univ from Set.ext fun x => ⟨fun _ => mem_univ x, fun _ => h⟩) ▸ M.univ_meas
  · exact (show (fun _ : α => c < a) = ∅ from Set.ext fun x => ⟨fun h' => absurd h' h, fun h' => absurd h' (not_mem_empty x)⟩) ▸
      M.empty_meas

theorem meas_smul {f : α → Real} (hf : Measurable M f) {a : Real} (ha : 0 ≤ a) : Measurable M (fun x => a * f x) := by
  rcases em (a = 0) with z | z
  · rw [show (fun x => a * f x) = fun _ => (0 : Real) from funext fun x => by rw [z, zero_mul]]; exact meas_const M 0
  · have hp : 0 < a := ⟨ha, fun e => z e.symm⟩
    have ia := mul_inv_cancel a z
    intro c
    have e : (fun x => c < a * f x) = (fun x => c * inv a < f x) := Set.ext fun x => by
      show c < a * f x ↔ c * inv a < f x
      constructor
      · intro h; have := mul_lt_mul_right h (inv_pos hp)
        rw [show a * f x * inv a = f x * (a * inv a) by grind, ia, mul_one] at this; exact this
      · intro h; have := mul_lt_mul_left h hp
        rw [show a * (c * inv a) = c * (a * inv a) by grind, ia, mul_one] at this; exact this
    rw [e]; exact hf _

theorem meas_max {f g : α → Real} (hf : Measurable M f) (hg : Measurable M g) :
    Measurable M (fun x => LinearOrderedField.max (f x) (g x)) := fun c => by
  have e : (fun x => c < LinearOrderedField.max (f x) (g x)) = (fun x => c < f x) ∪ (fun x => c < g x) :=
    Set.ext fun x => by
      show c < LinearOrderedField.max (f x) (g x) ↔ c < f x ∨ c < g x
      grind [LinearOrderedField.max]
  rw [e]; exact M.union_meas (hf _) (hg _)

theorem meas_abs {f : α → Real} (hf : Measurable M f) : Measurable M (fun x => abs (f x)) := fun c => by
  have e : (fun x => c < abs (f x)) = (fun x => c < f x) ∪ (fun x => c < -f x) := Set.ext fun x => by
    show c < abs (f x) ↔ c < f x ∨ c < -f x
    grind [LinearOrderedField.abs]
  rw [e]; exact M.union_meas (hf _) (meas_neg hf _)

/-- 有上界數列的上確界。 -/
noncomputable def supSeq (u : Nat → Real) (h : ∃ b, ∀ k, u k ≤ b) : Real :=
  Classical.choose (completeness (fun y => ∃ k, u k = y) ⟨u 0, 0, rfl⟩ (by
    obtain ⟨b, hb⟩ := h; exact ⟨b, fun y ⟨k, hk⟩ => hk ▸ hb k⟩))

theorem supSeq_spec (u : Nat → Real) (h : ∃ b, ∀ k, u k ≤ b) :
    (∀ k, u k ≤ supSeq u h) ∧ (∀ b, (∀ k, u k ≤ b) → supSeq u h ≤ b) := by
  have s := Classical.choose_spec (completeness (fun y => ∃ k, u k = y) ⟨u 0, 0, rfl⟩ (by
    obtain ⟨b, hb⟩ := h; exact ⟨b, fun y ⟨k, hk⟩ => hk ▸ hb k⟩))
  exact ⟨fun k => s.1 _ ⟨k, rfl⟩, fun b hb => s.2 b (fun y ⟨k, hk⟩ => hk ▸ hb k)⟩

/-- `sup > c` ⇔ 某一項 `> c`。 -/
theorem lt_supSeq (u : Nat → Real) (h : ∃ b, ∀ k, u k ≤ b) (c : Real) : c < supSeq u h ↔ ∃ k, c < u k := by
  obtain ⟨s1, s2⟩ := supSeq_spec u h
  constructor
  · intro hc
    rcases em (∃ k, c < u k) with e | e
    · exact e
    · exfalso
      have := s2 c (fun k => le_of_not_lt (fun h' => e ⟨k, h'⟩)); grind
  · rintro ⟨k, hk⟩; exact lt_of_lt_of_le hk (s1 k)

/-- **可數上確界可測**。 -/
theorem meas_sup {F : Nat → α → Real} (hF : ∀ k, Measurable M (F k)) (hb : ∀ x, ∃ b, ∀ k, F k x ≤ b) :
    Measurable M (fun x => supSeq (fun k => F k x) (hb x)) := fun c => by
  have e : (fun x => c < supSeq (fun k => F k x) (hb x)) = iUnion (fun k => fun x => c < F k x) :=
    Set.ext fun x => lt_supSeq (fun k => F k x) (hb x) c
  rw [e]; exact M.iUnion_meas _ (fun k => hF k c)

end MeasureTheory

end Minilib
