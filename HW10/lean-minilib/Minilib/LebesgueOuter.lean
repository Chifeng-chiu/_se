/-
# Minilib.LebesgueOuter

**`[0, 1]` 上的 Lebesgue 外測度**（區間覆蓋）。**本層零公理**（用到完備性：下確界、級數），
依賴 `DoubleSeries`、`OuterMeasure`。

- `Covers a b A`：開區間列 `(aₙ, bₙ)`（`aₙ ≤ bₙ`）覆蓋 `A ∩ [0, 1]`。
- `coverSums A`：所有覆蓋的總長 `Σ (bₙ − aₙ)`；非空（`(−1, 2)` 一個區間）、有下界 0。
- `lebOuter A = inf coverSums A`（`exists_glb`：由完備性對 `−S` 取上確界）。
- **`lebOuter_iUnion_le`**：可數次可加——每個 `Aₙ` 取總長 `< λ*(Aₙ) + ε/2ⁿ⁺¹` 的覆蓋，
  用 v1.97 的對角線列舉接成一個覆蓋。
- **`lebOuterMeasure`**：它是外測度。
-/

import Minilib.DoubleSeries
import Minilib.OuterMeasure

set_option autoImplicit false

namespace Minilib

namespace MeasureTheory

open Set LinearOrderedField Ring CommRing Field Real Series RealAnalysis

/-- **下確界存在**：非空、有下界的實數集合有最大下界。 -/
theorem exists_glb (s : Set Real) (hne : ∃ x, x ∈ s) (hbd : ∃ b, ∀ x ∈ s, b ≤ x) :
    ∃ G, (∀ x ∈ s, G ≤ x) ∧ (∀ b, (∀ x ∈ s, b ≤ x) → b ≤ G) := by
  obtain ⟨x0, hx0⟩ := hne; obtain ⟨b0, hb0⟩ := hbd
  obtain ⟨L, h1, h2⟩ := completeness (fun y => -y ∈ s) ⟨-x0, by show - -x0 ∈ s; rwa [neg_neg]⟩
    ⟨-b0, fun y hy => by have := hb0 _ hy; grind⟩
  refine ⟨-L, fun x hx => ?_, fun b hb => ?_⟩
  · have := h1 (-x) (by show - -x ∈ s; rwa [neg_neg]); grind
  · have := h2 (-b) (fun y hy => by have := hb _ hy; grind); grind

/-- 開區間列覆蓋 `A ∩ [0, 1]`。 -/
def Covers (a b : Nat → Real) (A : Set Real) : Prop :=
  (∀ n, a n ≤ b n) ∧ ∀ x, x ∈ A → 0 ≤ x → x ≤ 1 → ∃ n, a n < x ∧ x < b n

/-- 所有覆蓋的總長。 -/
def coverSums (A : Set Real) : Set Real :=
  fun S => ∃ a b, Covers a b A ∧ HasSum (fun n => b n - a n) S

theorem hasSum_nonneg {u : Nat → Real} (hu : ∀ n, 0 ≤ u n) {S : Real} (h : HasSum u S) : 0 ≤ S :=
  le_trans _ _ _ (partialSum_nonneg hu 0) (le_lim_of_mono (partialSum_mono hu) h 0)

theorem coverSums_nonneg {A : Set Real} {S : Real} (h : S ∈ coverSums A) : 0 ≤ S := by
  obtain ⟨a, b, ⟨hab, _⟩, hS⟩ := h
  exact hasSum_nonneg (fun n => by have := hab n; grind) hS

theorem coverSums_nonempty (A : Set Real) : ∃ S, S ∈ coverSums A := by
  refine ⟨2 - -1, fun n => if n = 0 then -1 else 0, fun n => if n = 0 then 2 else 0, ⟨fun n => ?_, fun x _ h0 h1 => ⟨0, ?_⟩⟩, ?_⟩
  · by_cases h : n = 0 <;> simp [h]; grind
  · simp only [ite_true]; constructor <;> grind
  · have := MeasureTheory.FiniteMeasure.eventually_const_hasSum
      (u := fun n => (if n = 0 then (2 : Real) else 0) - (if n = 0 then -1 else 0)) (N := 1)
      (fun n hn => by simp only [show n ≠ 0 by omega, ite_false]; grind)
    have e : partialSum (fun n => (if n = 0 then (2 : Real) else 0) - (if n = 0 then -1 else 0)) 1 = 2 - -1 := by
      show (0 : Real) + ((if (0 : Nat) = 0 then (2 : Real) else 0) - (if (0 : Nat) = 0 then -1 else 0)) = _
      simp only [ite_true]; rw [zero_add]
    rwa [e] at this

/-- **Lebesgue 外測度** `λ*(A) = inf Σ (bₙ − aₙ)`。 -/
noncomputable def lebOuter (A : Set Real) : Real :=
  Classical.choose (exists_glb (coverSums A) (coverSums_nonempty A) ⟨0, fun _ h => coverSums_nonneg h⟩)

theorem lebOuter_spec (A : Set Real) :
    (∀ S ∈ coverSums A, lebOuter A ≤ S) ∧ (∀ b, (∀ S ∈ coverSums A, b ≤ S) → b ≤ lebOuter A) :=
  Classical.choose_spec (exists_glb (coverSums A) (coverSums_nonempty A) ⟨0, fun _ h => coverSums_nonneg h⟩)

theorem lebOuter_nonneg (A : Set Real) : 0 ≤ lebOuter A :=
  (lebOuter_spec A).2 0 fun _ h => coverSums_nonneg h

theorem lebOuter_le {A : Set Real} {S : Real} (h : S ∈ coverSums A) : lebOuter A ≤ S := (lebOuter_spec A).1 S h

/-- 存在總長 `< λ*(A) + ε` 的覆蓋。 -/
theorem exists_cover_lt (A : Set Real) {ε : Real} (hε : 0 < ε) :
    ∃ S, S ∈ coverSums A ∧ S < lebOuter A + ε := by
  refine Classical.byContradiction fun h => ?_
  have := (lebOuter_spec A).2 (lebOuter A + ε) fun S hS => by
    refine Classical.byContradiction fun h' => h ⟨S, hS, ?_⟩
    exact lt_of_not_ge h'
  grind

theorem lebOuter_empty : lebOuter ∅ = 0 := by
  have h0 : (0 : Real) ∈ coverSums ∅ := ⟨fun _ => 0, fun _ => 0, ⟨fun _ => le_refl 0, fun _ h => absurd h id⟩,
    by have := MeasureTheory.FiniteMeasure.eventually_const_hasSum (u := fun _ => (0 : Real) - 0) (N := 0)
         (fun _ _ => sub_self 0)
       exact this⟩
  have := lebOuter_le h0; have := lebOuter_nonneg ∅; grind

theorem lebOuter_mono {A B : Set Real} (h : A ⊆ B) : lebOuter A ≤ lebOuter B :=
  (lebOuter_spec B).2 _ fun _ ⟨a, b, ⟨hab, hc⟩, hS⟩ =>
    lebOuter_le ⟨a, b, ⟨hab, fun x hx => hc x (h hx)⟩, hS⟩

theorem npow_pos'' {t : Real} (ht : 0 < t) : ∀ n : Nat, 0 < npow t n
  | 0 => zero_lt_one
  | n + 1 => mul_pos (npow_pos'' ht n) ht

/-- 正的權重 `wₙ`，`Σ wₙ = ε`。 -/
theorem exists_pos_weights {ε : Real} (hε : 0 < ε) : ∃ w : Nat → Real, (∀ n, 0 < w n) ∧ HasSum w ε := by
  have h2 : (0 : Real) < 1 + 1 := by grind
  obtain ⟨r, hr⟩ : ∃ r, r = inv (1 + 1 : Real) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact inv_pos h2
  have hr2 : (1 + 1) * r = 1 := by rw [hr]; exact mul_inv_cancel _ (fun e => h2.2 e.symm)
  have hr1 : LinearOrderedField.abs r < 1 := by rw [abs_of_nonneg (le_of_lt hr0)]; grind
  have hg := hasSum_geom hr1
  have hg0 : 0 < inv (1 - r) := inv_pos (by grind)
  refine ⟨fun n => ε * inv (inv (1 - r)) * npow r n, fun n => mul_pos (mul_pos hε (inv_pos hg0)) (npow_pos'' hr0 n), ?_⟩
  have := seq_const_mul (ε * inv (inv (1 - r))) hg
  have e : ε * inv (inv (1 - r)) * inv (1 - r) = ε := by
    rw [mul_assoc, inv_mul_cancel _ (fun e => hg0.2 e.symm), mul_one]
  rw [e] at this
  intro δ hδ; obtain ⟨N, hN⟩ := this δ hδ
  exact ⟨N, fun n hn => by rw [partialSum_const_mul]; exact hN n hn⟩

/-- **可數次可加**。 -/
theorem lebOuter_iUnion_le (A : Nat → Set Real) (S : Real) (hS : HasSum (fun n => lebOuter (A n)) S) :
    lebOuter (iUnion A) ≤ S := by
  have key : ∀ ε, 0 < ε → lebOuter (iUnion A) ≤ S + ε := fun ε hε => by
    obtain ⟨w, hw, hwS⟩ := exists_pos_weights hε
    obtain ⟨c, hc⟩ := Classical.axiomOfChoice fun n => exists_cover_lt (A n) (hw n)
    obtain ⟨F, hF⟩ := Classical.axiomOfChoice fun n =>
      (let ⟨a, b, h1, h2⟩ := (hc n).1; (⟨(a, b), h1, h2⟩ : ∃ ab : (Nat → Real) × (Nat → Real),
        Covers ab.1 ab.2 (A n) ∧ HasSum (fun k => ab.2 k - ab.1 k) (c n)))
    have hu : ∀ i j, 0 ≤ (F i).2 j - (F i).1 j := fun i j => by have := (hF i).1.1 j; grind
    have hc0 : ∀ n, 0 ≤ c n := fun n => hasSum_nonneg (hu n) (hF n).2
    have hbd : ∀ n, partialSum c n ≤ S + ε := fun n => by
      have h1 : partialSum c n ≤ partialSum (fun k => lebOuter (A k) + w k) n :=
        partialSum_le_termwise (fun k => le_of_lt (hc k).2) n
      rw [partialSum_add] at h1
      have h2 := le_lim_of_mono (partialSum_mono fun k => lebOuter_nonneg (A k)) hS n
      have h3 := le_lim_of_mono (partialSum_mono fun k => le_of_lt (hw k)) hwS n
      grind
    obtain ⟨S', hS', _⟩ := monotone_convergence (partialSum_mono hc0) ⟨S + ε, hbd⟩
    have hS'le := lim_le_of_le hbd hS'
    obtain ⟨T, hT, hTle⟩ := hasSum_enum_le (fun i j => (F i).2 j - (F i).1 j) hu (fun i => (hF i).2) hS'
    have hcov : T ∈ coverSums (iUnion A) :=
      ⟨fun m => (F (enum m).1).1 (enum m).2, fun m => (F (enum m).1).2 (enum m).2,
       ⟨fun m => (hF _).1.1 _, fun x ⟨n, hn⟩ h0 h1 => by
         obtain ⟨k, hk⟩ := (hF n).1.2 x hn h0 h1
         exact ⟨tri (n + k) + n, by simp only [enum_surj]; exact hk⟩⟩, hT⟩
    have := lebOuter_le hcov; grind
  refine Classical.byContradiction fun h => ?_
  have hlt : S < lebOuter (iUnion A) := lt_of_not_ge h
  have h2 : (0 : Real) < 1 + 1 := by grind
  have i2 : (1 + 1) * inv (1 + 1 : Real) = 1 := mul_inv_cancel _ (fun e => h2.2 e.symm)
  have hd : 0 < (lebOuter (iUnion A) - S) * inv (1 + 1) := mul_pos (by grind) (inv_pos h2)
  have := key _ hd
  have e : (lebOuter (iUnion A) - S) * inv (1 + 1) + (lebOuter (iUnion A) - S) * inv (1 + 1)
      = lebOuter (iUnion A) - S := by
    have : (lebOuter (iUnion A) - S) * inv (1 + 1) + (lebOuter (iUnion A) - S) * inv (1 + 1)
        = (lebOuter (iUnion A) - S) * ((1 + 1) * inv (1 + 1)) := by grind
    rw [this, i2, mul_one]
  grind

/-- **Lebesgue 外測度**。 -/
noncomputable def lebOuterMeasure : OuterMeasure Real where
  μ := lebOuter
  empty := lebOuter_empty
  mono h := lebOuter_mono h
  iUnion_le := lebOuter_iUnion_le

end MeasureTheory

end Minilib
