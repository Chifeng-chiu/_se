/-
# Minilib.Baire

**Baire 範疇定理**（完備賦範空間）。**本層零公理**（用到完備性），依賴 `BoundedOps`。

- `SeqClosed F`：序列閉（`F` 中序列的極限仍在 `F`）；`HasBall F`：`F` 含一個開球。
- `avoid_ball`：`F` 閉且不含球 ⇒ 任何球 `B(c, r)` 內有閉球 `B̄(c', r')`（`r' ≤ r/2`、`‖c' − c‖ < r/2`）與 `F` 不交。
- **`baire`**：`V` 完備、`V = ⋃ Fₙ`、每個 `Fₙ` 閉 ⇒ 某個 `Fₙ` 含一個球
  （否則逐步取套疊閉球避開 `F₀, F₁, …`，球心是 Cauchy 數列，極限不在任何 `Fₙ` 中）。
-/

import Minilib.BoundedOps

set_option autoImplicit false

namespace Minilib

namespace Functional

open LinearOrderedField Ring CommRing Field Real RealAnalysis NormedVS

attribute [local instance] Classical.propDecidable

variable {V : Type} [NormedVS V]

/-- 序列閉。 -/
def SeqClosed (F : V → Prop) : Prop := ∀ (u : Nat → V) (L : V), (∀ n, F (u n)) → Tendsto u L → F L

/-- `F` 含一個開球。 -/
def HasBall (F : V → Prop) : Prop := ∃ c r, 0 < r ∧ ∀ v, norm (sub v c) < r → F v

theorem inv_succ_pos (j : Nat) : (0 : Real) < inv (natCast j + 1) := inv_pos (by have := natCast_nonneg j; grind)

theorem inv_succ_small {ε : Real} (hε : 0 < ε) : ∃ N : Nat, ∀ j, N ≤ j → inv (natCast j + 1) < ε := by
  obtain ⟨N, hN⟩ := archimedean (inv ε)
  refine ⟨N, fun j hj => ?_⟩
  have hp : (0 : Real) < natCast j + 1 := by have := natCast_nonneg j; grind
  have i1 := mul_inv_cancel _ (fun e => hp.2 e.symm)
  have ie := mul_inv_cancel ε (fun e => hε.2 e.symm)
  have hj' := natCast_le_natCast hj
  have m := mul_lt_mul_left (show inv ε < natCast j + 1 by grind) hε
  rw [ie] at m
  rcases le_total ε (inv (natCast j + 1)) with h | h
  · exfalso; have := mul_le_mul_right h (le_of_lt hp); rw [CommRing.mul_comm (inv _), i1] at this; grind
  · rcases em (inv (natCast j + 1) = ε) with e | e
    · exfalso; rw [← e] at m; rw [CommRing.mul_comm, i1] at m; grind
    · exact ⟨h, e⟩

/-- 閉集的補集是開的。 -/
theorem open_compl {F : V → Prop} (hF : SeqClosed F) {p : V} (hp : ¬ F p) :
    ∃ s, 0 < s ∧ ∀ v, norm (sub v p) < s → ¬ F v := by
  rcases em (∃ s, 0 < s ∧ ∀ v, norm (sub v p) < s → ¬ F v) with h | h
  · exact h
  · exfalso
    have hex : ∀ j : Nat, ∃ v, norm (sub v p) < inv (natCast j + 1) ∧ F v := fun j => by
      rcases em (∃ v, norm (sub v p) < inv (natCast j + 1) ∧ F v) with h' | h'
      · exact h'
      · exact absurd ⟨inv (natCast j + 1), inv_succ_pos j, fun v hv hFv => h' ⟨v, hv, hFv⟩⟩ h
    obtain ⟨u, hu⟩ : ∃ u : Nat → V, ∀ j, norm (sub (u j) p) < inv (natCast j + 1) ∧ F (u j) :=
      ⟨fun j => Classical.choose (hex j), fun j => Classical.choose_spec (hex j)⟩
    exact hp (hF u p (fun j => (hu j).2) (fun ε hε => by
      obtain ⟨N, hN⟩ := inv_succ_small hε
      exact ⟨N, fun j hj => lt_trans (hu j).1 (hN j hj)⟩))

/-- 一步：在 `B(c, r)` 中取一個避開 `F` 的閉球。 -/
theorem avoid_ball {F : V → Prop} (hF : SeqClosed F) (hnb : ¬ HasBall F) (c : V) {r : Real} (hr : 0 < r) :
    ∃ c' r', 0 < r' ∧ r' + r' ≤ r ∧ norm (sub c' c) + norm (sub c' c) < r ∧ ∀ v, norm (sub v c') ≤ r' → ¬ F v := by
  have h2 : (0 : Real) < 1 + 1 := by grind
  have hr2 : 0 < r * inv (1 + 1) := mul_pos hr (inv_pos h2)
  have e2 : r * inv (1 + 1) + r * inv (1 + 1) = r := by
    have := mul_inv_cancel (1 + 1 : Real) (fun e => h2.2 e.symm)
    rw [show r * inv (1 + 1) + r * inv (1 + 1) = r * ((1 + 1) * inv (1 + 1)) by grind, this, mul_one]
  -- `B(c, r/2) ⊄ F`
  have : ∃ p, norm (sub p c) < r * inv (1 + 1) ∧ ¬ F p := by
    rcases em (∃ p, norm (sub p c) < r * inv (1 + 1) ∧ ¬ F p) with h | h
    · exact h
    · exact absurd ⟨c, r * inv (1 + 1), hr2, fun v hv => by
        rcases em (F v) with h' | h'
        · exact h'
        · exact absurd ⟨v, hv, h'⟩ h⟩ hnb
  obtain ⟨p, hp, hpF⟩ := this
  obtain ⟨s, hs, hsF⟩ := open_compl hF hpF
  have hs2 : 0 < s * inv (1 + 1) := mul_pos hs (inv_pos h2)
  have es : s * inv (1 + 1) + s * inv (1 + 1) = s := by
    have := mul_inv_cancel (1 + 1 : Real) (fun e => h2.2 e.symm)
    rw [show s * inv (1 + 1) + s * inv (1 + 1) = s * ((1 + 1) * inv (1 + 1)) by grind, this, mul_one]
  obtain ⟨r', hr'⟩ : ∃ r', r' = LinearOrderedField.min (s * inv (1 + 1)) (r * inv (1 + 1)) := ⟨_, rfl⟩
  have a1 : r' ≤ s * inv (1 + 1) := by rw [hr']; exact min_le_left _ _
  have a2 : r' ≤ r * inv (1 + 1) := by rw [hr']; exact min_le_right _ _
  have a0 : 0 < r' := by rw [hr']; exact lt_min hs2 hr2
  exact ⟨p, r', a0, by grind, by grind, fun v hv => hsF v (by grind)⟩

/-- `2ᵏ`。 -/
noncomputable def pow2R : Nat → Real
  | 0 => 1
  | k + 1 => (1 + 1) * pow2R k

theorem pow2R_ge : ∀ k, natCast k + 1 ≤ pow2R k
  | 0 => by show natCast 0 + 1 ≤ (1 : Real); rw [show (natCast 0 : Real) = 0 from rfl]; grind
  | k + 1 => by
    show natCast k + 1 + 1 ≤ (1 + 1) * pow2R k
    have := pow2R_ge k; have := natCast_nonneg k; grind

/-- 套疊球的序列。 -/
noncomputable def baireSeq {F : Nat → V → Prop} (hF : ∀ n, SeqClosed (F n)) (hnb : ∀ n, ¬ HasBall (F n)) :
    Nat → V × Real
  | 0 => (zero, 1)
  | k + 1 =>
    if h : 0 < (baireSeq hF hnb k).2 then
      (Classical.choose (avoid_ball (hF k) (hnb k) (baireSeq hF hnb k).1 h),
       Classical.choose (Classical.choose_spec (avoid_ball (hF k) (hnb k) (baireSeq hF hnb k).1 h)))
    else baireSeq hF hnb k

/-- **Baire 範疇定理**。 -/
theorem baire (hC : Complete V) {F : Nat → V → Prop} (hF : ∀ n, SeqClosed (F n)) (hcov : ∀ v, ∃ n, F n v) :
    ∃ n, HasBall (F n) := by
  rcases em (∃ n, HasBall (F n)) with h | h
  · exact h
  exfalso
  have hnb : ∀ n, ¬ HasBall (F n) := fun n hn => h ⟨n, hn⟩
  let c : Nat → V := fun k => (baireSeq hF hnb k).1
  let r : Nat → Real := fun k => (baireSeq hF hnb k).2
  have hpos : ∀ k, 0 < r k := by
    intro k; induction k with
    | zero => exact zero_lt_one
    | succ k ih =>
      show 0 < (baireSeq hF hnb (k + 1)).2
      rw [baireSeq, dite_eq_left ih]
      exact (Classical.choose_spec (Classical.choose_spec (avoid_ball (hF k) (hnb k) (baireSeq hF hnb k).1 ih))).1
  have step : ∀ k, r (k + 1) + r (k + 1) ≤ r k ∧ norm (sub (c (k + 1)) (c k)) + norm (sub (c (k + 1)) (c k)) < r k ∧
      ∀ v, norm (sub v (c (k + 1))) ≤ r (k + 1) → ¬ F k v := fun k => by
    have hk := hpos k
    have e : baireSeq hF hnb (k + 1) = (Classical.choose (avoid_ball (hF k) (hnb k) (baireSeq hF hnb k).1 hk),
        Classical.choose (Classical.choose_spec (avoid_ball (hF k) (hnb k) (baireSeq hF hnb k).1 hk))) := by
      rw [baireSeq, dite_eq_left hk]
    have sp := (Classical.choose_spec (Classical.choose_spec (avoid_ball (hF k) (hnb k) (baireSeq hF hnb k).1 hk))).2
    show (baireSeq hF hnb (k + 1)).2 + (baireSeq hF hnb (k + 1)).2 ≤ (baireSeq hF hnb k).2 ∧
      norm (sub (baireSeq hF hnb (k + 1)).1 (baireSeq hF hnb k).1) + norm (sub (baireSeq hF hnb (k + 1)).1 (baireSeq hF hnb k).1)
        < (baireSeq hF hnb k).2 ∧ ∀ v, norm (sub v (baireSeq hF hnb (k + 1)).1) ≤ (baireSeq hF hnb (k + 1)).2 → ¬ F k v
    rw [e]; exact sp
  -- 套疊：`‖c_{k+j} − c_k‖ + r_{k+j} ≤ r_k`
  have nest : ∀ k j, norm (sub (c (k + j)) (c k)) + r (k + j) ≤ r k := by
    intro k j; induction j with
    | zero => rw [Nat.add_zero, sub_self', norm_zero'']; grind
    | succ j ih =>
      obtain ⟨s1, s2, _⟩ := step (k + j)
      have t := norm_sub_le (c (k + j + 1)) (c (k + j)) (c k)
      have := norm_nonneg (sub (c (k + j + 1)) (c (k + j)))
      show norm (sub (c (k + j + 1)) (c k)) + r (k + j + 1) ≤ r k
      grind
  -- `rₖ·2ᵏ ≤ 1`
  have hr : ∀ k, r k * pow2R k ≤ 1 := by
    intro k; induction k with
    | zero => show (1 : Real) * 1 ≤ 1; grind
    | succ k ih =>
      obtain ⟨s1, _, _⟩ := step k
      have := mul_le_mul_right s1 (le_of_lt (show (0 : Real) < pow2R k by have := pow2R_ge k; have := natCast_nonneg k; grind))
      show r (k + 1) * ((1 + 1) * pow2R k) ≤ 1; grind
  -- 球心是 Cauchy 數列
  have hcau : Cauchy c := fun ε hε => by
    obtain ⟨K, hK⟩ := archimedean ((1 + 1) * inv ε)
    refine ⟨K, fun m n hm hn => ?_⟩
    obtain ⟨j1, rfl⟩ := Nat.exists_eq_add_of_le hm
    obtain ⟨j2, rfl⟩ := Nat.exists_eq_add_of_le hn
    have a := nest K j1; have b := nest K j2
    have t := norm_sub_le (c (K + j1)) (c K) (c (K + j2))
    rw [norm_sub_comm (c K) (c (K + j2))] at t
    have := hpos (K + j1); have := hpos (K + j2)
    -- `2 r_K < ε`
    have h2 : r K + r K < ε := by
      have hp := pow2R_ge K
      have ie := mul_inv_cancel ε (fun e => hε.2 e.symm)
      have m := mul_lt_mul_left (lt_of_lt_of_le hK (show natCast K ≤ pow2R K by grind)) hε
      rw [show ε * ((1 + 1) * inv ε) = (1 + 1) * (ε * inv ε) by grind, ie] at m
      have := hr K
      have hpK : 0 < pow2R K := by have := natCast_nonneg K; grind
      rcases le_total ε (r K + r K) with h' | h'
      · exfalso; have := mul_le_mul_right h' (le_of_lt hpK); grind
      · rcases em (r K + r K = ε) with e | e
        · exfalso; rw [← e] at m; grind
        · exact ⟨h', e⟩
    grind
  obtain ⟨L, hL⟩ := hC c hcau
  obtain ⟨n, hn⟩ := hcov L
  obtain ⟨_, _, s3⟩ := step n
  refine s3 L ?_ hn
  have := norm_le_of_tendsto (x := c (n + 1)) (a := r (n + 1)) hL ⟨n + 1, fun m hm => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    have := nest (n + 1) j; have := hpos (n + 1 + j)
    rw [norm_sub_comm]; grind⟩
  rw [norm_sub_comm]; exact this

end Functional

end Minilib
