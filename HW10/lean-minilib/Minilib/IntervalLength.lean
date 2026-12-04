/-
# Minilib.IntervalLength

**區間的 Lebesgue 外測度等於長度**：`0 ≤ p ≤ q ≤ 1` ⇒ `λ*([p, q]) = q − p`。
**本層零公理**（用到完備性），依賴 `LebesgueOuter`、`HeineBorelCover`。

- `removeAt k f`：拿掉第 `k` 項後重新編號；`Σ_{n<N+1} f = Σ_{n<N} (removeAt k f) + f k`。
- **`finite_cover_length`**：`[p, q]` 被 `N` 個開區間覆蓋 ⇒ `q − p ≤ Σ (bₙ − aₙ)`
  （對 `N` 歸納：取含 `q` 的區間 `(a_k, b_k)`；若 `a_k ≥ p`，`[p, a_k]` 被其餘 `N` 個覆蓋）。
- **`lebOuter_Icc`**：`≤` 用單一區間 `(p − ε, q + ε)`；`≥` 用有限子覆蓋（v1.99）。
-/

import Minilib.LebesgueOuter
import Minilib.HeineBorelCover

set_option autoImplicit false

namespace Minilib

namespace MeasureTheory

open Set LinearOrderedField Ring CommRing Field Real Series RealAnalysis

/-- 拿掉第 `k` 項。 -/
def removeAt {β : Type} (k : Nat) (f : Nat → β) : Nat → β := fun n => if n < k then f n else f (n + 1)

theorem partialSum_removeAt (f : Nat → Real) : ∀ N k, k ≤ N →
    partialSum f (N + 1) = partialSum (removeAt k f) N + f k
  | N, k, h => by
    induction N with
    | zero => rw [show k = 0 by omega]; show (0 : Real) + f 0 = 0 + f 0; rfl
    | succ N ih =>
      rcases Nat.lt_or_ge k (N + 1) with h' | h'
      · show partialSum f (N + 1) + f (N + 1) = partialSum (removeAt k f) N + removeAt k f N + f k
        rw [ih (by omega)]
        unfold removeAt; rw [ite_eq_right (by omega)]; grind
      · rw [show k = N + 1 by omega]
        show partialSum f (N + 1) + f (N + 1) = partialSum (removeAt (N + 1) f) (N + 1) + f (N + 1)
        congr 1
        exact partialSum_congr' fun n hn => by unfold removeAt; rw [ite_eq_left hn]

/-- **有限覆蓋的總長 `≥` 區間長度**。 -/
theorem finite_cover_length : ∀ (N : Nat) (a b : Nat → Real) (p q : Real), (∀ n, a n ≤ b n) → p ≤ q →
    (∀ x, p ≤ x → x ≤ q → ∃ n, n < N ∧ a n < x ∧ x < b n) → q - p ≤ partialSum (fun n => b n - a n) N
  | 0, _, _, p, _, _, hpq, hc => by obtain ⟨n, hn, _⟩ := hc p (le_refl p) hpq; omega
  | N + 1, a, b, p, q, hab, hpq, hc => by
    obtain ⟨k, hk, hk1, hk2⟩ := hc q hpq (le_refl q)
    have hsplit := partialSum_removeAt (fun n => b n - a n) N k (by omega)
    have hrest : 0 ≤ partialSum (removeAt k fun n => b n - a n) N :=
      partialSum_nonneg (fun n => by unfold removeAt; split <;> (have := hab n; have := hab (n + 1); grind)) N
    rw [hsplit]
    by_cases hp : a k < p
    · grind
    · have ih := finite_cover_length N (removeAt k a) (removeAt k b) p (a k)
        (fun n => by unfold removeAt; split <;> exact hab _) (by grind) (fun x h1 h2 => by
          obtain ⟨n, hn, hx1, hx2⟩ := hc x h1 (by grind)
          have hnk : n ≠ k := fun e => by rw [e] at hx1; grind
          rcases Nat.lt_or_ge n k with h' | h'
          · exact ⟨n, by omega, by unfold removeAt; rw [ite_eq_left h']; exact hx1,
              by unfold removeAt; rw [ite_eq_left h']; exact hx2⟩
          · exact ⟨n - 1, by omega, by unfold removeAt; rw [ite_eq_right (by omega), show n - 1 + 1 = n by omega]; exact hx1,
              by unfold removeAt; rw [ite_eq_right (by omega), show n - 1 + 1 = n by omega]; exact hx2⟩)
      have e : (removeAt k fun n => b n - a n) = fun n => removeAt k b n - removeAt k a n := by
        funext n; unfold removeAt; split <;> rfl
      rw [e]; grind

theorem le_of_forall_pos_le {x y : Real} (h : ∀ ε, 0 < ε → x ≤ y + ε) : x ≤ y := by
  refine Classical.byContradiction fun hc => ?_
  have hlt : y < x := lt_of_not_ge hc
  have h2 : (0 : Real) < 1 + 1 := by grind
  have i2 : (1 + 1) * inv (1 + 1 : Real) = 1 := mul_inv_cancel _ (fun e => h2.2 e.symm)
  have hd : 0 < (x - y) * inv (1 + 1) := mul_pos (by grind) (inv_pos h2)
  have := h _ hd
  have e : (x - y) * inv (1 + 1) + (x - y) * inv (1 + 1) = x - y := by
    have : (x - y) * inv (1 + 1) + (x - y) * inv (1 + 1) = (x - y) * ((1 + 1) * inv (1 + 1)) := by grind
    rw [this, i2, mul_one]
  grind

/-- 閉區間 `[p, q]`。 -/
def Icc (p q : Real) : Set Real := fun x => p ≤ x ∧ x ≤ q

/-- 單一區間 `(c, d)` 的覆蓋。 -/
theorem single_cover {A : Set Real} {c d : Real} (hcd : c ≤ d)
    (h : ∀ x, x ∈ A → 0 ≤ x → x ≤ 1 → c < x ∧ x < d) : d - c ∈ coverSums A := by
  refine ⟨fun n => if n = 0 then c else 0, fun n => if n = 0 then d else 0,
    ⟨fun n => ?_, fun x hx h0 h1 => ⟨0, by simp only [ite_true]; exact h x hx h0 h1⟩⟩, ?_⟩
  · by_cases hn : n = 0
    · simp only [hn, ite_true]; exact hcd
    · simp only [hn, ite_false]; exact le_refl 0
  · have := FiniteMeasure.eventually_const_hasSum
      (u := fun n => (if n = 0 then d else 0) - (if n = 0 then c else 0)) (N := 1)
      (fun n hn => by simp only [show n ≠ 0 by omega, ite_false]; grind)
    have e : partialSum (fun n => (if n = 0 then d else 0) - (if n = 0 then c else 0)) 1 = d - c := by
      show (0 : Real) + ((if (0 : Nat) = 0 then d else 0) - (if (0 : Nat) = 0 then c else 0)) = _
      simp only [ite_true]; rw [zero_add]
    rwa [e] at this

/-- **`λ*([p, q]) = q − p`**（`0 ≤ p ≤ q ≤ 1`）。 -/
theorem lebOuter_Icc {p q : Real} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) : lebOuter (Icc p q) = q - p := by
  apply le_antisymm
  · apply le_of_forall_pos_le; intro ε hε
    have h2 : (0 : Real) < 1 + 1 := by grind
    have i2 : (1 + 1) * inv (1 + 1 : Real) = 1 := mul_inv_cancel _ (fun e => h2.2 e.symm)
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = ε * inv (1 + 1) := ⟨_, rfl⟩
    have hδ0 : 0 < δ := by rw [hδ]; exact mul_pos hε (inv_pos h2)
    have hδε : δ + δ = ε := by rw [hδ]; grind
    have := lebOuter_le (single_cover (A := Icc p q) (c := p - δ) (d := q + δ) (by grind)
      (fun x hx _ _ => ⟨by have := hx.1; grind, by have := hx.2; grind⟩))
    grind
  · refine (lebOuter_spec (Icc p q)).2 (q - p) fun S ⟨a, b, ⟨hab, hc⟩, hS⟩ => ?_
    obtain ⟨N, hN⟩ := finite_subcover (p := p) (q := q) (a := a) (b := b)
      (fun x h1 h2 => hc x ⟨h1, h2⟩ (le_trans _ _ _ hp h1) (le_trans _ _ _ h2 hq))
    have h1 := finite_cover_length N a b p q hab hpq hN
    have h2 := le_lim_of_mono (partialSum_mono fun n => by have := hab n; grind) hS N
    exact le_trans _ _ _ h1 h2

end MeasureTheory

end Minilib
