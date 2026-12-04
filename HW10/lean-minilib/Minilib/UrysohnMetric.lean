/-
# Minilib.UrysohnMetric

**一般拓樸 (6)：度量空間的 Urysohn 引理**。**本層零公理**（用到完備性），依賴 `MetricCompact`。

- `distSet A x = inf_{a ∈ A} d(x, a)`：非負、**1-Lipschitz**、閉集上 `= 0` ⇔ 屬於集合。
- **`urysohn`**：`A`、`B` 不交的非空閉集 ⇒ 存在連續 `f : X → [0, 1]`，`f|_A = 0`、`f|_B = 1`
  （`f = d(·, A)/(d(·, A) + d(·, B))`）。
-/

import Minilib.MetricCompact

set_option autoImplicit false

namespace Minilib

namespace TopSp

open Set LinearOrderedField Ring CommRing Field Real RealAnalysis

attribute [local instance] Classical.propDecidable

namespace MetricSp

variable {X : Type} [MetricSp X]

/-- 序列閉。 -/
def ClosedM (A : Set X) : Prop := ∀ (u : Nat → X) (L : X), (∀ n, u n ∈ A) → Conv u L → L ∈ A

/-- 連續（到 `ℝ`）。 -/
def ContM (f : X → Real) : Prop := ∀ x ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ y, d y x < δ → abs (f y - f x) < ε

theorem distSet_ex (A : Set X) (hA : ∃ a, a ∈ A) (x : X) :
    ∃ L, (∀ t ∈ (fun t => ∃ a, a ∈ A ∧ t = -d x a), t ≤ L) ∧ (∀ b, (∀ t ∈ (fun t => ∃ a, a ∈ A ∧ t = -d x a), t ≤ b) → L ≤ b) := by
  obtain ⟨a, ha⟩ := hA
  exact completeness _ ⟨_, a, ha, rfl⟩ ⟨0, fun t ⟨a, _, ht⟩ => by have := d_nonneg x a; grind⟩

/-- 到集合的距離。 -/
noncomputable def distSet (A : Set X) (hA : ∃ a, a ∈ A) (x : X) : Real := -Classical.choose (distSet_ex A hA x)

theorem distSet_le {A : Set X} (hA : ∃ a, a ∈ A) (x : X) {a : X} (ha : a ∈ A) : distSet A hA x ≤ d x a := by
  have := (Classical.choose_spec (distSet_ex A hA x)).1 _ ⟨a, ha, rfl⟩; unfold distSet; grind

theorem distSet_nonneg {A : Set X} (hA : ∃ a, a ∈ A) (x : X) : 0 ≤ distSet A hA x := by
  have := (Classical.choose_spec (distSet_ex A hA x)).2 0 (fun t ⟨a, _, ht⟩ => by have := d_nonneg x a; grind)
  unfold distSet; grind

theorem distSet_approx {A : Set X} (hA : ∃ a, a ∈ A) (x : X) {ε : Real} (hε : 0 < ε) :
    ∃ a, a ∈ A ∧ d x a < distSet A hA x + ε := by
  obtain ⟨a0, ha0⟩ := hA
  obtain ⟨t, ⟨a, ha, ht⟩, hlt⟩ := exists_lt_of_sup (s := fun t => ∃ a, a ∈ A ∧ t = -d x a) hε ⟨_, a0, ha0, rfl⟩
    ⟨0, fun t ⟨a, _, ht⟩ => by have := d_nonneg x a; grind⟩ (Classical.choose_spec (distSet_ex A ⟨a0, ha0⟩ x))
  exact ⟨a, ha, by unfold distSet; grind⟩

/-- **1-Lipschitz**：`d(x, A) ≤ d(x, y) + d(y, A)`。 -/
theorem distSet_lip {A : Set X} (hA : ∃ a, a ∈ A) (x y : X) : distSet A hA x ≤ d x y + distSet A hA y := by
  refine le_of_not_lt fun hlt => ?_
  obtain ⟨a, ha, hd⟩ := distSet_approx hA y (ε := distSet A hA x - (d x y + distSet A hA y)) (by grind)
  have := distSet_le hA x ha; have := d_tri x y a; grind

theorem abs_distSet_sub {A : Set X} (hA : ∃ a, a ∈ A) (x y : X) :
    abs (distSet A hA y - distSet A hA x) ≤ d y x := by
  have h1 := distSet_lip hA x y; have h2 := distSet_lip hA y x; rw [d_comm x y] at h1
  grind [LinearOrderedField.abs]

/-- 閉集上 `d(x, A) = 0` ⇒ `x ∈ A`。 -/
theorem mem_of_distSet_zero {A : Set X} (hA : ∃ a, a ∈ A) (hcl : ClosedM A) {x : X} (h : distSet A hA x = 0) : x ∈ A := by
  have hpos : ∀ n : Nat, (0 : Real) < inv (natCast n + 1) := fun n => inv_pos (by have := natCast_nonneg n; grind)
  obtain ⟨u, hu'⟩ : ∃ u : Nat → X, ∀ n, u n ∈ A ∧ d x (u n) < distSet A hA x + inv (natCast n + 1) :=
    ⟨fun n => Classical.choose (distSet_approx hA x (hpos n)), fun n => Classical.choose_spec (distSet_approx hA x (hpos n))⟩
  have hu : ∀ n, u n ∈ A ∧ d x (u n) < inv (natCast n + 1) := fun n => by have := hu' n; rw [h] at this; grind
  refine hcl u x (fun n => (hu n).1) (fun ε hε => ?_)
  obtain ⟨N, hN⟩ := archimedean (inv ε)
  refine ⟨N, fun n hn => ?_⟩
  rw [d_comm]
  have hq : (0 : Real) < natCast n + 1 := by have := natCast_nonneg n; grind
  have i1 := mul_inv_cancel _ (fun e => hq.2 e.symm)
  have ie := mul_inv_cancel ε (fun e => hε.2 e.symm)
  have hnn := natCast_le_natCast hn
  have m := mul_lt_mul_left (show inv ε < natCast n + 1 by grind) hε
  rw [ie] at m
  have : inv (natCast n + 1) < ε := by
    rcases le_total ε (inv (natCast n + 1)) with h' | h'
    · exfalso; have := mul_le_mul_right h' (le_of_lt hq); rw [CommRing.mul_comm (inv _), i1] at this; grind
    · rcases em (inv (natCast n + 1) = ε) with e | e
      · exfalso; rw [← e, CommRing.mul_comm, i1] at m; grind
      · exact ⟨h', e⟩
  exact lt_trans (hu n).2 this

/-- 商的估計：`Q/2 ≤ P`、`|aQ − bP| ≤ 3tQ`、`6t < εQ` ⇒ `|a/P − b/Q| < ε`。 -/
theorem quot_bound {a b P Q t ε : Real} (hQ : 0 < Q) (hP : Q * inv (1 + 1) ≤ P) (hnum : abs (a * Q - b * P) ≤ (1 + 1 + 1) * t * Q)
    (ht : (1 + 1 + 1 + 1 + 1 + 1) * t < ε * Q) : abs (a * inv P - b * inv Q) < ε := by
  have h2 : (0 : Real) < 1 + 1 := by grind
  have i2 := mul_inv_cancel (1 + 1 : Real) (fun e => h2.2 e.symm)
  have hPp : 0 < P := lt_of_lt_of_le (mul_pos hQ (inv_pos h2)) hP
  have iP := mul_inv_cancel P (fun e => hPp.2 e.symm)
  have iQ := mul_inv_cancel Q (fun e => hQ.2 e.symm)
  have e : a * inv P - b * inv Q = (a * Q - b * P) * (inv P * inv Q) := by
    rw [show (a * Q - b * P) * (inv P * inv Q) = a * inv P * (Q * inv Q) - b * inv Q * (P * inv P) by grind, iP, iQ]; grind
  rw [e, LinearOrderedField.abs_mul, abs_of_nonneg (mul_nonneg (le_of_lt (inv_pos hPp)) (le_of_lt (inv_pos hQ)))]
  -- `inv P ≤ 2 inv Q`
  have hinv : inv P ≤ (1 + 1) * inv Q := by
    have m := mul_le_mul_right hP (mul_nonneg (le_of_lt (inv_pos hPp)) (mul_nonneg (le_of_lt h2) (le_of_lt (inv_pos hQ))))
    rw [show Q * inv (1 + 1) * (inv P * ((1 + 1) * inv Q)) = inv P * ((Q * inv Q) * ((1 + 1) * inv (1 + 1))) by grind, iQ, i2,
      show P * (inv P * ((1 + 1) * inv Q)) = (P * inv P) * ((1 + 1) * inv Q) by grind, iP] at m
    grind
  have t0 : 0 ≤ t := by
    have := LinearOrderedField.abs_nonneg (a * Q - b * P)
    refine le_of_not_lt fun hlt => ?_
    have := mul_lt_mul_right hlt hQ; grind
  have hpq := mul_pos (inv_pos hPp) (inv_pos hQ)
  have m1 := mul_le_mul_right hnum (le_of_lt hpq)
  rw [show (1 + 1 + 1) * t * Q * (inv P * inv Q) = (1 + 1 + 1) * t * inv P * (Q * inv Q) by grind, iQ, mul_one] at m1
  have m2 := mul_le_mul_left hinv ((1 + 1 + 1) * t) (by grind)
  have m3 := mul_lt_mul_right ht (inv_pos hQ)
  rw [show ε * Q * inv Q = ε * (Q * inv Q) by grind, iQ, mul_one] at m3
  grind

/-- **Urysohn 引理**（度量空間）。 -/
theorem urysohn {A B : Set X} (hA : ∃ a, a ∈ A) (hB : ∃ b, b ∈ B) (hAc : ClosedM A) (hBc : ClosedM B)
    (hdisj : ∀ x, x ∈ A → x ∈ B → False) :
    ∃ f : X → Real, ContM f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ (∀ x, x ∈ A → f x = 0) ∧ (∀ x, x ∈ B → f x = 1) := by
  have hD : ∀ x, 0 < distSet A hA x + distSet B hB x := fun x => by
    have a0 := distSet_nonneg hA x; have b0 := distSet_nonneg hB x
    rcases em (distSet A hA x + distSet B hB x = 0) with z | z
    · exfalso
      exact hdisj x (mem_of_distSet_zero hA hAc (by grind)) (mem_of_distSet_zero hB hBc (by grind))
    · exact ⟨by grind, fun e => z e.symm⟩
  have z0 : ∀ {C : Set X} (hC : ∃ c, c ∈ C) x, x ∈ C → distSet C hC x = 0 := fun hC x hx => by
    have := distSet_le hC x hx; rw [d_self] at this; have := distSet_nonneg hC x; grind
  refine ⟨fun x => distSet A hA x * inv (distSet A hA x + distSet B hB x), fun x ε hε => ?_, fun x => ?_,
    fun x hx => ?_, fun x hx => ?_⟩
  · -- 連續
    obtain ⟨Q, hQd⟩ : ∃ Q, Q = distSet A hA x + distSet B hB x := ⟨_, rfl⟩
    have hQ : 0 < Q := by rw [hQd]; exact hD x
    have h6 : (0 : Real) < 1 + 1 + 1 + 1 + 1 + 1 := by grind
    refine ⟨LinearOrderedField.min (Q * inv (1 + 1 + 1 + 1)) (ε * Q * inv (1 + 1 + 1 + 1 + 1 + 1)),
      lt_min (mul_pos hQ (inv_pos (by grind))) (mul_pos (mul_pos hε hQ) (inv_pos h6)), fun y hy => ?_⟩
    have hy1 := lt_of_lt_of_le hy (min_le_left _ _)
    have hy2 := lt_of_lt_of_le hy (min_le_right _ _)
    have la := abs_distSet_sub hA x y; have lb := abs_distSet_sub hB x y
    have hdy := d_nonneg y x
    have i4 := mul_inv_cancel (1 + 1 + 1 + 1 : Real) (fun e => (show (0 : Real) < 1 + 1 + 1 + 1 by grind).2 e.symm)
    have i2 := mul_inv_cancel (1 + 1 : Real) (fun e => (show (0 : Real) < 1 + 1 by grind).2 e.symm)
    have i6 := mul_inv_cancel _ (fun e => h6.2 e.symm)
    have q4 : Q * inv (1 + 1 + 1 + 1) * (1 + 1) = Q * inv (1 + 1) := by
      have : inv (1 + 1 + 1 + 1 : Real) * (1 + 1) = inv (1 + 1) := by
        calc inv (1 + 1 + 1 + 1 : Real) * (1 + 1) = inv (1 + 1 + 1 + 1 : Real) * (1 + 1) * ((1 + 1) * inv (1 + 1)) := by rw [i2, mul_one]
          _ = ((1 + 1 + 1 + 1) * inv (1 + 1 + 1 + 1 : Real)) * inv (1 + 1) := by grind
          _ = _ := by rw [i4, one_mul]
      grind
    have qh : Q * inv (1 + 1) + Q * inv (1 + 1) = Q := by
      rw [show Q * inv (1 + 1) + Q * inv (1 + 1) = Q * ((1 + 1) * inv (1 + 1)) by grind, i2, mul_one]
    show abs (distSet A hA y * inv (distSet A hA y + distSet B hB y) - distSet A hA x * inv (distSet A hA x + distSet B hB x)) < ε
    rw [← hQd]
    refine quot_bound (t := d y x) hQ ?_ ?_ ?_
    · grind [LinearOrderedField.abs]
    · rw [hQd]
      have a0 := distSet_nonneg hA x
      have : distSet A hA y * (distSet A hA x + distSet B hB x) - distSet A hA x * (distSet A hA y + distSet B hB y)
          = (distSet A hA y - distSet A hA x) * (distSet A hA x + distSet B hB x)
            - distSet A hA x * ((distSet A hA y - distSet A hA x) + (distSet B hB y - distSet B hB x)) := by grind
      rw [this]
      have t1 := abs_triangle ((distSet A hA y - distSet A hA x) * (distSet A hA x + distSet B hB x))
        (-(distSet A hA x * ((distSet A hA y - distSet A hA x) + (distSet B hB y - distSet B hB x))))
      rw [abs_neg, LinearOrderedField.abs_mul, LinearOrderedField.abs_mul, abs_of_nonneg (le_of_lt (hD x)), abs_of_nonneg a0] at t1
      have t2 := abs_triangle (distSet A hA y - distSet A hA x) (distSet B hB y - distSet B hB x)
      have m1 := mul_le_mul_right la (le_of_lt (hD x))
      have m2 := mul_le_mul_left (le_trans _ _ _ t2 (show abs (distSet A hA y - distSet A hA x) + abs (distSet B hB y - distSet B hB x)
        ≤ d y x + d y x by grind)) (distSet A hA x) a0
      have m3 := mul_le_mul_right (show distSet A hA x ≤ distSet A hA x + distSet B hB x by have := distSet_nonneg hB x; grind)
        (show (0 : Real) ≤ d y x + d y x by grind)
      grind
    · have := mul_lt_mul_right hy2 h6
      rw [show ε * Q * inv (1 + 1 + 1 + 1 + 1 + 1) * (1 + 1 + 1 + 1 + 1 + 1) = ε * Q * ((1 + 1 + 1 + 1 + 1 + 1) * inv (1 + 1 + 1 + 1 + 1 + 1)) by grind,
        i6, mul_one] at this
      grind
  · have := hD x; have a0 := distSet_nonneg hA x; have b0 := distSet_nonneg hB x
    have iD := mul_inv_cancel _ (fun e => (hD x).2 e.symm)
    refine ⟨mul_nonneg a0 (le_of_lt (inv_pos (hD x))), ?_⟩
    have := mul_le_mul_right (show distSet A hA x ≤ distSet A hA x + distSet B hB x by grind) (le_of_lt (inv_pos (hD x)))
    rw [iD] at this; exact this
  · show distSet A hA x * _ = 0; rw [z0 hA x hx, zero_mul]
  · show distSet A hA x * inv (distSet A hA x + distSet B hB x) = 1
    rw [z0 hB x hx, show distSet A hA x + 0 = distSet A hA x by grind]
    exact mul_inv_cancel _ (fun e => by have := hD x; rw [z0 hB x hx] at this; grind)

end MetricSp

end TopSp

end Minilib
