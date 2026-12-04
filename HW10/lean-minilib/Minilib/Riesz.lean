/-
# Minilib.Riesz

**Hilbert 空間 (4)：正交投影與 Riesz 表示定理**。**本層零公理**（用到完備性），依賴 `Hilbert`。

- `Subsp N`：閉線性子空間。**`proj_orth'`**：`y` 是 `x` 在 `N` 中的最近點 ⇒ `x − y ⊥ N`
  （`‖x − y − tk‖² ≥ ‖x − y‖²` 對所有 `t`）。**`projection`**：投影存在。
- **`riesz`**（Riesz 表示定理）：完備內積空間上的有界線性泛函 `f` 都形如 `f(v) = ⟨v, z⟩`
  （`z` 取自 `ker f` 的正交補）。
-/

import Minilib.Hilbert

set_option autoImplicit false

namespace Minilib

namespace Functional

open LinearOrderedField Ring CommRing Field Real RealAnalysis Series NormedVS HilbertVS

attribute [local instance] Classical.propDecidable

variable {V : Type} [HilbertVS V]

/-- 閉線性子空間。 -/
structure Subsp (N : V → Prop) : Prop where
  zero_mem : N zero
  add_mem : ∀ u v, N u → N v → N (add u v)
  smul_mem : ∀ (c : Real) u, N u → N (smul c u)
  closed : SeqClosed N

theorem sub_add_smul (x y k : V) (t : Real) : sub x (add y (smul t k)) = sub (sub x y) (smul t k) := by
  unfold sub; rw [neg_add']; ac_rfl

theorem inner_sub_smul (w k : V) (t : Real) :
    inner (sub w (smul t k)) (sub w (smul t k)) = inner w w - (1 + 1) * t * inner w k + t * t * inner k k := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right,
    inner_smul_right, inner_comm k w]
  grind

/-- **最近點 ⇒ 正交**。 -/
theorem proj_orth' {N : V → Prop} (hN : Subsp N) {x y : V} (hy : N y)
    (hmin : ∀ z, N z → norm (sub x y) ≤ norm (sub x z)) : ∀ k, N k → inner (sub x y) k = 0 := by
  intro k hk
  obtain ⟨a, ha⟩ : ∃ a, a = inner (sub x y) k := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = inner k k := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by rw [hb, inner_self]; exact sq_nonneg _
  -- 對 `t = a/(b + 1)`
  have hq : 0 < b + 1 := by grind
  obtain ⟨t, ht⟩ : ∃ t, t = a * inv (b + 1) := ⟨_, rfl⟩
  have hz := hmin (add y (smul t k)) (hN.add_mem _ _ hy (hN.smul_mem t k hk))
  rw [sub_add_smul] at hz
  have hsq := sq_le_sq' (norm_nonneg _) hz
  rw [← inner_self, ← inner_self, inner_sub_smul, ← ha, ← hb] at hsq
  -- `2ta ≤ t²b`，代入 `t = a/(b+1)`
  have ib := mul_inv_cancel (b + 1) (fun e => hq.2 e.symm)
  have e1 : t * (b + 1) = a := by rw [ht, show a * inv (b + 1) * (b + 1) = a * ((b + 1) * inv (b + 1)) by grind, ib, mul_one]
  have e2 : t * t * b = t * a - t * t := by
    have : t * t * (b + 1) = t * a := by rw [show t * t * (b + 1) = t * (t * (b + 1)) by grind, e1]
    grind
  have h1 : t * a + t * t ≤ 0 := by grind
  have hta : 0 ≤ t * a := by
    have : t * a = t * t * (b + 1) := by rw [← e1]; grind
    rw [this]; exact mul_nonneg (sq_nonneg t) (le_of_lt hq)
  have htt : t * t = 0 := by have := sq_nonneg t; grind
  rcases mul_eq_zero _ _ htt with h | h <;> · rw [← ha, ← e1, h]; grind

/-- **正交投影存在**。 -/
theorem projection (hC : Complete V) {N : V → Prop} (hN : Subsp N) (x : V) :
    ∃ y, N y ∧ ∀ k, N k → inner (sub x y) k = 0 := by
  have i2 := mul_inv_cancel (1 + 1 : Real) (fun e => (show (0 : Real) < 1 + 1 by grind).2 e.symm)
  obtain ⟨y, hy, hmin⟩ := closest_point hC ⟨zero, hN.zero_mem⟩ (fun u v hu hv =>
    ⟨smul (inv (1 + 1)) (add u v), hN.smul_mem _ _ (hN.add_mem _ _ hu hv), by rw [← NormedVS.mul_smul, i2, NormedVS.one_smul]⟩)
    hN.closed x
  exact ⟨y, hy, proj_orth' hN hy hmin⟩

theorem inner_zero_right' (v : V) : inner v (zero : V) = 0 := by
  rw [show (zero : V) = smul 0 zero from (smul_zero_eq zero).symm, inner_smul_right]; grind

/-- **Riesz 表示定理**。 -/
theorem riesz (hC : Complete V) {f : V → Real} {C : Real} (hadd : ∀ u v, f (add u v) = f u + f v)
    (hsm : ∀ (c : Real) u, f (smul c u) = c * f u) (hb : ∀ u, abs (f u) ≤ C * norm u) : ∃ z, ∀ v, f v = inner v z := by
  have fsub : ∀ u v, f (sub u v) = f u - f v := fun u v => by
    unfold sub; rw [hadd, neg_eq_smul, hsm]; grind
  have f0 : f zero = 0 := by rw [show (zero : V) = smul 0 zero from (smul_zero_eq zero).symm, hsm]; grind
  rcases em (∀ v, f v = 0) with hz | hz
  · exact ⟨zero, fun v => by rw [hz v, inner_zero_right']⟩
  obtain ⟨x0, hx0⟩ : ∃ x0, f x0 ≠ 0 := by
    rcases em (∃ x0, f x0 ≠ 0) with h | h
    · exact h
    · exact absurd (fun v => Classical.byContradiction fun hv => h ⟨v, hv⟩) hz
  -- `ker f` 是閉子空間
  have hN : Subsp (fun v => f v = 0) := ⟨f0, fun u v hu hv => by show f _ = 0; rw [hadd, hu, hv]; grind,
    fun c u hu => by show f _ = 0; rw [hsm, hu]; grind, fun u L hu hL => by
      show f L = 0
      refine Classical.byContradiction fun hne => ?_
      have hp : 0 < abs (f L) := abs_pos_of_ne hne
      have hc : 0 < abs C + 1 := by have := LinearOrderedField.abs_nonneg C; grind
      obtain ⟨n, hn⟩ := hL (abs (f L) * inv (abs C + 1)) (mul_pos hp (inv_pos hc))
      have h1 := hn n (Nat.le_refl n)
      have h2 := hb (sub (u n) L)
      rw [fsub, hu n] at h2
      have ic := mul_inv_cancel _ (fun e => hc.2 e.symm)
      have m := mul_lt_mul_left h1 hc
      rw [show (abs C + 1) * (abs (f L) * inv (abs C + 1)) = abs (f L) * ((abs C + 1) * inv (abs C + 1)) by grind, ic,
        mul_one] at m
      have := mul_le_mul_right (le_abs_self C) (norm_nonneg (sub (u n) L))
      have := norm_nonneg (sub (u n) L)
      rw [show (0 : Real) - f L = -f L by grind, abs_neg] at h2
      grind⟩
  obtain ⟨y, hy, horth⟩ := projection hC hN x0
  obtain ⟨w, hw⟩ : ∃ w, w = sub x0 y := ⟨_, rfl⟩
  have hfw : f w = f x0 := by rw [hw, fsub, hy]; grind
  have hww : inner w w ≠ 0 := fun e => by
    rw [inner_self] at e
    have : norm w = 0 := by rcases mul_eq_zero _ _ e with h | h <;> exact h
    have := norm_eq_zero w this; rw [this, f0] at hfw; exact hx0 hfw.symm
  have ifw := mul_inv_cancel (f w) (by rw [hfw]; exact hx0)
  have iww := mul_inv_cancel (inner w w) hww
  refine ⟨smul (f w * inv (inner w w)) w, fun v => ?_⟩
  have hu : f (sub v (smul (f v * inv (f w)) w)) = 0 := by
    rw [fsub, hsm, show f v * inv (f w) * f w = f v * (f w * inv (f w)) by grind, ifw]; grind
  have h1 := horth _ hu
  rw [← hw, inner_comm, inner_sub_left, inner_smul_left] at h1
  rw [inner_smul_right]
  have : inner v w = f v * inv (f w) * inner w w := by grind
  rw [this, show f w * inv (inner w w) * (f v * inv (f w) * inner w w)
    = f v * (f w * inv (f w)) * (inner w w * inv (inner w w)) by grind, ifw, iww]; grind

end Functional

end Minilib
