/-
# Minilib.UniformBound

**一致有界原理**（Banach–Steinhaus）。**本層零公理**（用到完備性），依賴 `Baire`。

`V` 完備、`(Tᵢ)` 是一族有界線性算子 `V → W`，且對每個 `v`，`sup_i ‖Tᵢ v‖ < ∞` ⇒ 存在一致的界 `K`：
`‖Tᵢ v‖ ≤ K‖v‖`（對所有 `i`、`v`）。

證明：`Fₙ = {v : ∀ i, ‖Tᵢ v‖ ≤ n}` 是閉集且覆蓋 `V`；由 Baire，某個 `F_N` 含球 `B(c, r)`，
於是 `‖u‖ < r ⇒ ‖Tᵢ u‖ ≤ ‖Tᵢ(c + u)‖ + ‖Tᵢ c‖ ≤ 2N`，再以伸縮得 `K = 4N/r`。
-/

import Minilib.Baire

set_option autoImplicit false

namespace Minilib

namespace Functional

open LinearOrderedField Ring CommRing Field Real RealAnalysis NormedVS

variable {V W : Type} [NormedVS V] [NormedVS W]

theorem add_sub_cancel'' (c u : V) : sub (add c u) c = u := by
  unfold sub; rw [NormedVS.add_comm c u, NormedVS.add_assoc, NormedVS.add_neg, NormedVS.add_zero]

/-- `Fₙ` 是閉集。 -/
theorem level_closed {ι : Type} {T : ι → V → W} {C : ι → Real} (hT : ∀ i, BoundedLinear (T i) (C i)) (b : Real) :
    SeqClosed (fun v => ∀ i, norm (T i v) ≤ b) := fun u L hu hL i => by
  refine le_of_not_lt fun hlt => ?_
  have hc : 0 < LinearOrderedField.abs (C i) + 1 := by have := LinearOrderedField.abs_nonneg (C i); grind
  obtain ⟨N, hN⟩ := hL ((norm (T i L) - b) * inv (LinearOrderedField.abs (C i) + 1)) (mul_pos (by grind) (inv_pos hc))
  have h1 := hN N (Nat.le_refl N)
  have hlip := (hT i).lipschitz L (u N)
  rw [norm_sub_comm L (u N)] at hlip
  have t := norm_sub_le (T i L) (T i (u N)) zero
  have e1 : ∀ w : W, sub w zero = w := fun w => by
    have := sub_add_cancel' w (zero : W); rw [NormedVS.add_zero] at this; exact this
  rw [e1, e1] at t
  have hb := hu N i
  have m1 := mul_le_mul_left (le_of_lt h1) (LinearOrderedField.abs (C i) + 1) (le_of_lt hc)
  have ic := mul_inv_cancel _ (fun e => hc.2 e.symm)
  rw [show (LinearOrderedField.abs (C i) + 1) * ((norm (T i L) - b) * inv (LinearOrderedField.abs (C i) + 1))
    = (norm (T i L) - b) * ((LinearOrderedField.abs (C i) + 1) * inv (LinearOrderedField.abs (C i) + 1)) by grind,
    ic, mul_one] at m1
  have m2 := mul_le_mul_right (le_abs_self (C i)) (norm_nonneg (sub (u N) L))
  have m3 := mul_lt_mul_left h1 hc
  rw [show (LinearOrderedField.abs (C i) + 1) * ((norm (T i L) - b) * inv (LinearOrderedField.abs (C i) + 1))
    = (norm (T i L) - b) * ((LinearOrderedField.abs (C i) + 1) * inv (LinearOrderedField.abs (C i) + 1)) by grind,
    ic, mul_one] at m3
  have := norm_nonneg (sub (u N) L)
  grind

/-- **一致有界原理**。 -/
theorem uniform_boundedness (hC : Complete V) {ι : Type} {T : ι → V → W} {C : ι → Real}
    (hT : ∀ i, BoundedLinear (T i) (C i)) (hpt : ∀ v, ∃ M, ∀ i, norm (T i v) ≤ M) :
    ∃ K, ∀ i v, norm (T i v) ≤ K * norm v := by
  obtain ⟨N, c, r, hr, hball⟩ := baire hC (F := fun n v => ∀ i, norm (T i v) ≤ natCast n)
    (fun n => level_closed hT _) (fun v => by
      obtain ⟨M, hM⟩ := hpt v
      obtain ⟨n, hn⟩ := archimedean M
      exact ⟨n, fun i => le_trans _ _ _ (hM i) (le_of_lt hn)⟩)
  -- `‖u‖ < r ⇒ ‖Tᵢ u‖ ≤ 2N`
  have small : ∀ i u, norm u < r → norm (T i u) ≤ natCast N + natCast N := fun i u hu => by
    have a := hball (add c u) (by rw [add_sub_cancel'']; exact hu) i
    have b := hball c (by rw [sub_self', norm_zero'']; exact hr) i
    have e : T i u = sub (T i (add c u)) (T i c) := by rw [← (hT i).map_sub, add_sub_cancel'']
    rw [e]
    have t := norm_sub_le (T i (add c u)) zero (T i c)
    have e1 : ∀ w : W, sub w zero = w := fun w => by
      have := sub_add_cancel' w (zero : W); rw [NormedVS.add_zero] at this; exact this
    rw [e1, norm_sub_comm zero (T i c), e1] at t
    grind
  refine ⟨(1 + 1 + 1 + 1) * natCast N * inv r, fun i v => ?_⟩
  refine le_of_not_lt fun hlt => ?_
  -- 取 `δ`，伸縮 `s = r/(2(‖v‖ + δ))`
  have hv := norm_nonneg v
  have hN0 := natCast_nonneg N
  have ir := mul_inv_cancel r (fun e => hr.2 e.symm)
  obtain ⟨D, hD, hDdef⟩ : ∃ D, 0 < D ∧ D = norm (T i v) - (1 + 1 + 1 + 1) * natCast N * inv r * norm v :=
    ⟨_, by grind, rfl⟩
  -- `δ = D·r/(4N + 1)`
  have hq : 0 < (1 + 1 + 1 + 1) * natCast N + 1 := by grind
  obtain ⟨δ, hδ, hδd⟩ : ∃ δ, 0 < δ ∧ δ = D * r * inv ((1 + 1 + 1 + 1) * natCast N + 1) :=
    ⟨_, mul_pos (mul_pos hD hr) (inv_pos hq), rfl⟩
  have hw : 0 < (1 + 1) * (norm v + δ) := by grind
  obtain ⟨s, hs, hsd⟩ : ∃ s, 0 < s ∧ s = r * inv ((1 + 1) * (norm v + δ)) := ⟨_, mul_pos hr (inv_pos hw), rfl⟩
  have iw := mul_inv_cancel _ (fun e => hw.2 e.symm)
  have hsw : s * ((1 + 1) * (norm v + δ)) = r := by
    rw [hsd, show r * inv ((1 + 1) * (norm v + δ)) * ((1 + 1) * (norm v + δ))
      = r * ((1 + 1) * (norm v + δ) * inv ((1 + 1) * (norm v + δ))) by grind, iw, mul_one]
  have hsv : norm (smul s v) < r := by
    rw [norm_smul, abs_of_nonneg (le_of_lt hs)]
    have := mul_le_mul_left (show norm v ≤ (1 + 1) * (norm v + δ) by grind) s (le_of_lt hs)
    have := mul_lt_mul_left (show norm v < (1 + 1) * (norm v + δ) by grind) hs
    grind
  have hsm := small i (smul s v) hsv
  rw [(hT i).map_smul, norm_smul, abs_of_nonneg (le_of_lt hs)] at hsm
  -- `‖Tᵢ v‖ ≤ 2N/s = 4N(‖v‖ + δ)/r`
  have m1 := mul_le_mul_left hsm ((1 + 1) * (norm v + δ)) (le_of_lt hw)
  rw [show (1 + 1) * (norm v + δ) * (s * norm (T i v)) = (s * ((1 + 1) * (norm v + δ))) * norm (T i v) by grind, hsw] at m1
  have m2 := mul_le_mul_right m1 (le_of_lt (inv_pos hr))
  rw [show r * norm (T i v) * inv r = norm (T i v) * (r * inv r) by grind, ir, mul_one] at m2
  -- `4Nδ/r < D`
  have iq := mul_inv_cancel _ (fun e => hq.2 e.symm)
  have hbound : (1 + 1 + 1 + 1) * natCast N * inv r * δ < D := by
    rw [hδd, show (1 + 1 + 1 + 1) * natCast N * inv r * (D * r * inv ((1 + 1 + 1 + 1) * natCast N + 1))
      = D * ((1 + 1 + 1 + 1) * natCast N * inv ((1 + 1 + 1 + 1) * natCast N + 1)) * (r * inv r) by grind, ir, mul_one]
    have := mul_lt_mul_right (show (1 + 1 + 1 + 1) * natCast N < (1 + 1 + 1 + 1) * natCast N + 1 by grind) (inv_pos hq)
    rw [iq] at this
    have := mul_lt_mul_left this hD; grind
  have : (natCast N + natCast N) * ((1 + 1) * (norm v + δ)) * inv r
      = (1 + 1 + 1 + 1) * natCast N * inv r * norm v + (1 + 1 + 1 + 1) * natCast N * inv r * δ := by grind
  grind

end Functional

end Minilib
