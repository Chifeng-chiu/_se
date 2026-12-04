/-
# Minilib.BoundedOps

**有界線性算子空間的完備性與算子範數**。**本層零公理**（用到完備性），依賴 `NormedSpace`。

- `tendsto_add`、`tendsto_smul`：賦範空間中極限與運算可交換。
- **`bl_complete`**：`W` 完備、有界線性算子 `Tₙ` 在單位球上一致 Cauchy（`‖Tₘv − Tₙv‖ ≤ ε‖v‖`）⇒
  存在有界線性算子 `S` 使 `Tₙ → S` 一致——有界線性算子構成 Banach 空間。
- **算子範數** `opNorm T = inf{C ≥ 0 : ‖Tu‖ ≤ C‖u‖}`：`‖Tu‖ ≤ ‖T‖‖u‖`、`‖T‖ ≤ C`（任何界）、
  **`opNorm_add`**：`‖S + T‖ ≤ ‖S‖ + ‖T‖`。
-/

import Minilib.NormedSpace

set_option autoImplicit false

namespace Minilib

namespace Functional

open LinearOrderedField Ring CommRing Field Real RealAnalysis NormedVS

attribute [local instance] Classical.propDecidable

variable {V W : Type} [NormedVS V] [NormedVS W]

theorem norm_zero'' : norm (zero : V) = 0 := by
  have := norm_smul (0 : Real) (zero : V); rw [smul_zero_eq, abs_of_nonneg (le_refl 0), zero_mul] at this; exact this

theorem sub_add_cancel' (a b : W) : add (sub a b) b = a := by
  unfold sub; rw [NormedVS.add_assoc, NormedVS.add_comm (neg b), NormedVS.add_neg, NormedVS.add_zero]

theorem tendsto_add {u v : Nat → W} {L M : W} (hu : Tendsto u L) (hv : Tendsto v M) :
    Tendsto (fun n => add (u n) (v n)) (add L M) := fun ε hε => by
  have h2 : (0 : Real) < 1 + 1 := by grind
  have i2 := mul_inv_cancel (1 + 1 : Real) (fun e => h2.2 e.symm)
  obtain ⟨N1, h1⟩ := hu _ (mul_pos hε (inv_pos h2))
  obtain ⟨N2, h2'⟩ := hv _ (mul_pos hε (inv_pos h2))
  refine ⟨N1 + N2, fun n hn => ?_⟩
  have e : sub (add (u n) (v n)) (add L M) = add (sub (u n) L) (sub (v n) M) := by
    unfold sub; rw [neg_add']
    rw [NormedVS.add_assoc, NormedVS.add_assoc, NormedVS.add_comm (v n) (add (neg L) (neg M)), NormedVS.add_assoc,
      NormedVS.add_comm (neg M) (v n)]
  rw [e]
  have t := norm_add (sub (u n) L) (sub (v n) M)
  have a := h1 n (by omega); have b := h2' n (by omega)
  have : ε * inv (1 + 1) + ε * inv (1 + 1) = ε := by
    rw [show ε * inv (1 + 1) + ε * inv (1 + 1) = ε * ((1 + 1) * inv (1 + 1)) by grind, i2, mul_one]
  grind

theorem smul_sub' (c : Real) (u v : W) : sub (smul c u) (smul c v) = smul c (sub u v) := by
  unfold sub; rw [NormedVS.smul_add, neg_eq_smul, neg_eq_smul, ← NormedVS.mul_smul, ← NormedVS.mul_smul, show (-1 : Real) * c = c * -1 by grind]

theorem tendsto_smul (c : Real) {u : Nat → W} {L : W} (hu : Tendsto u L) : Tendsto (fun n => smul c (u n)) (smul c L) :=
  fun ε hε => by
    have hc : 0 < LinearOrderedField.abs c + 1 := by have := LinearOrderedField.abs_nonneg c; grind
    obtain ⟨N, hN⟩ := hu (ε * inv (LinearOrderedField.abs c + 1)) (mul_pos hε (inv_pos hc))
    refine ⟨N, fun n hn => ?_⟩
    rw [smul_sub', norm_smul]
    have h1 := hN n hn
    have ic := mul_inv_cancel _ (fun e => hc.2 e.symm)
    have m1 := mul_le_mul_left (le_of_lt h1) (LinearOrderedField.abs c) (LinearOrderedField.abs_nonneg c)
    have m2 := mul_le_mul_right (show LinearOrderedField.abs c ≤ LinearOrderedField.abs c + 1 by grind)
      (le_of_lt (mul_pos hε (inv_pos hc)))
    have e : (LinearOrderedField.abs c + 1) * (ε * inv (LinearOrderedField.abs c + 1)) = ε := by
      rw [show (LinearOrderedField.abs c + 1) * (ε * inv (LinearOrderedField.abs c + 1))
        = ε * ((LinearOrderedField.abs c + 1) * inv (LinearOrderedField.abs c + 1)) by grind, ic, mul_one]
    have := mul_lt_mul_left (show ε * inv (LinearOrderedField.abs c + 1) * LinearOrderedField.abs c
      < ε * inv (LinearOrderedField.abs c + 1) * (LinearOrderedField.abs c + 1) by
        have := mul_pos hε (inv_pos hc); have := mul_lt_mul_left (show LinearOrderedField.abs c < LinearOrderedField.abs c + 1 by grind) this
        grind) (show (0 : Real) < 1 by grind)
    rcases em (norm (sub (u n) L) = 0) with z | z
    · rw [z, mul_zero]; exact hε
    · grind

/-- 範數的極限：`‖Tₙv − Tₘv‖ ≤ a` 對大 `m`、`Tₘv → L` ⇒ `‖Tₙv − L‖ ≤ a`。 -/
theorem norm_le_of_tendsto {x : W} {u : Nat → W} {L : W} {a : Real} (hu : Tendsto u L)
    (h : ∃ N, ∀ m, N ≤ m → norm (sub x (u m)) ≤ a) : norm (sub x L) ≤ a := by
  obtain ⟨N, hN⟩ := h
  refine le_of_not_lt fun hlt => ?_
  obtain ⟨M, hM⟩ := hu (norm (sub x L) - a) (by grind)
  have t := norm_sub_le x (u (N + M)) L
  have := hN (N + M) (by omega); have := hM (N + M) (by omega)
  grind

/-- **有界線性算子空間的完備性**。 -/
theorem bl_complete (hW : Complete W) {T : Nat → V → W} {C : Nat → Real} (hT : ∀ n, BoundedLinear (T n) (C n))
    (hcau : ∀ ε, 0 < ε → ∃ N, ∀ m n, N ≤ m → N ≤ n → ∀ v, norm (sub (T m v) (T n v)) ≤ ε * norm v) :
    ∃ S : V → W, ∃ D, BoundedLinear S D ∧ ∀ ε, 0 < ε → ∃ N, ∀ n, N ≤ n → ∀ v, norm (sub (T n v) (S v)) ≤ ε * norm v := by
  -- 逐點收斂
  have hpt : ∀ v, ∃ L, Tendsto (fun n => T n v) L := fun v => hW _ (fun ε hε => by
    have hv : 0 < norm v + 1 := by have := norm_nonneg v; grind
    obtain ⟨N, hN⟩ := hcau (ε * inv (norm v + 1)) (mul_pos hε (inv_pos hv))
    refine ⟨N, fun m n hm hn => lt_of_le_of_lt (hN m n hm hn v) ?_⟩
    have iv := mul_inv_cancel _ (fun e => hv.2 e.symm)
    have := mul_lt_mul_left (show norm v < norm v + 1 by grind) (mul_pos hε (inv_pos hv))
    rw [show ε * inv (norm v + 1) * (norm v + 1) = ε * ((norm v + 1) * inv (norm v + 1)) by grind, iv, mul_one] at this
    grind)
  obtain ⟨S, hS⟩ : ∃ S : V → W, ∀ v, Tendsto (fun n => T n v) (S v) :=
    ⟨fun v => Classical.choose (hpt v), fun v => Classical.choose_spec (hpt v)⟩
  -- 一致收斂
  have unif : ∀ ε, 0 < ε → ∃ N, ∀ n, N ≤ n → ∀ v, norm (sub (T n v) (S v)) ≤ ε * norm v := fun ε hε => by
    obtain ⟨N, hN⟩ := hcau ε hε
    exact ⟨N, fun n hn v => norm_le_of_tendsto (hS v) ⟨N, fun m hm => hN n m hn hm v⟩⟩
  obtain ⟨N1, hN1⟩ := unif 1 zero_lt_one
  refine ⟨S, LinearOrderedField.abs (C N1) + 1, ⟨fun u v => ?_, fun c u => ?_, fun u => ?_⟩, unif⟩
  · have h := tendsto_add (hS u) (hS v)
    simp only [← (hT _).map_add] at h
    exact tendsto_unique (hS (add u v)) h
  · have h := tendsto_smul c (hS u)
    simp only [← (hT _).map_smul] at h
    exact tendsto_unique (hS (smul c u)) h
  · have a := hN1 N1 (Nat.le_refl _) u
    have b := (hT N1).bound u
    have t := norm_add (sub (S u) (T N1 u)) (T N1 u)
    rw [sub_add_cancel', norm_sub_comm] at t
    have := LinearOrderedField.le_abs_self (C N1)
    have := mul_le_mul_right this (norm_nonneg u)
    grind

/-! ## 算子範數 -/

/-- `C` 是 `T` 的界。 -/
def IsBound (T : V → W) (C : Real) : Prop := 0 ≤ C ∧ ∀ u, norm (T u) ≤ C * norm u

theorem opNorm_ex {T : V → W} (h : ∃ C, IsBound T C) :
    ∃ L, (∀ y ∈ (fun y => IsBound T (-y)), y ≤ L) ∧ (∀ b, (∀ y ∈ (fun y => IsBound T (-y)), y ≤ b) → L ≤ b) := by
  obtain ⟨C, hC⟩ := h
  exact completeness (fun y => IsBound T (-y)) ⟨-C, by show IsBound T (- -C); rw [neg_neg]; exact hC⟩
    ⟨0, fun y hy => by have := hy.1; grind⟩

/-- **算子範數** `‖T‖ = inf{C ≥ 0 : ‖Tu‖ ≤ C‖u‖}`。 -/
noncomputable def opNorm (T : V → W) (h : ∃ C, IsBound T C) : Real := -Classical.choose (opNorm_ex h)

theorem opNorm_le {T : V → W} (h : ∃ C, IsBound T C) {C : Real} (hC : IsBound T C) : opNorm T h ≤ C := by
  have := (Classical.choose_spec (opNorm_ex h)).1 (-C) (by show IsBound T (- -C); rw [neg_neg]; exact hC)
  unfold opNorm; grind

theorem opNorm_nonneg {T : V → W} (h : ∃ C, IsBound T C) : 0 ≤ opNorm T h := by
  have := (Classical.choose_spec (opNorm_ex h)).2 0 (fun y hy => by have := hy.1; grind)
  unfold opNorm; grind

/-- **`‖Tu‖ ≤ ‖T‖·‖u‖`**。 -/
theorem bound_opNorm {T : V → W} (h : ∃ C, IsBound T C) (u : V) : norm (T u) ≤ opNorm T h * norm u := by
  refine le_of_not_lt fun hlt => ?_
  have hu : 0 < norm u + 1 := by have := norm_nonneg u; grind
  obtain ⟨y, hy, hyL⟩ := exists_lt_of_sup (s := fun y => IsBound T (-y))
    (ε := (norm (T u) - opNorm T h * norm u) * inv (norm u + 1)) (mul_pos (by grind) (inv_pos hu))
    (by obtain ⟨C, hC⟩ := h; exact ⟨-C, by show IsBound T (- -C); rw [neg_neg]; exact hC⟩)
    ⟨0, fun y hy => by have := hy.1; grind⟩ (Classical.choose_spec (opNorm_ex h))
  have hb := hy.2 u
  have iu := mul_inv_cancel _ (fun e => hu.2 e.symm)
  -- `-y < ‖T‖ + ε`
  have h1 : -y < opNorm T h + (norm (T u) - opNorm T h * norm u) * inv (norm u + 1) := by
    have hO : opNorm T h = -Classical.choose (opNorm_ex h) := rfl
    generalize (norm (T u) - opNorm T h * norm u) * inv (norm u + 1) = E at hyL ⊢
    generalize Classical.choose (opNorm_ex h) = L at hyL hO
    grind
  have m := mul_le_mul_right (le_of_lt h1) (norm_nonneg u)
  have m2 := mul_le_mul_left (show norm u ≤ norm u + 1 by grind) ((norm (T u) - opNorm T h * norm u) * inv (norm u + 1))
    (le_of_lt (mul_pos (by grind) (inv_pos hu)))
  have e : (norm (T u) - opNorm T h * norm u) * inv (norm u + 1) * (norm u + 1) = norm (T u) - opNorm T h * norm u := by
    rw [show (norm (T u) - opNorm T h * norm u) * inv (norm u + 1) * (norm u + 1)
      = (norm (T u) - opNorm T h * norm u) * ((norm u + 1) * inv (norm u + 1)) by grind, iu, mul_one]
  have strict : (norm (T u) - opNorm T h * norm u) * inv (norm u + 1) * norm u < norm (T u) - opNorm T h * norm u := by
    have := mul_lt_mul_left (show norm u < norm u + 1 by grind) (mul_pos (show 0 < norm (T u) - opNorm T h * norm u by grind)
      (inv_pos hu))
    grind
  grind

/-- **`‖S + T‖ ≤ ‖S‖ + ‖T‖`**。 -/
theorem opNorm_add {S T : V → W} (hS : ∃ C, IsBound S C) (hT : ∃ C, IsBound T C)
    (hST : ∃ C, IsBound (fun u => add (S u) (T u)) C) :
    opNorm (fun u => add (S u) (T u)) hST ≤ opNorm S hS + opNorm T hT :=
  opNorm_le hST ⟨by have := opNorm_nonneg hS; have := opNorm_nonneg hT; grind, fun u => by
    have := norm_add (S u) (T u); have := bound_opNorm hS u; have := bound_opNorm hT u; grind⟩

end Functional

end Minilib
