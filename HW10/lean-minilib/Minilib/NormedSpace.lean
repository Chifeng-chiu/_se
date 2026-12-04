/-
# Minilib.NormedSpace

**賦範向量空間與 Banach 空間**（泛函分析入門）。**本層零公理**（實數例子用到完備性），依賴 `Sequence`。

- `NormedVS V`：實係數向量空間（加法交換群、純量乘法）＋範數（非負、正定、齊次、三角不等式）。
- 數列收斂、Cauchy 數列、**完備（Banach）**；極限唯一、收斂 ⇒ Cauchy。
- **有界線性算子**：`‖Tv‖ ≤ C‖v‖` ⇒ Lipschitz 連續；有界算子的合成仍有界（界相乘）。
- **`ℝ` 是 Banach 空間**（`|·|` 範數，Cauchy 判準）。
-/

import Minilib.Sequence

set_option autoImplicit false

namespace Minilib

namespace Functional

open LinearOrderedField Ring CommRing Field Real RealAnalysis

/-- **實賦範向量空間**。 -/
class NormedVS (V : Type) where
  add : V → V → V
  zero : V
  neg : V → V
  smul : Real → V → V
  norm : V → Real
  add_assoc : ∀ u v w, add (add u v) w = add u (add v w)
  add_comm : ∀ u v, add u v = add v u
  add_zero : ∀ u, add u zero = u
  add_neg : ∀ u, add u (neg u) = zero
  smul_add : ∀ (c : Real) u v, smul c (add u v) = add (smul c u) (smul c v)
  add_smul : ∀ (c d : Real) u, smul (c + d) u = add (smul c u) (smul d u)
  mul_smul : ∀ (c d : Real) u, smul (c * d) u = smul c (smul d u)
  one_smul : ∀ u, smul 1 u = u
  norm_nonneg : ∀ u, 0 ≤ norm u
  norm_eq_zero : ∀ u, norm u = 0 → u = zero
  norm_smul : ∀ (c : Real) u, norm (smul c u) = LinearOrderedField.abs c * norm u
  norm_add : ∀ u v, norm (add u v) ≤ norm u + norm v

namespace NormedVS

variable {V W : Type} [NormedVS V] [NormedVS W]

/-- `u − v`。 -/
def sub (u v : V) : V := add u (neg v)

theorem smul_zero_eq (u : V) : smul (0 : Real) u = zero := by
  have h := add_smul (0 : Real) 0 u
  rw [show (0 : Real) + 0 = 0 by grind] at h
  calc smul 0 u = add (smul 0 u) zero := (add_zero _).symm
    _ = add (smul 0 u) (add (smul 0 u) (neg (smul 0 u))) := by rw [add_neg]
    _ = add (add (smul 0 u) (smul 0 u)) (neg (smul 0 u)) := by rw [add_assoc]
    _ = add (smul 0 u) (neg (smul 0 u)) := by rw [← h]
    _ = zero := add_neg _

theorem neg_eq_smul (u : V) : neg u = smul (-1 : Real) u := by
  have h1 : add u (smul (-1 : Real) u) = zero := by
    have := add_smul (1 : Real) (-1) u
    rw [one_smul, show (1 : Real) + -1 = 0 by grind, smul_zero_eq] at this
    exact this.symm
  calc neg u = add (neg u) zero := (add_zero _).symm
    _ = add (neg u) (add u (smul (-1 : Real) u)) := by rw [h1]
    _ = add (add u (neg u)) (smul (-1 : Real) u) := by rw [← add_assoc, add_comm (neg u) u]
    _ = smul (-1 : Real) u := by rw [add_neg, add_comm, add_zero]

theorem norm_neg (u : V) : norm (neg u) = norm u := by
  rw [neg_eq_smul, norm_smul, show LinearOrderedField.abs (-1 : Real) = 1 by
    rw [abs_neg]; exact abs_of_nonneg (le_of_lt zero_lt_one), one_mul]

theorem neg_add' (u v : V) : neg (add u v) = add (neg u) (neg v) := by
  rw [neg_eq_smul, smul_add, ← neg_eq_smul, ← neg_eq_smul]

theorem neg_neg' (u : V) : neg (neg u) = u := by
  rw [neg_eq_smul, neg_eq_smul u, ← mul_smul, show (-1 : Real) * -1 = 1 by grind, one_smul]

theorem norm_sub_comm (u v : V) : norm (sub u v) = norm (sub v u) := by
  have : sub u v = neg (sub v u) := by
    unfold sub; rw [neg_add', neg_neg', add_comm]
  rw [this, norm_neg]

/-- 三角不等式（差的形式）：`‖u − w‖ ≤ ‖u − v‖ + ‖v − w‖`。 -/
theorem norm_sub_le (u v w : V) : norm (sub u w) ≤ norm (sub u v) + norm (sub v w) := by
  have e : sub u w = add (sub u v) (sub v w) := by
    unfold sub
    rw [add_assoc, ← add_assoc (neg v) v, add_comm (neg v) v, add_neg, add_comm zero, add_zero]
  rw [e]; exact norm_add _ _

/-- **反三角不等式** `|‖u‖ − ‖v‖| ≤ ‖u − v‖`。 -/
theorem abs_norm_sub_le (u v : V) : LinearOrderedField.abs (norm u - norm v) ≤ norm (sub u v) := by
  have h1 : norm u ≤ norm (sub u v) + norm v := by
    have : u = add (sub u v) v := by
      unfold sub; rw [add_assoc, add_comm (neg v), add_neg, add_zero]
    calc norm u = norm (add (sub u v) v) := by rw [← this]
      _ ≤ _ := norm_add _ _
  have h2 : norm v ≤ norm (sub v u) + norm u := by
    have : v = add (sub v u) u := by
      unfold sub; rw [add_assoc, add_comm (neg u), add_neg, add_zero]
    calc norm v = norm (add (sub v u) u) := by rw [← this]
      _ ≤ _ := norm_add _ _
  rw [norm_sub_comm v u] at h2
  grind [LinearOrderedField.abs]

/-- 數列收斂 `uₙ → L`。 -/
def Tendsto (u : Nat → V) (L : V) : Prop := ∀ ε, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → norm (sub (u n) L) < ε

/-- Cauchy 數列。 -/
def Cauchy (u : Nat → V) : Prop :=
  ∀ ε, 0 < ε → ∃ N : Nat, ∀ m n, N ≤ m → N ≤ n → norm (sub (u m) (u n)) < ε

/-- **完備**（Banach 空間）：每個 Cauchy 數列都收斂。 -/
def Complete (V : Type) [NormedVS V] : Prop := ∀ u : Nat → V, Cauchy u → ∃ L, Tendsto u L

theorem sub_self' (u : V) : sub u u = zero := add_neg u

theorem eq_of_norm_sub_zero {u v : V} (h : norm (sub u v) = 0) : u = v := by
  have h0 := norm_eq_zero _ h
  calc u = add (sub u v) v := by unfold sub; rw [add_assoc, add_comm (neg v), add_neg, add_zero]
    _ = v := by rw [h0, add_comm, add_zero]

/-- **極限唯一**。 -/
theorem tendsto_unique {u : Nat → V} {L M : V} (hL : Tendsto u L) (hM : Tendsto u M) : L = M := by
  apply eq_of_norm_sub_zero
  refine le_antisymm _ _ (Classical.byContradiction fun h => ?_) (norm_nonneg _)
  have hp : 0 < norm (sub L M) := lt_of_not_ge h
  have h2 : (0 : Real) < 1 + 1 := by grind
  have i2 := mul_inv_cancel (1 + 1 : Real) (fun e => h2.2 e.symm)
  obtain ⟨N1, h1⟩ := hL _ (mul_pos hp (inv_pos h2))
  obtain ⟨N2, h2'⟩ := hM _ (mul_pos hp (inv_pos h2))
  have a := h1 (N1 + N2) (by omega); have b := h2' (N1 + N2) (by omega)
  have t := norm_sub_le L (u (N1 + N2)) M
  rw [norm_sub_comm L (u (N1 + N2))] at t
  have e : norm (sub L M) * inv (1 + 1) + norm (sub L M) * inv (1 + 1) = norm (sub L M) := by
    have : norm (sub L M) * inv (1 + 1) + norm (sub L M) * inv (1 + 1) = norm (sub L M) * ((1 + 1) * inv (1 + 1)) := by
      grind
    rw [this, i2, mul_one]
  grind

/-- **收斂 ⇒ Cauchy**。 -/
theorem cauchy_of_tendsto {u : Nat → V} {L : V} (h : Tendsto u L) : Cauchy u := fun ε hε => by
  have h2 : (0 : Real) < 1 + 1 := by grind
  have i2 := mul_inv_cancel (1 + 1 : Real) (fun e => h2.2 e.symm)
  obtain ⟨N, hN⟩ := h _ (mul_pos hε (inv_pos h2))
  refine ⟨N, fun m n hm hn => ?_⟩
  have t := norm_sub_le (u m) L (u n)
  rw [norm_sub_comm L (u n)] at t
  have a := hN m hm; have b := hN n hn
  have e : ε * inv (1 + 1) + ε * inv (1 + 1) = ε := by
    have : ε * inv (1 + 1) + ε * inv (1 + 1) = ε * ((1 + 1) * inv (1 + 1)) := by grind
    rw [this, i2, mul_one]
  grind

/-- **有界線性算子**：線性且 `‖Tv‖ ≤ C‖v‖`。 -/
structure BoundedLinear (T : V → W) (C : Real) : Prop where
  map_add : ∀ u v, T (add u v) = add (T u) (T v)
  map_smul : ∀ (c : Real) u, T (smul c u) = smul c (T u)
  bound : ∀ u, norm (T u) ≤ C * norm u

theorem BoundedLinear.map_sub {T : V → W} {C : Real} (h : BoundedLinear T C) (u v : V) :
    T (sub u v) = sub (T u) (T v) := by
  unfold sub; rw [h.map_add, neg_eq_smul, h.map_smul, ← neg_eq_smul]

/-- **有界 ⇒ Lipschitz**：`‖Tu − Tv‖ ≤ C‖u − v‖`。 -/
theorem BoundedLinear.lipschitz {T : V → W} {C : Real} (h : BoundedLinear T C) (u v : V) :
    norm (sub (T u) (T v)) ≤ C * norm (sub u v) := by
  rw [← h.map_sub]; exact h.bound _

/-- **合成**：界相乘。 -/
theorem BoundedLinear.comp {X : Type} [NormedVS X] {T : V → W} {S : W → X} {C D : Real}
    (hT : BoundedLinear T C) (hS : BoundedLinear S D) (hD : 0 ≤ D) :
    BoundedLinear (fun v => S (T v)) (D * C) where
  map_add u v := by rw [hT.map_add, hS.map_add]
  map_smul c u := by rw [hT.map_smul, hS.map_smul]
  bound u := by
    have h1 := hS.bound (T u)
    have h2 := mul_le_mul_left' (hT.bound u) hD
    grind
where
  mul_le_mul_left' {a b c : Real} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
    have := mul_le_mul_right h hc; grind

end NormedVS

/-- **`ℝ` 是賦範向量空間**（`|·|`）。 -/
noncomputable instance realNormed : NormedVS Real where
  add := fun a b => a + b
  zero := 0
  neg := fun a => -a
  smul := fun c a => c * a
  norm := LinearOrderedField.abs
  add_assoc := by intros; grind
  add_comm := by intros; grind
  add_zero := by intros; grind
  add_neg := by intros; grind
  smul_add := by intros; grind
  add_smul := by intros; grind
  mul_smul := by intros; grind
  one_smul := by intros; grind
  norm_nonneg := abs_nonneg
  norm_eq_zero := fun u h => by grind [LinearOrderedField.abs]
  norm_smul := fun c u => LinearOrderedField.abs_mul c u
  norm_add := fun u v => abs_triangle u v

/-- **`ℝ` 是 Banach 空間**。 -/
theorem real_complete : NormedVS.Complete Real := fun u hu => by
  have hc : IsCauchy u := fun ε hε => hu ε hε
  obtain ⟨L, hL⟩ := cauchy_iff.mp hc
  exact ⟨L, fun ε hε => hL ε hε⟩

end Functional

end Minilib
