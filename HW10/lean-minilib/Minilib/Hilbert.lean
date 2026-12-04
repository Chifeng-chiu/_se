/-
# Minilib.Hilbert

**Hilbert 空間 (3)：閉凸集的最近點**。**本層零公理**（用到完備性），依賴 `OpenMapping`。

- `HilbertVS V`：賦範空間加上內積，`⟨u, u⟩ = ‖u‖²`（以 `NormedVS` 的運算）。
- **平行四邊形律** `‖a + b‖² + ‖a − b‖² = 2‖a‖² + 2‖b‖²`。
- **`closest_point`**：`V` 完備、`K` 非空、中點凸、閉 ⇒ 對每個 `x` 有 `y ∈ K` 使 `‖x − y‖ = dist(x, K)`
  （極小化序列由平行四邊形律成為 Cauchy 數列）。
-/

import Minilib.OpenMapping

set_option autoImplicit false

namespace Minilib

namespace Functional

open LinearOrderedField Ring CommRing Field Real RealAnalysis Series NormedVS

attribute [local instance] Classical.propDecidable

/-- **內積空間**（以賦範空間為底）。 -/
class HilbertVS (V : Type) extends NormedVS V where
  inner : V → V → Real
  inner_comm : ∀ u v, inner u v = inner v u
  inner_add_left : ∀ u v w, inner (add u v) w = inner u w + inner v w
  inner_smul_left : ∀ (c : Real) u v, inner (smul c u) v = c * inner u v
  inner_self : ∀ u, inner u u = norm u * norm u

namespace HilbertVS

variable {V : Type} [HilbertVS V]

theorem inner_add_right (u v w : V) : inner u (add v w) = inner u v + inner u w := by
  rw [inner_comm, inner_add_left, inner_comm v, inner_comm w]

theorem inner_smul_right (c : Real) (u v : V) : inner u (smul c v) = c * inner u v := by
  rw [inner_comm, inner_smul_left, inner_comm]

theorem inner_neg_left (u v : V) : inner (neg u) v = -inner u v := by
  rw [neg_eq_smul, inner_smul_left]; grind

theorem inner_sub_left (u v w : V) : inner (sub u v) w = inner u w - inner v w := by
  unfold sub; rw [inner_add_left, inner_neg_left]; grind

theorem inner_sub_right (u v w : V) : inner u (sub v w) = inner u v - inner u w := by
  rw [inner_comm, inner_sub_left, inner_comm v, inner_comm w]

/-- **平行四邊形律**。 -/
theorem parallelogram (a b : V) :
    norm (add a b) * norm (add a b) + norm (sub a b) * norm (sub a b) = (1 + 1) * (norm a * norm a) + (1 + 1) * (norm b * norm b) := by
  rw [← inner_self, ← inner_self, ← inner_self, ← inner_self, inner_add_left, inner_add_right, inner_add_right,
    inner_sub_left, inner_sub_right, inner_sub_right, inner_comm b a]
  grind

end HilbertVS

section Closest

variable {V : Type} [HilbertVS V]

instance hAssoc : Std.Associative (NormedVS.add : V → V → V) := ⟨NormedVS.add_assoc⟩
instance hComm : Std.Commutative (NormedVS.add : V → V → V) := ⟨NormedVS.add_comm⟩

theorem two_smul' (x : V) : smul (1 + 1) x = add x x := by rw [NormedVS.add_smul, NormedVS.one_smul]

theorem add_sub_sub (x a b : V) : add (sub x a) (sub x b) = sub (add x x) (add a b) := by
  unfold sub; rw [neg_add']; ac_rfl

theorem norm_sub_sub_swap (x a b : V) : norm (sub (sub x a) (sub x b)) = norm (sub a b) := by
  rw [sub4, sub_self']
  rw [norm_sub_comm, norm_sub_zero']

theorem norm_two_smul (w : V) : norm (smul (1 + 1) w) = (1 + 1) * norm w := by
  rw [norm_smul, abs_of_nonneg (by grind)]

/-- 平方比較：`0 ≤ a < b` ⇒ `a² ≤ b²`。 -/
theorem sq_le_sq' {a b : Real} (ha : 0 ≤ a) (h : a ≤ b) : a * a ≤ b * b := by
  have := mul_le_mul_right h ha; have := mul_le_mul_left h b (le_trans _ _ _ ha h); grind

/-- **閉凸集的最近點**。 -/
theorem closest_point (hC : Complete V) {K : V → Prop} (hne : ∃ y, K y)
    (hmid : ∀ u v, K u → K v → ∃ m, K m ∧ smul (1 + 1) m = add u v) (hcl : SeqClosed K) (x : V) :
    ∃ y, K y ∧ ∀ z, K z → norm (sub x y) ≤ norm (sub x z) := by
  -- 距離的下確界 `d`
  obtain ⟨y0, hy0⟩ := hne
  have hS : ∃ L, (∀ t ∈ (fun t => ∃ z, K z ∧ t = -norm (sub x z)), t ≤ L) ∧
      (∀ b, (∀ t ∈ (fun t => ∃ z, K z ∧ t = -norm (sub x z)), t ≤ b) → L ≤ b) :=
    completeness _ ⟨_, y0, hy0, rfl⟩ ⟨0, fun t ⟨z, _, hz⟩ => by have := norm_nonneg (sub x z); grind⟩
  obtain ⟨L, hL1, hL2⟩ := hS
  have hd_le : ∀ z, K z → -L ≤ norm (sub x z) := fun z hz => by have := hL1 _ ⟨z, hz, rfl⟩; grind
  have hd0 : 0 ≤ -L := by have := hL2 0 (fun t ⟨z, _, hz⟩ => by have := norm_nonneg (sub x z); grind); grind
  have happ : ∀ ε, 0 < ε → ∃ z, K z ∧ norm (sub x z) < -L + ε := fun ε hε => by
    obtain ⟨t, ⟨z, hz, ht⟩, hlt⟩ := exists_lt_of_sup (s := fun t => ∃ z, K z ∧ t = -norm (sub x z)) hε ⟨_, y0, hy0, rfl⟩
      ⟨0, fun t ⟨z, _, hz⟩ => by have := norm_nonneg (sub x z); grind⟩ ⟨hL1, hL2⟩
    exact ⟨z, hz, by grind⟩
  obtain ⟨d, hd⟩ : ∃ d, d = -L := ⟨_, rfl⟩
  rw [← hd] at hd_le hd0 happ
  -- 極小化序列
  obtain ⟨y, hy⟩ : ∃ y : Nat → V, ∀ n, K (y n) ∧ norm (sub x (y n)) < d + inv (natCast n + 1) :=
    ⟨fun n => Classical.choose (happ _ (inv_succ_pos n)), fun n => Classical.choose_spec (happ _ (inv_succ_pos n))⟩
  -- 主要估計：`‖yₙ − yₘ‖² ≤ 2(d+eₙ)² + 2(d+eₘ)² − 4d²`
  have key : ∀ n m, norm (sub (y n) (y m)) * norm (sub (y n) (y m))
      ≤ (1 + 1) * ((d + inv (natCast n + 1)) * (d + inv (natCast n + 1)))
        + (1 + 1) * ((d + inv (natCast m + 1)) * (d + inv (natCast m + 1))) - (1 + 1 + 1 + 1) * (d * d) := fun n m => by
    obtain ⟨mid, hmK, hmid'⟩ := hmid (y n) (y m) (hy n).1 (hy m).1
    have par := HilbertVS.parallelogram (sub x (y n)) (sub x (y m))
    rw [add_sub_sub, norm_sub_sub_swap, ← two_smul' x, ← hmid', smul_sub', norm_two_smul] at par
    have h1 := hd_le mid hmK
    have h2 := sq_le_sq' hd0 h1
    have h3 := sq_le_sq' (norm_nonneg _) (le_of_lt (hy n).2)
    have h4 := sq_le_sq' (norm_nonneg _) (le_of_lt (hy m).2)
    grind
  have hcau : Cauchy y := fun ε hε => by
    have hq : 0 < (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) * d + (1 + 1 + 1 + 1) + 1 := by grind
    obtain ⟨N, hN⟩ := inv_succ_small (show 0 < LinearOrderedField.min 1 (ε * ε * inv ((1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) * d + (1 + 1 + 1 + 1) + 1))
      from lt_min zero_lt_one (mul_pos (mul_pos hε hε) (inv_pos hq)))
    refine ⟨N, fun n m hn hm => ?_⟩
    have a := lt_of_lt_of_le (hN n hn) (min_le_left _ _)
    have b := lt_of_lt_of_le (hN m hm) (min_le_left _ _)
    have a2 := lt_of_lt_of_le (hN n hn) (min_le_right _ _)
    have b2 := lt_of_lt_of_le (hN m hm) (min_le_right _ _)
    have k := key n m
    have en0 := inv_succ_pos n; have eM0 := inv_succ_pos m
    generalize inv (natCast n + 1) = en at a a2 k en0
    generalize inv (natCast m + 1) = eM at b b2 k eM0
    generalize hη : ε * ε * inv ((1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) * d + (1 + 1 + 1 + 1) + 1) = η at a2 b2
    have iq := mul_inv_cancel _ (fun e => hq.2 e.symm)
    have hηq : η * ((1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) * d + (1 + 1 + 1 + 1) + 1) = ε * ε := by
      rw [← hη, show ε * ε * inv ((1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) * d + (1 + 1 + 1 + 1) + 1)
        * ((1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) * d + (1 + 1 + 1 + 1) + 1)
        = ε * ε * (((1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) * d + (1 + 1 + 1 + 1) + 1)
          * inv ((1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) * d + (1 + 1 + 1 + 1) + 1)) by grind, iq, mul_one]
    have s1 := mul_le_mul_right (le_of_lt a) (le_of_lt en0)
    have s2 := mul_le_mul_right (le_of_lt b) (le_of_lt eM0)
    have s3 := mul_le_mul_left (le_of_lt a2) d hd0
    have s4 := mul_le_mul_left (le_of_lt b2) d hd0
    have hsq : norm (sub (y n) (y m)) * norm (sub (y n) (y m)) < ε * ε := by grind
    rcases le_total ε (norm (sub (y n) (y m))) with h | h
    · exfalso; have := sq_le_sq' (le_of_lt hε) h; grind
    · rcases em (norm (sub (y n) (y m)) = ε) with e | e
      · exfalso; rw [e] at hsq; grind
      · exact ⟨h, e⟩
  obtain ⟨yl, hyl⟩ := hC y hcau
  have hK : K yl := hcl y yl (fun n => (hy n).1) hyl
  refine ⟨yl, hK, fun z hz => le_trans _ _ _ ?_ (hd_le z hz)⟩
  refine le_of_not_lt fun hlt => ?_
  obtain ⟨g, hg, hgd⟩ : ∃ g, 0 < g ∧ g + g = norm (sub x yl) - d := ⟨(norm (sub x yl) - d) * inv (1 + 1),
    half_pos' (by grind), half_add' _⟩
  obtain ⟨N1, hN1⟩ := hyl g hg
  obtain ⟨N2, hN2⟩ := inv_succ_small hg
  have t := norm_sub_le x (y (N1 + N2)) yl
  have := hN1 (N1 + N2) (by omega); have := hN2 (N1 + N2) (by omega); have := (hy (N1 + N2)).2
  grind

end Closest

end Functional

end Minilib
