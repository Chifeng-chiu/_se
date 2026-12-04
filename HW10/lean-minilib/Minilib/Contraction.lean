/-
# Minilib.Contraction

**壓縮映射定理**（Banach，實數版）。**本層零公理**。

`|f x − f y| ≤ k·|x − y|`（`0 ≤ k < 1`）⇒ `f` 有唯一不動點，且從任意起點迭代都收斂到它。
證明：相鄰兩項的差 `≤ kⁿ·d`，用有限幾何和得 `|uₙ₊ⱼ − uₙ| ≤ kⁿ·d/(1 − k)`，
由 `kⁿ → 0` 得 Cauchy 數列，再用 Cauchy 判準取極限。
-/

import Minilib.Series

set_option autoImplicit false

namespace Minilib

namespace Contraction

open LinearOrderedField Ring CommRing Field Real RealAnalysis Series

/-- 迭代 `u₀ = x₀`、`uₙ₊₁ = f(uₙ)`。 -/
noncomputable def iter (f : Real → Real) (x0 : Real) : Nat → Real
  | 0 => x0
  | n + 1 => f (iter f x0 n)

/-- `xᵐ⁺ⁿ = xᵐ·xⁿ`（實數）。 -/
theorem npow_add (x : Real) (m n : Nat) : npow x (m + n) = npow x m * npow x n := by
  induction n with
  | zero => show npow x m = npow x m * One.one; exact (mul_one _).symm
  | succ n ih =>
    show npow x (m + n) * x = npow x m * (npow x n * x)
    rw [ih, mul_assoc]

variable {f : Real → Real} {k : Real}

/-- 相鄰兩項的差：`|uₙ₊₁ − uₙ| ≤ kⁿ·|u₁ − u₀|`。 -/
theorem iter_step (hk0 : 0 ≤ k)
    (hlip : ∀ x y, abs (f x - f y) ≤ k * abs (x - y)) (x0 : Real) (n : Nat) :
    abs (iter f x0 (n + 1) - iter f x0 n) ≤ npow k n * abs (iter f x0 1 - iter f x0 0) := by
  induction n with
  | zero => show _ ≤ One.one * _; rw [show (One.one : Real) = 1 from rfl, one_mul]; exact le_refl _
  | succ n ih =>
    refine le_trans _ _ _ (hlip _ _) ?_
    have h := mul_le_mul_left ih k hk0
    refine le_trans _ _ _ h (le_of_eq ?_)
    rw [npow_succ]; grind

/-- `|uₙ₊ⱼ − uₙ| ≤ kⁿ·d·(1 + k + ⋯ + kʲ⁻¹)`。 -/
theorem iter_dist (hk0 : 0 ≤ k)
    (hlip : ∀ x y, abs (f x - f y) ≤ k * abs (x - y)) (x0 : Real) (n j : Nat) :
    abs (iter f x0 (n + j) - iter f x0 n)
      ≤ npow k n * abs (iter f x0 1 - iter f x0 0) * partialSum (fun i => npow k i) j := by
  induction j with
  | zero => show abs (iter f x0 n - iter f x0 n) ≤ _ * 0; grind [abs]
  | succ j ih =>
    show abs (iter f x0 (n + j + 1) - iter f x0 n) ≤ _
    have h := abs_triangle (iter f x0 (n + j + 1) - iter f x0 (n + j)) (iter f x0 (n + j) - iter f x0 n)
    rw [show (iter f x0 (n + j + 1) - iter f x0 (n + j)) + (iter f x0 (n + j) - iter f x0 n)
      = iter f x0 (n + j + 1) - iter f x0 n by grind] at h
    have := iter_step hk0 hlip x0 (n + j)
    show _ ≤ npow k n * abs (iter f x0 1 - iter f x0 0)
      * (partialSum (fun i => npow k i) j + npow k j)
    rw [npow_add] at this; grind

/-- `1 + k + ⋯ + kʲ⁻¹ ≤ 1/(1 − k)`。 -/
theorem partialSum_geom_le (hk0 : 0 ≤ k) (hk1 : k < 1) (j : Nat) :
    partialSum (fun i => npow k i) j ≤ inv (1 - k) := by
  have hpos : 0 < 1 - k := sub_pos hk1
  have h := partialSum_geom k j
  have hle : partialSum (fun i => npow k i) j * (1 - k) ≤ 1 := by
    rw [h]; exact sub_le_self (npow_nonneg hk0 j)
  have := mul_le_mul_right hle (le_of_lt (inv_pos hpos))
  have := mul_inv_cancel _ (Ne.symm hpos.right)
  grind

/-- **壓縮映射定理（存在性）**：從任意 `x₀` 出發的迭代收斂到某個 `L`，且 `f(L) = L`。 -/
theorem contraction_fixed (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hlip : ∀ x y, abs (f x - f y) ≤ k * abs (x - y)) (x0 : Real) :
    ∃ L, SeqTendsTo (iter f x0) L ∧ f L = L := by
  let C := abs (iter f x0 1 - iter f x0 0) * inv (1 - k)
  have hC : 0 ≤ C := mul_nonneg (abs_nonneg _) (le_of_lt (inv_pos (sub_pos hk1)))
  -- `|uₙ₊ⱼ − uₙ| ≤ kⁿ·C`
  have hbound : ∀ n j, abs (iter f x0 (n + j) - iter f x0 n) ≤ npow k n * C := fun n j => by
    refine le_trans _ _ _ (iter_dist hk0 hlip x0 n j) ?_
    rw [show npow k n * C = npow k n * abs (iter f x0 1 - iter f x0 0) * inv (1 - k) from
      (mul_assoc _ _ _).symm]
    exact mul_le_mul_left (partialSum_geom_le hk0 hk1 j) _
      (mul_nonneg (npow_nonneg hk0 n) (abs_nonneg _))
  -- Cauchy
  have hcauchy : IsCauchy (iter f x0) := by
    intro ε hε
    have hC1 : 0 < C + 1 := lt_of_le_of_lt hC (lt_add_one C)
    obtain ⟨N, hN⟩ := npow_tendsto_zero hk0 hk1 (half ε / (C + 1)) (div_pos (half_pos hε) hC1)
    have hkN : npow k N < half ε / (C + 1) := by
      have := hN N (Nat.le_refl N); have := npow_nonneg hk0 N; grind [abs]
    have hsmall : npow k N * C < half ε := by
      have := mul_le_mul_left (le_of_lt (lt_add_one C)) (npow k N) (npow_nonneg hk0 N)
      have := mul_lt_mul_right hkN hC1
      have := div_mul_cancel (half ε) _ (Ne.symm hC1.right)
      grind
    have hnear : ∀ m, N ≤ m → abs (iter f x0 m - iter f x0 N) < half ε := fun m hm => by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
      exact lt_of_le_of_lt (hbound N j) hsmall
    refine ⟨N, fun m n hm hn => ?_⟩
    have := hnear m hm
    have := hnear n hn
    have := half_add ε
    grind [abs]
  obtain ⟨L, hL⟩ := tendsTo_of_cauchy hcauchy
  refine ⟨L, hL, ?_⟩
  -- `f(uₙ) = uₙ₊₁ → L`，而 `f(uₙ) → f(L)`（`f` 是 Lipschitz）
  have hfL : SeqTendsTo (fun n => f (iter f x0 n)) (f L) := by
    intro ε hε
    obtain ⟨N, hN⟩ := hL ε hε
    refine ⟨N, fun n hn => ?_⟩
    have := hlip (iter f x0 n) L
    have := mul_le_mul_right (le_of_lt hk1) (abs_nonneg (iter f x0 n - L))
    have := hN n hn
    grind
  exact seq_unique hfL (seq_shift hL)

/-- **壓縮映射定理（唯一性）**：不動點至多一個。 -/
theorem contraction_unique (hk1 : k < 1) (hlip : ∀ x y, abs (f x - f y) ≤ k * abs (x - y))
    {p q : Real} (hp : f p = p) (hq : f q = q) : p = q := by
  refine by_contra fun hne => ?_
  have hpos : 0 < abs (p - q) := abs_pos_of_ne (fun h => hne (sub_eq_zero h))
  have h1 := hlip p q
  rw [hp, hq] at h1
  have := mul_lt_mul_right hk1 hpos
  grind

end Contraction

end Minilib
