/-
# Minilib.BanachFixed

**Banach 空間的壓縮映射定理**。**本層零公理**（用到完備性），依賴 `NormedSpace`、`Contraction`。

`V` 是 Banach 空間，`T : V → V` 滿足 `‖Tu − Tv‖ ≤ k‖u − v‖`（`0 ≤ k < 1`）。
- 迭代 `xₙ = Tⁿx₀`：`‖xₙ₊₁ − xₙ‖ ≤ kⁿ d`、`‖xₙ₊ⱼ − xₙ‖ ≤ kⁿ d/(1 − k)`（`d = ‖x₁ − x₀‖`），故為 Cauchy 數列。
- **`banach_fixed_point`**：存在唯一的不動點 `Tx = x`，且迭代收斂到它。
-/

import Minilib.NormedSpace
import Minilib.Contraction

set_option autoImplicit false

namespace Minilib

namespace Functional

open LinearOrderedField Ring CommRing Field Real RealAnalysis Series

namespace NormedVS

variable {V : Type} [NormedVS V]

/-- 迭代 `Tⁿ x₀`。 -/
def iter (T : V → V) (x0 : V) : Nat → V
  | 0 => x0
  | n + 1 => T (iter T x0 n)

variable {T : V → V} {k : Real}

theorem dist_step (hT : ∀ u v, norm (sub (T u) (T v)) ≤ k * norm (sub u v)) (hk0 : 0 ≤ k) (x0 : V) :
    ∀ n, norm (sub (iter T x0 (n + 1)) (iter T x0 n)) ≤ npow k n * norm (sub (iter T x0 1) x0)
  | 0 => by show _ ≤ One.one * _; rw [show (One.one : Real) = 1 from rfl, one_mul]; exact le_refl _
  | n + 1 => by
    have h1 := hT (iter T x0 (n + 1)) (iter T x0 n)
    have h2 := mul_le_mul_left' (dist_step hT hk0 x0 n) hk0
    show norm (sub (T (iter T x0 (n + 1))) (T (iter T x0 n))) ≤ npow k n * k * _
    grind
where
  mul_le_mul_left' {a b c : Real} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
    have := mul_le_mul_right h hc; grind

theorem dist_far (hT : ∀ u v, norm (sub (T u) (T v)) ≤ k * norm (sub u v)) (hk0 : 0 ≤ k) (hk1 : k < 1)
    (x0 : V) (n : Nat) : ∀ j, norm (sub (iter T x0 (n + j)) (iter T x0 n))
      ≤ npow k n * (norm (sub (iter T x0 1) x0) * partialSum (fun i => npow k i) j)
  | 0 => by
    show norm (sub (iter T x0 n) (iter T x0 n)) ≤ _ * (_ * 0)
    rw [sub_self', show norm (zero : V) = 0 from by
      have := norm_smul (0 : Real) (zero : V); rw [smul_zero_eq, abs_of_nonneg (le_refl 0), zero_mul] at this
      exact this]
    grind
  | j + 1 => by
    have ih := dist_far hT hk0 hk1 x0 n j
    have hs := dist_step hT hk0 x0 (n + j)
    have t := norm_sub_le (iter T x0 (n + (j + 1))) (iter T x0 (n + j)) (iter T x0 n)
    rw [show n + (j + 1) = n + j + 1 by omega] at t ⊢
    have e : npow k (n + j) = npow k n * npow k j := Contraction.npow_add k n j
    show _ ≤ npow k n * (norm (sub (iter T x0 1) x0) * (partialSum (fun i => npow k i) j + npow k j))
    rw [e] at hs
    grind

theorem norm_zero' : norm (zero : V) = 0 := by
  have := norm_smul (0 : Real) (zero : V); rw [smul_zero_eq, abs_of_nonneg (le_refl 0), zero_mul] at this
  exact this

/-- **Banach 不動點定理**：完備空間上的壓縮映射有唯一不動點，且迭代收斂到它。 -/
theorem banach_fixed_point (hC : Complete V) (hT : ∀ u v, norm (sub (T u) (T v)) ≤ k * norm (sub u v))
    (hk0 : 0 ≤ k) (hk1 : k < 1) (x0 : V) :
    ∃ x, T x = x ∧ (∀ y, T y = y → y = x) ∧ Tendsto (iter T x0) x := by
  obtain ⟨D, hD⟩ : ∃ D, D = norm (sub (iter T x0 1) x0) * inv (1 - k) := ⟨_, rfl⟩
  have hk1' : 0 < 1 - k := by grind
  have hD0 : 0 ≤ D := by rw [hD]; exact mul_nonneg (norm_nonneg _) (le_of_lt (inv_pos hk1'))
  -- `‖x_{n+j} − xₙ‖ ≤ kⁿ D`
  have hfar : ∀ n j, norm (sub (iter T x0 (n + j)) (iter T x0 n)) ≤ npow k n * D := fun n j => by
    have h1 := dist_far hT hk0 hk1 x0 n j
    have h2 := Contraction.partialSum_geom_le hk0 hk1 j
    have h3 := mul_le_mul_right h2 (norm_nonneg (sub (iter T x0 1) x0))
    have h4 := mul_le_mul_right h3 (npow_nonneg hk0 n)
    rw [hD]; grind
  have hcauchy : Cauchy (iter T x0) := fun ε hε => by
    have hD1 : 0 < D + 1 := by grind
    obtain ⟨N, hN⟩ := npow_tendsto_zero hk0 hk1 (ε * inv (D + 1)) (mul_pos hε (inv_pos hD1))
    refine ⟨N, fun m n hm hn => ?_⟩
    have bound : ∀ a j, N ≤ a → norm (sub (iter T x0 (a + j)) (iter T x0 a)) < ε := fun a j ha => by
      have h1 := hfar a j
      have h2 := hN a ha
      rw [sub_zero, abs_of_nonneg (npow_nonneg hk0 a)] at h2
      have h3 := mul_le_mul_right (le_of_lt h2) hD0
      have e : ε * inv (D + 1) * D < ε := by
        have i := mul_inv_cancel (D + 1) (fun e => hD1.2 e.symm)
        have : ε * inv (D + 1) * D + ε * inv (D + 1) = ε := by
          have : ε * inv (D + 1) * D + ε * inv (D + 1) = ε * ((D + 1) * inv (D + 1)) := by grind
          rw [this, i, mul_one]
        have := mul_pos hε (inv_pos hD1); grind
      grind
    rcases Nat.le_total n m with h | h
    · obtain ⟨j, rfl⟩ : ∃ j, m = n + j := ⟨m - n, by omega⟩; exact bound n j hn
    · obtain ⟨j, rfl⟩ : ∃ j, n = m + j := ⟨n - m, by omega⟩
      rw [norm_sub_comm]; exact bound m j hm
  obtain ⟨L, hL⟩ := hC _ hcauchy
  -- `T L = L`
  have hfix : T L = L := by
    apply eq_of_norm_sub_zero
    refine le_antisymm _ _ (Classical.byContradiction fun h => ?_) (norm_nonneg _)
    have hp : 0 < norm (sub (T L) L) := lt_of_not_ge h
    have h2 : (0 : Real) < 1 + 1 := by grind
    obtain ⟨e, he⟩ : ∃ e, e = norm (sub (T L) L) * inv (1 + 1) := ⟨_, rfl⟩
    have he0 : 0 < e := by rw [he]; exact mul_pos hp (inv_pos h2)
    have hee : e + e = norm (sub (T L) L) := by
      rw [he]; have := mul_inv_cancel (1 + 1 : Real) (fun x => h2.2 x.symm); grind
    obtain ⟨N, hN⟩ := hL e he0
    have a1 := hN N (Nat.le_refl N); have a2 := hN (N + 1) (by omega)
    have t := norm_sub_le (T L) (T (iter T x0 N)) L
    have l := hT L (iter T x0 N)
    rw [norm_sub_comm L (iter T x0 N)] at l
    have hkl := mul_le_mul_right (le_of_lt hk1) (norm_nonneg (sub (iter T x0 N) L))
    have : T (iter T x0 N) = iter T x0 (N + 1) := rfl
    rw [this] at t l
    grind
  refine ⟨L, hfix, fun y hy => ?_, hL⟩
  -- 唯一
  apply eq_of_norm_sub_zero
  have h := hT y L; rw [hy, hfix] at h
  have h0 := norm_nonneg (sub y L)
  refine le_antisymm _ _ (Classical.byContradiction fun hc => ?_) h0
  have hp : 0 < norm (sub y L) := lt_of_not_ge hc
  have := mul_lt_mul_right hk1 hp
  grind

end NormedVS

end Functional

end Minilib
