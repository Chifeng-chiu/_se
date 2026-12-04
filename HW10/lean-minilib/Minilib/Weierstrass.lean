/-
# Minilib.Weierstrass

**Weierstrass 逼近定理**（Bernstein 多項式）。**本層零公理**（用到完備性），依賴 `DiscreteProb`、`IntegralAbs`。

`[0, 1]` 上的連續函數 `f` 可以被多項式一致逼近：

`Bₙf(x) = Σ_{k≤n} f(k/n)·C(n,k)xᵏ(1 − x)ⁿ⁻ᵏ`（二項分布 `B(n, x)` 下 `f(k/n)` 的期望值）。

證明（Bernstein 的機率論證）：`|Bₙf(x) − f(x)| ≤ Σ |f(k/n) − f(x)|·pₖ`；`|k/n − x| < δ` 時用一致連續，
否則 `|f(k/n) − f(x)| ≤ 2M ≤ 2M(k/n − x)²/δ²`，而 `Σ (k/n − x)² pₖ = x(1 − x)/n ≤ 1/n`（二項分布的變異數）。

- **`weierstrass`**：`∀ ε > 0, ∃ n, ∀ x ∈ [0, 1], |Bₙf(x) − f(x)| < ε`。
-/

import Minilib.DiscreteProb
import Minilib.IntegralAbs

set_option autoImplicit false

namespace Minilib

namespace Stats

open Ring CommRing Field LinearOrderedField Real Binomial RealAnalysis Integral

/-- Bernstein 多項式。 -/
noncomputable def bernstein (f : Real → Real) (n : Nat) (x : Real) : Real :=
  sumRange (fun k => f (natCast k * inv (natCast n)) * binomPmf n x k) (n + 1)

theorem sumRange_le_on {f g : Nat → Real} {n : Nat} (h : ∀ k, k < n → f k ≤ g k) : sumRange f n ≤ sumRange g n := by
  induction n with
  | zero => exact le_refl _
  | succ n ih => exact add_le_add (ih fun k hk => h k (by omega)) (h n (by omega))

theorem abs_sumRange_le (g : Nat → Real) (n : Nat) : abs (sumRange g n) ≤ sumRange (fun k => abs (g k)) n := by
  induction n with
  | zero => show abs (0 : Real) ≤ 0; rw [abs_of_nonneg (le_refl _)]; exact le_refl _
  | succ n ih => exact le_trans _ _ _ (abs_triangle _ _) (add_le_add ih (le_refl _))

/-- `Σ (k/n − x)² pₖ = x(1 − x)/n`。 -/
theorem bern_var (n : Nat) (hn : 0 < (natCast n : Real)) (x : Real) :
    sumRange (fun k => (natCast k * inv (natCast n) - x) * (natCast k * inv (natCast n) - x) * binomPmf n x k) (n + 1)
      = x * (1 - x) * inv (natCast n) := by
  have i1 := mul_inv_cancel (natCast n : Real) (fun e => hn.2 e.symm)
  have e : ∀ k, (natCast k * inv (natCast n) - x) * (natCast k * inv (natCast n) - x) * binomPmf n x k
      = (inv (natCast n) * inv (natCast n)) * ((natCast k - natCast n * x) * (natCast k - natCast n * x) * binomPmf n x k) :=
    fun k => by
      have : natCast k * inv (natCast n) - x = (natCast k - natCast n * x) * inv (natCast n) := by
        rw [show (natCast k - natCast n * x) * inv (natCast n) = natCast k * inv (natCast n) - x * (natCast n * inv (natCast n)) by grind,
          i1, mul_one]
      rw [this]; grind
  rw [sumRange_congr (fun k _ => e k), ← mul_sumRange, binom_var]
  rw [show inv (natCast n) * inv (natCast n) * (natCast n * x * (1 - x)) = x * (1 - x) * inv (natCast n) * (natCast n * inv (natCast n)) by grind,
    i1, mul_one]

/-- **Weierstrass 逼近定理**。 -/
theorem weierstrass {f : Real → Real} (hf : ContinuousOn f 0 1) {ε : Real} (hε : 0 < ε) :
    ∃ n : Nat, ∀ x, 0 ≤ x → x ≤ 1 → abs (bernstein f n x - f x) < ε := by
  have h01 : (0 : Real) ≤ 1 := le_of_lt zero_lt_one
  obtain ⟨M, hM⟩ := continuousOn_bddAbove h01 (continuousOn_abs hf)
  have hM0 : 0 ≤ M := le_trans _ _ _ (abs_nonneg _) (hM 0 (le_refl _) h01)
  have h2 : (0 : Real) < 1 + 1 := by grind
  obtain ⟨e2, he2, hee⟩ : ∃ e2, 0 < e2 ∧ e2 + e2 = ε := ⟨ε * inv (1 + 1), mul_pos hε (inv_pos h2), by
    have := mul_inv_cancel (1 + 1 : Real) (fun e => h2.2 e.symm); grind⟩
  obtain ⟨δ, hδ, hδc⟩ := heine_cantor h01 hf e2 he2
  have hδ2 : 0 < δ * δ := mul_pos hδ hδ
  have iδ := mul_inv_cancel (δ * δ) (fun e => hδ2.2 e.symm)
  -- 取 `n` 使 `2M/(nδ²) < ε/2`
  obtain ⟨n, hn⟩ := archimedean ((1 + 1) * M * inv (δ * δ) * inv e2)
  have hA : 0 ≤ (1 + 1) * M * inv (δ * δ) * inv e2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt h2) hM0) (le_of_lt (inv_pos hδ2))) (le_of_lt (inv_pos he2))
  have hn0 : 0 < (natCast n : Real) := lt_of_le_of_lt hA hn
  have in1 := mul_inv_cancel (natCast n : Real) (fun e => hn0.2 e.symm)
  have ie2 := mul_inv_cancel e2 (fun e => he2.2 e.symm)
  refine ⟨n, fun x hx0 hx1 => ?_⟩
  have hp0 : ∀ k, 0 ≤ binomPmf n x k := binomPmf_nonneg hx0 hx1 n
  have hsum := binomPmf_sum n x
  -- 逐項估計
  have pt : ∀ k, k < n + 1 → abs ((f (natCast k * inv (natCast n)) - f x) * binomPmf n x k)
      ≤ e2 * binomPmf n x k + ((1 + 1) * M * inv (δ * δ)) *
        ((natCast k * inv (natCast n) - x) * (natCast k * inv (natCast n) - x) * binomPmf n x k) := fun k hk => by
    have hkn : (natCast k : Real) ≤ natCast n := by
      have := natCast_add k (n - k); rw [show k + (n - k) = n by omega] at this
      rw [this]; have := natCast_nonneg (n - k); grind
    have hk0 : 0 ≤ natCast k * inv (natCast n) := mul_nonneg (natCast_nonneg k) (le_of_lt (inv_pos hn0))
    have hk1 : natCast k * inv (natCast n) ≤ 1 := by
      have := mul_le_mul_right hkn (le_of_lt (inv_pos hn0)); grind
    rw [LinearOrderedField.abs_mul, abs_of_nonneg (hp0 k)]
    obtain ⟨y, hy⟩ : ∃ y, y = natCast k * inv (natCast n) := ⟨_, rfl⟩
    rw [← hy] at hk0 hk1 ⊢
    have sq0 := sq_nonneg (y - x)
    have hq : 0 ≤ (1 + 1) * M * inv (δ * δ) * ((y - x) * (y - x)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt h2) hM0) (le_of_lt (inv_pos hδ2))) sq0
    have key : abs (f y - f x) ≤ e2 + (1 + 1) * M * inv (δ * δ) * ((y - x) * (y - x)) := by
      by_cases h : abs (y - x) < δ
      · have := hδc y x hk0 hk1 hx0 hx1 h; grind
      · have h : δ ≤ abs (y - x) := le_of_not_lt h
        -- `(y − x)² ≥ δ²`
        have hsq : δ * δ ≤ (y - x) * (y - x) := by
          have a1 := mul_le_mul_right h (le_of_lt hδ)
          have a2 := mul_le_mul_right h (abs_nonneg (y - x))
          rw [← LinearOrderedField.abs_mul, abs_of_nonneg sq0] at a2; grind
        have m1 := mul_le_mul_right hsq (mul_nonneg (mul_nonneg (le_of_lt h2) hM0) (le_of_lt (inv_pos hδ2)))
        have e3 : δ * δ * ((1 + 1) * M * inv (δ * δ)) = (1 + 1) * M := by
          rw [show δ * δ * ((1 + 1) * M * inv (δ * δ)) = (1 + 1) * M * (δ * δ * inv (δ * δ)) by grind, iδ, mul_one]
        have t := abs_triangle (f y) (-f x); rw [abs_neg] at t
        have := hM y hk0 hk1; have := hM x hx0 hx1
        grind
    have := mul_le_mul_right key (hp0 k)
    grind
  have hB : sumRange (fun k => (f (natCast k * inv (natCast n)) - f x) * binomPmf n x k) (n + 1) = bernstein f n x - f x := by
    rw [sumRange_congr (g := fun k => f (natCast k * inv (natCast n)) * binomPmf n x k + (-f x) * binomPmf n x k)
      (fun k _ => by grind), sumRange_add, ← mul_sumRange, hsum]
    unfold bernstein; grind
  rw [← hB]
  have s1 := le_trans _ _ _ (abs_sumRange_le _ _) (sumRange_le_on pt)
  rw [sumRange_add, ← mul_sumRange, ← mul_sumRange, hsum, bern_var n hn0 x] at s1
  -- `x(1 − x) ≤ 1`
  have hx : x * (1 - x) ≤ 1 := by have := mul_le_mul_right hx1 (show 0 ≤ 1 - x by grind); grind
  have m2 := mul_le_mul_right hx (le_of_lt (inv_pos hn0))
  have m3 := mul_le_mul_right m2 (mul_nonneg (mul_nonneg (le_of_lt h2) hM0) (le_of_lt (inv_pos hδ2)))
  -- `2M/(δ² n) < e2`
  have m4 := mul_lt_mul_left hn he2
  have e5 : e2 * ((1 + 1) * M * inv (δ * δ) * inv e2) = (1 + 1) * M * inv (δ * δ) := by
    rw [show e2 * ((1 + 1) * M * inv (δ * δ) * inv e2) = (1 + 1) * M * inv (δ * δ) * (e2 * inv e2) by grind, ie2, mul_one]
  rw [e5] at m4
  have m5 := mul_lt_mul_right m4 (inv_pos hn0)
  rw [show e2 * natCast n * inv (natCast n) = e2 * (natCast n * inv (natCast n)) by grind, in1, mul_one] at m5
  grind

end Stats

end Minilib
