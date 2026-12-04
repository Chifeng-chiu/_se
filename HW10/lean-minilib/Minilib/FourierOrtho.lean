/-
# Minilib.FourierOrtho

**三角函數系的正交性**（Fourier 分析入門）。**本層零公理**（用到完備性），依賴 `SinSqIntegral`、`IntegralCS`。

在 `[0, 2π]` 上（`k, m, n` 為自然數）：
- `∫ cos(kx) = 0`、`∫ sin(kx) = 0`（`k ≥ 1`）：反導數 `sin(kx)/k`、`−cos(kx)/k`，週期 `2π`。
- **`∫ sin(mx) sin(nx) = 0`**、**`∫ cos(mx) cos(nx) = 0`**（`m ≠ n`）、**`∫ sin(mx) cos(nx) = 0`**；
  **`∫ sin²(nx) = π`**（`n ≥ 1`）（積化和差）。
-/

import Minilib.SinSqIntegral
import Minilib.IntegralCS
import Minilib.Polar

set_option autoImplicit false

namespace Minilib

namespace FTC

open LinearOrderedField Ring CommRing Field Real RealAnalysis Integral Trig

theorem sin_nat_two_pi : ∀ k : Nat, sin (natCast k * (pi + pi)) = 0 ∧ cos (natCast k * (pi + pi)) = 1
  | 0 => by rw [show natCast 0 = (0 : Real) from rfl, zero_mul, sin_zero, cos_zero]; exact ⟨rfl, rfl⟩
  | k + 1 => by
    rw [show natCast (k + 1) * (pi + pi) = natCast k * (pi + pi) + (pi + pi) by
      rw [show natCast (k + 1) = natCast k + (1 : Real) from rfl]; grind, sin_add_two_pi, cos_add_two_pi]
    exact sin_nat_two_pi k

theorem deriv_sin_mul (k x : Real) : HasDerivAt (fun t => sin (k * t)) x (k * cos (k * x)) :=
  deriv_eq_of (deriv_comp (g := sin) (deriv_eq_of (deriv_const_mul k (deriv_id x)) (mul_one k)) (deriv_sin (k * x)))
    (CommRing.mul_comm _ _)

theorem deriv_cos_mul (k x : Real) : HasDerivAt (fun t => cos (k * t)) x (-(k * sin (k * x))) :=
  deriv_eq_of (deriv_comp (g := cos) (deriv_eq_of (deriv_const_mul k (deriv_id x)) (mul_one k)) (deriv_cos (k * x)))
    (by grind)

theorem cont_cos_mul (k : Real) (a b : Real) : ContinuousOn (fun t => cos (k * t)) a b :=
  fun x _ _ => continuousAt_of_deriv (deriv_cos_mul k x)

theorem cont_sin_mul (k : Real) (a b : Real) : ContinuousOn (fun t => sin (k * t)) a b :=
  fun x _ _ => continuousAt_of_deriv (deriv_sin_mul k x)

theorem two_pi_nonneg : 0 ≤ pi + pi := by have := pi_pos; grind

/-- **`∫₀^{2π} cos(kx) = 0`**（`k ≥ 1`）。 -/
theorem integral_cos_nat {k : Nat} (hk : 0 < k) : integral (fun t => cos (natCast k * t)) 0 (pi + pi) = 0 := by
  have hk0 : (0 : Real) < natCast k := natCast_pos k hk
  have ik := mul_inv_cancel (natCast k : Real) (fun e => hk0.2 e.symm)
  rw [ftc2 (F := fun t => inv (natCast k) * sin (natCast k * t)) two_pi_nonneg
    (fun x _ _ => continuousAt_of_deriv (deriv_const_mul _ (deriv_sin_mul _ x)))
    (fun x _ _ => deriv_eq_of (deriv_const_mul _ (deriv_sin_mul _ x)) (by
      rw [← mul_assoc, CommRing.mul_comm (inv _), ik, one_mul])) (cont_cos_mul _ _ _)]
  show inv (natCast k) * sin (natCast k * (pi + pi)) - inv (natCast k) * sin (natCast k * 0) = 0
  rw [(sin_nat_two_pi k).1, mul_zero, mul_zero, sin_zero]; grind

/-- **`∫₀^{2π} sin(kx) = 0`**（任意 `k`）。 -/
theorem integral_sin_nat (k : Nat) : integral (fun t => sin (natCast k * t)) 0 (pi + pi) = 0 := by
  rcases Nat.eq_zero_or_pos k with h | hk
  · subst h
    have := integral_const (0 : Real) 0 (pi + pi)
    rw [show (fun t => sin (natCast 0 * t)) = fun _ => (0 : Real) from funext fun t => by
      rw [show natCast 0 = (0 : Real) from rfl, zero_mul, sin_zero], this, zero_mul]
  · have hk0 : (0 : Real) < natCast k := natCast_pos k hk
    have ik := mul_inv_cancel (natCast k : Real) (fun e => hk0.2 e.symm)
    rw [ftc2 (F := fun t => -(inv (natCast k) * cos (natCast k * t))) two_pi_nonneg
      (fun x _ _ => continuousAt_of_deriv (deriv_neg (deriv_const_mul _ (deriv_cos_mul _ x))))
      (fun x _ _ => deriv_eq_of (deriv_neg (deriv_const_mul _ (deriv_cos_mul _ x))) (by
        rw [show -(inv (natCast k) * -(natCast k * sin (natCast k * x))) = (natCast k * inv (natCast k)) * sin (natCast k * x)
          by grind, ik, one_mul])) (cont_sin_mul _ _ _)]
    show -(inv (natCast k) * cos (natCast k * (pi + pi))) - -(inv (natCast k) * cos (natCast k * 0)) = 0
    rw [(sin_nat_two_pi k).2, mul_zero, cos_zero]; grind

theorem natCast_sub'' {n k : Nat} (h : k ≤ n) : natCast (n - k) = natCast n - (natCast k : Real) := by
  have := natCast_add (n - k) k; rw [show n - k + k = n by omega] at this; grind

/-- `∫ (αf + βg) = α∫f + β∫g`。 -/
theorem integral_lin2 {f g : Real → Real} {a b : Real} (hab : a ≤ b) (hf : ContinuousOn f a b)
    (hg : ContinuousOn g a b) (α β : Real) :
    integral (fun t => α * f t + β * g t) a b = α * integral f a b + β * integral g a b := by
  rw [integral_add hab (continuousOn_const_mul α hf) (continuousOn_const_mul β hg),
    integral_const_mul α hab hf, integral_const_mul β hab hg]

/-- 積化和差：`cos(a−b) ± cos(a+b)`、`sin(a+b) + sin(a−b)`。 -/
theorem prod_to_sum (a b : Real) :
    cos (a - b) - cos (a + b) = (1 + 1) * (sin a * sin b) ∧
    cos (a - b) + cos (a + b) = (1 + 1) * (cos a * cos b) ∧
    sin (a + b) + sin (a - b) = (1 + 1) * (sin a * cos b) := by
  have h1 := sin_add_cos_add a b
  have h2 := sin_add_cos_add a (-b)
  rw [(cos_neg_sin_neg b).1, (cos_neg_sin_neg b).2, show a + -b = a - b by grind] at h2
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- `|m − n|`。 -/
def ndist (m n : Nat) : Nat := if n ≤ m then m - n else n - m

theorem ndist_pos {m n : Nat} (h : m ≠ n) : 0 < ndist m n := by
  unfold ndist; split <;> omega

theorem ndist_self (n : Nat) : ndist n n = 0 := by unfold ndist; simp

theorem cos_ndist (m n : Nat) (t : Real) : cos (natCast m * t - natCast n * t) = cos (natCast (ndist m n) * t) := by
  unfold ndist; split
  · rename_i h; rw [natCast_sub'' h]; congr 1; grind
  · rename_i h; rw [natCast_sub'' (by omega : m ≤ n), ← (cos_neg_sin_neg _).1]; congr 1; grind

theorem sin_ndist (m n : Nat) (t : Real) : ∃ σ : Real, (σ = 1 ∨ σ = -1) ∧
    sin (natCast m * t - natCast n * t) = σ * sin (natCast (ndist m n) * t) := by
  unfold ndist; split
  · rename_i h; exact ⟨1, Or.inl rfl, by rw [natCast_sub'' h, one_mul]; congr 1; grind⟩
  · rename_i h
    exact ⟨-1, Or.inr rfl, by rw [natCast_sub'' (by omega : m ≤ n), show -1 * sin ((natCast n - natCast m) * t)
      = -sin ((natCast n - natCast m) * t) by grind, ← (cos_neg_sin_neg _).2]; congr 1; grind⟩

theorem natCast_add_mul (m n : Nat) (t : Real) : natCast m * t + natCast n * t = natCast (m + n) * t := by
  rw [natCast_add]; grind

/-- **`∫₀^{2π} sin(mx) sin(nx) = 0`**（`m ≠ n`）。 -/
theorem integral_sin_sin {m n : Nat} (hmn : m ≠ n) :
    integral (fun t => sin (natCast m * t) * sin (natCast n * t)) 0 (pi + pi) = 0 := by
  have h2 : (0 : Real) < 1 + 1 := by grind
  have i2 := mul_inv_cancel (1 + 1 : Real) (fun e => h2.2 e.symm)
  have e : (fun t => sin (natCast m * t) * sin (natCast n * t))
      = fun t => inv (1 + 1) * cos (natCast (ndist m n) * t) + (-inv (1 + 1)) * cos (natCast (m + n) * t) :=
    funext fun t => by
      have hp := (prod_to_sum (natCast m * t) (natCast n * t)).1
      rw [cos_ndist, natCast_add_mul] at hp
      have hq : sin (natCast m * t) * sin (natCast n * t)
          = inv (1 + 1) * ((1 + 1) * (sin (natCast m * t) * sin (natCast n * t))) := by
        rw [← mul_assoc, CommRing.mul_comm (inv _), i2, one_mul]
      rw [← hp] at hq; rw [hq]; grind
  rw [e, integral_lin2 two_pi_nonneg (cont_cos_mul _ _ _) (cont_cos_mul _ _ _),
    integral_cos_nat (ndist_pos hmn), integral_cos_nat (by omega : 0 < m + n)]
  grind

theorem half_mul (x : Real) : x = inv (1 + 1) * ((1 + 1) * x) := by
  have h2 : (0 : Real) < 1 + 1 := by grind
  rw [← mul_assoc, CommRing.mul_comm (inv _), mul_inv_cancel _ (fun e => h2.2 e.symm), one_mul]

/-- **`∫₀^{2π} cos(mx) cos(nx) = 0`**（`m ≠ n`）。 -/
theorem integral_cos_cos {m n : Nat} (hmn : m ≠ n) :
    integral (fun t => cos (natCast m * t) * cos (natCast n * t)) 0 (pi + pi) = 0 := by
  have e : (fun t => cos (natCast m * t) * cos (natCast n * t))
      = fun t => inv (1 + 1) * cos (natCast (ndist m n) * t) + inv (1 + 1) * cos (natCast (m + n) * t) :=
    funext fun t => by
      have hp := (prod_to_sum (natCast m * t) (natCast n * t)).2.1
      rw [cos_ndist, natCast_add_mul] at hp
      have hq := half_mul (cos (natCast m * t) * cos (natCast n * t))
      rw [← hp] at hq; rw [hq]; grind
  rw [e, integral_lin2 two_pi_nonneg (cont_cos_mul _ _ _) (cont_cos_mul _ _ _),
    integral_cos_nat (ndist_pos hmn), integral_cos_nat (by omega : 0 < m + n)]
  grind

/-- **`∫₀^{2π} sin(mx) cos(nx) = 0`**（任意 `m, n`）。 -/
theorem integral_sin_cos (m n : Nat) :
    integral (fun t => sin (natCast m * t) * cos (natCast n * t)) 0 (pi + pi) = 0 := by
  rcases Nat.le_total n m with h | h
  · have e : (fun t => sin (natCast m * t) * cos (natCast n * t))
        = fun t => inv (1 + 1) * sin (natCast (m + n) * t) + inv (1 + 1) * sin (natCast (m - n) * t) :=
      funext fun t => by
        have hp := (prod_to_sum (natCast m * t) (natCast n * t)).2.2
        rw [natCast_add_mul, show natCast m * t - natCast n * t = natCast (m - n) * t by
          rw [natCast_sub'' h]; grind] at hp
        have hq := half_mul (sin (natCast m * t) * cos (natCast n * t))
        rw [← hp] at hq; rw [hq]; grind
    rw [e, integral_lin2 two_pi_nonneg (cont_sin_mul _ _ _) (cont_sin_mul _ _ _), integral_sin_nat, integral_sin_nat]
    grind
  · have e : (fun t => sin (natCast m * t) * cos (natCast n * t))
        = fun t => inv (1 + 1) * sin (natCast (m + n) * t) + (-inv (1 + 1)) * sin (natCast (n - m) * t) :=
      funext fun t => by
        have hp := (prod_to_sum (natCast m * t) (natCast n * t)).2.2
        rw [natCast_add_mul, show natCast m * t - natCast n * t = -(natCast (n - m) * t) by
          rw [natCast_sub'' h]; grind, (cos_neg_sin_neg _).2] at hp
        have hq := half_mul (sin (natCast m * t) * cos (natCast n * t))
        rw [← hp] at hq; rw [hq]; grind
    rw [e, integral_lin2 two_pi_nonneg (cont_sin_mul _ _ _) (cont_sin_mul _ _ _), integral_sin_nat, integral_sin_nat]
    grind

/-- **`∫₀^{2π} sin²(nx) = π`**（`n ≥ 1`）。 -/
theorem integral_sin_sq_nat {n : Nat} (hn : 0 < n) :
    integral (fun t => sin (natCast n * t) * sin (natCast n * t)) 0 (pi + pi) = pi := by
  have e : (fun t => sin (natCast n * t) * sin (natCast n * t))
      = fun t => inv (1 + 1) * cos (natCast 0 * t) + (-inv (1 + 1)) * cos (natCast (n + n) * t) :=
    funext fun t => by
      have hp := (prod_to_sum (natCast n * t) (natCast n * t)).1
      rw [natCast_add_mul, show natCast n * t - natCast n * t = natCast 0 * t by
        rw [show natCast 0 = (0 : Real) from rfl]; grind] at hp
      have hq := half_mul (sin (natCast n * t) * sin (natCast n * t))
      rw [← hp] at hq; rw [hq]; grind
  have h0 : integral (fun t => cos (natCast 0 * t)) 0 (pi + pi) = pi + pi := by
    rw [show (fun t => cos (natCast 0 * t)) = fun _ => (1 : Real) from funext fun t => by
      rw [show natCast 0 = (0 : Real) from rfl, zero_mul, cos_zero], integral_const]; grind
  rw [e, integral_lin2 two_pi_nonneg (cont_cos_mul _ _ _) (cont_cos_mul _ _ _), h0,
    integral_cos_nat (by omega : 0 < n + n)]
  have := half_mul pi; grind

end FTC

end Minilib
