/-
# Minilib.Exp

指數函數的微分理論與一階線性 ODE。**本層零公理**，只依賴 `Series`（`exp x = Σ xⁿ/n!` 的定義與收斂）。

- 逐項導數 `(xⁿ⁺¹/(n+1)!)' = xⁿ/n!`（`deriv_expTerm`）與部分和的導數（`deriv_partialSum_expTerm`）。
- 部分和的一致界：`|c| ≤ B` ⇒ `|Pₙ(c)| ≤ exp B`。
- **Taylor 估計**：對部分和沿 `t ↦ x + t·h` 用二階 Taylor 定理，再讓 `n → ∞`，得
  `|exp(x + h) − exp x − exp x·h| ≤ exp(|x| + 1)·h²`（`exp_quadratic_bound`）。
- **二次誤差 ⇒ 可微**（`deriv_of_quadratic_bound`），因此 **`exp' = exp`**（`deriv_exp`）。
- **ODE 唯一性**（v0.89）：`f' = k·f` ⇒ `f(x) = f(0)·exp(k·x)`（`ode_solution`；看 `f·exp(−k·x)` 的導數為零）。
  由此得 **加法公式** `exp(x + y) = exp x · exp y`、`exp(−x) = 1/exp x`、**`exp > 0`**、**嚴格遞增**。

不必建立一般的冪級數逐項微分理論：只用到二階 Taylor 定理與「極限保持 `≤`」。
-/

import Minilib.Series
import Minilib.RealAnalysis

set_option autoImplicit false

namespace Minilib

namespace Exp

open LinearOrderedField Ring CommRing Field Real RealAnalysis Series

/-- 每一項的導數：`(xⁿ⁺¹/(n+1)!)' = xⁿ/n!`。 -/
theorem deriv_expTerm (n : Nat) (c : Real) :
    HasDerivAt (fun t => expTerm t (n + 1)) c (expTerm c n) := by
  induction n with
  | zero =>
    have h := deriv_mul (deriv_mul (deriv_const (1 : Real) c) (deriv_id c))
      (deriv_const (inv (natCast 0 + 1)) c)
    refine deriv_eq_of h ?_
    show (0 * c + 1 * 1) * inv (natCast 0 + 1) + 1 * c * 0 = (1 : Real)
    rw [show natCast 0 = (0 : Real) from rfl, zero_add, inv_one]
    grind
  | succ n ih =>
    have h := deriv_mul (deriv_mul ih (deriv_id c)) (deriv_const (inv (natCast (n + 1) + 1)) c)
    refine deriv_eq_of h ?_
    -- `tₙ·c = tₙ₊₁·(n + 1)`，所以 `tₙ·c + tₙ₊₁ = tₙ₊₁·(n + 2)`
    have h1 := Field.inv_mul_cancel _ (Ne.symm (natCast_succ_pos n).right)
    have h2 := Field.mul_inv_cancel _ (Ne.symm (natCast_succ_pos (n + 1)).right)
    have e1 : expTerm c (n + 1) = expTerm c n * c * inv (natCast n + 1) := rfl
    have e2 : natCast (n + 1) = natCast n + 1 := rfl
    show (expTerm c n * c + expTerm c (n + 1) * 1) * inv (natCast (n + 1) + 1)
        + expTerm c (n + 1) * c * 0 = expTerm c (n + 1)
    grind

/-- 部分和的導數：`(Σ_{k<n+1} xᵏ/k!)' = Σ_{k<n} xᵏ/k!`。 -/
theorem deriv_partialSum_expTerm (n : Nat) (c : Real) :
    HasDerivAt (fun t => partialSum (expTerm t) (n + 1)) c (partialSum (expTerm c) n) := by
  induction n with
  | zero =>
    refine deriv_eq_of (deriv_add (deriv_const 0 c) (deriv_const 1 c)) ?_
    show (0 : Real) + 0 = 0; rw [add_zero]
  | succ n ih =>
    exact deriv_add ih (deriv_expTerm n c)


/-! ## 部分和的一致界 -/

/-- `0 ≤ a ≤ b` ⇒ `aⁿ/n! ≤ bⁿ/n!`。 -/
theorem expTerm_mono {a b : Real} (ha : 0 ≤ a) (hab : a ≤ b) (n : Nat) :
    expTerm a n ≤ expTerm b n := by
  induction n with
  | zero => exact le_refl _
  | succ n ih =>
    show expTerm a n * a * inv (natCast n + 1) ≤ expTerm b n * b * inv (natCast n + 1)
    refine mul_le_mul_right ?_ (le_of_lt (inv_pos (natCast_succ_pos n)))
    exact le_trans _ _ _ (mul_le_mul_right ih ha)
      (mul_le_mul_left hab _ (le_trans _ _ _ (expTerm_nonneg ha n) ih))

/-- 部分和的三角不等式。 -/
theorem abs_partialSum_le (u : Nat → Real) (n : Nat) :
    abs (partialSum u n) ≤ partialSum (fun k => abs (u k)) n := by
  induction n with
  | zero => show abs (0 : Real) ≤ 0; rw [abs_of_nonneg (le_refl 0)]; exact le_refl _
  | succ n ih => exact le_trans _ _ _ (abs_triangle _ _) (add_le_add ih (le_refl _))

/-- 逐項 `≤` ⇒ 部分和 `≤`。 -/
theorem partialSum_le {u v : Nat → Real} (h : ∀ k, u k ≤ v k) (n : Nat) :
    partialSum u n ≤ partialSum v n := by
  induction n with
  | zero => exact le_refl _
  | succ n ih => exact add_le_add ih (h n)

/-- `|c| ≤ B` ⇒ `|Σ_{k<n} cᵏ/k!| ≤ exp B`（與 `n` 無關的界）。 -/
theorem abs_partialSum_expTerm_le {c B : Real} (hB : abs c ≤ B) (n : Nat) :
    abs (partialSum (expTerm c) n) ≤ exp B := by
  have hB0 : 0 ≤ B := le_trans _ _ _ (abs_nonneg c) hB
  refine le_trans _ _ _ (abs_partialSum_le _ n) ?_
  refine le_trans _ _ _ (partialSum_le (fun k => ?_) n)
    (le_lim_of_mono (partialSum_mono (expTerm_nonneg hB0)) (hasSum_exp B) n)
  rw [abs_expTerm]
  exact expTerm_mono (abs_nonneg c) hB k

/-! ## Taylor 估計 -/

/-- 對部分和用二階 Taylor 定理（沿 `t ↦ x + t·h`，`t ∈ [0, 1]`）：
    `|2(Pₙ₊₂(x + h) − Pₙ₊₂(x) − Pₙ₊₁(x)·h)| ≤ exp(|x| + 1)·h²`（`|h| ≤ 1`）。 -/
theorem taylor_partialSum (x h : Real) (hh : abs h ≤ 1) (N : Nat) :
    abs (2 * (partialSum (expTerm (x + h)) (N + 2) - partialSum (expTerm x) (N + 2)
      - partialSum (expTerm x) (N + 1) * h)) ≤ exp (abs x + 1) * (h * h) := by
  have hg : ∀ t, HasDerivAt (fun t => x + t * h) t h := fun t => by
    refine deriv_eq_of (deriv_add (deriv_const x t) (deriv_mul (deriv_id t) (deriv_const h t))) ?_
    show (0 : Real) + (1 * h + t * 0) = h
    rw [mul_zero, add_zero, one_mul, zero_add]
  have hQ : ∀ t, 0 ≤ t → t ≤ 1 → HasDerivAt (fun t => partialSum (expTerm (x + t * h)) (N + 2)) t
      ((fun t => partialSum (expTerm (x + t * h)) (N + 1) * h) t) := fun t _ _ =>
    deriv_comp (g := fun y => partialSum (expTerm y) (N + 2)) (hg t)
      (deriv_partialSum_expTerm (N + 1) _)
  have hQ2 : ∀ t, 0 ≤ t → t ≤ 1 → HasDerivAt (fun t => partialSum (expTerm (x + t * h)) (N + 1) * h) t
      ((fun t => partialSum (expTerm (x + t * h)) N * h * h) t) := fun t _ _ => by
    have h1 := deriv_comp (g := fun y => partialSum (expTerm y) (N + 1)) (hg t)
      (deriv_partialSum_expTerm N _)
    refine deriv_eq_of (deriv_mul h1 (deriv_const h t)) ?_
    show partialSum (expTerm (x + t * h)) N * h * h + _ * 0 = _
    rw [mul_zero, add_zero]
  obtain ⟨ξ, hξ0, hξ1, hT⟩ := taylor2 zero_lt_one hQ hQ2
  simp only [one_mul, zero_mul, add_zero, sub_zero, mul_one] at hT
  rw [hT, abs_mul, abs_mul, mul_assoc,
    show abs h * abs h = h * h by rw [← abs_mul]; exact abs_of_nonneg (sq_nonneg h)]
  refine mul_le_mul_right (abs_partialSum_expTerm_le ?_ N) (sq_nonneg h)
  refine le_trans _ _ _ (abs_triangle _ _) (add_le_add (le_refl _) ?_)
  rw [abs_mul, abs_of_nonneg (le_of_lt hξ0)]
  have := mul_le_mul_right (le_of_lt hξ1) (abs_nonneg h)
  rw [one_mul] at this
  exact le_trans _ _ _ this hh


/-! ## `exp' = exp` -/

/-- **二次誤差 ⇒ 可微**：`|f(x + h) − f(x) − L·h| ≤ C·h²`（`|h| ≤ 1`）⇒ `f'(x) = L`。 -/
theorem deriv_of_quadratic_bound {f : Real → Real} {x L C : Real} (hC : 0 ≤ C)
    (hb : ∀ h, abs h ≤ 1 → abs (f (x + h) - f x - L * h) ≤ C * (h * h)) :
    HasDerivAt f x L := by
  intro ε hε
  have hC1 : 0 < C + 1 := lt_of_le_of_lt hC (lt_add_one C)
  refine ⟨min 1 (ε * inv (C + 1)), lt_min zero_lt_one (mul_pos hε (inv_pos hC1)), ?_⟩
  intro y hy hδ
  have hδ1 : abs (y - x) < 1 := lt_of_lt_of_le hδ (min_le_left _ _)
  have hδ2 : abs (y - x) < ε * inv (C + 1) := lt_of_lt_of_le hδ (min_le_right _ _)
  have hne : y - x ≠ 0 := fun h => hy (sub_eq_zero h)
  have hpos : 0 < abs (y - x) := abs_pos_of_ne hne
  have hbound := hb (y - x) (le_of_lt hδ1)
  rw [show x + (y - x) = y by rw [add_comm, sub_add_cancel]] at hbound
  have e : (f y - f x) / (y - x) - L = (f y - f x - L * (y - x)) * inv (y - x) := by
    rw [div_eq_mul_inv]
    show _ = (f y - f x + -(L * (y - x))) * inv (y - x)
    rw [right_distrib, neg_mul, mul_assoc L, Field.mul_inv_cancel _ hne, mul_one]; rfl
  show abs ((f y - f x) / (y - x) - L) < ε
  rw [e, abs_mul, abs_inv hne]
  -- `|N|·|h|⁻¹ ≤ C·|h| ≤ (C + 1)·|h| < ε`
  have hhh : (y - x) * (y - x) = abs (y - x) * abs (y - x) := by
    rw [← abs_mul, abs_of_nonneg (sq_nonneg _)]
  rw [hhh, ← mul_assoc] at hbound
  have h1 := mul_le_mul_right hbound (le_of_lt (inv_pos hpos))
  rw [mul_assoc (C * abs (y - x)), Field.mul_inv_cancel _ (Ne.symm hpos.right), mul_one] at h1
  refine lt_of_le_of_lt h1 (lt_of_le_of_lt
    (mul_le_mul_right (le_of_lt (lt_add_one C)) (le_of_lt hpos)) ?_)
  have h2 := mul_lt_mul_left hδ2 hC1
  rwa [CommRing.mul_comm ε, ← mul_assoc, Field.mul_inv_cancel _ (Ne.symm hC1.right), one_mul]
    at h2

/-- `exp` 的二次估計：`|exp(x + h) − exp x − exp x·h| ≤ exp(|x| + 1)·h²`（`|h| ≤ 1`）。 -/
theorem exp_quadratic_bound (x h : Real) (hh : abs h ≤ 1) :
    abs (exp (x + h) - exp x - exp x * h) ≤ exp (abs x + 1) * (h * h) := by
  let A := fun N => partialSum (expTerm (x + h)) (N + 2)
  let B := fun N => partialSum (expTerm x) (N + 2)
  let C := fun N => partialSum (expTerm x) (N + 1)
  have hA : SeqTendsTo A (exp (x + h)) := seq_shift (seq_shift (hasSum_exp (x + h)))
  have hB : SeqTendsTo B (exp x) := seq_shift (seq_shift (hasSum_exp x))
  have hC : SeqTendsTo C (exp x) := seq_shift (hasSum_exp x)
  have hv := seq_const_mul 2 (seq_add (seq_add hA (seq_neg hB)) (seq_neg (seq_const_mul h hC)))
  have hbnd : ∀ N, abs (2 * (A N + -B N + -(h * C N))) ≤ exp (abs x + 1) * (h * h) :=
    fun N => by
      have := taylor_partialSum x h hh N
      rwa [CommRing.mul_comm (partialSum (expTerm x) (N + 1)) h] at this
  have hle := lim_le_of_le (fun N => le_trans _ _ _ (le_abs_self _) (hbnd N)) hv
  have hge := lim_le_of_le (fun N => le_trans _ _ _ (neg_le_abs_self _) (hbnd N)) (seq_neg hv)
  have h2 : abs (2 * (exp (x + h) + -exp x + -(h * exp x))) ≤ exp (abs x + 1) * (h * h) := by
    refine abs_le.mpr ⟨?_, hle⟩
    have := neg_le_neg hge; rwa [neg_neg] at this
  -- `|R| ≤ |R| + |R| = |2R|`
  rw [abs_mul, abs_of_nonneg (le_of_lt Real.two_pos)] at h2
  have := abs_nonneg (exp (x + h) + -exp x + -(h * exp x))
  rw [show exp (x + h) - exp x - exp x * h = exp (x + h) + -exp x + -(h * exp x) by grind]
  grind

/-- **`exp' = exp`**。 -/
theorem deriv_exp (x : Real) : HasDerivAt exp x (exp x) :=
  deriv_of_quadratic_bound (le_of_lt (lt_of_lt_of_le zero_lt_one (one_le_exp
    (add_nonneg (abs_nonneg x) (le_of_lt zero_lt_one)))))
    (exp_quadratic_bound x)

/-! ## 加法公式與 ODE 唯一性 -/

/-- 處處導數為零 ⇒ 常數（全域版）。 -/
theorem eq_of_deriv_zero {f : Real → Real} (hf : ∀ t, HasDerivAt f t 0) (x : Real) :
    f x = f 0 := by
  have hc : ∀ a b, ContinuousOn f a b := fun a b t _ _ => continuousAt_of_deriv (hf t)
  rcases le_total 0 x with h | h
  · exact const_of_deriv_zero (f' := fun _ => 0) (hc 0 x) (fun t _ _ => hf t)
      (fun _ _ _ => rfl) x h (le_refl x)
  · exact (const_of_deriv_zero (f' := fun _ => 0) (hc x 0) (fun t _ _ => hf t)
      (fun _ _ _ => rfl) 0 h (le_refl 0)).symm

/-- 鏈式法則的特例：`(exp(k·x))' = k·exp(k·x)`。 -/
theorem deriv_exp_mul (k x : Real) : HasDerivAt (fun x => exp (k * x)) x (k * exp (k * x)) := by
  have hin : HasDerivAt (fun x => k * x) x k :=
    deriv_eq_of (deriv_const_mul k (deriv_id x)) (mul_one k)
  exact deriv_eq_of (deriv_comp (g := exp) hin (deriv_exp (k * x))) (CommRing.mul_comm _ _)

/-- **ODE 唯一性**：`f' = k·f` ⇒ `f(x) = f(0)·exp(k·x)`。
    `g(x) = f(x)·exp(−k·x)` 的導數是 `k·f·e + f·(−k·e) = 0`，所以 `g` 是常數。 -/
theorem ode_unique {f : Real → Real} {k : Real} (hf : ∀ t, HasDerivAt f t (k * f t)) (x : Real) :
    f x * exp (-k * x) = f 0 := by
  have hg : ∀ t, HasDerivAt (fun t => f t * exp (-k * t)) t 0 := fun t =>
    deriv_eq_of (deriv_mul (hf t) (deriv_exp_mul (-k) t)) (by grind)
  have := eq_of_deriv_zero hg x
  rw [this, mul_zero, exp_zero, mul_one]

/-- `exp(−x)·exp(x) = 1`。 -/
theorem exp_neg_mul_exp (x : Real) : exp (-x) * exp x = 1 := by
  have h := ode_unique (f := exp) (k := 1) (fun t => deriv_eq_of (deriv_exp t) (one_mul _).symm) x
  rw [exp_zero, neg_mul, one_mul, CommRing.mul_comm] at h
  exact h

/-- `exp x ≠ 0`。 -/
theorem exp_ne_zero (x : Real) : exp x ≠ 0 := fun h => by
  have := exp_neg_mul_exp x
  rw [h, mul_zero] at this
  exact zero_ne_one this

/-- **`exp x > 0`**：`exp x = exp(x/2)²` 且不為零。 -/
theorem exp_pos (x : Real) : 0 < exp x := by
  have e : exp x = exp (half x) * exp (half x) := by
    have h := ode_unique (f := fun t => exp (t + half x)) (k := 1)
      (fun t => deriv_eq_of (deriv_comp (g := exp)
        (deriv_eq_of (deriv_add (deriv_id t) (deriv_const (half x) t)) (add_zero 1))
        (deriv_exp (t + half x))) (by rw [mul_one, one_mul])) (half x)
    rw [zero_add, half_add, neg_mul, one_mul] at h
    -- `exp x · exp(−x/2) = exp(x/2)` ⇒ 兩邊乘 `exp(x/2)`
    have h2 := congrArg (· * exp (half x)) h
    rwa [mul_assoc, exp_neg_mul_exp, mul_one] at h2
  exact ⟨by rw [e]; exact sq_nonneg _, Ne.symm (exp_ne_zero x)⟩

/-- **加法公式** `exp(x + y) = exp x · exp y`。
    `f(t) = exp(t + y)` 滿足 `f' = f`，由 ODE 唯一性 `f(x)·exp(−x) = f(0) = exp y`。 -/
theorem exp_add (x y : Real) : exp (x + y) = exp x * exp y := by
  have h := ode_unique (f := fun t => exp (t + y)) (k := 1)
    (fun t => deriv_eq_of (deriv_comp (g := exp)
      (deriv_eq_of (deriv_add (deriv_id t) (deriv_const y t)) (add_zero 1))
      (deriv_exp (t + y))) (by rw [mul_one, one_mul])) x
  rw [zero_add, neg_mul, one_mul] at h
  have h2 := congrArg (· * exp x) h
  rwa [mul_assoc, exp_neg_mul_exp, mul_one, CommRing.mul_comm (exp y)] at h2

/-- `exp(−x) = 1/exp x`。 -/
theorem exp_neg (x : Real) : exp (-x) = inv (exp x) := by
  have h := exp_neg_mul_exp x
  have h2 := congrArg (· * inv (exp x)) h
  rwa [mul_assoc, Field.mul_inv_cancel _ (exp_ne_zero x), mul_one, one_mul] at h2

/-- **`exp` 嚴格遞增**。 -/
theorem exp_lt_exp {x y : Real} (h : x < y) : exp x < exp y :=
  strictMono_of_deriv_pos (f' := exp) (fun t _ _ => continuousAt_of_deriv (deriv_exp t))
    (fun t _ _ => deriv_exp t) (fun t _ _ => exp_pos t) x y (le_refl x) h (le_refl y)

/-- **`f' = k·f` 的解恰好是 `C·exp(k·x)`**。 -/
theorem ode_solution {f : Real → Real} {k : Real} (hf : ∀ t, HasDerivAt f t (k * f t)) (x : Real) :
    f x = f 0 * exp (k * x) := by
  have h := ode_unique hf x
  have h2 := congrArg (· * exp (k * x)) h
  rw [mul_assoc, ← exp_add, neg_mul, add_left_neg, exp_zero, mul_one] at h2
  exact h2

end Exp

end Minilib
