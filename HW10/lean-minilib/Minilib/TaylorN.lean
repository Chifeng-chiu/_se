/-
# Minilib.TaylorN

**`n` 階 Taylor 定理**（Lagrange 餘項）。**本層零公理**（用到完備性：Rolle 定理），依賴 `Exp`。

係數用 `expTerm h k = hᵏ/k!`（`Series`）表示，不需要除法：

- `S(t) = Σ_{k ≤ n} f⁽ᵏ⁾(t)·(x − t)ᵏ/k!` 的導數**伸縮**成 `f⁽ⁿ⁺¹⁾(t)·(x − t)ⁿ/n!`（`deriv_taylorSum`）。
- **Taylor 定理**（`taylor`）：`f, f', …, f⁽ⁿ⁾` 在 `[a, x]` 上可微 ⇒ 有 `ξ ∈ (a, x)` 使
  `f(x) − Σ_{k ≤ n} f⁽ᵏ⁾(a)(x − a)ᵏ/k! = f⁽ⁿ⁺¹⁾(ξ)(x − a)ⁿ⁺¹/(n + 1)!`。
  證明：對 `g(t) = f(x) − S(t) − M·(x − t)ⁿ⁺¹/(n + 1)!`（`M` 使 `g(a) = 0`）用 Rolle 定理。
- 範例：`exp` 的 Taylor 展開誤差 `e^x − Σ_{k ≤ n} xᵏ/k! = e^ξ xⁿ⁺¹/(n + 1)!`。
-/

import Minilib.Exp

set_option autoImplicit false

namespace Minilib

namespace Exp

open LinearOrderedField Ring CommRing Field Real RealAnalysis Series

theorem expTerm_pos {h : Real} (hh : 0 < h) : ∀ k : Nat, 0 < expTerm h k
  | 0 => zero_lt_one
  | k + 1 => mul_pos (mul_pos (expTerm_pos hh k) hh) (inv_pos (natCast_succ_pos k))

theorem expTerm_zero_succ (k : Nat) : expTerm 0 (k + 1) = 0 := by
  show expTerm 0 k * 0 * _ = 0; grind

/-- `t ↦ (x − t)^{k+1}/(k + 1)!` 的導數是 `−(x − t)ᵏ/k!`。 -/
theorem deriv_expTerm_sub (x t : Real) (k : Nat) :
    HasDerivAt (fun s => expTerm (x - s) (k + 1)) t (-expTerm (x - t) k) := by
  have hin : HasDerivAt (fun s => x - s) t (0 - 1) := deriv_sub (deriv_const x t) (deriv_id t)
  exact deriv_eq_of (deriv_comp (g := fun u => expTerm u (k + 1)) hin (deriv_expTerm k (x - t))) (by grind)

/-- Taylor 和 `S(t) = Σ_{k < n+1} f⁽ᵏ⁾(t)·(x − t)ᵏ/k!`。 -/
noncomputable def taylorSum (f : Nat → Real → Real) (x t : Real) (n : Nat) : Real :=
  partialSum (fun k => f k t * expTerm (x - t) k) (n + 1)

/-- **伸縮**：`S'(t) = f⁽ⁿ⁺¹⁾(t)·(x − t)ⁿ/n!`。 -/
theorem deriv_taylorSum (f : Nat → Real → Real) (x t : Real) :
    ∀ n : Nat, (∀ k, k ≤ n → HasDerivAt (f k) t (f (k + 1) t)) →
    HasDerivAt (fun s => taylorSum f x s n) t (f (n + 1) t * expTerm (x - t) n)
  | 0, hd => by
    refine deriv_eq_of (deriv_add (deriv_const 0 t) (deriv_mul (hd 0 (Nat.le_refl 0)) (deriv_const 1 t))) ?_
    show (0 : Real) + (f 1 t * 1 + f 0 t * 0) = f 1 t * 1; grind
  | n + 1, hd => by
    have ih := deriv_taylorSum f x t n (fun k hk => hd k (by omega))
    have h2 := deriv_mul (hd (n + 1) (Nat.le_refl _)) (deriv_expTerm_sub x t n)
    exact deriv_eq_of (deriv_add ih h2) (by grind)

/-- 在 `t = x` 時 Taylor 和就是 `f(x)`。 -/
theorem taylorSum_self (f : Nat → Real → Real) (x : Real) : ∀ n : Nat, taylorSum f x x n = f 0 x
  | 0 => by show (0 : Real) + f 0 x * expTerm (x - x) 0 = f 0 x; show (0 : Real) + f 0 x * 1 = f 0 x; grind
  | n + 1 => by
    show taylorSum f x x n + f (n + 1) x * expTerm (x - x) (n + 1) = f 0 x
    rw [taylorSum_self f x n, show x - x = 0 by grind, expTerm_zero_succ]; grind

/-- **`n` 階 Taylor 定理**（Lagrange 餘項）。 -/
theorem taylor (f : Nat → Real → Real) {a x : Real} (n : Nat) (hax : a < x)
    (hd : ∀ k, k ≤ n → ∀ t, a ≤ t → t ≤ x → HasDerivAt (f k) t (f (k + 1) t)) :
    ∃ ξ, a < ξ ∧ ξ < x ∧
      f 0 x - taylorSum f x a n = f (n + 1) ξ * expTerm (x - a) (n + 1) := by
  have hE := expTerm_pos (sub_pos hax) (n + 1)
  have hEk := Field.mul_inv_cancel _ (Ne.symm hE.right)
  obtain ⟨M, hM⟩ : ∃ M, M = (f 0 x - taylorSum f x a n) * Field.inv (expTerm (x - a) (n + 1)) := ⟨_, rfl⟩
  let g : Real → Real := fun t => f 0 x - taylorSum f x t n - M * expTerm (x - t) (n + 1)
  have hg : ∀ t, a ≤ t → t ≤ x → HasDerivAt g t (-(f (n + 1) t * expTerm (x - t) n) + M * expTerm (x - t) n) :=
    fun t h1 h2 => deriv_eq_of (deriv_sub (deriv_sub (deriv_const _ t)
      (deriv_taylorSum f x t n (fun k hk => hd k hk t h1 h2)))
      (deriv_const_mul M (deriv_expTerm_sub x t n))) (by grind)
  -- `g(a) = 0 = g(x)`
  have hga : g a = 0 := by show f 0 x - taylorSum f x a n - M * _ = 0; rw [hM]; grind
  have hgx : g x = 0 := by
    show f 0 x - taylorSum f x x n - M * expTerm (x - x) (n + 1) = 0
    rw [taylorSum_self, show x - x = 0 by grind, expTerm_zero_succ]; grind
  obtain ⟨ξ, h1, h2, hξ⟩ := rolle hax (fun t ht1 ht2 => continuousAt_of_deriv (hg t ht1 ht2))
    (fun t ht1 ht2 => hg t (le_of_lt ht1) (le_of_lt ht2)) (by rw [hga, hgx])
  -- `g'(ξ) = (M − f⁽ⁿ⁺¹⁾(ξ))·(x − ξ)ⁿ/n! = 0` ⇒ `M = f⁽ⁿ⁺¹⁾(ξ)`
  have hEn := expTerm_pos (sub_pos h2) n
  have hMf : M = f (n + 1) ξ := by
    have hf : (M - f (n + 1) ξ) * expTerm (x - ξ) n = 0 := by grind
    rcases Field.mul_eq_zero _ _ hf with h | h
    · grind
    · exact absurd h (Ne.symm hEn.right)
  refine ⟨ξ, h1, h2, ?_⟩
  rw [← hMf, hM]; grind

/-- 範例：`e^x − Σ_{k ≤ n} xᵏ/k! = e^ξ·xⁿ⁺¹/(n + 1)!`（`0 < ξ < x`）。 -/
theorem exp_taylor {x : Real} (hx : 0 < x) (n : Nat) :
    ∃ ξ, 0 < ξ ∧ ξ < x ∧ exp x - partialSum (expTerm x) (n + 1) = exp ξ * expTerm x (n + 1) := by
  obtain ⟨ξ, h1, h2, h⟩ := taylor (fun _ => exp) n hx (fun _ _ t _ _ => deriv_exp t)
  refine ⟨ξ, h1, h2, ?_⟩
  have e : taylorSum (fun _ => exp) x 0 n = partialSum (expTerm x) (n + 1) := by
    unfold taylorSum
    exact partialSum_congr (fun k => by show exp 0 * expTerm (x - 0) k = _; rw [exp_zero, show x - 0 = x by grind]; grind) _
  rw [← e, h, show x - 0 = x by grind]

end Exp

end Minilib
