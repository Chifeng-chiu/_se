/-
# Minilib.AMGM

**`n` 元算幾不等式**。**本層零公理**（用到完備性：`exp`），依賴 `ExpIneq`。

- `prodR a n = a₀ a₁ ⋯ aₙ₋₁`。
- `prod_le_exp`：`A > 0`、`aᵢ ≥ 0` ⇒ `Π aᵢ ≤ Aⁿ · exp(Σ (aᵢ/A − 1))`（每項 `aᵢ ≤ A·exp(aᵢ/A − 1)`，
  由 `1 + x ≤ exp x`；相乘並用 `exp_add`）。
- **`am_gm_n`**：`aᵢ ≥ 0`、`n ≥ 1` ⇒ **`Π aᵢ ≤ ((Σ aᵢ)/n)ⁿ`**（Pólya 的證法：取 `A` 為算術平均，指數部分為 `exp 0 = 1`）。
-/

import Minilib.ExpIneq

set_option autoImplicit false

namespace Minilib

namespace Log

open LinearOrderedField Ring CommRing Field Real RealAnalysis Series Exp

/-- 前 `n` 項的乘積 `a₀ ⋯ aₙ₋₁`。 -/
noncomputable def prodR (a : Nat → Real) : Nat → Real
  | 0 => 1
  | n + 1 => prodR a n * a n

theorem prodR_nonneg {a : Nat → Real} (h : ∀ k, 0 ≤ a k) (n : Nat) : 0 ≤ prodR a n := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih => exact mul_nonneg ih (h n)

theorem npow_pos {t : Real} (ht : 0 < t) (n : Nat) : 0 < npow t n := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih => exact mul_pos ih ht

theorem prod_le_exp {a : Nat → Real} (h : ∀ k, 0 ≤ a k) {A : Real} (hA : 0 < A) (n : Nat) :
    prodR a n ≤ npow A n * exp (partialSum (fun k => a k * inv A - 1) n) := by
  induction n with
  | zero => show (1 : Real) ≤ 1 * exp 0; rw [exp_zero, one_mul]; exact le_refl 1
  | succ n ih =>
    show prodR a n * a n ≤ npow A n * A * exp (partialSum (fun k => a k * inv A - 1) n + (a n * inv A - 1))
    have hi : A * inv A = 1 := mul_inv_cancel A (fun e => hA.2 e.symm)
    have h1 := add_one_le_exp (a n * inv A - 1)
    have h2 := mul_le_mul_right h1 (le_of_lt hA)
    have e : (1 + (a n * inv A - 1)) * A = a n := by
      have : (1 + (a n * inv A - 1)) * A = a n * (A * inv A) := by grind
      rw [this, hi, mul_one]
    rw [e] at h2
    rw [exp_add]
    have h3 := mul_le_mul_right ih (h n)
    have h4 := mul_le_mul_right h2 (le_of_lt (mul_pos (npow_pos hA n) (exp_pos (partialSum (fun k => a k * inv A - 1) n))))
    grind

theorem partialSum_affine (a : Nat → Real) (c : Real) (n : Nat) :
    partialSum (fun k => a k * c - 1) n = partialSum a n * c - natCast n := by
  induction n with
  | zero => show (0 : Real) = 0 * c - 0; grind
  | succ n ih => show partialSum (fun k => a k * c - 1) n + (a n * c - 1) = (partialSum a n + a n) * c - (natCast n + 1); grind

/-- **`n` 元算幾不等式** `Π aᵢ ≤ ((Σ aᵢ)/n)ⁿ`。 -/
theorem am_gm_n {a : Nat → Real} (h : ∀ k, 0 ≤ a k) {n : Nat} (hn : 0 < n) :
    prodR a n ≤ npow (partialSum a n * inv (natCast n)) n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hS := partialSum_nonneg h (m + 1)
  have hN : 0 < natCast (m + 1) := natCast_pos _ hn
  have hiN : natCast (m + 1) * inv (natCast (m + 1)) = 1 := mul_inv_cancel _ (fun e => hN.2 e.symm)
  by_cases h0 : partialSum a (m + 1) = 0
  · -- 和為 0：最後一項為 0，乘積為 0
    have hl : a m ≤ partialSum a (m + 1) := by
      show a m ≤ partialSum a m + a m; have := partialSum_nonneg h m; grind
    have : a m = 0 := by have := h m; grind
    show prodR a m * a m ≤ _
    rw [this, mul_zero]; exact npow_nonneg (by rw [h0, zero_mul]; exact le_refl 0) _
  · have hpos : 0 < partialSum a (m + 1) := ⟨hS, fun e => h0 e.symm⟩
    obtain ⟨A, hA⟩ : ∃ A, A = partialSum a (m + 1) * inv (natCast (m + 1)) := ⟨_, rfl⟩
    have hApos : 0 < A := by rw [hA]; exact mul_pos hpos (inv_pos hN)
    have hiA : A * inv A = 1 := mul_inv_cancel A (fun e => hApos.2 e.symm)
    have key := prod_le_exp h hApos (m + 1)
    rw [partialSum_affine] at key
    have e : partialSum a (m + 1) * inv A = natCast (m + 1) := by
      have hS' : partialSum a (m + 1) = A * natCast (m + 1) := by
        rw [hA, mul_assoc, CommRing.mul_comm (inv _), hiN, mul_one]
      rw [hS']; grind
    rw [e, show natCast (m + 1) - natCast (m + 1) = (0 : Real) by grind, exp_zero, mul_one] at key
    rw [← hA]; exact key

end Log

end Minilib
