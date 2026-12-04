/-
# Minilib.WallisPrep

`Iₙ = ∫₀^π sinⁿ` **遞減**，以及**封閉形式**。**本層零公理**（用到完備性），依賴 `SinPowIntegral`、`TrigIneq`。

- `sinI_succ_le`：`[0, π]` 上 `0 ≤ sin ≤ 1`，所以 `sinⁿ⁺¹ ≤ sinⁿ`，`Iₙ₊₁ ≤ Iₙ`。
- `wP k = Π_{j<k} (2j+1)/(2j+2)`、`wQ k = Π_{j<k} (2j+2)/(2j+3)`（皆為正）。
- **`sinI_even`**：`I₂ₖ = π·wP k`；**`sinI_odd`**：`I₂ₖ₊₁ = 2·wQ k`（由 v1.56 的遞迴公式歸納）。
-/

import Minilib.SinPowIntegral
import Minilib.TrigIneq

set_option autoImplicit false

namespace Minilib

namespace FTC

open LinearOrderedField Ring CommRing Field Real RealAnalysis Integral Trig

/-- `Iₙ = ∫₀^π sinⁿ`。 -/
noncomputable def sinI (n : Nat) : Real := integral (fun x => npow (sin x) n) 0 pi

/-- **`Iₙ₊₁ ≤ Iₙ`**。 -/
theorem sinI_succ_le (n : Nat) : sinI (n + 1) ≤ sinI n :=
  integral_mono (le_of_lt pi_pos) (continuousOn_sin_pow (n + 1) 0 pi) (continuousOn_sin_pow n 0 pi)
    (fun x h0 h1 => by
      have hs := sin_nonneg_of_le_pi h0 h1
      have h1' := le_trans _ _ _ (le_abs_self (sin x)) (abs_sin_le_one x)
      have := mul_le_mul_right h1' (npow_nonneg hs n)
      show npow (sin x) n * sin x ≤ npow (sin x) n; grind)

/-- `Π_{j<k} (2j+1)/(2j+2)`。 -/
noncomputable def wP : Nat → Real
  | 0 => 1
  | k + 1 => wP k * (natCast k + natCast k + 1) * inv (natCast k + natCast k + 1 + 1)

/-- `Π_{j<k} (2j+2)/(2j+3)`。 -/
noncomputable def wQ : Nat → Real
  | 0 => 1
  | k + 1 => wQ k * (natCast k + natCast k + 1 + 1) * inv (natCast k + natCast k + 1 + 1 + 1)

theorem two_k_pos (k : Nat) : 0 < natCast k + natCast k + 1 := by have := natCast_nonneg k; grind

theorem wP_pos (k : Nat) : 0 < wP k := by
  induction k with
  | zero => exact zero_lt_one
  | succ k ih =>
    have h := two_k_pos k
    exact mul_pos (mul_pos ih h) (inv_pos (by grind))

theorem wQ_pos (k : Nat) : 0 < wQ k := by
  induction k with
  | zero => exact zero_lt_one
  | succ k ih =>
    have h := two_k_pos k
    exact mul_pos (mul_pos ih (by grind)) (inv_pos (by grind))

/-- 由 `d·X = e·Y` 與 `d·(1/d) = 1` 解出 `X`。 -/
theorem solve_lin {d e X Y : Real} (h : d * X = e * Y) (hd : d * inv d = 1) : X = Y * e * inv d := by
  have : X = X * (d * inv d) := by rw [hd, mul_one]
  rw [this]; grind

theorem natCast_two_mul (k : Nat) : natCast (2 * k) = natCast k + natCast k := by
  rw [show 2 * k = k + k by omega, natCast_add]

/-- **`I₂ₖ = π·wP k`**。 -/
theorem sinI_even (k : Nat) : sinI (2 * k) = pi * wP k := by
  induction k with
  | zero => show integral (fun x => npow (sin x) 0) 0 pi = pi * 1; rw [sin_pow_zero, mul_one]
  | succ k ih =>
    have r := sin_pow_reduction (2 * k)
    rw [natCast_two_mul] at r
    have hd := two_k_pos k
    have hinv : (natCast k + natCast k + 1 + 1) * inv (natCast k + natCast k + 1 + 1) = 1 :=
      mul_inv_cancel _ (fun e => (show (0 : Real) < natCast k + natCast k + 1 + 1 by grind).2 e.symm)
    have := solve_lin r hinv
    show sinI (2 * k + 2) = pi * (wP k * (natCast k + natCast k + 1) * inv (natCast k + natCast k + 1 + 1))
    unfold sinI; rw [this]; unfold sinI at ih; rw [ih]; grind

/-- **`I₂ₖ₊₁ = 2·wQ k`**。 -/
theorem sinI_odd (k : Nat) : sinI (2 * k + 1) = 2 * wQ k := by
  induction k with
  | zero => show integral (fun x => npow (sin x) 1) 0 pi = 2 * 1; rw [sin_pow_one, mul_one]
  | succ k ih =>
    have r := sin_pow_reduction (2 * k + 1)
    rw [show natCast (2 * k + 1) = natCast k + natCast k + 1 by rw [← natCast_two_mul]; rfl] at r
    have hd := two_k_pos k
    have hinv : (natCast k + natCast k + 1 + 1 + 1) * inv (natCast k + natCast k + 1 + 1 + 1) = 1 :=
      mul_inv_cancel _ (fun e => (show (0 : Real) < natCast k + natCast k + 1 + 1 + 1 by grind).2 e.symm)
    have := solve_lin r hinv
    show sinI (2 * k + 1 + 2) = 2 * (wQ k * (natCast k + natCast k + 1 + 1) * inv (natCast k + natCast k + 1 + 1 + 1))
    unfold sinI; rw [this]; unfold sinI at ih; rw [ih]; grind

end FTC

end Minilib
