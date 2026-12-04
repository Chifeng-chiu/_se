/-
# Minilib.SinPowIntegral

**`Iₙ = ∫₀^π sinⁿ` 的遞迴公式** `(n + 2)·Iₙ₊₂ = (n + 1)·Iₙ`（Wallis 公式的基礎）。
**本層零公理**（用到完備性），依賴 `SinSqIntegral`。

- 分部積分：`u = sinⁿ⁺¹`、`v = −cos`；邊界項為 0（`sin 0 = sin π = 0`），
  `u'v = −(n + 1) sinⁿ cos² = −(n + 1)(sinⁿ − sinⁿ⁺²)`。
- 推論：`I₀ = π`、`I₁ = 2`、`2·I₂ = π`、`3·I₃ = 4`（`I₁ = 2`）。
-/

import Minilib.SinSqIntegral

set_option autoImplicit false

namespace Minilib

namespace FTC

open LinearOrderedField Ring CommRing Field Real RealAnalysis Integral Trig

/-- `(sinᵏ)' = k·sinᵏ⁻¹·cos`。 -/
theorem deriv_sin_pow (k : Nat) (t : Real) :
    HasDerivAt (fun x => npow (sin x) k) t (natCast k * npow (sin t) (k - 1) * cos t) :=
  deriv_comp (g := fun y => npow y k) (deriv_sin t) (deriv_npow k (sin t))

theorem continuousOn_sin_pow (k : Nat) (a b : Real) : ContinuousOn (fun x => npow (sin x) k) a b :=
  fun t _ _ => continuousAt_of_deriv (deriv_sin_pow k t)

/-- **`(n + 2)·Iₙ₊₂ = (n + 1)·Iₙ`**。 -/
theorem sin_pow_reduction (n : Nat) :
    (natCast n + 1 + 1) * integral (fun x => npow (sin x) (n + 2)) 0 pi
      = (natCast n + 1) * integral (fun x => npow (sin x) n) 0 pi := by
  have hp := le_of_lt pi_pos
  have hbp := integral_by_parts (u := fun x => npow (sin x) (n + 1)) (v := fun x => -cos x)
    (u' := fun x => natCast (n + 1) * npow (sin x) (n + 1 - 1) * cos x) (v' := sin) hp
    (deriv_sin_pow (n + 1)) (fun t => deriv_eq_of (deriv_neg (deriv_cos t)) (by grind))
    (fun t _ _ => continuousAt_of_deriv (deriv_eq_of
      (deriv_mul (deriv_const_mul (natCast (n + 1)) (deriv_sin_pow n t)) (deriv_cos t)) rfl))
    (continuousOn_sin 0 pi)
  have e1 : (fun x => npow (sin x) (n + 1) * sin x) = fun x => npow (sin x) (n + 2) := rfl
  have e2 : (fun x => natCast (n + 1) * npow (sin x) (n + 1 - 1) * cos x * -cos x)
      = fun x => (-(natCast n + 1)) * npow (sin x) n + (natCast n + 1) * npow (sin x) (n + 2) := by
    funext x
    have := sin_sq_add_cos_sq x
    have e : npow (sin x) (n + 2) = npow (sin x) n * sin x * sin x := rfl
    rw [e, show n + 1 - 1 = n by omega]
    show (natCast n + 1) * npow (sin x) n * cos x * -cos x = _
    grind
  rw [e1, e2, integral_add hp (continuousOn_const_mul _ (continuousOn_sin_pow n 0 pi))
    (continuousOn_const_mul _ (continuousOn_sin_pow (n + 2) 0 pi)),
    integral_const_mul _ hp (continuousOn_sin_pow n 0 pi),
    integral_const_mul _ hp (continuousOn_sin_pow (n + 2) 0 pi)] at hbp
  have z0 : npow (sin 0) (n + 1) = 0 := by
    show npow (sin 0) n * sin 0 = 0; rw [sin_zero, mul_zero]
  have zp : npow (sin pi) (n + 1) = 0 := by
    show npow (sin pi) n * sin pi = 0; rw [sin_pi, mul_zero]
  simp only [z0, zp, zero_mul] at hbp
  grind

theorem sin_pow_zero : integral (fun x => npow (sin x) 0) 0 pi = pi := by
  rw [show (fun x => npow (sin x) 0) = fun _ => (1 : Real) from rfl, integral_const]; grind

theorem sin_pow_one : integral (fun x => npow (sin x) 1) 0 pi = 2 := by
  rw [show (fun x => npow (sin x) 1) = sin from funext fun x => one_mul (sin x), integral_sin_pi]

/-- `2·I₂ = π`、`3·I₃ = 4`（`I₁ = 2`）。 -/
theorem sin_pow_two_three :
    (1 + 1) * integral (fun x => npow (sin x) 2) 0 pi = pi ∧
    (1 + 1 + 1) * integral (fun x => npow (sin x) 3) 0 pi = 2 * 2 := by
  have h2 := sin_pow_reduction 0; have h3 := sin_pow_reduction 1
  rw [sin_pow_zero] at h2; rw [sin_pow_one] at h3
  have c0 : natCast 0 = (0 : Real) := rfl
  have c1 : natCast 1 = (1 : Real) := zero_add 1
  rw [c0] at h2; rw [c1] at h3
  constructor <;> grind

end FTC

end Minilib
