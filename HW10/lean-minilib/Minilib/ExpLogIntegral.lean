/-
# Minilib.ExpLogIntegral

**`∫ₐᵇ eˣ dx = eᵇ − eᵃ`** 與 **`∫₁ˣ log t dt = x log x − x + 1`**（`x ≥ 1`）。**本層零公理**（用到完備性），
依賴 `LogIntegral`。

- `integral_exp`：微積分基本定理，`exp' = exp`。
- `deriv_xlogx`：`(t log t − t)' = log t`（`t > 0`：`1·log t + t·(1/t) − 1`）。
- **`integral_log`**：微積分基本定理配上 `deriv_xlogx`，`log` 在 `[1, x]` 上連續。
-/

import Minilib.LogIntegral

set_option autoImplicit false

namespace Minilib

namespace FTC

open LinearOrderedField Ring CommRing Field Real RealAnalysis Integral Log Series Exp

/-- **`∫ₐᵇ eˣ dx = eᵇ − eᵃ`**。 -/
theorem integral_exp {a b : Real} (hab : a ≤ b) : integral exp a b = exp b - exp a :=
  ftc2 hab (fun t _ _ => continuousAt_of_deriv (deriv_exp t)) (fun t _ _ => deriv_exp t) (exp_continuousOn a b)

/-- `(t log t − t)' = log t`（`t > 0`）。 -/
theorem deriv_xlogx {t : Real} (ht : 0 < t) : HasDerivAt (fun s => s * log s - s) t (log t) := by
  have it : t * inv t = 1 := mul_inv_cancel t (fun e => ht.2 e.symm)
  exact deriv_eq_of (deriv_sub (deriv_mul (deriv_id t) (deriv_log ht)) (deriv_id t)) (by grind)

/-- **`∫₁ˣ log t dt = x log x − x + 1`**。 -/
theorem integral_log {x : Real} (hx : 1 ≤ x) : integral log 1 x = x * log x - x + 1 := by
  have hpos : ∀ t : Real, 1 ≤ t → 0 < t := fun t h => lt_of_lt_of_le zero_lt_one h
  rw [ftc2 (F := fun s => s * log s - s) hx
    (fun t h1 _ => continuousAt_of_deriv (deriv_xlogx (hpos t h1)))
    (fun t h1 _ => deriv_xlogx (hpos t (le_of_lt h1)))
    (fun t h1 _ => log_continuousAt (hpos t h1))]
  show x * log x - x - (1 * log 1 - 1) = _
  rw [log_one]; grind

end FTC

end Minilib
