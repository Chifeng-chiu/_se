/-
# Minilib.LogIntegral

**`∫₁ˣ 1/t dt = log x`**（`x ≥ 1`）。**本層零公理**，依賴 `FTC`、`Log`。

- `continuousOn_inv`：`1/t` 在正數區間上連續（`lim_inv`）。
- **`integral_inv_eq_log`**：微積分基本定理（`ftc2`）配上 `log' = 1/x`、`log` 連續。
-/

import Minilib.FTC
import Minilib.Log

set_option autoImplicit false

namespace Minilib

namespace FTC

open LinearOrderedField Ring CommRing Field Real RealAnalysis Integral Log

theorem continuousOn_inv {a b : Real} (ha : 0 < a) : ContinuousOn (fun t => inv t) a b :=
  fun t h1 _ => lim_inv (continuousAt_id t) (fun e => (lt_of_lt_of_le ha h1).2 e.symm)

/-- **`∫₁ˣ 1/t dt = log x`**。 -/
theorem integral_inv_eq_log {x : Real} (hx : 1 ≤ x) : integral (fun t => inv t) 1 x = log x := by
  rw [ftc2 hx (fun t h1 _ => log_continuousAt (lt_of_lt_of_le zero_lt_one h1))
    (fun t h1 _ => deriv_log (lt_trans zero_lt_one h1)) (continuousOn_inv zero_lt_one), log_one]
  grind

end FTC

end Minilib
