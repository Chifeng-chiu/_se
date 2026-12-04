/-
# Minilib.SinSqIntegral

**倍角公式**與 **`∫₀^π sin² = π/2`**。**本層零公理**（用到完備性），依賴 `Substitution`、`IntegralCS`。

- `sin_double`：`sin 2x = 2 sin x cos x`；`cos_double`：`cos 2x = 1 − 2 sin² x`（加法公式＋`sin² + cos² = 1`）。
- **`integral_sin_sq`**：`F(t) = 2t − sin 2t` 的導數是 `4 sin² t`，由微積分基本定理 `4∫₀^π sin² = 2π`。
-/

import Minilib.Substitution
import Minilib.IntegralCS

set_option autoImplicit false

namespace Minilib

namespace FTC

open LinearOrderedField Ring CommRing Field Real RealAnalysis Integral Trig

/-- **`sin 2x = 2 sin x cos x`**。 -/
theorem sin_double (x : Real) : sin (x + x) = (1 + 1) * (sin x * cos x) := by
  rw [(sin_add_cos_add x x).1]; grind

/-- **`cos 2x = 1 − 2 sin² x`**。 -/
theorem cos_double (x : Real) : cos (x + x) = 1 - (1 + 1) * (sin x * sin x) := by
  rw [(sin_add_cos_add x x).2]; have := sin_sq_add_cos_sq x; grind

/-- `(2t − sin 2t)' = 4 sin² t`。 -/
theorem deriv_sin_sq_anti (t : Real) :
    HasDerivAt (fun t => (t + t) - sin (t + t)) t ((1 + 1 + 1 + 1) * (sin t * sin t)) := by
  have hin : HasDerivAt (fun t => t + t) t (1 + 1) := deriv_add (deriv_id t) (deriv_id t)
  exact deriv_eq_of (deriv_sub hin (deriv_comp (g := sin) hin (deriv_sin (t + t))))
    (by rw [cos_double]; grind)

/-- **`∫₀^π sin² = π/2`**（寫成 `2∫₀^π sin² = π`）。 -/
theorem integral_sin_sq : (1 + 1) * integral (fun x => sin x * sin x) 0 pi = pi := by
  have hc := continuousOn_mul (continuousOn_sin 0 pi) (continuousOn_sin 0 pi)
  have h := ftc2 (F := fun t => (t + t) - sin (t + t)) (le_of_lt pi_pos)
    (fun t _ _ => continuousAt_of_deriv (deriv_sin_sq_anti t)) (fun t _ _ => deriv_sin_sq_anti t)
    (continuousOn_const_mul (1 + 1 + 1 + 1) hc)
  rw [integral_const_mul _ (le_of_lt pi_pos) hc] at h
  rw [sin_two_pi, add_zero, sin_zero] at h; grind

end FTC

end Minilib
