/-
# Minilib.FibSums

**Fibonacci 數的求和恆等式**。**本層零公理**，依賴 `Fibonacci`、`ChooseIdent`（`sumN`）。

- **`sum_fib`**：`F₀ + F₁ + ⋯ + Fₙ₋₁ + 1 = Fₙ₊₁`。
- **`sum_fib_sq`**：`F₀² + F₁² + ⋯ + Fₙ² = Fₙ·Fₙ₊₁`。
- **`fib_odd`**：`F₂ₙ₊₁ = Fₙ² + Fₙ₊₁²`（加法公式取 `m = n`）。
-/

import Minilib.Fibonacci
import Minilib.ChooseIdent

set_option autoImplicit false

namespace Minilib

namespace NumberTheory

open Binomial

/-- **`Σ_{k<n} Fₖ + 1 = Fₙ₊₁`**。 -/
theorem sum_fib : ∀ n, sumN fib n + 1 = fib (n + 1)
  | 0 => rfl
  | n + 1 => by
    show sumN fib n + fib n + 1 = fib (n + 2)
    rw [fib_add_two, ← sum_fib n]; omega

/-- **`Σ_{k ≤ n} Fₖ² = Fₙ·Fₙ₊₁`**。 -/
theorem sum_fib_sq : ∀ n, sumN (fun k => fib k * fib k) (n + 1) = fib n * fib (n + 1)
  | 0 => rfl
  | n + 1 => by
    show sumN (fun k => fib k * fib k) (n + 1) + fib (n + 1) * fib (n + 1) = fib (n + 1) * fib (n + 2)
    rw [sum_fib_sq n, fib_add_two]; grind

/-- **`F₂ₙ₊₁ = Fₙ² + Fₙ₊₁²`**。 -/
theorem fib_odd (n : Nat) : fib (2 * n + 1) = fib n * fib n + fib (n + 1) * fib (n + 1) := by
  rw [show 2 * n + 1 = n + n + 1 by omega, fib_add]; grind

end NumberTheory

end Minilib
