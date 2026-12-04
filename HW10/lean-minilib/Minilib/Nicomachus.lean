/-
# Minilib.Nicomachus

**Nicomachus 定理** `1³ + 2³ + ⋯ + n³ = (1 + 2 + ⋯ + n)²`。**本層零公理**，依賴 `NumberTheory`。

- `two_mul_triSum`：`2·(1 + ⋯ + n) = n(n + 1)`。
- `four_mul_cubeSum`：`4·(1³ + ⋯ + n³) = (n(n + 1))²`。
- **`nicomachus`**：兩式合起來（`4a = 4b²` ⇒ `a = b²`）。
-/

import Minilib.NumberTheory

set_option autoImplicit false

namespace Minilib

namespace NumberTheory

/-- `1 + 2 + ⋯ + n`。 -/
def triSum : Nat → Nat
  | 0 => 0
  | n + 1 => triSum n + (n + 1)

/-- `1³ + 2³ + ⋯ + n³`。 -/
def cubeSum : Nat → Nat
  | 0 => 0
  | n + 1 => cubeSum n + (n + 1) * (n + 1) * (n + 1)

theorem two_mul_triSum (n : Nat) : 2 * triSum n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => show 2 * (triSum n + (n + 1)) = (n + 1) * (n + 1 + 1); grind

theorem four_mul_cubeSum (n : Nat) : 4 * cubeSum n = (n * (n + 1)) * (n * (n + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show 4 * (cubeSum n + (n + 1) * (n + 1) * (n + 1)) = ((n + 1) * (n + 1 + 1)) * ((n + 1) * (n + 1 + 1))
    grind

/-- **Nicomachus 定理** `Σ k³ = (Σ k)²`。 -/
theorem nicomachus (n : Nat) : cubeSum n = triSum n * triSum n := by
  have h1 := two_mul_triSum n; have h2 := four_mul_cubeSum n
  rw [← h1] at h2
  have : 4 * cubeSum n = 4 * (triSum n * triSum n) := by rw [h2]; grind
  omega

end NumberTheory

end Minilib
