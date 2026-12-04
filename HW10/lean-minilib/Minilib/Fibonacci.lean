/-
# Minilib.Fibonacci

**Fibonacci 數**。**本層零公理**，依賴 `NumberTheory`。

- `fib 0 = 0`、`fib 1 = 1`、`fib (n + 2) = fib n + fib (n + 1)`。
- **Cassini 恆等式**（`cassini`）：`F(n)F(n+2) − F(n+1)² = (−1)ⁿ⁺¹`（在整數中；歸納，一步用 `F(n+2) = F(n) + F(n+1)`）。
- **相鄰兩項互質**（`fib_coprime`）：`gcd(F(n+1), F(n) + F(n+1)) = gcd(F(n+1), F(n))`。
- `fib_add`：**加法公式** `F(m + n + 1) = F(m + 1)F(n + 1) + F(m)F(n)`。
-/

import Minilib.NumberTheory

set_option autoImplicit false

namespace Minilib

namespace NumberTheory

/-- Fibonacci 數。 -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

theorem fib_add_two (n : Nat) : fib (n + 2) = fib n + fib (n + 1) := rfl

/-- **Cassini 恆等式** `F(n)F(n+2) − F(n+1)² = (−1)ⁿ⁺¹`。 -/
theorem cassini (n : Nat) :
    (fib n : Int) * fib (n + 2) - fib (n + 1) * fib (n + 1) = (-1) ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [fib_add_two (n + 1), fib_add_two n] at *
    rw [Int.pow_succ]; push_cast at *; grind

/-- **相鄰兩項互質**。 -/
theorem fib_coprime (n : Nat) : Nat.gcd (fib n) (fib (n + 1)) = 1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [fib_add_two, Nat.gcd_add_self_right, Nat.gcd_comm]; exact ih

/-- **加法公式** `F(m + n + 1) = F(m + 1)F(n + 1) + F(m)F(n)`。 -/
theorem fib_add (m : Nat) : ∀ n, fib (m + n + 1) = fib (m + 1) * fib (n + 1) + fib m * fib n
  | 0 => by simp [fib]
  | 1 => by simp [fib, fib_add_two]; omega
  | n + 2 => by
    have h1 := fib_add m n; have h2 := fib_add m (n + 1)
    have e : fib (m + (n + 2) + 1) = fib (m + n + 1) + fib (m + (n + 1) + 1) :=
      show fib ((m + n + 1) + 2) = _ from fib_add_two _
    rw [e, h1, h2, show n + 2 + 1 = (n + 1) + 2 from rfl, fib_add_two (n + 1), fib_add_two n]
    generalize fib n = a at *; generalize fib (n + 1) = b at *
    generalize fib m = c at *; generalize fib (m + 1) = d at *
    grind

end NumberTheory

end Minilib
