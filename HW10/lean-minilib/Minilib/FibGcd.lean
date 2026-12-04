/-
# Minilib.FibGcd

**`gcd(Fₘ, Fₙ) = F_{gcd(m, n)}`**。**本層零公理**，依賴 `Fibonacci`。

- `gcd_fib_add`：`gcd(Fₖ₊ₙ, Fₙ) = gcd(Fₖ, Fₙ)`——加法公式
  `Fₖ₊ₙ₊₁ = Fₖ₊₁Fₙ₊₁ + FₖFₙ` 與 `gcd(Fₙ, Fₙ₊₁) = 1`。
- `gcd_fib_mod`：`gcd(Fₘ, Fₙ) = gcd(F_{m mod n}, Fₙ)`（反覆減去 `n`）。
- **`fib_gcd`**：沿 Euclid 演算法（`Nat.gcd.induction`）歸納。
-/

import Minilib.Fibonacci

set_option autoImplicit false

namespace Minilib

namespace NumberTheory

/-- `gcd(Fₖ₊ₙ, Fₙ) = gcd(Fₖ, Fₙ)`。 -/
theorem gcd_fib_add (k n : Nat) : Nat.gcd (fib (k + n)) (fib n) = Nat.gcd (fib k) (fib n) := by
  rcases n with _ | n
  · rfl
  rw [show k + (n + 1) = k + n + 1 by omega, fib_add k n, Nat.gcd_mul_right_add_left]
  exact Nat.gcd_mul_left_left_of_gcd_eq_one (fib_coprime n)

/-- `gcd(Fₙ, Fₘ) = gcd(F_{n mod m}, Fₘ)`。 -/
theorem gcd_fib_mod (n m : Nat) : Nat.gcd (fib n) (fib m) = Nat.gcd (fib (n % m)) (fib m) := by
  have key : ∀ q r, Nat.gcd (fib (r + m * q)) (fib m) = Nat.gcd (fib r) (fib m) := by
    intro q r
    induction q with
    | zero => rfl
    | succ q ih => rw [show r + m * (q + 1) = (r + m * q) + m by grind, gcd_fib_add, ih]
  conv => lhs; rw [← Nat.mod_add_div n m]
  exact key _ _

/-- **`gcd(Fₘ, Fₙ) = F_{gcd(m, n)}`**。 -/
theorem fib_gcd (m n : Nat) : Nat.gcd (fib m) (fib n) = fib (Nat.gcd m n) := by
  induction m, n using Nat.gcd.induction with
  | H0 n => simp [fib]
  | H1 m n _ ih => rw [Nat.gcd_comm, gcd_fib_mod, ih, ← Nat.gcd_rec]

end NumberTheory

end Minilib
