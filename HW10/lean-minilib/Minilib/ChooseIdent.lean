/-
# Minilib.ChooseIdent

**二項式係數的恆等式**（自然數版）。**本層零公理**，依賴 `Binomial`。

- `sumN f n = f 0 + ⋯ + f (n − 1)`（自然數）。
- **曲棍球棒恆等式**（`hockey_stick`）：`C(0, k) + C(1, k) + ⋯ + C(n, k) = C(n + 1, k + 1)`。
- **`sum_choose_nat`**：`Σ_{k ≤ n} C(n, k) = 2ⁿ`。
- **`sum_mul_choose`**：`Σ_{k ≤ n+1} k·C(n + 1, k) = (n + 1)·2ⁿ`（吸收恆等式）。
-/

import Minilib.Binomial

set_option autoImplicit false

namespace Minilib

namespace Binomial

/-- 自然數的和 `f 0 + ⋯ + f (n − 1)`。 -/
def sumN (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumN f n + f n

/-- **曲棍球棒恆等式** `Σ_{i ≤ n} C(i, k) = C(n + 1, k + 1)`。 -/
theorem hockey_stick (k : Nat) : ∀ n, sumN (fun i => choose i k) (n + 1) = choose (n + 1) (k + 1)
  | 0 => by show 0 + choose 0 k = choose 0 k + choose 0 (k + 1); rw [show choose 0 (k + 1) = 0 from rfl]; omega
  | n + 1 => by
    show sumN (fun i => choose i k) (n + 1) + choose (n + 1) k = choose (n + 2) (k + 1)
    rw [hockey_stick k n, choose_succ_succ (n + 1) k]; omega

theorem sumN_choose_succ (n : Nat) : ∀ m,
    sumN (fun k => choose (n + 1) k) (m + 1) = sumN (choose n) (m + 1) + sumN (choose n) m
  | 0 => by show 0 + choose (n + 1) 0 = 0 + choose n 0 + 0; rw [choose_zero_right, choose_zero_right]
  | m + 1 => by
    show sumN (fun k => choose (n + 1) k) (m + 1) + choose (n + 1) (m + 1)
      = (sumN (choose n) (m + 1) + choose n (m + 1)) + sumN (choose n) (m + 1)
    rw [sumN_choose_succ n m, choose_succ_succ]
    show sumN (choose n) (m + 1) + sumN (choose n) m + (choose n m + choose n (m + 1))
      = sumN (choose n) (m + 1) + choose n (m + 1) + (sumN (choose n) m + choose n m)
    omega

/-- **`Σ_{k ≤ n} C(n, k) = 2ⁿ`**。 -/
theorem sum_choose_nat : ∀ n, sumN (choose n) (n + 1) = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    rw [show sumN (choose (n + 1)) (n + 1 + 1) = sumN (fun k => choose (n + 1) k) (n + 1 + 1) from rfl,
      sumN_choose_succ n (n + 1), Nat.pow_succ, ← sum_choose_nat n]
    show sumN (choose n) (n + 1) + choose n (n + 1) + sumN (choose n) (n + 1) = _
    rw [choose_eq_zero_of_lt (Nat.lt_succ_self n)]; omega

theorem sumN_shift (f : Nat → Nat) : ∀ m, sumN f (m + 1) = f 0 + sumN (fun j => f (j + 1)) m
  | 0 => by show 0 + f 0 = f 0 + 0; omega
  | m + 1 => by
    show sumN f (m + 1) + f (m + 1) = f 0 + (sumN (fun j => f (j + 1)) m + f (m + 1))
    rw [sumN_shift f m]; omega

theorem sumN_mul (c : Nat) (f : Nat → Nat) : ∀ m, sumN (fun j => c * f j) m = c * sumN f m
  | 0 => rfl
  | m + 1 => by
    show sumN (fun j => c * f j) m + c * f m = c * (sumN f m + f m)
    rw [sumN_mul c f m, Nat.mul_add]

/-- **`Σ_{k ≤ n+1} k·C(n + 1, k) = (n + 1)·2ⁿ`**。 -/
theorem sum_mul_choose (n : Nat) : sumN (fun k => k * choose (n + 1) k) (n + 2) = (n + 1) * 2 ^ n := by
  rw [sumN_shift]
  have e : (fun j => (j + 1) * choose (n + 1) (j + 1)) = fun j => (n + 1) * choose n j :=
    funext fun j => succ_mul_choose n j
  show 0 * choose (n + 1) 0 + sumN (fun j => (j + 1) * choose (n + 1) (j + 1)) (n + 1) = _
  rw [e, sumN_mul, Nat.zero_mul, Nat.zero_add]
  show (n + 1) * sumN (choose n) (n + 1) = _
  rw [sum_choose_nat]

end Binomial

end Minilib
