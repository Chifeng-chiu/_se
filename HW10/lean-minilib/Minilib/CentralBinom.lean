/-
# Minilib.CentralBinom

**中央二項式係數** `C(2n, n)`。**本層零公理**，依賴 `Vandermonde`。

- **`sum_choose_sq`**：`Σ_{k≤n} C(n, k)² = C(2n, n)`（Vandermonde 取 `m = r = n`，再用對稱性 `C(n, n − k) = C(n, k)`）。
- **`central_le_four_pow`**：`C(2n, n) ≤ 4ⁿ`（單項 `≤ Σ_k C(2n, k) = 2²ⁿ`）。
-/

import Minilib.Vandermonde

set_option autoImplicit false

namespace Minilib

namespace Binomial

/-- **`Σ_{k≤n} C(n, k)² = C(2n, n)`**。 -/
theorem sum_choose_sq (n : Nat) : sumN (fun k => choose n k * choose n k) (n + 1) = choose (n + n) n := by
  rw [← vandermonde n n n]
  exact sumN_congr fun j hj => by rw [choose_symm (show j ≤ n by omega)]

theorem le_sumN (f : Nat → Nat) {j m : Nat} (h : j < m) : f j ≤ sumN f m := by
  induction m with
  | zero => omega
  | succ m ih =>
    show f j ≤ sumN f m + f m
    rcases Nat.lt_or_ge j m with h' | h'
    · have := ih h'; omega
    · rw [show j = m by omega]; omega

/-- **`C(2n, n) ≤ 4ⁿ`**。 -/
theorem central_le_four_pow (n : Nat) : choose (n + n) n ≤ 4 ^ n := by
  have h := le_sumN (choose (n + n)) (show n < n + n + 1 by omega)
  rw [sum_choose_nat, show n + n = 2 * n by omega, Nat.pow_mul] at h
  rw [show n + n = 2 * n by omega]; exact h

end Binomial

end Minilib
