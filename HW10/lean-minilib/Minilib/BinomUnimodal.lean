/-
# Minilib.BinomUnimodal

**二項式係數的單峰性**與 **`4ⁿ ≤ (2n + 1)·C(2n, n)`**。**本層零公理**，依賴 `CentralBinom`。

- `choose_le_succ`：`2k + 1 ≤ m` ⇒ `C(m, k) ≤ C(m, k + 1)`（對 `m` 歸納，Pascal 法則；`m = 2k + 2` 的邊界用對稱性）。
- **`choose_le_central`**：`C(2n, k) ≤ C(2n, n)`（中央係數最大）。
- **`four_pow_le_central`**：`4ⁿ = Σ_k C(2n, k) ≤ (2n + 1)·C(2n, n)`。
-/

import Minilib.CentralBinom

set_option autoImplicit false

namespace Minilib

namespace Binomial

theorem choose_le_succ : ∀ m k, 2 * k + 1 ≤ m → choose m k ≤ choose m (k + 1)
  | 0, _, h => absurd h (by omega)
  | m + 1, 0, _ => by
    rw [choose_zero_right, choose_succ_succ, choose_zero_right]; omega
  | m + 1, j + 1, h => by
    rw [choose_succ_succ m j, choose_succ_succ m (j + 1)]
    have h1 := choose_le_succ m j (by omega)
    rcases Nat.lt_or_ge (2 * j + 3) (m + 1) with h' | h'
    · have h2 := choose_le_succ m (j + 1) (by omega); omega
    · -- `m = 2j + 2`：`C(m + 1, j + 1) = C(m + 1, j + 2)`（對稱）
      have hm : m = 2 * j + 2 := by omega
      have hs := choose_symm (n := m + 1) (k := j + 1) (by omega)
      rw [show m + 1 - (j + 1) = j + 2 by omega, choose_succ_succ, choose_succ_succ] at hs
      omega

theorem choose_le_central_aux (n : Nat) : ∀ d, d ≤ n → choose (n + n) (n - d) ≤ choose (n + n) n
  | 0, _ => by rw [Nat.sub_zero]; exact Nat.le_refl _
  | d + 1, h => by
    have ih := choose_le_central_aux n d (by omega)
    have := choose_le_succ (n + n) (n - (d + 1)) (by omega)
    rw [show n - (d + 1) + 1 = n - d by omega] at this
    omega

/-- **中央係數最大**：`C(2n, k) ≤ C(2n, n)`。 -/
theorem choose_le_central (n k : Nat) : choose (n + n) k ≤ choose (n + n) n := by
  rcases Nat.lt_or_ge n k with h | h
  · rcases Nat.lt_or_ge (n + n) k with h' | h'
    · rw [choose_eq_zero_of_lt h']; exact Nat.zero_le _
    · rw [choose_symm h']
      have := choose_le_central_aux n (k - n) (by omega)
      rwa [show n - (k - n) = n + n - k by omega] at this
  · have := choose_le_central_aux n (n - k) (by omega)
    rwa [show n - (n - k) = k by omega] at this

theorem sumN_le_mul {f : Nat → Nat} {M : Nat} : ∀ m, (∀ j, j < m → f j ≤ M) → sumN f m ≤ m * M
  | 0, _ => Nat.zero_le _
  | m + 1, h => by
    show sumN f m + f m ≤ (m + 1) * M
    have := sumN_le_mul m (fun j hj => h j (by omega)); have := h m (by omega)
    rw [Nat.succ_mul]; omega

/-- **`4ⁿ ≤ (2n + 1)·C(2n, n)`**。 -/
theorem four_pow_le_central (n : Nat) : 4 ^ n ≤ (n + n + 1) * choose (n + n) n := by
  have h := sumN_le_mul (f := choose (n + n)) (M := choose (n + n) n) (n + n + 1)
    (fun j _ => choose_le_central n j)
  rw [sum_choose_nat] at h
  rw [show (4 : Nat) ^ n = 2 ^ (n + n) by rw [show n + n = 2 * n by omega, Nat.pow_mul]]
  exact h

end Binomial

end Minilib
