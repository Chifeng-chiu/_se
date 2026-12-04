/-
# Minilib.Catalan

**Catalan 數是整數**：`Cₙ = C(2n, n) − C(2n, n + 1)` 滿足 `(n + 1)·Cₙ = C(2n, n)`，故 `(n + 1) ∣ C(2n, n)`。
**本層零公理**，依賴 `BinomUnimodal`。

- `succ_mul_choose_succ`：`(n + 1)·C(2n, n + 1) = n·C(2n, n)`（兩次吸收恆等式＋對稱 `C(2n−1, n) = C(2n−1, n−1)`）。
- **`catalan_mul`**：`(n + 1)·Cₙ = C(2n, n)`；**`succ_dvd_central`**：`(n + 1) ∣ C(2n, n)`。
-/

import Minilib.BinomUnimodal

set_option autoImplicit false

namespace Minilib

namespace Binomial

/-- `(n + 1)·C(2n, n + 1) = n·C(2n, n)`。 -/
theorem succ_mul_choose_succ : ∀ n, (n + 1) * choose (n + n) (n + 1) = n * choose (n + n) n
  | 0 => rfl
  | j + 1 => by
    have h1 := succ_mul_choose (j + j + 1) (j + 1)
    have h2 := succ_mul_choose (j + j + 1) j
    have hs := choose_symm (n := j + j + 1) (k := j) (by omega)
    rw [show j + j + 1 - j = j + 1 by omega] at hs
    rw [show j + 1 + (j + 1) = j + j + 1 + 1 by omega]
    rw [h1, ← hs, ← h2]

/-- Catalan 數 `Cₙ = C(2n, n) − C(2n, n + 1)`。 -/
def catalan (n : Nat) : Nat := choose (n + n) n - choose (n + n) (n + 1)

/-- **`(n + 1)·Cₙ = C(2n, n)`**。 -/
theorem catalan_mul (n : Nat) : (n + 1) * catalan n = choose (n + n) n := by
  have hle := choose_le_central n (n + 1)
  have h := succ_mul_choose_succ n
  unfold catalan
  rw [Nat.mul_sub, h]
  have : (n + 1) * choose (n + n) n = n * choose (n + n) n + choose (n + n) n := by grind
  omega

/-- **`(n + 1) ∣ C(2n, n)`**。 -/
theorem succ_dvd_central (n : Nat) : n + 1 ∣ choose (n + n) n := ⟨catalan n, (catalan_mul n).symm⟩

end Binomial

end Minilib
