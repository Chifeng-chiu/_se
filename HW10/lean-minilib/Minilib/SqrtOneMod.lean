/-
# Minilib.SqrtOneMod

**模質數時 `1` 只有兩個平方根**。**本層零公理**，依賴 `QuadResidue`。

- **`sq_eq_one_mod`**：`x² ≡ 1 (mod p)` ⇒ `x ≡ 1` 或 `x ≡ −1`（`p ∣ (x − 1)(x + 1)`，Euclid 引理）。
- **`pow_half_mod`**（Euler 判別法的一半）：奇質數 `p ∤ a` ⇒ `a^((p−1)/2) ≡ ±1 (mod p)`
  （它的平方是 `a^{p−1} ≡ 1`，費馬小定理）。
-/

import Minilib.QuadResidue

set_option autoImplicit false

namespace Minilib

namespace NumberTheory

/-- **`x² ≡ 1 (mod p)` ⇒ `x ≡ ±1 (mod p)`**。 -/
theorem sq_eq_one_mod {p x : Nat} (hp : Prime p) (h : x * x % p = 1) : x % p = 1 ∨ x % p = p - 1 := by
  have hp2 := hp.left
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := by
    rcases x with _ | y
    · simp at h
    · exact ⟨y, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, (y + 1) * (y + 1) = p * q + 1 := ⟨(y + 1) * (y + 1) / p, by
    have := Nat.div_add_mod ((y + 1) * (y + 1)) p; rw [h] at this; omega⟩
  have hd : p ∣ y * (y + 2) := ⟨q, by grind⟩
  rcases euclid_lemma hp hd with ⟨c, hc⟩ | ⟨c, hc⟩
  · left; rw [hc, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  · right
    obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := by
      rcases c with _ | d
      · simp at hc
      · exact ⟨d, rfl⟩
    rw [Nat.mul_succ] at hc
    rw [show y + 1 = p * d + (p - 1) by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

/-- **`a^((p−1)/2) ≡ ±1 (mod p)`**（`p` 奇質數、`p ∤ a`）。 -/
theorem pow_half_mod {p a : Nat} (hp : Prime p) (h2 : p ≠ 2) (ha : ¬ p ∣ a) :
    a ^ ((p - 1) / 2) % p = 1 ∨ a ^ ((p - 1) / 2) % p = p - 1 := by
  have hodd := odd_of_prime hp h2
  apply sq_eq_one_mod hp
  rw [← Nat.pow_add, show (p - 1) / 2 + (p - 1) / 2 = p - 1 by omega]
  exact fermat_mod hp ha

end NumberTheory

end Minilib
