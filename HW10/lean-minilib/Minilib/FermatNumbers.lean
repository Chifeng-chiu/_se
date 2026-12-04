/-
# Minilib.FermatNumbers

**Fermat 數兩兩互質**。**本層零公理**，依賴 `NumberTheory`。

- `fermat n = 2^(2ⁿ) + 1`；`prodF n = F₀F₁⋯Fₙ₋₁`。
- `prodF_add_two`：**`F₀F₁⋯Fₙ₋₁ = Fₙ − 2`**（`x = 2^(2ⁿ)`：`(x − 1)(x + 1) + 2 = x² + 1`）。
- **`fermat_coprime`**：`m < n` ⇒ `gcd(Fₘ, Fₙ) = 1`（公因數整除 `Fₙ − prodF n = 2`，而 `Fₘ` 是奇數）。
-/

import Minilib.NumberTheory

set_option autoImplicit false

namespace Minilib

namespace NumberTheory

/-- Fermat 數 `2^(2ⁿ) + 1`。 -/
def fermat (n : Nat) : Nat := 2 ^ (2 ^ n) + 1

/-- `F₀F₁⋯Fₙ₋₁`。 -/
def prodF : Nat → Nat
  | 0 => 1
  | n + 1 => prodF n * fermat n

/-- **`F₀⋯Fₙ₋₁ + 2 = Fₙ`**。 -/
theorem prodF_add_two (n : Nat) : prodF n + 2 = fermat n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold fermat at *
    show prodF n * (2 ^ 2 ^ n + 1) + 2 = 2 ^ 2 ^ (n + 1) + 1
    rw [Nat.pow_succ, Nat.pow_mul]
    generalize 2 ^ 2 ^ n = x at *
    have : prodF n + 1 = x := by omega
    subst this; grind

theorem fermat_dvd_prodF {m : Nat} : ∀ n, m < n → fermat m ∣ prodF n
  | 0, h => absurd h (by omega)
  | n + 1, h => by
    rcases Nat.lt_or_ge m n with h' | h'
    · exact Nat.dvd_trans (fermat_dvd_prodF n h') (Nat.dvd_mul_right _ _)
    · rw [show m = n by omega]; exact Nat.dvd_mul_left _ _

theorem fermat_odd (m : Nat) : fermat m % 2 = 1 := by
  unfold fermat
  obtain ⟨k, hk⟩ : ∃ k, 2 ^ m = k + 1 := ⟨2 ^ m - 1, by have := Nat.one_le_two_pow (n := m); omega⟩
  rw [hk, Nat.pow_succ]; omega

/-- **Fermat 數兩兩互質**。 -/
theorem fermat_coprime {m n : Nat} (h : m < n) : Nat.gcd (fermat m) (fermat n) = 1 := by
  have h1 : Nat.gcd (fermat m) (fermat n) ∣ prodF n :=
    Nat.dvd_trans (Nat.gcd_dvd_left _ _) (fermat_dvd_prodF n h)
  have h2 : Nat.gcd (fermat m) (fermat n) ∣ 2 := by
    have := (Nat.dvd_add_right h1).mp (by rw [prodF_add_two]; exact Nat.gcd_dvd_right _ _)
    exact this
  have hodd := fermat_odd m
  generalize hd : Nat.gcd (fermat m) (fermat n) = d at h2
  have hle := Nat.le_of_dvd (by decide) h2
  have hdm : d ∣ fermat m := hd ▸ Nat.gcd_dvd_left _ _
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with e | e | e
  · subst e; have := Nat.eq_zero_of_zero_dvd h2; omega
  · exact e
  · subst e; omega

end NumberTheory

end Minilib
