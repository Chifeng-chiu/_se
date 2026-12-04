/-
# Minilib.QuadResidue

**`−1` 何時是模 `p` 的平方**，以及 **`4k + 1` 型質數有無限多個**。**本層零公理**，依賴 `TwoSquares`。

- 奇質數 `p`：`p ∣ x² + 1` ⇒ `p ≡ 1 (mod 4)`（`mod_four_of_dvd_sq_add_one`）：
  費馬小定理 `x^{p−1} ≡ 1`，而 `x^{p−1} = (x²)^{(p−1)/2} ≡ (−1)^{(p−1)/2}`，所以 `(p − 1)/2` 是偶數。
- 與 v1.25 合起來：**`−1` 是模 `p` 的平方 ⇔ `p ≡ 1 (mod 4)`**（`neg_one_sq_iff`）。
- **`4k + 1` 型質數有無限多個**（`exists_prime_mod_four_one`）：`(2·n!)² + 1` 的質因數 `p` 是奇數、`p > n`，
  且 `p ≡ 1 (mod 4)`。
-/

import Minilib.TwoSquares

set_option autoImplicit false

namespace Minilib

namespace NumberTheory

/-- `(p − 1)ᵐ mod p`：偶次為 1，奇次為 `p − 1`。 -/
theorem pow_pred_mod {p : Nat} (hp : 2 ≤ p) : ∀ m : Nat,
    (p - 1) ^ m % p = if m % 2 = 0 then 1 else p - 1
  | 0 => by simp [Nat.mod_eq_of_lt (show 1 < p by omega)]
  | m + 1 => by
    rw [Nat.pow_succ, Nat.mul_mod, pow_pred_mod hp m, Nat.mod_eq_of_lt (show p - 1 < p by omega)]
    by_cases h : m % 2 = 0
    · rw [ite_eq_left h, ite_eq_right (by omega), Nat.one_mul, Nat.mod_eq_of_lt (show p - 1 < p by omega)]
    · rw [ite_eq_right h, ite_eq_left (by omega)]
      -- `(p − 1)² = p(p − 2) + 1`
      have : (p - 1) * (p - 1) = p * (p - 2) + 1 := by
        obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
        simp only [show q + 2 - 1 = q + 1 by omega, show q + 2 - 2 = q by omega]; grind
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (show 1 < p by omega)]

/-- 奇質數。 -/
theorem odd_of_prime {p : Nat} (hp : Prime p) (h2 : p ≠ 2) : p % 2 = 1 := by
  refine by_contra fun h => ?_
  rcases hp.2 2 (Nat.dvd_of_mod_eq_zero (by omega)) with h' | h'
  · omega
  · exact h2 h'.symm

/-- **奇質數 `p ∣ x² + 1` ⇒ `p ≡ 1 (mod 4)`**。 -/
theorem mod_four_of_dvd_sq_add_one {p x : Nat} (hp : Prime p) (h2 : p ≠ 2) (h : p ∣ x * x + 1) :
    p % 4 = 1 := by
  have hp2 := hp.left
  have hodd := odd_of_prime hp h2
  have hx : ¬ p ∣ x := fun hd => by
    have := (Nat.dvd_add_right (Nat.dvd_mul_right_of_dvd hd x)).mp h
    have := Nat.le_of_dvd (by omega) this; omega
  have hf := fermat_mod hp hx
  obtain ⟨m, hm⟩ : ∃ m, p - 1 = 2 * m := ⟨(p - 1) / 2, by omega⟩
  -- `x² ≡ p − 1`
  have hsq : x * x % p = p - 1 := by
    obtain ⟨c, hc⟩ := h
    have : x * x = p * (c - 1) + (p - 1) := by
      have hc1 : 1 ≤ c := by rcases c with _ | c <;> simp_all
      obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; rw [Nat.mul_succ] at hc; omega
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (show p - 1 < p by omega)]
  rw [hm, Nat.pow_mul, Nat.pow_mod, show x ^ 2 = x * x from Nat.pow_two x, hsq,
    pow_pred_mod hp2] at hf
  by_cases hme : m % 2 = 0
  · omega
  · rw [ite_eq_right hme] at hf; omega

/-- **`−1` 是模 `p` 的平方 ⇔ `p ≡ 1 (mod 4)`**（奇質數 `p`）。 -/
theorem neg_one_sq_iff {p : Nat} (hp : Prime p) (h2 : p ≠ 2) :
    (∃ x, p ∣ x * x + 1) ↔ p % 4 = 1 := by
  refine ⟨fun ⟨x, hx⟩ => mod_four_of_dvd_sq_add_one hp h2 hx, fun h4 => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, p = 4 * m + 1 := ⟨p / 4, by omega⟩
  refine ⟨fact (2 * m), Int.natCast_dvd_natCast.mp ?_⟩
  have := sq_eq_neg_one hp
  push_cast; exact this

/-- **`4k + 1` 型質數有無限多個**。 -/
theorem exists_prime_mod_four_one (n : Nat) : ∃ p, n < p ∧ Prime p ∧ p % 4 = 1 := by
  obtain ⟨x, hx⟩ : ∃ x, x = 2 * fact n := ⟨_, rfl⟩
  have hfp := fact_pos n
  obtain ⟨p, hp, hpd⟩ := exists_prime_dvd (x * x + 1) (by
    have : 1 ≤ x * x := Nat.mul_le_mul (show 1 ≤ x by omega) (show 1 ≤ x by omega); omega)
  have hp2 := hp.left
  -- `x² + 1` 是奇數，所以 `p ≠ 2`
  have hne2 : p ≠ 2 := fun e => by
    subst e
    have : (x * x + 1) % 2 = 1 := by rw [hx]; simp [Nat.mul_assoc, Nat.add_mod, Nat.mul_mod_right]
    omega
  refine ⟨p, ?_, hp, mod_four_of_dvd_sq_add_one hp hne2 hpd⟩
  -- `p ≤ n` ⇒ `p ∣ n!` ⇒ `p ∣ 1`
  refine Nat.lt_of_not_le fun hle => ?_
  have h1 : p ∣ x * x := Nat.dvd_mul_right_of_dvd (by rw [hx]; exact Nat.dvd_mul_left_of_dvd (dvd_fact (by omega) hle) 2) x
  have := (Nat.dvd_add_right h1).mp hpd
  have := Nat.le_of_dvd (by omega) this; omega

end NumberTheory

end Minilib
