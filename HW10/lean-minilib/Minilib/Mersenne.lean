/-
# Minilib.Mersenne

**Mersenne 與 Fermat 質數的必要條件**。**本層零公理**，依賴 `NumberTheory`。

- `sub_one_dvd_pow_sub_one`：`x − 1 ∣ xᵏ − 1`（`x ≥ 1`）。
- **`prime_of_mersenne`**：`2ⁿ − 1` 是質數 ⇒ `n` 是質數（`n = de` ⇒ `2ᵈ − 1 ∣ 2ⁿ − 1`）。
- `add_one_dvd_pow_odd`：`x + 1 ∣ x^(2j+1) + 1`（在整數中歸納，再轉回自然數）。
- **`fermat_prime_odd_factor`**：`n ≥ 1`、`2ⁿ + 1` 是質數 ⇒ `n` 的奇因數只有 1（即 `n` 是 2 的冪）。
-/

import Minilib.NumberTheory

set_option autoImplicit false

namespace Minilib

namespace NumberTheory

theorem sub_one_dvd_pow_sub_one {x : Nat} (hx : 1 ≤ x) : ∀ k, x - 1 ∣ x ^ k - 1
  | 0 => by simp
  | k + 1 => by
    have ih := sub_one_dvd_pow_sub_one hx k
    obtain ⟨Q, hQ⟩ : ∃ Q, x ^ k = Q + 1 := ⟨x ^ k - 1, by have := Nat.one_le_pow k x hx; omega⟩
    obtain ⟨z, rfl⟩ : ∃ z, x = z + 1 := ⟨x - 1, by omega⟩
    have e : (z + 1) ^ (k + 1) - 1 = (z + 1) * ((z + 1) ^ k - 1) + (z + 1 - 1) := by
      rw [Nat.pow_succ, hQ]
      have : (Q + 1) * (z + 1) = (z + 1) * Q + z + 1 := by grind
      rw [this]; simp only [Nat.add_sub_cancel]
    rw [e]; exact Nat.dvd_add (Nat.dvd_mul_left_of_dvd ih _) (Nat.dvd_refl _)

/-- **`2ⁿ − 1` 是質數 ⇒ `n` 是質數**。 -/
theorem prime_of_mersenne {n : Nat} (hp : Prime (2 ^ n - 1)) : Prime n := by
  have h2 := hp.left
  have hn : 2 ≤ n := by
    rcases (show n = 0 ∨ n = 1 ∨ 2 ≤ n by omega) with e | e | e
    · subst e; simp at h2
    · subst e; simp at h2
    · exact e
  refine ⟨hn, fun d hd => ?_⟩
  obtain ⟨e, rfl⟩ := hd
  have hdvd : 2 ^ d - 1 ∣ 2 ^ (d * e) - 1 := by
    rw [Nat.pow_mul]; exact sub_one_dvd_pow_sub_one (Nat.one_le_two_pow) e
  rcases hp.right _ hdvd with h1 | h1
  · left
    have : 2 ^ d = 2 ^ 1 := by have := Nat.one_le_two_pow (n := d); omega
    exact (Nat.pow_right_inj (by decide)).mp this
  · right
    have : 2 ^ d = 2 ^ (d * e) := by
      have := Nat.one_le_two_pow (n := d); have := Nat.one_le_two_pow (n := d * e); omega
    exact (Nat.pow_right_inj (by decide)).mp this

theorem add_one_dvd_pow_odd_int (x : Int) : ∀ j : Nat, x + 1 ∣ x ^ (2 * j + 1) + 1
  | 0 => by rw [show 2 * 0 + 1 = 1 from rfl, Int.pow_one]; exact Int.dvd_refl _
  | j + 1 => by
    have ih := add_one_dvd_pow_odd_int x j
    have e : x ^ (2 * (j + 1) + 1) + 1 = x * x * (x ^ (2 * j + 1) + 1) - (x - 1) * (x + 1) := by
      rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, Int.pow_add]; grind
    rw [e]; exact Int.dvd_sub (Int.dvd_mul_of_dvd_right ih) (Int.dvd_mul_left _ _)

theorem add_one_dvd_pow_odd (x j : Nat) : x + 1 ∣ x ^ (2 * j + 1) + 1 := by
  have := add_one_dvd_pow_odd_int (x : Int) j
  exact Int.natCast_dvd_natCast.mp (by push_cast; exact this)

/-- **`n ≥ 1`、`2ⁿ + 1` 是質數 ⇒ `n` 沒有大於 1 的奇因數**（`n` 是 2 的冪）。 -/
theorem fermat_prime_odd_factor {n m : Nat} (hn : 0 < n) (hp : Prime (2 ^ n + 1)) (hm : m % 2 = 1) (hd : m ∣ n) :
    m = 1 := by
  obtain ⟨e, rfl⟩ := hd
  obtain ⟨j, rfl⟩ : ∃ j, m = 2 * j + 1 := ⟨m / 2, by omega⟩
  have hdvd : 2 ^ e + 1 ∣ 2 ^ ((2 * j + 1) * e) + 1 := by
    rw [Nat.mul_comm, Nat.pow_mul]; exact add_one_dvd_pow_odd _ j
  rcases hp.right _ hdvd with h1 | h1
  · -- `2ᵉ + 1 = 1` 不可能
    have := Nat.one_le_two_pow (n := e); omega
  · have h' : 2 ^ e = 2 ^ ((2 * j + 1) * e) := by omega
    have := (Nat.pow_right_inj (by decide)).mp h'
    rcases Nat.eq_zero_or_pos e with he | he
    · subst he; omega
    · have : (2 * j + 1) * e = 1 * e := by omega
      have := Nat.eq_of_mul_eq_mul_right he this
      omega

end NumberTheory

end Minilib
