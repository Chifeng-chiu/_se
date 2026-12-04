/-
# Minilib.PrimeThree

**`4k + 3` 型質數有無限多個**。**本層零公理**，依賴 `QuadResidue`。

- 質因數全是 `4k + 1` 型的正整數本身是 `4k + 1` 型（`mod_four_of_factors`，強歸納）。
- `N = 4·n! − 1 ≡ 3 (mod 4)` 是奇數，所以必有 `4k + 3` 型的質因數 `p`；而 `p ≤ n` 會使 `p ∣ 1`。
-/

import Minilib.QuadResidue

set_option autoImplicit false

namespace Minilib

namespace NumberTheory

/-- 質因數全是 `4k + 1` 型 ⇒ 本身是 `4k + 1` 型。 -/
theorem mod_four_of_factors : ∀ M : Nat, 0 < M → (∀ p, Prime p → p ∣ M → p % 4 = 1) → M % 4 = 1 := by
  intro M
  induction M using Nat.strongRecOn with
  | _ M ih =>
    intro hM h
    by_cases h1 : M = 1
    · subst h1; rfl
    · obtain ⟨p, hp, ⟨c, hc⟩⟩ := exists_prime_dvd M (by omega)
      have hp2 := hp.left
      have hc0 : 0 < c := by rcases c with _ | c <;> simp_all
      have hcM : c < M := by
        rw [hc]; have := Nat.mul_le_mul_right c hp2; omega
      have ihc := ih c hcM hc0 (fun q hq hqc => h q hq (by rw [hc]; exact Nat.dvd_mul_left_of_dvd hqc p))
      rw [hc, Nat.mul_mod, h p hp ⟨c, hc⟩, ihc]

/-- **`4k + 3` 型質數有無限多個**。 -/
theorem exists_prime_mod_four_three (n : Nat) : ∃ p, n < p ∧ Prime p ∧ p % 4 = 3 := by
  have hf := fact_pos n
  obtain ⟨N, hN⟩ : ∃ N, N = 4 * fact n - 1 := ⟨_, rfl⟩
  have hN4 : N % 4 = 3 := by omega
  -- 若所有質因數都是 `4k + 1` 型則 `N ≡ 1`，矛盾
  obtain ⟨p, hp, hpd, hp3⟩ : ∃ p, Prime p ∧ p ∣ N ∧ p % 4 = 3 := by
    refine by_contra fun hno => ?_
    have := mod_four_of_factors N (by omega) fun p hp hpd => by
      have hp2 := hp.left
      have hne2 : p ≠ 2 := fun e => by subst e; omega
      have hodd := odd_of_prime hp hne2
      refine by_contra fun h1 => hno ⟨p, hp, hpd, by omega⟩
    omega
  have hp2 := hp.left
  refine ⟨p, Nat.lt_of_not_le fun hle => ?_, hp, hp3⟩
  -- `p ≤ n` ⇒ `p ∣ 4·n!` 且 `p ∣ 4·n! − 1` ⇒ `p ∣ 1`
  have h1 : p ∣ 4 * fact n := Nat.dvd_mul_left_of_dvd (dvd_fact (by omega) hle) 4
  have h2 : p ∣ 4 * fact n - N := Nat.dvd_sub h1 hpd
  rw [show 4 * fact n - N = 1 by omega] at h2
  have := Nat.le_of_dvd (by omega) h2; omega

end NumberTheory

end Minilib
