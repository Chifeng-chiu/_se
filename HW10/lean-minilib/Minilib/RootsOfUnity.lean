/-
# Minilib.RootsOfUnity

**單位根**。**本層零公理**（用到完備性），依賴 `Polar`。

- `cis(2πk) = 1`；**`cis(2πk/n)ⁿ = 1`**（`root_of_unity`，De Moivre）。
- `(0, π)` 上 `sin > 0`、`(π, 2π)` 上 `sin < 0`，所以 `cis d = 1`、`0 ≤ d < 2π` ⇒ `d = 0`；
  **`cis` 在 `[0, 2π)` 上單射**（`cis_injOn`）。
- **`n` 個單位根兩兩不同**（`roots_distinct`）：`k ≠ l < n` ⇒ `cis(2πk/n) ≠ cis(2πl/n)`。
-/

import Minilib.Polar

set_option autoImplicit false

namespace Minilib

namespace Complex

open LinearOrderedField Ring CommRing Field Real RealAnalysis Trig

/-- `cis(2πk) = 1`。 -/
theorem cis_nat_mul_two_pi : ∀ k : Nat, cis (natCast k * (pi + pi)) = 1
  | 0 => by show cis ((0 : Real) * (pi + pi)) = 1; rw [show (0 : Real) * (pi + pi) = 0 by grind, cis_zero]
  | k + 1 => by
    rw [show natCast (k + 1) * (pi + pi) = natCast k * (pi + pi) + (pi + pi) by
      show (natCast k + 1) * (pi + pi) = _; grind, cis_add_two_pi, cis_nat_mul_two_pi k]

/-- **`cis(2πk/n)ⁿ = 1`**。 -/
theorem root_of_unity {n : Nat} (hn : 0 < n) (k : Nat) :
    npow (cis (natCast k * (pi + pi) * Field.inv (natCast n))) n = 1 := by
  have hk := Field.mul_inv_cancel _ (Ne.symm (natCast_pos n hn).right)
  rw [← de_moivre, show natCast n * (natCast k * (pi + pi) * Field.inv (natCast n)) = natCast k * (pi + pi) by
    grind, cis_nat_mul_two_pi]

/-- `(0, π)` 上 `sin > 0`。 -/
theorem sin_pos_of_lt_pi {x : Real} (h0 : 0 < x) (hx : x < pi) : 0 < sin x := by
  have hmono := sin_strictMono (X := halfPi) (fun t ht h => cos_pos_of_lt_halfPi (le_of_lt ht) h)
  by_cases h1 : x ≤ halfPi
  · have := hmono 0 x (le_refl 0) h0 h1; rwa [sin_zero] at this
  · have hs : sin x = cos (x - halfPi) := by
      rw [show x = halfPi + (x - halfPi) by grind, (sin_add_cos_add halfPi (x - halfPi)).1, sin_halfPi,
        cos_halfPi, show halfPi + (x - halfPi) - halfPi = x - halfPi by grind]; grind
    rw [hs]; exact cos_pos_of_lt_halfPi (by grind) (by unfold pi at hx; grind)

/-- `cis d = 1`、`0 ≤ d < 2π` ⇒ `d = 0`。 -/
theorem eq_zero_of_cis_eq_one {d : Real} (h0 : 0 ≤ d) (h1 : d < pi + pi) (h : cis d = 1) : d = 0 := by
  have hc : cos d = 1 := congrArg Complex.re h
  have hs : sin d = 0 := congrArg Complex.im h
  have hpi := pi_pos
  refine by_contra fun hne => ?_
  have hd : 0 < d := ⟨h0, Ne.symm hne⟩
  by_cases hlt : d < pi
  · have := sin_pos_of_lt_pi hd hlt; grind
  · by_cases heq : d = pi
    · rw [heq, cos_pi] at hc; grind
    · have hgt : pi < d := ⟨le_of_not_lt hlt, fun e => heq e.symm⟩
      have := sin_pos_of_lt_pi (x := d - pi) (by grind) (by grind)
      have e := sin_add_pi (d - pi)
      rw [show d - pi + pi = d by grind, hs] at e; grind

/-- **`cis` 在 `[0, 2π)` 上單射**。 -/
theorem cis_injOn {a b : Real} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a < pi + pi) (hb' : b < pi + pi)
    (h : cis a = cis b) : a = b := by
  have hne : cis a ≠ 0 := fun e => by have := abs_cis a; rw [e, abs_zero] at this; grind
  have key : ∀ x y : Real, 0 ≤ x → x ≤ y → y < pi + pi → cis x = cis y → x = y := fun x y hx hxy hy hcis => by
    have e := cis_add x (y - x)
    rw [show x + (y - x) = y by grind, ← hcis] at e
    have hx0 : cis x ≠ 0 := fun e0 => by have := abs_cis x; rw [e0, abs_zero] at this; grind
    have h1 : cis (y - x) = 1 := (Field.mul_left_cancel _ hx0 _ _ (by rw [← e]; grind)).symm
    have := eq_zero_of_cis_eq_one (by grind) (by grind) h1; grind
  rcases le_total a b with hab | hab
  · exact key a b ha hab hb' h
  · exact (key b a hb hab ha' h.symm).symm

/-- **`n` 個單位根兩兩不同**。 -/
theorem roots_distinct {n k l : Nat} (hk : k < n) (hl : l < n) (hkl : k ≠ l) :
    cis (natCast k * (pi + pi) * Field.inv (natCast n)) ≠ cis (natCast l * (pi + pi) * Field.inv (natCast n)) := by
  intro h
  have hn : (0 : Real) < natCast n := natCast_pos n (by omega)
  have hi := inv_pos hn
  have hni := Field.mul_inv_cancel _ (Ne.symm hn.right)
  have hτ : 0 < pi + pi := by have := pi_pos; grind
  -- `0 ≤ 2πk/n < 2π`
  have hrange : ∀ m : Nat, m < n → 0 ≤ natCast m * (pi + pi) * Field.inv (natCast n) ∧
      natCast m * (pi + pi) * Field.inv (natCast n) < pi + pi := fun m hm => by
    have h1 := natCast_nonneg m
    have h2 := natCast_lt_natCast hm
    refine ⟨mul_nonneg (mul_nonneg h1 (le_of_lt hτ)) (le_of_lt hi), ?_⟩
    have := mul_lt_mul_right (mul_lt_mul_right h2 hτ) hi
    grind
  have := cis_injOn (hrange k hk).1 (hrange l hl).1 (hrange k hk).2 (hrange l hl).2 h
  -- 兩邊乘 `n/(2π)`
  have e : natCast k * (pi + pi) = natCast l * (pi + pi) := by
    have h2 : natCast k * (pi + pi) * Field.inv (natCast n) * natCast n
        = natCast l * (pi + pi) * Field.inv (natCast n) * natCast n := by rw [this]
    grind
  have e2 : natCast k = natCast l :=
    Field.mul_left_cancel (pi + pi) (Ne.symm hτ.right) (natCast k) (natCast l) (by grind)
  exact hkl (natCast_inj e2)

end Complex

end Minilib
