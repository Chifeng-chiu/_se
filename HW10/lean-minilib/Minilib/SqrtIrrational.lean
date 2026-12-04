/-
# Minilib.SqrtIrrational

**`√n` 是無理數，除非 `n` 是完全平方**。**本層零公理**（用到完備性：平方根），依賴 `Sqrt`。

- **`sq_of_mul_self_eq`**（自然數）：`x² = n·y²`、`y ≠ 0` ⇒ `n = r²`。約去 `g = gcd(x, y)`：`x = ag`、`y = bg`、
  `a, b` 互質，`a² = n b²`，所以 `b² ∣ a²` 而 `gcd(b², a²) = 1`，`b = 1`。
- **`sqrt_irrational`**：`x/y = √n` ⇒ `n` 是完全平方。
-/

import Minilib.Sqrt

set_option autoImplicit false

namespace Minilib

namespace NumberTheory

/-- **`x² = n·y²`（`y ≠ 0`）⇒ `n` 是完全平方**。 -/
theorem sq_of_mul_self_eq {x y n : Nat} (hy : y ≠ 0) (h : x * x = n * (y * y)) : ∃ r, n = r * r := by
  have hg : 0 < Nat.gcd x y := Nat.gcd_pos_of_pos_right x (Nat.pos_of_ne_zero hy)
  have hcop := Nat.coprime_div_gcd_div_gcd hg
  generalize ha : x / Nat.gcd x y = a at hcop
  generalize hb : y / Nat.gcd x y = b at hcop
  have hxa : x = a * Nat.gcd x y := by rw [← ha, Nat.div_mul_cancel (Nat.gcd_dvd_left x y)]
  have hyb : y = b * Nat.gcd x y := by rw [← hb, Nat.div_mul_cancel (Nat.gcd_dvd_right x y)]
  generalize Nat.gcd x y = g at hg hxa hyb
  subst hxa hyb
  have hgg : 0 < g * g := Nat.mul_pos hg hg
  have h2 : a * a = n * (b * b) := by
    apply Nat.eq_of_mul_eq_mul_left hgg
    have : g * g * (a * a) = a * g * (a * g) := by grind
    rw [this, h]; grind
  have hba : Nat.Coprime b a := hcop.symm
  have c1 : Nat.Coprime (a * a) b := (hba.mul_right hba).symm
  have c2 : Nat.Coprime (b * b) (a * a) := (c1.mul_right c1).symm
  have hb1 := c2.eq_one_of_dvd ⟨n, by rw [h2, Nat.mul_comm]⟩
  exact ⟨a, by rw [h2, hb1, Nat.mul_one]⟩

end NumberTheory

namespace Real

open LinearOrderedField Ring CommRing Field

/-- **`x/y = √n` ⇒ `n` 是完全平方**（即非平方數的平方根是無理數）。 -/
theorem sqrt_irrational {n x y : Nat} (hy : y ≠ 0) (h : natCast x * Field.inv (natCast y) = sqrt (natCast n)) :
    ∃ r, n = r * r := by
  have hypos : (0 : Real) < natCast y := natCast_pos y (Nat.pos_of_ne_zero hy)
  have hw : Field.inv (natCast y) * natCast y = 1 := Field.inv_mul_cancel _ (Ne.symm hypos.right)
  have hsq : natCast x * Field.inv (natCast y) * (natCast x * Field.inv (natCast y)) = natCast n := by
    rw [h]; exact mul_self_sqrt (natCast_nonneg n)
  have hreal : natCast x * natCast x = natCast n * (natCast y * natCast y) := by grind
  have hnat : x * x = n * (y * y) := by
    apply natCast_inj
    rw [natCast_mul, natCast_mul, natCast_mul]
    exact hreal
  exact NumberTheory.sq_of_mul_self_eq hy hnat

end Real

end Minilib
