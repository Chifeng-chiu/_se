/-
# Minilib.ExpLimit

**`(1 + x/n)ⁿ → eˣ`**（對所有實數 `x`）。**本層零公理**（用到完備性），依賴 `FactUpper`（`npow_mul'`）。

記 `m = n + 1`、`y = x/m`；`|x| ≤ m` 時 `−1 ≤ y ≤ 1`。

- 上界：`(1 + y)ᵐ ≤ e^{my} = eˣ`（v1.46）。
- 下界：`e^{−y} ≥ 1 − y` 乘上 `(1 + y)eʸ ≥ 0` 得 `1 + y ≥ (1 − y²)eʸ`；取 `m` 次方並用 Bernoulli
  `(1 − y²)ᵐ ≥ 1 − m y² = 1 − x y`：`(1 + y)ᵐ ≥ (1 − xy)eˣ`。
- **`tendsTo_compound`**：`|eˣ − (1 + y)ᵐ| ≤ x² eˣ / m → 0`。
-/

import Minilib.FactUpper

set_option autoImplicit false

namespace Minilib

namespace Log

open LinearOrderedField Ring CommRing Field Real RealAnalysis Series Exp

/-- `(1 + x/(n + 1))ⁿ⁺¹`。 -/
noncomputable def compoundSeq (x : Real) (n : Nat) : Real := npow (1 + x * inv (natCast n + 1)) (n + 1)

/-- `|x| ≤ m` ⇒ `(1 − x·y)·eˣ ≤ (1 + y)ᵐ ≤ eˣ`，`y = x/m`。 -/
theorem compoundSeq_bounds (x : Real) (n : Nat) (hx : LinearOrderedField.abs x ≤ natCast n + 1) :
    (1 - x * (x * inv (natCast n + 1))) * exp x ≤ compoundSeq x n ∧ compoundSeq x n ≤ exp x := by
  obtain ⟨m, hm⟩ : ∃ m, m = natCast n + 1 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = x * inv m := ⟨_, rfl⟩
  unfold compoundSeq; rw [← hm] at hx ⊢; rw [← hy]
  have hm0 : 0 < m := by rw [hm]; exact natCast_succ_pos n
  have im : m * inv m = 1 := mul_inv_cancel m (fun e => hm0.2 e.symm)
  have hmy : m * y = x := by rw [hy, CommRing.mul_comm x, ← mul_assoc, im, one_mul]
  have hmy' : natCast (n + 1) * y = x := by rw [show natCast (n + 1) = m from hm.symm]; exact hmy
  -- `−1 ≤ y ≤ 1`
  have hxb : -m ≤ x ∧ x ≤ m := by grind [LinearOrderedField.abs]
  have hi := le_of_lt (inv_pos hm0)
  have y1 := mul_le_mul_right hxb.2 hi
  have y2 := mul_le_mul_right hxb.1 hi
  rw [im] at y1; rw [← hy] at y1 y2
  have e2 : -m * inv m = -1 := by grind
  rw [e2] at y2
  have hy1 : 0 ≤ 1 + y := by grind
  have hyy : 0 ≤ 1 - y * y := by have := mul_nonneg (show 0 ≤ 1 - y by grind) hy1; grind
  constructor
  · -- 下界
    have h1 := add_one_le_exp (-y)
    have hee : exp (-y) * exp y = 1 := by rw [← exp_add, show -y + y = 0 by grind, exp_zero]
    have h2 := mul_le_mul_right h1 (mul_nonneg hy1 (le_of_lt (exp_pos y)))
    have key : (1 - y * y) * exp y ≤ 1 + y := by
      have e : exp (-y) * ((1 + y) * exp y) = 1 + y := by
        rw [CommRing.mul_comm (1 + y), ← mul_assoc, hee, one_mul]
      rw [e] at h2; grind
    have hp := npow_le_npow (mul_nonneg hyy (le_of_lt (exp_pos y))) key (n + 1)
    rw [npow_mul', npow_exp, hmy'] at hp
    have hb := bernoulli (x := -(y * y)) (by grind) (n + 1)
    rw [show natCast (n + 1) = m from hm.symm] at hb
    have hb' := mul_le_mul_right hb (le_of_lt (exp_pos x))
    have e3 : m * -(y * y) = -(x * y) := by rw [← hmy]; grind
    rw [e3, show (1 : Real) + -(y * y) = 1 - y * y by grind] at hb'
    grind
  · have := one_add_npow_le_exp hy1 (n + 1); rw [hmy'] at this; exact this

/-- **`(1 + x/n)ⁿ → eˣ`**。 -/
theorem tendsTo_compound (x : Real) : SeqTendsTo (compoundSeq x) (exp x) := by
  intro ε hε
  have hex := exp_pos x
  obtain ⟨N, hN⟩ := archimedean (x * x * exp x * inv ε + LinearOrderedField.abs x)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, m = natCast n + 1 := ⟨_, rfl⟩
  have hNn := natCast_le_natCast hn
  have hA : 0 ≤ x * x * exp x * inv ε :=
    mul_nonneg (mul_nonneg (sq_nonneg x) (le_of_lt hex)) (le_of_lt (inv_pos hε))
  have hax := abs_nonneg x
  have hxm : LinearOrderedField.abs x ≤ natCast n + 1 := by grind
  obtain ⟨lo, hi⟩ := compoundSeq_bounds x n hxm
  rw [← hm] at lo
  have hm0 : 0 < m := by rw [hm]; exact natCast_succ_pos n
  have im : m * inv m = 1 := mul_inv_cancel m (fun e => hm0.2 e.symm)
  have hie : inv ε * ε = 1 := inv_mul_cancel ε (fun e => hε.2 e.symm)
  -- `x²eˣ < ε m`
  have h1 := mul_lt_mul_right (show x * x * exp x * inv ε < m by grind) hε
  rw [mul_assoc, hie, mul_one] at h1
  have h2 := mul_lt_mul_right h1 (inv_pos hm0)
  have e : m * ε * inv m = ε := by rw [CommRing.mul_comm m, mul_assoc, im, mul_one]
  rw [e] at h2
  have e2 : (1 - x * (x * inv m)) * exp x = exp x - x * x * exp x * inv m := by grind
  rw [e2] at lo
  show LinearOrderedField.abs (compoundSeq x n - exp x) < ε
  grind [LinearOrderedField.abs]

end Log

end Minilib
