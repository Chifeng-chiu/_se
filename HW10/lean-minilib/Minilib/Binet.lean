/-
# Minilib.Binet

**Binet 公式** `√5·Fₙ = φⁿ − ψⁿ`，`φ = (1 + √5)/2`、`ψ = (1 − √5)/2`。**本層零公理**（用到完備性：平方根），
依賴 `Fibonacci`、`Sqrt`。

- `phi_sq`：`φ² = φ + 1`、`ψ² = ψ + 1`（`(√5)² = 5`）。
- **`binet`**：兩步歸納，`φⁿ⁺² = φⁿ + φⁿ⁺¹`。
-/

import Minilib.Fibonacci
import Minilib.Sqrt

set_option autoImplicit false

namespace Minilib

namespace Real

open LinearOrderedField Ring CommRing Field NumberTheory

/-- `√5`。 -/
noncomputable def sqrt5 : Real := sqrt 5

theorem sqrt5_sq : sqrt5 * sqrt5 = 5 := mul_self_sqrt (le_of_lt (natCast_pos 5 (by decide)))

/-- 黃金比 `φ = (1 + √5)/2`。 -/
noncomputable def phi : Real := (1 + sqrt5) * inv 2

/-- `ψ = (1 − √5)/2`。 -/
noncomputable def psi : Real := (1 - sqrt5) * inv 2

theorem two_inv : (2 : Real) * inv 2 = 1 := mul_inv_cancel _ (fun e => (natCast_pos 2 (by decide)).2 e.symm)

theorem phi_sq : phi * phi = phi + 1 ∧ psi * psi = psi + 1 := by
  have h5 := sqrt5_sq; have hi := two_inv
  have e4 : (4 : Real) * (inv 2 * inv 2) = 1 := by
    rw [show (4 : Real) * (inv 2 * inv 2) = (2 * inv 2) * (2 * inv 2) by grind, hi, one_mul]
  unfold phi psi; constructor <;> grind

theorem phi_sub_psi : phi - psi = sqrt5 := by
  have hi := two_inv; unfold phi psi; grind

theorem natCast_fib_add_two (n : Nat) : natCast (fib (n + 2)) = natCast (fib n) + natCast (fib (n + 1)) :=
  natCast_add _ _

/-- **Binet 公式** `√5·Fₙ = φⁿ − ψⁿ`。 -/
theorem binet : ∀ n : Nat, sqrt5 * natCast (fib n) = npow phi n - npow psi n
  | 0 => by show sqrt5 * 0 = One.one - One.one; rw [mul_zero]; grind
  | 1 => by
    show sqrt5 * natCast 1 = One.one * phi - One.one * psi
    rw [show natCast 1 = (1 : Real) from zero_add 1, show (One.one : Real) = 1 from rfl, mul_one, one_mul, one_mul,
      phi_sub_psi]
  | n + 2 => by
    have h0 := binet n; have h1 := binet (n + 1)
    obtain ⟨hp, hq⟩ := phi_sq
    rw [natCast_fib_add_two]
    have e1 : npow phi (n + 2) = npow phi n * (phi * phi) := by show npow phi n * phi * phi = _; grind
    have e2 : npow psi (n + 2) = npow psi n * (psi * psi) := by show npow psi n * psi * psi = _; grind
    have e3 : npow phi (n + 1) = npow phi n * phi := rfl
    have e4 : npow psi (n + 1) = npow psi n * psi := rfl
    rw [e1, e2, hp, hq]; rw [e3, e4] at h1; grind

end Real

end Minilib
