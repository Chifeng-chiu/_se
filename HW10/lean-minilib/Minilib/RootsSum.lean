/-
# Minilib.RootsSum

**單位根之和為 0**：`ω = cis(2π/n)`（`n ≥ 2`）⇒ `1 + ω + ω² + ⋯ + ωⁿ⁻¹ = 0`。**本層零公理**，
依賴 `RootsOfUnity`、`Binomial`。

- `omega_ne_one`：`ω ≠ 1`（v1.34：`k = 1` 與 `k = 0` 兩個單位根不同）。
- **`sum_roots_of_unity`**：等比求和 `(1 − ω)·Σ ωᵏ = 1 − ωⁿ = 0`，而 `1 − ω ≠ 0`。
-/

import Minilib.RootsOfUnity
import Minilib.Binomial

set_option autoImplicit false

namespace Minilib

namespace Complex

open LinearOrderedField Ring CommRing Field Real RealAnalysis Trig Binomial

/-- 本原 `n` 次單位根 `ω = cis(2π/n)`。 -/
noncomputable def omega (n : Nat) : Complex := cis (natCast 1 * (pi + pi) * Field.inv (natCast n))

theorem omega_ne_one {n : Nat} (hn : 2 ≤ n) : omega n ≠ 1 := by
  have h := roots_distinct (n := n) (k := 1) (l := 0) (by omega) (by omega) (by omega)
  intro e; apply h; unfold omega at e; rw [e]
  rw [show natCast 0 * (pi + pi) * Field.inv (natCast n) = (0 : Real) by
    rw [show natCast 0 = (0 : Real) from rfl, zero_mul, zero_mul], cis_zero]

/-- **`1 + ω + ⋯ + ωⁿ⁻¹ = 0`**（`n ≥ 2`）。 -/
theorem sum_roots_of_unity {n : Nat} (hn : 2 ≤ n) :
    sumRange (fun k => npow (omega n) k) n = 0 := by
  have hg := geom_sum (omega n) n
  rw [show npow (omega n) n = 1 from root_of_unity (by omega) 1, sub_self] at hg
  have hne : (1 : Complex) - omega n ≠ 0 := fun e => omega_ne_one hn (by
    have : (1 : Complex) - omega n + omega n = 0 + omega n := by rw [e]
    rw [sub_add_cancel, zero_add] at this; exact this.symm)
  have := congrArg (fun t => Field.inv (1 - omega n) * t) hg
  simp only [← mul_assoc, Field.inv_mul_cancel _ hne, one_mul, mul_zero] at this
  exact this

end Complex

end Minilib
