/-
# Minilib.AMHM

**算術–調和平均不等式** `n² ≤ (Σ aₖ)(Σ 1/aₖ)`（`aₖ > 0`）。**本層零公理**，依賴 `Series`。

- `add_inv_ge_two`：`a, x > 0` ⇒ `a/x + x/a ≥ 2`（`(a − x)² ≥ 0` 除以 `ax`）。
- `cross_sum_ge`：`Σ_{k<n} (aₖ/x + x/aₖ) ≥ 2n`。
- **`am_hm`**：對 `n` 歸納，`(S + x)(T + 1/x) = ST + (S/x + xT) + 1`。
-/

import Minilib.Series

set_option autoImplicit false

namespace Minilib

namespace Series

open LinearOrderedField Ring CommRing Field Real RealAnalysis

theorem add_inv_ge_two {a x : Real} (ha : 0 < a) (hx : 0 < x) : 1 + 1 ≤ a * inv x + x * inv a := by
  have ia : a * inv a = 1 := mul_inv_cancel a (fun e => ha.2 e.symm)
  have ix : x * inv x = 1 := mul_inv_cancel x (fun e => hx.2 e.symm)
  have hp : 0 < inv a * inv x := mul_pos (inv_pos ha) (inv_pos hx)
  have h := mul_le_mul_right (sq_nonneg (a - x)) (le_of_lt hp)
  have e : (a - x) * (a - x) * (inv a * inv x) = a * inv x + x * inv a - (1 + 1) := by
    have : (a - x) * (a - x) * (inv a * inv x)
        = a * inv x * (a * inv a) + x * inv a * (x * inv x) - (a * inv a) * (x * inv x) - (a * inv a) * (x * inv x) := by
      grind
    rw [this, ia, ix]; grind
  rw [e] at h; grind

theorem cross_sum_ge {a : Nat → Real} (ha : ∀ k, 0 < a k) {x : Real} (hx : 0 < x) (n : Nat) :
    natCast n * (1 + 1) ≤ partialSum a n * inv x + x * partialSum (fun k => inv (a k)) n := by
  induction n with
  | zero => show (0 : Real) * (1 + 1) ≤ 0 * inv x + x * 0; grind
  | succ n ih =>
    show (natCast n + 1) * (1 + 1)
      ≤ (partialSum a n + a n) * inv x + x * (partialSum (fun k => inv (a k)) n + inv (a n))
    have := add_inv_ge_two (ha n) hx; grind

/-- **`n² ≤ (Σ aₖ)(Σ 1/aₖ)`**。 -/
theorem am_hm {a : Nat → Real} (ha : ∀ k, 0 < a k) (n : Nat) :
    natCast n * natCast n ≤ partialSum a n * partialSum (fun k => inv (a k)) n := by
  induction n with
  | zero => show (0 : Real) * 0 ≤ 0 * 0; exact le_refl _
  | succ n ih =>
    show (natCast n + 1) * (natCast n + 1)
      ≤ (partialSum a n + a n) * (partialSum (fun k => inv (a k)) n + inv (a n))
    have hc := cross_sum_ge ha (ha n) n
    have ia : a n * inv (a n) = 1 := mul_inv_cancel _ (fun e => (ha n).2 e.symm)
    grind

end Series

end Minilib
