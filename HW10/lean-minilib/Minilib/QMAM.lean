/-
# Minilib.QMAM

**平方平均 ≥ 算術平均**：`(Σ aₖ)² ≤ n·Σ aₖ²`。**本層零公理**，依賴 `Series`。

- `partialSum_sq_dev`：`Σ_{k<n} (aₖ − x)² = Q − 2xS + n x²`（`S = Σ aₖ`、`Q = Σ aₖ²`）。
- **`sq_sum_le`**：對 `n` 歸納，增量是 `Q + n x² − 2xS = Σ (aₖ − x)² ≥ 0`。
-/

import Minilib.Series

set_option autoImplicit false

namespace Minilib

namespace Series

open LinearOrderedField Ring CommRing Field Real RealAnalysis

theorem partialSum_sq_dev (a : Nat → Real) (x : Real) (n : Nat) :
    partialSum (fun k => (a k - x) * (a k - x)) n
      = partialSum (fun k => a k * a k) n - (x + x) * partialSum a n + natCast n * (x * x) := by
  induction n with
  | zero => show (0 : Real) = 0 - (x + x) * 0 + 0 * (x * x); grind
  | succ n ih =>
    show partialSum (fun k => (a k - x) * (a k - x)) n + (a n - x) * (a n - x)
      = partialSum (fun k => a k * a k) n + a n * a n - (x + x) * (partialSum a n + a n)
        + (natCast n + 1) * (x * x)
    rw [ih]; grind

/-- **`(Σ aₖ)² ≤ n·Σ aₖ²`**。 -/
theorem sq_sum_le (a : Nat → Real) (n : Nat) :
    partialSum a n * partialSum a n ≤ natCast n * partialSum (fun k => a k * a k) n := by
  induction n with
  | zero => show (0 : Real) * 0 ≤ 0 * 0; exact le_refl _
  | succ n ih =>
    show (partialSum a n + a n) * (partialSum a n + a n)
      ≤ (natCast n + 1) * (partialSum (fun k => a k * a k) n + a n * a n)
    have h := partialSum_nonneg (fun k => sq_nonneg (a k - a n)) n
    rw [partialSum_sq_dev] at h
    grind

end Series

end Minilib
