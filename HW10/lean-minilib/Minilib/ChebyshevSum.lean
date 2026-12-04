/-
# Minilib.ChebyshevSum

**Chebyshev 和不等式**：`a`、`b` 都遞增 ⇒ `(Σ aₖ)(Σ bₖ) ≤ n·Σ aₖbₖ`。**本層零公理**，依賴 `Series`。

- `partialSum_cross`：`Σ_{k<n} (x − aₖ)(y − bₖ) = nxy − x·Σb − y·Σa + Σab`。
- **`chebyshev_sum`**：對 `n` 歸納；同向單調使每個 `(aₙ − aₖ)(bₙ − bₖ) ≥ 0`。
-/

import Minilib.Series

set_option autoImplicit false

namespace Minilib

namespace Series

open LinearOrderedField Ring CommRing Field Real RealAnalysis

theorem partialSum_cross (a b : Nat → Real) (x y : Real) (n : Nat) :
    partialSum (fun k => (x - a k) * (y - b k)) n
      = natCast n * (x * y) - x * partialSum b n - y * partialSum a n + partialSum (fun k => a k * b k) n := by
  induction n with
  | zero => show (0 : Real) = 0 * (x * y) - x * 0 - y * 0 + 0; grind
  | succ n ih =>
    show partialSum (fun k => (x - a k) * (y - b k)) n + (x - a n) * (y - b n)
      = (natCast n + 1) * (x * y) - x * (partialSum b n + b n) - y * (partialSum a n + a n)
        + (partialSum (fun k => a k * b k) n + a n * b n)
    rw [ih]; grind

/-- **Chebyshev 和不等式** `(Σ aₖ)(Σ bₖ) ≤ n·Σ aₖbₖ`（`a`、`b` 同向遞增）。 -/
theorem chebyshev_sum {a b : Nat → Real} (ha : ∀ i j, i ≤ j → a i ≤ a j) (hb : ∀ i j, i ≤ j → b i ≤ b j)
    (n : Nat) : partialSum a n * partialSum b n ≤ natCast n * partialSum (fun k => a k * b k) n := by
  induction n with
  | zero => show (0 : Real) * 0 ≤ 0 * 0; exact le_refl _
  | succ n ih =>
    show (partialSum a n + a n) * (partialSum b n + b n)
      ≤ (natCast n + 1) * (partialSum (fun k => a k * b k) n + a n * b n)
    -- 同向單調：對所有 `k`，`(aₙ − aₖ)(bₙ − bₖ) ≥ 0`
    have hterm : ∀ k, 0 ≤ (a n - a k) * (b n - b k) := fun k => by
      rcases Nat.le_total k n with h | h
      · exact mul_nonneg (by have := ha k n h; grind) (by have := hb k n h; grind)
      · exact mul_nonneg_of_nonpos (by have := ha n k h; grind) (by have := hb n k h; grind)
    have hnn := partialSum_nonneg hterm n
    rw [partialSum_cross] at hnn
    grind

end Series

end Minilib
