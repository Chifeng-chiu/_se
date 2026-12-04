/-
# Examples.Sequence

數列的範例（同時是迴歸測試：編譯通過即所有範例成立）。
-/

import Minilib

set_option autoImplicit false

/-! ## 10. 數列（`Minilib.Sequence`） -/

namespace Examples.Sequence

open Minilib LinearOrderedField RealAnalysis Real

/-- `1/(n+1) → 0`。 -/
example : SeqTendsTo (fun n => Field.inv (natCast n + 1)) 0 := seq_inv_nat

/-- **單調收斂定理**。 -/
example (u : Nat → Minilib.Real) (hmono : ∀ n, u n ≤ u (n + 1)) (hbd : ∃ B, ∀ n, u n ≤ B) :
    ∃ L, SeqTendsTo u L ∧ ∀ n, u n ≤ L := monotone_convergence hmono hbd

/-- 數列極限唯一。 -/
example (u : Nat → Minilib.Real) (L M : Minilib.Real) (hL : SeqTendsTo u L)
    (hM : SeqTendsTo u M) : L = M := seq_unique hL hM

/-- **連續的數列刻劃**：函數極限與數列極限接軌。 -/
example (f : Minilib.Real → Minilib.Real) (a : Minilib.Real) :
    ContinuousAt f a ↔
      ∀ u : Nat → Minilib.Real, SeqTendsTo u a → SeqTendsTo (fun n => f (u n)) (f a) :=
  continuousAt_iff_seq

/-- **Cauchy 判準**：實數列收斂 ⇔ Cauchy；**Bolzano–Weierstrass**（聚點形式）。 -/
example (u : Nat → Minilib.Real) : IsCauchy u ↔ ∃ L, SeqTendsTo u L := cauchy_iff
example (u : Nat → Minilib.Real) (B : Minilib.Real) (hB : ∀ n, abs (u n) ≤ B) :
    ∃ L, ∀ ε, 0 < ε → ∀ N, ∃ n, N ≤ n ∧ abs (u n - L) < ε := bolzano_weierstrass hB

end Examples.Sequence
