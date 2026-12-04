/-
# Examples.PolyCalculus

多項式與微積分的範例（同時是迴歸測試：編譯通過即所有範例成立）。
-/

import Minilib

set_option autoImplicit false

/-! ## 9. 多項式與微積分（`Minilib.PolyCalculus`） -/

namespace Examples.PolyCalculus

open Minilib Poly

/-- 多項式可微：`d/dx (x²) = 2x` 的形式導數版本。 -/
example (a : Minilib.Real) :
    LinearOrderedField.HasDerivAt (fun x => eval ([0, 0, 1] : Poly Minilib.Real) x) a
      (eval (derivPoly ([0, 0, 1] : Poly Minilib.Real)) a) := deriv_eval _ a

/-- **奇次實多項式必有實根**：`x³ − x − 1`（`q = [−1, −1, 0]`，首項 `1`）。 -/
example : ∃ x, eval (([-1, -1, 0] : List Minilib.Real) ++ [1]) x = 0 :=
  RealAnalysis.odd_degree_root _ (Ne.symm LinearOrderedField.zero_lt_one.right) (by decide)

/-- **根的個數**：首項非零的 `n` 次多項式至多 `n` 個相異根（任何域，例如複數）。 -/
example (q : List Complex) (k : Complex) (hk : k ≠ 0) (rs : List Complex) (hnd : rs.Nodup)
    (hroot : ∀ r ∈ rs, eval (q ++ [k]) r = 0) : rs.length ≤ q.length :=
  card_roots_le q.length q k rfl hk rs hnd hroot

end Examples.PolyCalculus
