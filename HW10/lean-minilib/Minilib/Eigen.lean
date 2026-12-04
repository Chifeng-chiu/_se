/-
# Minilib.Eigen

**每個複方陣都有特徵值**。**本層零公理**（用到完備性：代數基本定理），依賴 `CharPoly`、`FTA`、`Transpose`。

- 把冪級數的前 `n` 個係數寫成多項式串列 `(List.range n).map f`，其值就是截斷求值（`eval_range_map`）。
- **特徵值存在**（`exists_eigenvalue`）：`χ_A` 首一、次數 `n + 1 ≥ 1`，代數基本定理給出根 `λ`，
  而 `χ_A(λ) = det(λI − A)`（`ev_charPoly`）。
- 推論（`not_invertible_eigen`）：`λI − A` 沒有反矩陣。
-/

import Minilib.CharPoly
import Minilib.FTA

set_option autoImplicit false

namespace Minilib

namespace Matrix

open Ring CommRing PS Binomial

/-- 前 `n` 個係數組成的多項式串列。 -/
def coeffs (f : PS Complex) (n : Nat) : Poly Complex := (List.range n).map (fun k => f k)

theorem length_coeffs (f : PS Complex) (n : Nat) : (coeffs f n).length = n := by
  simp [coeffs]

/-- 其值就是截斷求值。 -/
theorem eval_coeffs (f : PS Complex) (x : Complex) : ∀ n : Nat, Poly.eval (coeffs f n) x = ev n f x
  | 0 => rfl
  | n + 1 => by
    have e : coeffs f (n + 1) = coeffs f n ++ [f n] := by simp [coeffs, List.range_succ]
    rw [e, Complex.eval_append_single, eval_coeffs f x n, length_coeffs]
    rfl

/-- **每個複方陣都有特徵值**：有 `λ` 使 `det(λI − A) = 0`。 -/
theorem exists_eigenvalue {n : Nat} (A : Mat (n + 1) Complex) :
    ∃ l : Complex, det (n + 1) (fun i j => (if i = j then l else 0) - A i j) = 0 := by
  have hmon := charPoly_monic (n + 1) A
  have h1 : charPoly A (n + 1) ≠ 0 := by rw [hmon]; exact fun h => zero_ne_one h.symm
  have hne : coeffs (charPoly A) (n + 1) ≠ [] := fun h => by
    have := congrArg List.length h; rw [length_coeffs] at this; simp at this
  obtain ⟨l, hl⟩ := Complex.fta h1 hne
  refine ⟨l, ?_⟩
  rw [← ev_charPoly, ← hl, Complex.eval_append_single, eval_coeffs, length_coeffs]
  show sumRange _ (n + 1) + _ * _ + charPoly A (n + 1 + 1) * npow l (n + 1 + 1) = _
  rw [degLe_charPoly A (n + 1 + 1) (by omega)]
  show _ = sumRange _ (n + 1) + charPoly A (n + 1) * npow l (n + 1)
  grind

/-- `λI − A`。 -/
noncomputable def eigMat {n : Nat} (A : Mat n Complex) (l : Complex) : Mat n Complex :=
  fun i j => (if i = j then l else 0) - A i j

/-- 推論：在特徵值 `λ` 處 `λI − A` 沒有反矩陣。 -/
theorem not_invertible_eigen {n : Nat} (A : Mat (n + 1) Complex) :
    ∃ l : Complex, ¬ ∃ B : Mat (n + 1) Complex, eigMat A l * B = one := by
  obtain ⟨l, hl⟩ := exists_eigenvalue A
  exact ⟨l, fun h => (exists_right_inv_iff _).mp h hl⟩

end Matrix

end Minilib
