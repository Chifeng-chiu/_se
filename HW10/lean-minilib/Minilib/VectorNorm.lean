/-
# Minilib.VectorNorm

`n` 維向量的**歐氏範數**與**三角不等式**。**本層零公理**（用到完備性：平方根），依賴 `Series` 與 `Sqrt`。

向量是 `a : ℕ → ℝ` 的前 `n` 個分量；`‖a‖ = √(Σ_{k<n} aₖ²)`。

- Cauchy–Schwarz（`Series.cauchy_schwarz_sum`）的範數形式：`|a·b| ≤ ‖a‖·‖b‖`（`abs_dot_le`）。
- **三角不等式**（`norm_add_le`）：`‖a + b‖ ≤ ‖a‖ + ‖b‖`；距離的三角不等式（`dist_triangle_n`）。
-/

import Minilib.Series
import Minilib.Sqrt

set_option autoImplicit false

namespace Minilib

namespace Series

open LinearOrderedField Ring CommRing Field Real

/-- 內積 `a·b = Σ_{k<n} aₖ bₖ`。 -/
noncomputable def dotN (n : Nat) (a b : Nat → Real) : Real := partialSum (fun k => a k * b k) n

/-- 範數 `‖a‖ = √(a·a)`。 -/
noncomputable def normN (n : Nat) (a : Nat → Real) : Real := Real.sqrt (dotN n a a)

theorem dotN_self_nonneg (n : Nat) (a : Nat → Real) : 0 ≤ dotN n a a :=
  partialSum_nonneg (fun k => sq_nonneg (a k)) n

theorem normN_nonneg (n : Nat) (a : Nat → Real) : 0 ≤ normN n a := Real.sqrt_nonneg _

theorem normN_mul_self (n : Nat) (a : Nat → Real) : normN n a * normN n a = dotN n a a :=
  Real.mul_self_sqrt (dotN_self_nonneg n a)

/-- **Cauchy–Schwarz**（範數形式）：`|a·b| ≤ ‖a‖‖b‖`。 -/
theorem abs_dot_le (n : Nat) (a b : Nat → Real) :
    LinearOrderedField.abs (dotN n a b) ≤ normN n a * normN n b := by
  refine le_of_mul_self_le (mul_nonneg (normN_nonneg n a) (normN_nonneg n b)) ?_
  rw [← LinearOrderedField.abs_mul, abs_of_nonneg (sq_nonneg _),
    show normN n a * normN n b * (normN n a * normN n b) = (normN n a * normN n a) * (normN n b * normN n b) by grind,
    normN_mul_self, normN_mul_self]
  exact cauchy_schwarz_sum a b n

/-- **三角不等式** `‖a + b‖ ≤ ‖a‖ + ‖b‖`。 -/
theorem norm_add_le (n : Nat) (a b : Nat → Real) :
    normN n (fun k => a k + b k) ≤ normN n a + normN n b := by
  refine le_of_mul_self_le (add_nonneg (normN_nonneg n a) (normN_nonneg n b)) ?_
  rw [normN_mul_self]
  have e : dotN n (fun k => a k + b k) (fun k => a k + b k) = dotN n a a + (dotN n a b + dotN n a b) + dotN n b b := by
    unfold dotN
    rw [← partialSum_add, ← partialSum_add, ← partialSum_add]
    exact partialSum_congr (fun k => by grind) n
  have h1 := le_abs_self (dotN n a b)
  have h2 := abs_dot_le n a b
  have h3 := normN_mul_self n a
  have h4 := normN_mul_self n b
  rw [e]; grind

/-- 距離 `d(a, b) = ‖a − b‖` 的三角不等式。 -/
theorem dist_triangle_n (n : Nat) (a b c : Nat → Real) :
    normN n (fun k => a k - c k) ≤ normN n (fun k => a k - b k) + normN n (fun k => b k - c k) := by
  have := norm_add_le n (fun k => a k - b k) (fun k => b k - c k)
  rwa [show (fun k => a k - b k + (b k - c k)) = fun k => a k - c k from funext fun k => by grind] at this

end Series

end Minilib
