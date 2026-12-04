/-
# Minilib.IntegralTest

**積分判別法的不等式**：`f` 在 `[0, ∞)` 上連續、非增 ⇒
`Σ_{k<n} f(k + 1) ≤ ∫₀ⁿ f ≤ Σ_{k<n} f(k)`。**本層零公理**（用到完備性：積分存在），依賴 `Integral`。

- 每一段 `[k, k + 1]` 上 `f(k + 1) ≤ f ≤ f(k)`，故 `f(k + 1) ≤ ∫ₖᵏ⁺¹ f ≤ f(k)`（`integral_bounds`）；
  再用區間可加性對 `n` 歸納。
- 推論 **`integral_test_summable`**：`f ≥ 0` 且 `∫₀ⁿ f ≤ B`（對所有 `n`）⇒ `Σ f(k)` 收斂。
-/

import Minilib.Integral

set_option autoImplicit false

namespace Minilib

namespace Integral

open LinearOrderedField Ring CommRing Field Real RealAnalysis Series

theorem integral_self (f : Real → Real) (a : Real) (hf : ContinuousOn f a a) : integral f a a = 0 := by
  have := integral_bounds (m := f a) (M := f a) (le_refl a) hf
    (fun x h1 h2 => by rw [le_antisymm _ _ h2 h1]; exact le_refl _)
    (fun x h1 h2 => by rw [le_antisymm _ _ h2 h1]; exact le_refl _)
  grind

/-- **積分判別法的不等式** `Σ_{k<n} f(k+1) ≤ ∫₀ⁿ f ≤ Σ_{k<n} f(k)`。 -/
theorem integral_test {f : Real → Real} (hc : ∀ b, ContinuousOn f 0 b)
    (hmono : ∀ x y, 0 ≤ x → x ≤ y → f y ≤ f x) (n : Nat) :
    partialSum (fun k => f (natCast k + 1)) n ≤ integral f 0 (natCast n) ∧
      integral f 0 (natCast n) ≤ partialSum (fun k => f (natCast k)) n := by
  induction n with
  | zero =>
    show (0 : Real) ≤ integral f 0 0 ∧ integral f 0 0 ≤ 0
    rw [integral_self f 0 (hc 0)]; exact ⟨le_refl 0, le_refl 0⟩
  | succ n ih =>
    have h0 := natCast_nonneg n
    have hs := integral_add_interval (f := f) (a := 0) (b := natCast n) (c := natCast n + 1) h0
      (by grind) (hc _)
    have hseg := integral_bounds (f := f) (a := natCast n) (b := natCast n + 1)
      (m := f (natCast n + 1)) (M := f (natCast n)) (by grind)
      (fun x h1 h2 => hc (natCast n + 1) x (le_trans _ _ _ h0 h1) h2)
      (fun x h1 h2 => hmono x _ (le_trans _ _ _ h0 h1) h2)
      (fun x h1 h2 => hmono _ x h0 h1)
    show partialSum (fun k => f (natCast k + 1)) n + f (natCast n + 1) ≤ integral f 0 (natCast n + 1) ∧
      integral f 0 (natCast n + 1) ≤ partialSum (fun k => f (natCast k)) n + f (natCast n)
    rw [hs]; grind

/-- **積分判別法（收斂方向）**：`f ≥ 0` 非增、`∫₀ⁿ f ≤ B` ⇒ `Σ f(k + 1)` 收斂。 -/
theorem integral_test_summable {f : Real → Real} (hc : ∀ b, ContinuousOn f 0 b)
    (hmono : ∀ x y, 0 ≤ x → x ≤ y → f y ≤ f x) (hpos : ∀ x, 0 ≤ x → 0 ≤ f x)
    {B : Real} (hB : ∀ n : Nat, integral f 0 (natCast n) ≤ B) :
    ∃ S, HasSum (fun k => f (natCast k + 1)) S := by
  have h0 : ∀ k : Nat, 0 ≤ f (natCast k + 1) := fun k => hpos _ (le_of_lt (natCast_succ_pos k))
  obtain ⟨S, hS, _⟩ := monotone_convergence (partialSum_mono h0)
    ⟨B, fun n => le_trans _ _ _ (integral_test hc hmono n).1 (hB n)⟩
  exact ⟨S, hS⟩

end Integral

end Minilib
