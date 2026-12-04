/-
# Minilib.UniformLimit

**一致收斂的極限是連續函數**（ε/3 論證）。**本層零公理**，依賴 `Limits`（只用到有序域）。

- `UnifConv F f`：`∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ y, |Fₙ y − f y| < ε`。
- **`continuousAt_of_unif`**：每個 `Fₙ` 在 `x` 連續 ⇒ `f` 在 `x` 連續：
  `|f y − f x| ≤ |f y − F_N y| + |F_N y − F_N x| + |F_N x − f x| < 3·(ε/3)`。
- `continuousOn_of_unif`：區間版。
-/

import Minilib.Limits

set_option autoImplicit false

namespace Minilib

namespace LinearOrderedField

open Ring CommRing Field

variable {F : Type} [LinearOrderedField F]

/-- `Fₙ → f` 一致收斂（在整個定義域上）。 -/
def UnifConv (Fn : Nat → F → F) (f : F → F) : Prop :=
  ∀ ε, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → ∀ y, abs (Fn n y - f y) < ε

/-- **一致收斂的極限在 `x` 連續**。 -/
theorem continuousAt_of_unif {Fn : Nat → F → F} {f : F → F} {x : F} (hU : UnifConv Fn f)
    (hc : ∀ n, ContinuousAt (Fn n) x) : ContinuousAt f x := by
  intro ε hε
  obtain ⟨e, he⟩ : ∃ e : F, e = ε * inv (1 + 1 + 1) := ⟨_, rfl⟩
  have h3 : (0 : F) < 1 + 1 + 1 := by grind
  have i3 : (1 + 1 + 1) * inv (1 + 1 + 1 : F) = 1 := mul_inv_cancel _ (fun e => h3.2 e.symm)
  have he0 : 0 < e := by rw [he]; exact mul_pos hε (inv_pos h3)
  have h3e : e + e + e = ε := by rw [he]; grind
  obtain ⟨N, hN⟩ := hU e he0
  obtain ⟨δ, hδ, hcont⟩ := hc N e he0
  refine ⟨δ, hδ, fun y hy hd => ?_⟩
  have a1 := hN N (Nat.le_refl N) y
  have a2 := hcont y hy hd
  have a3 := hN N (Nat.le_refl N) x
  have t1 := abs_triangle (f y - Fn N y) (Fn N y - f x)
  have t2 := abs_triangle (Fn N y - Fn N x) (Fn N x - f x)
  have s1 : abs (f y - Fn N y) = abs (Fn N y - f y) := by
    rw [show f y - Fn N y = -(Fn N y - f y) by grind, abs_neg]
  have e1 : f y - Fn N y + (Fn N y - f x) = f y - f x := by grind
  have e2 : Fn N y - Fn N x + (Fn N x - f x) = Fn N y - f x := by grind
  rw [e1] at t1; rw [e2] at t2
  grind

/-- 區間版：每個 `Fₙ` 在 `[a, b]` 上連續 ⇒ `f` 也是。 -/
theorem continuousOn_of_unif {Fn : Nat → F → F} {f : F → F} {a b : F} (hU : UnifConv Fn f)
    (hc : ∀ n, ContinuousOn (Fn n) a b) : ContinuousOn f a b :=
  fun x h1 h2 => continuousAt_of_unif hU (fun n => hc n x h1 h2)

end LinearOrderedField

end Minilib
