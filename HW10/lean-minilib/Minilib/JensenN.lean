/-
# Minilib.JensenN

**`n` 點 Jensen 不等式**。**本層零公理**，依賴 `Convex`、`Series`。

- `convex_two`：凸函數的兩點形式推廣到 `x, y ∈ [a, b]` 任意順序、`t ∈ [0, 1]`。
- `wsum_bounds`：權重 `wₖ > 0`、`pₖ ∈ [a, b]` ⇒ `a·W ≤ Σ wₖpₖ ≤ b·W`（`W = Σ wₖ`）。
- **`jensen_n`**：`W·f(Σ wₖpₖ / W) ≤ Σ wₖ f(pₖ)`。對點數歸納：新的平均是舊平均與 `pₙ` 的凸組合，
  權重 `t = W/W'`、`1 − t = wₙ/W'`。
- **`jensen_n_one`**：權重和為 1 時 `f(Σ wₖpₖ) ≤ Σ wₖ f(pₖ)`。
-/

import Minilib.Convex
import Minilib.Series

set_option autoImplicit false

namespace Minilib

namespace RealAnalysis

open LinearOrderedField Ring CommRing Field Real Series

/-- 凸函數的兩點形式（任意順序、`t ∈ [0, 1]`）。 -/
theorem convex_two {f : Real → Real} {a b : Real} (hf : ConvexOn f a b) {x y t : Real}
    (hx : a ≤ x ∧ x ≤ b) (hy : a ≤ y ∧ y ≤ b) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    f (t * x + (1 - t) * y) ≤ t * f x + (1 - t) * f y := by
  by_cases h0 : t = 0
  · subst h0; rw [show 0 * x + (1 - 0) * y = y by grind]; grind
  by_cases h1 : t = 1
  · subst h1; rw [show 1 * x + (1 - 1) * y = x by grind]; grind
  have tp : 0 < t := ⟨ht0, fun e => h0 e.symm⟩
  have tl : t < 1 := ⟨ht1, h1⟩
  by_cases hxy : x = y
  · subst hxy; rw [show t * x + (1 - t) * x = x by grind]; grind
  rcases le_total x y with h | h
  · exact hf x y t hx.1 ⟨h, hxy⟩ hy.2 tp tl
  · have := hf y x (1 - t) hy.1 ⟨h, fun e => hxy e.symm⟩ hx.2 (by grind) (by grind)
    rw [show (1 - t) * y + (1 - (1 - t)) * x = t * x + (1 - t) * y by grind] at this; grind

theorem wsum_bounds {w p : Nat → Real} {a b : Real} (hw : ∀ k, 0 < w k) (hp : ∀ k, a ≤ p k ∧ p k ≤ b)
    (n : Nat) : a * partialSum w n ≤ partialSum (fun k => w k * p k) n ∧
      partialSum (fun k => w k * p k) n ≤ b * partialSum w n := by
  induction n with
  | zero => show a * 0 ≤ 0 ∧ (0 : Real) ≤ b * 0; rw [mul_zero, mul_zero]; exact ⟨le_refl 0, le_refl 0⟩
  | succ n ih =>
    show a * (partialSum w n + w n) ≤ partialSum (fun k => w k * p k) n + w n * p n ∧
      partialSum (fun k => w k * p k) n + w n * p n ≤ b * (partialSum w n + w n)
    have h1 := mul_le_mul_right (hp n).1 (le_of_lt (hw n))
    have h2 := mul_le_mul_right (hp n).2 (le_of_lt (hw n))
    grind

theorem partialSum_pos {w : Nat → Real} (hw : ∀ k, 0 < w k) (n : Nat) : 0 < partialSum w (n + 1) := by
  induction n with
  | zero => show 0 < (0 : Real) + w 0; rw [zero_add]; exact hw 0
  | succ n ih => show 0 < partialSum w (n + 1) + w (n + 1); have := hw (n + 1); grind

/-- **`n` 點 Jensen 不等式** `W·f(Σ wₖpₖ / W) ≤ Σ wₖ f(pₖ)`。 -/
theorem jensen_n {f : Real → Real} {a b : Real} (hf : ConvexOn f a b) {w p : Nat → Real}
    (hw : ∀ k, 0 < w k) (hp : ∀ k, a ≤ p k ∧ p k ≤ b) (n : Nat) :
    partialSum w (n + 1) * f (partialSum (fun k => w k * p k) (n + 1) * inv (partialSum w (n + 1)))
      ≤ partialSum (fun k => w k * f (p k)) (n + 1) := by
  induction n with
  | zero =>
    show ((0 : Real) + w 0) * f (((0 : Real) + w 0 * p 0) * inv ((0 : Real) + w 0)) ≤ 0 + w 0 * f (p 0)
    have hi : w 0 * inv (w 0) = 1 := mul_inv_cancel _ (fun e => (hw 0).2 e.symm)
    rw [zero_add, zero_add, zero_add, show w 0 * p 0 * inv (w 0) = p 0 by grind]; exact le_refl _
  | succ n ih =>
    generalize hW : partialSum w (n + 1) = W at ih
    generalize hS : partialSum (fun k => w k * p k) (n + 1) = S at ih
    generalize hT : partialSum (fun k => w k * f (p k)) (n + 1) = T at ih
    have hWp : 0 < W := hW ▸ partialSum_pos hw n
    have hb := wsum_bounds hw hp (n + 1); rw [hW, hS] at hb
    show (partialSum w (n + 1) + w (n + 1)) *
        f ((partialSum (fun k => w k * p k) (n + 1) + w (n + 1) * p (n + 1)) *
          inv (partialSum w (n + 1) + w (n + 1)))
      ≤ partialSum (fun k => w k * f (p k)) (n + 1) + w (n + 1) * f (p (n + 1))
    rw [hW, hS, hT]
    have hwn := hw (n + 1)
    have hW' : 0 < W + w (n + 1) := by grind
    obtain ⟨i, hi⟩ : ∃ i, i = inv (W + w (n + 1)) := ⟨_, rfl⟩
    obtain ⟨j, hj⟩ : ∃ j, j = inv W := ⟨_, rfl⟩
    rw [← hi]; rw [← hj] at ih
    have ei : (W + w (n + 1)) * i = 1 := by rw [hi]; exact mul_inv_cancel _ (fun e => hW'.2 e.symm)
    have ej : W * j = 1 := by rw [hj]; exact mul_inv_cancel _ (fun e => hWp.2 e.symm)
    have hi0 : 0 < i := by rw [hi]; exact inv_pos hW'
    have hj0 : 0 < j := by rw [hj]; exact inv_pos hWp
    -- 舊平均 `m = S·j ∈ [a, b]`
    have hm : a ≤ S * j ∧ S * j ≤ b := by
      have h1 := mul_le_mul_right hb.1 (le_of_lt hj0)
      have h2 := mul_le_mul_right hb.2 (le_of_lt hj0)
      have e1 : a * W * j = a := by rw [mul_assoc, ej, mul_one]
      have e2 : b * W * j = b := by rw [mul_assoc, ej, mul_one]
      rw [e1] at h1; rw [e2] at h2; exact ⟨h1, h2⟩
    have ht0 : 0 ≤ W * i := le_of_lt (mul_pos hWp hi0)
    have ht1 : W * i ≤ 1 := by
      have := mul_le_mul_right (show W ≤ W + w (n + 1) by grind) (le_of_lt hi0); grind
    have hc := convex_two hf (x := S * j) (y := p (n + 1)) (t := W * i) hm (hp (n + 1)) ht0 ht1
    have e : W * i * (S * j) + (1 - W * i) * p (n + 1) = (S + w (n + 1) * p (n + 1)) * i := by
      have : W * i * (S * j) = S * i * (W * j) := by grind
      rw [this, ej]; grind
    rw [e] at hc
    have hc' := mul_le_mul_right hc (le_of_lt hW')
    have e2 : (W * i * f (S * j) + (1 - W * i) * f (p (n + 1))) * (W + w (n + 1))
        = W * f (S * j) + w (n + 1) * f (p (n + 1)) := by
      have a1 : W * i * f (S * j) * (W + w (n + 1)) = W * f (S * j) * ((W + w (n + 1)) * i) := by grind
      have a2 : (1 - W * i) * f (p (n + 1)) * (W + w (n + 1))
          = f (p (n + 1)) * (W + w (n + 1)) - W * f (p (n + 1)) * ((W + w (n + 1)) * i) := by grind
      have : (W * i * f (S * j) + (1 - W * i) * f (p (n + 1))) * (W + w (n + 1))
          = W * i * f (S * j) * (W + w (n + 1)) + (1 - W * i) * f (p (n + 1)) * (W + w (n + 1)) := by grind
      rw [this, a1, a2, ei]; grind
    rw [e2] at hc'
    grind

/-- **Jensen（權重和為 1）** `f(Σ wₖpₖ) ≤ Σ wₖ f(pₖ)`。 -/
theorem jensen_n_one {f : Real → Real} {a b : Real} (hf : ConvexOn f a b) {w p : Nat → Real}
    (hw : ∀ k, 0 < w k) (hp : ∀ k, a ≤ p k ∧ p k ≤ b) (n : Nat) (h1 : partialSum w (n + 1) = 1) :
    f (partialSum (fun k => w k * p k) (n + 1)) ≤ partialSum (fun k => w k * f (p k)) (n + 1) := by
  have := jensen_n hf hw hp n
  rw [h1, LinearOrderedField.inv_one, mul_one, one_mul] at this; exact this

end RealAnalysis

end Minilib
