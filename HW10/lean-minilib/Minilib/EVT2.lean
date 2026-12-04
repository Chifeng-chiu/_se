/-
# Minilib.EVT2

**矩形上的極值定理**（一致連續的函數在矩形上取得最小值）。**本層零公理**，只依賴 `Fubini`。

- **夾住** `clamp a b x = max a (min x b)`：1-Lipschitz、`[a, b]` 上是恆等。
  有一致連續模的 `f` 與 `clamp` 合成後在每一點（雙側）連續（`continuousOn_clamp`），
  因此 1 維極值定理可以用在只在 `[a, b]` 上有模的函數（`EVT_min'`）。
- **矩形上的最小值**（`exists_min_rect`）：對每個 `x` 取 `g(x, ·)` 的最小值 `m(x)`；
  `m` 有一致連續模（`|m(p) − m(q)| ≤ ε`），再對 `m` 用 1 維極值定理。
-/

import Minilib.Fubini

set_option autoImplicit false

namespace Minilib

namespace Integral

open LinearOrderedField Ring CommRing Field Real RealAnalysis

/-- 把 `x` 夾進 `[a, b]`。 -/
noncomputable def clamp (a b x : Real) : Real := max a (min x b)

theorem clamp_mem {a b : Real} (hab : a ≤ b) (x : Real) : a ≤ clamp a b x ∧ clamp a b x ≤ b := by
  unfold clamp; constructor <;> grind [LinearOrderedField.max, LinearOrderedField.min]

theorem clamp_eq {a b x : Real} (h1 : a ≤ x) (h2 : x ≤ b) : clamp a b x = x := by
  unfold clamp; grind [LinearOrderedField.max, LinearOrderedField.min]

theorem abs_clamp_sub (a b x y : Real) (hab : a ≤ b) : abs (clamp a b x - clamp a b y) ≤ abs (x - y) := by
  unfold clamp; grind [LinearOrderedField.max, LinearOrderedField.min, abs]

/-- 有一致連續模 ⇒ 與 `clamp` 合成後處處連續。 -/
theorem continuousAt_clamp {f : Real → Real} {a b : Real} (hab : a ≤ b) (hu : UnifOn f a b) (x : Real) :
    ContinuousAt (fun t => f (clamp a b t)) x := fun ε hε => by
  obtain ⟨δ, hδ, h⟩ := hu (half ε) (half_pos hε)
  refine ⟨δ, hδ, fun t _ ht => ?_⟩
  have := h _ _ (clamp_mem hab t).1 (clamp_mem hab t).2 (clamp_mem hab x).1 (clamp_mem hab x).2
    (lt_of_le_of_lt (abs_clamp_sub a b t x hab) ht)
  exact lt_of_le_of_lt this (half_lt_self hε)

/-- **極值定理**（一致連續模版本）：`f` 在 `[a, b]` 上取得最小值。 -/
theorem EVT_min' {f : Real → Real} {a b : Real} (hab : a ≤ b) (hu : UnifOn f a b) :
    ∃ x, a ≤ x ∧ x ≤ b ∧ ∀ y, a ≤ y → y ≤ b → f x ≤ f y := by
  obtain ⟨x, h1, h2, hx⟩ := EVT_min hab (fun t _ _ => continuousAt_clamp hab hu t)
  refine ⟨x, h1, h2, fun y hy1 hy2 => ?_⟩
  have := hx y hy1 hy2
  rwa [clamp_eq h1 h2, clamp_eq hy1 hy2] at this

/-- **矩形上的極值定理**：`g` 在 `[a, b] × [c, d]` 上一致連續 ⇒ 取得最小值。 -/
theorem exists_min_rect {g : Real → Real → Real} {a b c d : Real} (hab : a ≤ b) (hcd : c ≤ d)
    (hu : UnifOn2 g a b c d) :
    ∃ x y, a ≤ x ∧ x ≤ b ∧ c ≤ y ∧ y ≤ d ∧
      ∀ x' y', a ≤ x' → x' ≤ b → c ≤ y' → y' ≤ d → g x y ≤ g x' y' := by
  -- 對每個 `x` 取 `g(clamp x, ·)` 的最小值點 `Y x`
  have hmin : ∀ x, ∃ y, c ≤ y ∧ y ≤ d ∧ ∀ y', c ≤ y' → y' ≤ d →
      g (clamp a b x) y ≤ g (clamp a b x) y' := fun x =>
    EVT_min' hcd (hu.unifOn (clamp_mem hab x).1 (clamp_mem hab x).2)
  let Y := fun x => Classical.choose (hmin x)
  have hY : ∀ x, c ≤ Y x ∧ Y x ≤ d ∧ ∀ y', c ≤ y' → y' ≤ d → g (clamp a b x) (Y x) ≤ g (clamp a b x) y' :=
    fun x => Classical.choose_spec (hmin x)
  -- `m(x) = min_y g(x, y)` 有一致連續模
  have hm : UnifOn (fun x => g (clamp a b x) (Y x)) a b := fun ε hε => by
    obtain ⟨δ, hδ, h⟩ := hu ε hε
    refine ⟨δ, hδ, fun p q _ _ _ _ hpq => ?_⟩
    have hc := lt_of_le_of_lt (abs_clamp_sub a b p q hab) hpq
    have hc' : abs (clamp a b q - clamp a b p) < δ := by grind [abs]
    have e1 := h _ _ (Y q) (Y q) (clamp_mem hab p).1 (clamp_mem hab p).2 (clamp_mem hab q).1
      (clamp_mem hab q).2 (hY q).1 (hY q).2.1 (hY q).1 (hY q).2.1 hc (by grind [abs])
    have e2 := h _ _ (Y p) (Y p) (clamp_mem hab q).1 (clamp_mem hab q).2 (clamp_mem hab p).1
      (clamp_mem hab p).2 (hY p).1 (hY p).2.1 (hY p).1 (hY p).2.1 hc' (by grind [abs])
    have f1 := (hY p).2.2 (Y q) (hY q).1 (hY q).2.1
    have f2 := (hY q).2.2 (Y p) (hY p).1 (hY p).2.1
    have := abs_le.mp e1; have := abs_le.mp e2
    exact abs_le.mpr ⟨by grind, by grind⟩
  obtain ⟨x, hx1, hx2, hx⟩ := EVT_min' hab hm
  refine ⟨x, Y x, hx1, hx2, (hY x).1, (hY x).2.1, fun x' y' h1 h2 h3 h4 => ?_⟩
  have e1 := hx x' h1 h2
  have e2 := (hY x').2.2 y' h3 h4
  simp only [clamp_eq hx1 hx2, clamp_eq h1 h2] at e1 e2
  exact le_trans _ _ _ e1 e2

end Integral

end Minilib
