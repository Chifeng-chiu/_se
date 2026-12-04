/-
# Minilib.LineIntegral

平面向量場的**線積分**與**梯度定理**（線積分的微積分基本定理）。**本層零公理**，只依賴 `FDeriv` 與 `FTC`。

- `lineIntegral F γ γ' a b = ∫ₐᵇ F(γ(t))·γ'(t) dt`（`γ'` 是 `γ` 的速度，以 `HasCurveDeriv` 連結）。
- 線性：`∫_γ (F + G) = ∫_γ F + ∫_γ G`、`∫_γ cF = c ∫_γ F`。
- **梯度定理**（`line_integral_grad`）：`F = ∇φ` 沿曲線 ⇒ `∫_γ ∇φ · dr = φ(γ(b)) − φ(γ(a))`
  （曲線上的鏈式法則 `fderiv_comp_curve` 加上 `FTC.ftc2`）。
- 推論：**保守場的環路積分為零**（`line_integral_grad_closed`）、**與路徑無關**（`line_integral_grad_indep`）；
  範例：`∇(xy) = (y, x)` 沿任何曲線的線積分只看端點。

刻意不做：曲線的重新參數化（需要積分的變數變換）、Green 定理（需要二重積分與 Fubini）。
-/

import Minilib.FDeriv
import Minilib.FTC

set_option autoImplicit false

namespace Minilib

namespace Point

open Ring CommRing Field LinearOrderedField Real RealAnalysis Integral FTC

/-- **線積分** `∫_γ F · dr = ∫ₐᵇ F(γ(t)) · γ'(t) dt`。 -/
noncomputable def lineIntegral (F : Point → Point) (γ γ' : Real → Point) (a b : Real) : Real :=
  integral (fun t => dot (F (γ t)) (γ' t)) a b

/-- 線積分對向量場相加。 -/
theorem lineIntegral_add {F G : Point → Point} {γ γ' : Real → Point} {a b : Real} (hab : a ≤ b)
    (hF : ContinuousOn (fun t => dot (F (γ t)) (γ' t)) a b)
    (hG : ContinuousOn (fun t => dot (G (γ t)) (γ' t)) a b) :
    lineIntegral (fun p => F p + G p) γ γ' a b = lineIntegral F γ γ' a b + lineIntegral G γ γ' a b := by
  unfold lineIntegral
  rw [← integral_add hab hF hG]
  congr 1; funext t; exact dot_add_left _ _ _

/-- 線積分對向量場的常數倍。 -/
theorem lineIntegral_scale (c : Real) {F : Point → Point} {γ γ' : Real → Point} {a b : Real}
    (hab : a ≤ b) (hF : ContinuousOn (fun t => dot (F (γ t)) (γ' t)) a b) :
    lineIntegral (fun p => scale c (F p)) γ γ' a b = c * lineIntegral F γ γ' a b := by
  unfold lineIntegral
  rw [← integral_const_mul c hab hF]
  congr 1; funext t; exact dot_scale_left c _ _

/-- **梯度定理**：`φ` 在曲線上每點全微分、梯度為 `F`，`γ` 的速度為 `γ'`，被積函數連續 ⇒
    `∫_γ F · dr = φ(γ(b)) − φ(γ(a))`。 -/
theorem line_integral_grad {φ : Point → Real} {F : Point → Point} {γ γ' : Real → Point} {a b : Real}
    (hab : a ≤ b) (hφ : ∀ t, a ≤ t → t ≤ b → HasFDerivAt φ (γ t) (F (γ t)))
    (hγ : ∀ t, a ≤ t → t ≤ b → HasCurveDeriv γ t (γ' t))
    (hc : ContinuousOn (fun t => dot (F (γ t)) (γ' t)) a b) :
    lineIntegral F γ γ' a b = φ (γ b) - φ (γ a) := by
  have hd : ∀ t, a ≤ t → t ≤ b → HasDerivAt (fun s => φ (γ s)) t (dot (F (γ t)) (γ' t)) :=
    fun t h1 h2 => fderiv_comp_curve (hφ t h1 h2) (hγ t h1 h2)
  exact ftc2 (F := fun s => φ (γ s)) hab (fun t h1 h2 => continuousAt_of_deriv (hd t h1 h2))
    (fun t h1 h2 => hd t (le_of_lt h1) (le_of_lt h2)) hc

/-- **保守場的環路積分為零**：閉曲線 `γ(a) = γ(b)` 上 `∮ ∇φ · dr = 0`。 -/
theorem line_integral_grad_closed {φ : Point → Real} {F : Point → Point} {γ γ' : Real → Point}
    {a b : Real} (hab : a ≤ b) (hφ : ∀ t, a ≤ t → t ≤ b → HasFDerivAt φ (γ t) (F (γ t)))
    (hγ : ∀ t, a ≤ t → t ≤ b → HasCurveDeriv γ t (γ' t))
    (hc : ContinuousOn (fun t => dot (F (γ t)) (γ' t)) a b) (hclosed : γ a = γ b) :
    lineIntegral F γ γ' a b = 0 := by
  rw [line_integral_grad hab hφ hγ hc, hclosed]; grind

/-- **與路徑無關**：兩條端點相同的曲線上，保守場的線積分相等。 -/
theorem line_integral_grad_indep {φ : Point → Real} {F : Point → Point} {γ γ' η η' : Real → Point}
    {a b c d : Real} (hab : a ≤ b) (hcd : c ≤ d)
    (hφ : ∀ p, HasFDerivAt φ p (F p))
    (hγ : ∀ t, a ≤ t → t ≤ b → HasCurveDeriv γ t (γ' t))
    (hη : ∀ t, c ≤ t → t ≤ d → HasCurveDeriv η t (η' t))
    (hcγ : ContinuousOn (fun t => dot (F (γ t)) (γ' t)) a b)
    (hcη : ContinuousOn (fun t => dot (F (η t)) (η' t)) c d)
    (hs : γ a = η c) (he : γ b = η d) :
    lineIntegral F γ γ' a b = lineIntegral F η η' c d := by
  rw [line_integral_grad hab (fun t _ _ => hφ _) hγ hcγ, line_integral_grad hcd (fun t _ _ => hφ _) hη hcη,
    hs, he]

/-- 範例：`F(x, y) = (y, x) = ∇(xy)`，沿任何（可微）曲線的線積分等於 `x y` 在端點的差。 -/
theorem line_integral_xy {γ γ' : Real → Point} {a b : Real} (hab : a ≤ b)
    (hγ : ∀ t, a ≤ t → t ≤ b → HasCurveDeriv γ t (γ' t))
    (hc : ContinuousOn (fun t => dot (((γ t).2, (γ t).1) : Point) (γ' t)) a b) :
    lineIntegral (fun p => (p.2, p.1)) γ γ' a b = (γ b).1 * (γ b).2 - (γ a).1 * (γ a).2 :=
  line_integral_grad (φ := fun q => q.1 * q.2) hab (fun t _ _ => fderiv_xy (γ t)) hγ hc

end Point

end Minilib
