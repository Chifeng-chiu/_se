/-
# Minilib.CauchyRect

**矩形上的 Cauchy 定理**（由 Green 定理）。**本層零公理**（用到完備性），依賴 `Green`、`ComplexDeriv`。

`f = u + iv` 在矩形 `[a, b] × [c, d]` 上滿足 **Cauchy–Riemann 方程** `uₓ = v_y`、`u_y = −vₓ`
（偏導數一致連續）。則沿矩形邊界的 `∮ f dz = ∮ (u dx − v dy) + i ∮ (v dx + u dy)` 為 0：

- 實部：Green 定理取 `P = u`、`Q = −v`，`Qₓ − P_y = −vₓ − u_y = 0`。
- 虛部：取 `P = v`、`Q = u`，`Qₓ − P_y = uₓ − v_y = 0`。

邊界積分寫成 Green 定理的形式 `∫_c^d (Q(b, y) − Q(a, y)) dy − ∫_a^b (P(x, d) − P(x, c)) dx`。
-/

import Minilib.Green
import Minilib.ComplexDeriv

set_option autoImplicit false

namespace Minilib

namespace Integral

open LinearOrderedField Ring CommRing Field Real RealAnalysis

/-- 矩形邊界上 `∮ P dx + Q dy`（Green 定理的形式）。 -/
noncomputable def rectBoundary (P Q : Real → Real → Real) (a b c d : Real) : Real :=
  integral (fun y => Q b y - Q a y) c d - integral (fun x => P x d - P x c) a b

theorem double_zero (a b c d : Real) : integral (fun _ => integral (fun _ => (0 : Real)) c d) a b = 0 := by
  rw [show (fun _ : Real => integral (fun _ => (0 : Real)) c d) = fun _ => (0 : Real) from funext fun _ => by
    rw [integral_const, zero_mul], integral_const, zero_mul]

/-- **矩形上的 Cauchy 定理**：`∮ f dz` 的實部與虛部都是 0。 -/
theorem cauchy_rect {u v ux uy vx vy : Real → Real → Real} {a b c d : Real} (hab : a ≤ b) (hcd : c ≤ d)
    (hux : ∀ x y, a ≤ x → x ≤ b → c ≤ y → y ≤ d → HasDerivAt (fun s => u s y) x (ux x y))
    (huy : ∀ x y, a ≤ x → x ≤ b → c ≤ y → y ≤ d → HasDerivAt (fun t => u x t) y (uy x y))
    (hvx : ∀ x y, a ≤ x → x ≤ b → c ≤ y → y ≤ d → HasDerivAt (fun s => v s y) x (vx x y))
    (hvy : ∀ x y, a ≤ x → x ≤ b → c ≤ y → y ≤ d → HasDerivAt (fun t => v x t) y (vy x y))
    (cr1 : ∀ x y, ux x y = vy x y) (cr2 : ∀ x y, uy x y = -vx x y)
    (hcux : UnifOn2 ux a b c d) (hcuy : UnifOn2 uy a b c d) :
    rectBoundary u (fun x y => -v x y) a b c d = 0 ∧ rectBoundary v u a b c d = 0 := by
  constructor
  · -- `P = u`、`Q = −v`，`Qₓ = −vₓ = u_y`
    have h := green_rect (P := u) (Q := fun x y => -v x y) (Py := uy) (Qx := uy) hab hcd
      (fun x y h1 h2 h3 h4 => deriv_eq_of (deriv_neg (hvx x y h1 h2 h3 h4)) (by rw [cr2]))
      huy hcuy hcuy
    rw [show (fun x => integral (fun y => uy x y - uy x y) c d) = fun _ => integral (fun _ => (0 : Real)) c d from
      funext fun x => by congr 1; funext y; grind, double_zero] at h
    unfold rectBoundary; rw [← h]
  · -- `P = v`、`Q = u`，`Qₓ = uₓ = v_y`
    have h := green_rect (P := v) (Q := u) (Py := ux) (Qx := ux) hab hcd hux
      (fun x y h1 h2 h3 h4 => deriv_eq_of (hvy x y h1 h2 h3 h4) (cr1 x y).symm) hcux hcux
    rw [show (fun x => integral (fun y => ux x y - ux x y) c d) = fun _ => integral (fun _ => (0 : Real)) c d from
      funext fun x => by congr 1; funext y; grind, double_zero] at h
    unfold rectBoundary; rw [← h]

end Integral

end Minilib
