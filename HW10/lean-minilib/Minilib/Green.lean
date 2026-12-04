/-
# Minilib.Green

矩形上的 **Green 定理**。**本層零公理**，只依賴 `Fubini` 與 `FTC`。

- 一致連續模版本的工具：`ftc2'`（微積分基本定理）、`integral_sub'`（線性）、`integral_congr`（只看 `[a, b]` 上的值）。
- **Green 定理**（`green_rect`）：`P`、`Q` 在矩形 `[a, b] × [c, d]` 上（含邊界，雙側）有偏導 `P_y`、`Qₓ`，
  且 `P_y`、`Qₓ` 在矩形上一致連續 ⇒
  `∫ₐᵇ ∫_cᵈ (Qₓ − P_y) dy dx = ∫_cᵈ (Q(b, y) − Q(a, y)) dy − ∫ₐᵇ (P(x, d) − P(x, c)) dx`，
  右邊就是逆時針邊界上的線積分 `∮ P dx + Q dy`（右邊減左邊、下邊減上邊）。
  證明：`∬ Qₓ` 用 Fubini 換成先對 `x` 積分，再對 `x` 用微積分基本定理；`∬ P_y` 直接對 `y` 用。
- 範例：`Q = x`、`P = 0` 得矩形面積 `(b − a)(d − c)`。
-/

import Minilib.Fubini
import Minilib.FTC

set_option autoImplicit false

namespace Minilib

namespace Integral

open LinearOrderedField Ring CommRing Field Real RealAnalysis Binomial FTC

/-- 等分 Riemann 和只用到 `[a, b]` 上的值。 -/
theorem R_congr {f g : Real → Real} {a b : Real} (hab : a ≤ b)
    (h : ∀ x, a ≤ x → x ≤ b → f x = g x) (n : Nat) : R f a b n = R g a b n := by
  rw [R_eq_sum, R_eq_sum]
  exact sumRange_congr fun i hi => by
    rw [h _ (unif_pt_mem hab n i (by omega)).1 (unif_pt_mem hab n i (by omega)).2]

/-- **積分只看 `[a, b]` 上的值**。 -/
theorem integral_congr {f g : Real → Real} {a b : Real} (hab : a ≤ b)
    (h : ∀ x, a ≤ x → x ≤ b → f x = g x) : integral f a b = integral g a b := by
  have hR : R f a b = R g a b := funext (R_congr hab h)
  unfold integral; rw [hR]

theorem R_sub (f g : Real → Real) (a b : Real) (n : Nat) :
    R (fun x => f x - g x) a b n = R f a b n - R g a b n := by
  rw [R_eq_sum, R_eq_sum, R_eq_sum,
    show ∀ x y : Real, x - y = x + -y from fun _ _ => rfl, ← sumRange_neg', ← sumRange_add]
  exact sumRange_congr fun i _ => by grind

/-- 一致連續模版本的線性：`∫ (f − g) = ∫ f − ∫ g`。 -/
theorem integral_sub' {f g : Real → Real} {a b : Real} (hab : a ≤ b) (hf : UnifOn f a b)
    (hg : UnifOn g a b) : integral (fun x => f x - g x) a b = integral f a b - integral g a b := by
  apply integral_eq_of_tendsTo
  have := seq_add (R_tendsTo' hab hf) (seq_neg (R_tendsTo' hab hg))
  rw [show R (fun x => f x - g x) a b = fun n => R f a b n + -R g a b n from funext fun n => R_sub f g a b n]
  exact this

/-- 一致連續模版本的**微積分基本定理**（第二部分）。 -/
theorem ftc2' {F f : Real → Real} {a b : Real} (hab : a ≤ b) (hF : ContinuousOn F a b)
    (hd : ∀ t, a < t → t < b → HasDerivAt F t (f t)) (hu : UnifOn f a b) :
    integral f a b = F b - F a := by
  have key := eq_zero_of_abs_le (sub_nonneg hab) (fun ε hε => by
    obtain ⟨δ, hδ, hmod⟩ := hu ε hε
    obtain ⟨N, hN⟩ := step_small a b hδ
    have hlim := seq_add (seq_const (F b - F a)) (seq_neg (seq_shift' N (R_tendsTo' hab hu)))
    refine abs_le_of_tendsTo hlim (fun n => ?_)
    have h := rsum_mvt hF hd hmod a (unif a b (n + N)) (unif_sorted' hab _)
      (unif_fine (lt_of_le_of_lt (le_abs_self _) (hN _ (Nat.le_add_left N n))) a _)
      (unif_bounds hab _)
    rw [unif_last] at h
    exact h)
  grind

/-! ## Green 定理 -/

/-- **矩形上的 Green 定理**：`∬ (Qₓ − P_y) = ∮ P dx + Q dy`（邊界按對邊分組）。 -/
theorem green_rect {P Q Py Qx : Real → Real → Real} {a b c d : Real} (hab : a ≤ b) (hcd : c ≤ d)
    (hQ : ∀ x y, a ≤ x → x ≤ b → c ≤ y → y ≤ d → HasDerivAt (fun s => Q s y) x (Qx x y))
    (hP : ∀ x y, a ≤ x → x ≤ b → c ≤ y → y ≤ d → HasDerivAt (fun t => P x t) y (Py x y))
    (hQx : UnifOn2 Qx a b c d) (hPy : UnifOn2 Py a b c d) :
    integral (fun x => integral (fun y => Qx x y - Py x y) c d) a b
      = integral (fun y => Q b y - Q a y) c d - integral (fun x => P x d - P x c) a b := by
  -- 內層線性
  rw [integral_congr hab (g := fun x => integral (Qx x) c d - integral (Py x) c d)
    (fun x h1 h2 => integral_sub' hcd (hQx.unifOn h1 h2) (hPy.unifOn h1 h2))]
  -- 外層線性
  rw [integral_sub' hab (hQx.integral_unifOn hcd) (hPy.integral_unifOn hcd)]
  congr 1
  · -- `∬ Qₓ`：Fubini，再對 `x` 用微積分基本定理
    rw [fubini hab hcd hQx]
    exact integral_congr hcd fun y h1 h2 =>
      ftc2' hab (fun s hs1 hs2 => continuousAt_of_deriv (hQ s y hs1 hs2 h1 h2))
        (fun s hs1 hs2 => hQ s y (le_of_lt hs1) (le_of_lt hs2) h1 h2) (hQx.swap.unifOn h1 h2)
  · -- `∬ P_y`：直接對 `y` 用微積分基本定理
    exact integral_congr hab fun x h1 h2 =>
      ftc2' hcd (fun t ht1 ht2 => continuousAt_of_deriv (hP x t h1 h2 ht1 ht2))
        (fun t ht1 ht2 => hP x t h1 h2 (le_of_lt ht1) (le_of_lt ht2)) (hPy.unifOn h1 h2)

theorem unifOn2_const (k a b c d : Real) : UnifOn2 (fun _ _ => k) a b c d :=
  fun ε hε => ⟨1, zero_lt_one, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by grind [abs]⟩

/-- 範例：`Q = x`、`P = 0`（`Qₓ = 1`、`P_y = 0`）給出矩形面積 `∬ 1 = (b − a)(d − c)`。 -/
theorem green_area {a b c d : Real} (hab : a ≤ b) (hcd : c ≤ d) :
    integral (fun _ => integral (fun _ => (1 : Real) - 0) c d) a b = (b - a) * (d - c) := by
  have h := green_rect (P := fun _ _ => 0) (Q := fun x _ => x) (Py := fun _ _ => 0)
    (Qx := fun _ _ => 1) hab hcd (fun x _ _ _ _ _ => deriv_id x) (fun _ y _ _ _ _ => deriv_const 0 y)
    (unifOn2_const 1 a b c d) (unifOn2_const 0 a b c d)
  rw [h, integral_const, integral_const]; grind

end Integral

end Minilib
