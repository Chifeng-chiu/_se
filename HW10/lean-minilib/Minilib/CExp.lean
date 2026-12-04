/-
# Minilib.CExp

**複數指數函數**與 **Euler 公式**。**本層零公理**，只依賴 `Complex` 與 `Trig`。

- 定義 `cexp z = e^{Re z}(cos Im z + i sin Im z)`、`cis y = cos y + i sin y`。
- **加法公式** `cexp (z + w) = cexp z · cexp w`（實指數與三角函數的加法公式）、`cexp 0 = 1`、
  `cexp z ≠ 0`、`cexp (−z) = (cexp z)⁻¹`、在實軸上就是 `exp`。
- **Euler 公式** `e^{iy} = cos y + i sin y`（`euler_formula`）、`|e^{iy}| = 1`、`|e^z| = e^{Re z}`、
  **De Moivre**：`cis(n y) = (cis y)ⁿ`。
- **刻畫**：`z(t) = cis t` 是 `z' = i·z`、`z(0) = 1` 的唯一解——以實部、虛部寫成
  `f' = −g`、`g' = f`（`cis_unique`，能量法：`|z − cis|²` 的導數為零）。

刻意不做：複數上的冪級數與複變導數；`π` 與輻角（極座標 `z = |z| cis θ` 需要 `cos` 的零點）。
-/

import Minilib.Complex
import Minilib.Trig

set_option autoImplicit false

namespace Minilib

namespace Complex

open LinearOrderedField Ring CommRing Field Real RealAnalysis Series Exp Trig

/-- 複數指數：`cexp z = e^{Re z}(cos Im z + i sin Im z)`。 -/
noncomputable def cexp (z : Complex) : Complex := ⟨exp z.re * cos z.im, exp z.re * sin z.im⟩

/-- `cis y = cos y + i sin y`。 -/
noncomputable def cis (y : Real) : Complex := ⟨cos y, sin y⟩

@[simp] theorem cexp_re (z : Complex) : (cexp z).re = exp z.re * cos z.im := rfl
@[simp] theorem cexp_im (z : Complex) : (cexp z).im = exp z.re * sin z.im := rfl
@[simp] theorem cis_re (y : Real) : (cis y).re = cos y := rfl
@[simp] theorem cis_im (y : Real) : (cis y).im = sin y := rfl

/-! ## 加法公式 -/

theorem cexp_zero : cexp 0 = 1 :=
  ext (by simp [exp_zero, cos_zero]) (by simp [exp_zero, sin_zero])

/-- **加法公式** `e^{z + w} = e^z e^w`。 -/
theorem cexp_add (z w : Complex) : cexp (z + w) = cexp z * cexp w := by
  obtain ⟨hs, hc⟩ := sin_add_cos_add z.im w.im
  apply ext
  · simp only [cexp_re, add_re, add_im, mul_re, cexp_im, exp_add, hc]; grind
  · simp only [cexp_im, add_re, add_im, mul_im, cexp_re, exp_add, hs]; grind

theorem cexp_neg_mul_cexp (z : Complex) : cexp (-z) * cexp z = 1 := by
  rw [← cexp_add, show -z + z = 0 from ext (by simp; grind) (by simp; grind), cexp_zero]

theorem cexp_ne_zero (z : Complex) : cexp z ≠ 0 := fun h => by
  have := cexp_neg_mul_cexp z
  rw [h, show cexp (-z) * 0 = 0 from ext (by simp) (by simp)] at this
  exact zero_ne_one this

/-- 在實軸上就是實指數。 -/
theorem cexp_ofReal (x : Real) : cexp (ofReal x) = ofReal (exp x) :=
  ext (by simp [cos_zero]) (by simp [sin_zero])

/-- `e^z = e^{Re z} · cis (Im z)`。 -/
theorem cexp_eq (z : Complex) : cexp z = ofReal (exp z.re) * cis z.im :=
  ext (by simp; grind) (by simp)

/-! ## Euler 公式與 De Moivre -/

/-- **Euler 公式** `e^{iy} = cos y + i sin y`。 -/
theorem euler_formula (y : Real) : cexp (I * ofReal y) = ofReal (cos y) + I * ofReal (sin y) := by
  apply ext
  · simp [exp_zero]
  · simp [exp_zero]

theorem cexp_I_mul (y : Real) : cexp (I * ofReal y) = cis y :=
  ext (by simp [exp_zero]) (by simp [exp_zero])

theorem cis_add (x y : Real) : cis (x + y) = cis x * cis y := by
  obtain ⟨hs, hc⟩ := sin_add_cos_add x y
  exact ext (by simp [hc]) (by simp [hs]; grind)

theorem cis_zero : cis 0 = 1 := ext (by simp [cos_zero]) (by simp [sin_zero])

/-- `|e^{iy}|² = cos² y + sin² y = 1`。 -/
theorem normSq_cis (y : Real) : normSq (cis y) = 1 := by
  have := sin_sq_add_cos_sq y
  show cos y * cos y + sin y * sin y = 1; grind

/-- **`|e^{iy}| = 1`**：`cis y` 在單位圓上。 -/
theorem abs_cis (y : Real) : abs (cis y) = 1 := by
  unfold abs; rw [normSq_cis, Real.sqrt_one]

/-- **`|e^z| = e^{Re z}`**。 -/
theorem abs_cexp (z : Complex) : abs (cexp z) = exp z.re := by
  have h := sin_sq_add_cos_sq z.im
  unfold abs
  rw [show normSq (cexp z) = exp z.re * exp z.re by
    show exp z.re * cos z.im * (exp z.re * cos z.im) + exp z.re * sin z.im * (exp z.re * sin z.im) = _
    grind, Real.sqrt_mul_self (le_of_lt (exp_pos _))]

/-- **De Moivre**：`cis(n·y) = (cis y)ⁿ`。 -/
theorem de_moivre (y : Real) : ∀ n : Nat, cis (natCast n * y) = npow (cis y) n
  | 0 => by
    show cis (natCast 0 * y) = One.one
    rw [show natCast 0 * y = 0 by show (0 : Real) * y = 0; grind, cis_zero]; rfl
  | n + 1 => by
    rw [show natCast (n + 1) * y = natCast n * y + y by show (natCast n + 1) * y = _; grind,
      cis_add, de_moivre y n]; rfl

/-! ## `cis` 是 `z' = i·z`、`z(0) = 1` 的唯一解 -/

/-- `cis` 滿足 `z' = i·z`：實部 `cos' = −sin`、虛部 `sin' = cos`。 -/
theorem deriv_cis (t : Real) : HasDerivAt cos t (-sin t) ∧ HasDerivAt sin t (cos t) :=
  ⟨deriv_cos t, deriv_sin t⟩

/-- **唯一性**：`z = f + i g` 滿足 `z' = i·z`（即 `f' = −g`、`g' = f`）且 `z(0) = 1` ⇒ `z = cis`。
    能量法：`F = f − cos`、`G = g − sin` 滿足同樣的方程，`F² + G²` 的導數為零，而在 `0` 為零。 -/
theorem cis_unique {f g : Real → Real} (hf : ∀ t, HasDerivAt f t (-g t))
    (hg : ∀ t, HasDerivAt g t (f t)) (hf0 : f 0 = 1) (hg0 : g 0 = 0) (x : Real) :
    f x = cos x ∧ g x = sin x := by
  let F := fun t => f t - cos t
  let G := fun t => g t - sin t
  have hF : ∀ t, HasDerivAt F t (-G t) := fun t =>
    deriv_eq_of (deriv_sub (hf t) (deriv_cos t)) (by show -g t - -sin t = -(g t - sin t); grind)
  have hG : ∀ t, HasDerivAt G t (F t) := fun t => deriv_sub (hg t) (deriv_sin t)
  have hE : ∀ t, HasDerivAt (fun t => F t * F t + G t * G t) t 0 := fun t =>
    deriv_eq_of (deriv_add (deriv_mul (hF t) (hF t)) (deriv_mul (hG t) (hG t))) (by grind)
  have h0 : F 0 * F 0 + G 0 * G 0 = 0 := by
    show (f 0 - cos 0) * _ + (g 0 - sin 0) * _ = 0
    rw [hf0, hg0, cos_zero, sin_zero]; grind
  have := eq_of_deriv_zero hE x
  rw [h0] at this
  obtain ⟨hF0, hG0⟩ := eq_zero_of_sq_add_sq this
  exact ⟨sub_eq_zero hF0, sub_eq_zero hG0⟩

end Complex

end Minilib
