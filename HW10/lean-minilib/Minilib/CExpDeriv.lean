/-
# Minilib.CExpDeriv

**複指數是全純的**：`(e^z)' = e^z`。**本層零公理**（用到完備性），依賴 `ComplexRules`、`CExp`、`PolyEst`、`FDeriv`、`TrigIneq`。

證明只用實變數的一階資訊：`e^a`、`cos b`、`sin b` 在 0 的導數給出

`|e^a cos b − 1 − a| ≤ 3ε|h|`、`|e^a sin b − b| ≤ 3ε|h|`（`h = a + ib` 夠小），

所以 `|e^h − 1 − h| ≤ 6ε|h|`；再用加法公式 `e^w = e^z e^{w−z}` 平移到任一點。

- **`hasCDerivAt_cexp`**：`cexp` 處處複可微，導數是自己。
- 複三角函數 `ccos z = (e^{iz} + e^{−iz})/2`、`csin z = (e^{iz} − e^{−iz})/(2i)`：
  **`ccos' = −csin`、`csin' = ccos`**，以及 **`csin² + ccos² = 1`**。
-/

import Minilib.ComplexRules
import Minilib.CExp
import Minilib.PolyEst
import Minilib.FDeriv
import Minilib.TrigIneq

set_option autoImplicit false

namespace Minilib

namespace Complex

open LinearOrderedField Ring CommRing Real Series Exp Trig

/-- 收尾的實數估計。 -/
theorem cexp_lin {x1 c x2 u x3 s x4 A B H ε : Real} (hA : 0 ≤ A) (hB : 0 ≤ B) (hε : 0 < ε)
    (hc0 : 0 ≤ c) (hx2 : 0 ≤ x2) (hs0 : 0 ≤ s) (hx3 : 0 ≤ x3)
    (b1 : x1 ≤ ε * A) (bc : c ≤ 1) (b2 : x2 ≤ ε * B) (bu : u ≤ 1 + A) (b3 : x3 ≤ (1 + 1) * A)
    (bs : s ≤ B) (b4 : x4 ≤ ε * B) (hAH : A ≤ H) (hBH : B ≤ H) (hH1 : H ≤ 1) (hHε : H ≤ ε) :
    x1 * c + u * x2 + (x3 * s + x4) ≤ 6 * ε * H := by
  have hH : 0 ≤ H := le_trans _ _ _ hA hAH
  have hA1 : A ≤ 1 := le_trans _ _ _ hAH hH1
  have hAε : A ≤ ε := le_trans _ _ _ hAH hHε
  have hεA := mul_nonneg (le_of_lt hε) hA
  have hεB := mul_nonneg (le_of_lt hε) hB
  have f1 := mul_le_mul_right b1 hc0
  have f2 := mul_le_mul_right bc hεA
  have f3 := mul_le_mul_right bu hx2
  have f4 := mul_le_mul_right b2 (by grind : (0 : Real) ≤ 1 + A)
  have f5 := mul_le_mul_right hA1 hεB
  have f6 := mul_le_mul_right b3 hs0
  have f7 := mul_le_mul_right bs (mul_nonneg (by grind : (0 : Real) ≤ 1 + 1) hA)
  have f8 := mul_le_mul_right hBH hA
  have f9 := mul_le_mul_right hAε hH
  have f10 := mul_le_mul_right hAH (le_of_lt hε)
  have f11 := mul_le_mul_right hBH (le_of_lt hε)
  grind

/-- **`|e^h − 1 − h| ≤ 6ε|h|`**（`|h|` 夠小）。 -/
theorem cexp_small {ε : Real} (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ h, abs h < δ → abs (cexp h - 1 - h) ≤ 6 * ε * abs h := by
  obtain ⟨δ1, h1, bE⟩ := Point.bound_of_hasDerivAt (deriv_exp 0) ε hε
  obtain ⟨δ2, h2, bC⟩ := Point.bound_of_hasDerivAt (deriv_cos 0) ε hε
  obtain ⟨δ3, h3, bS⟩ := Point.bound_of_hasDerivAt (deriv_sin 0) ε hε
  obtain ⟨δ4, h4, bL⟩ := Point.lip_of_hasDerivAt (deriv_exp 0)
  have hm := lt_min (lt_min h1 h2) (lt_min (lt_min h3 h4) (lt_min zero_lt_one hε))
  refine ⟨_, hm, fun h hh => ?_⟩
  have m1 := lt_of_lt_of_le hh (min_le_left _ _)
  have m2 := lt_of_lt_of_le hh (min_le_right _ _)
  have k1 := lt_of_lt_of_le m1 (min_le_left _ _)
  have k2 := lt_of_lt_of_le m1 (min_le_right _ _)
  have m3 := lt_of_lt_of_le m2 (min_le_left _ _)
  have m4 := lt_of_lt_of_le m2 (min_le_right _ _)
  have k3 := lt_of_lt_of_le m3 (min_le_left _ _)
  have k4 := lt_of_lt_of_le m3 (min_le_right _ _)
  have k5 := lt_of_lt_of_le m4 (min_le_left _ _)
  have k6 := lt_of_lt_of_le m4 (min_le_right _ _)
  clear m1 m2 m3 m4 hm
  obtain ⟨a, b⟩ := h
  have ha := abs_re_le ⟨a, b⟩
  have hb := abs_im_le_abs ⟨a, b⟩
  simp only at ha hb
  have a0 : a - 0 = a := by grind
  have b0 : b - 0 = b := by grind
  have eE := bE a (by rw [a0]; exact lt_of_le_of_lt ha k1)
  have eC := bC b (by rw [b0]; exact lt_of_le_of_lt hb k2)
  have eS := bS b (by rw [b0]; exact lt_of_le_of_lt hb k3)
  have eL := bL a (by rw [a0]; exact lt_of_le_of_lt ha k4)
  rw [a0] at eE eL; rw [b0] at eC eS
  rw [Series.exp_zero, one_mul] at eE
  rw [Series.exp_zero, show LinearOrderedField.abs (1 : Real) = 1 from abs_of_nonneg (le_of_lt zero_lt_one)] at eL
  rw [cos_zero, sin_zero, show cos b - 1 - -0 * b = cos b - 1 by grind] at eC
  rw [cos_zero, sin_zero, one_mul, show sin b - 0 - b = sin b - b by grind] at eS
  have hre : (cexp ⟨a, b⟩ - 1 - ⟨a, b⟩).re
      = (exp a - 1 - a) * cos b + (1 + a) * (cos b - 1) := by
    show exp a * cos b + -1 + -a = _; grind
  have him : (cexp ⟨a, b⟩ - 1 - ⟨a, b⟩).im = (exp a - 1) * sin b + (sin b - b) := by
    show exp a * sin b + -0 + -b = _; grind
  have t := abs_le_re_im (cexp ⟨a, b⟩ - 1 - ⟨a, b⟩)
  rw [hre, him] at t
  have tr := abs_triangle ((exp a - 1 - a) * cos b) ((1 + a) * (cos b - 1))
  have ti := abs_triangle ((exp a - 1) * sin b) (sin b - b)
  rw [LinearOrderedField.abs_mul, LinearOrderedField.abs_mul] at tr; rw [LinearOrderedField.abs_mul] at ti
  have hu : LinearOrderedField.abs (1 + a) ≤ 1 + LinearOrderedField.abs a := by
    have := abs_triangle 1 a; rwa [abs_of_nonneg (le_of_lt zero_lt_one)] at this
  have := cexp_lin (LinearOrderedField.abs_nonneg a) (LinearOrderedField.abs_nonneg b) hε
    (LinearOrderedField.abs_nonneg _) (LinearOrderedField.abs_nonneg _) (LinearOrderedField.abs_nonneg _)
    (LinearOrderedField.abs_nonneg _)
    eE (abs_cos_le_one b) eC hu eL (abs_sin_le b) eS ha hb (le_of_lt k5) (le_of_lt k6)
  grind

/-- **`(e^z)' = e^z`**：複指數處處全純。 -/
theorem hasCDerivAt_cexp (z : Complex) : HasCDerivAt cexp z (cexp z) := by
  have hpos : 0 < abs (cexp z) * 6 := by rw [abs_cexp]; exact mul_pos (exp_pos _) (by grind)
  refine of_bound hpos fun ε hε => ?_
  obtain ⟨δ, hδ, hb⟩ := cexp_small hε
  refine ⟨δ, hδ, fun w hw => ?_⟩
  have e : cexp w - cexp z - cexp z * (w - z) = cexp z * (cexp (w - z) - 1 - (w - z)) := by
    rw [show cexp w = cexp z * cexp (w - z) by rw [← cexp_add]; congr 1; grind]; grind
  rw [e, abs_mul]
  have := mul_le_mul_right (hb (w - z) hw) (abs_nonneg (cexp z))
  grind

/-! ## 複三角函數 -/

/-- `1/2`（複數）。 -/
noncomputable def half : Complex := ofReal (Field.inv (1 + 1))

theorem half_two : half * (1 + 1) = 1 := by
  have h2 : (1 + 1 : Real) ≠ 0 := fun e => by have : (0 : Real) < 1 + 1 := by grind
                                              exact this.2 e.symm
  have := Field.mul_inv_cancel (1 + 1 : Real) h2
  have e2 : ofReal (1 + 1) = 1 + 1 := by rw [ofReal_add, ofReal_one]
  rw [← e2]; unfold half
  rw [← ofReal_mul, CommRing.mul_comm (Field.inv (1 + 1 : Real)), this, ofReal_one]

/-- `ccos z = (e^{iz} + e^{−iz})/2`。 -/
noncomputable def ccos (z : Complex) : Complex := half * (cexp (I * z) + cexp (-I * z))

/-- `csin z = (e^{iz} − e^{−iz})/(2i)`。 -/
noncomputable def csin (z : Complex) : Complex := (-I * half) * (cexp (I * z) - cexp (-I * z))

theorem hasCDerivAt_cexp_mul (c z : Complex) : HasCDerivAt (fun w => cexp (c * w)) z (c * cexp (c * z)) :=
  hasCDerivAt_congr (hasCDerivAt_comp (hasCDerivAt_cexp (c * z)) (hasCDerivAt_const_mul c (hasCDerivAt_id z)))
    (by grind)

theorem ccos_eq : ccos = fun w => half * (cexp (I * w) + cexp (-I * w)) := rfl

theorem csin_eq : csin = fun w => (-I * half) * (cexp (I * w) + -1 * cexp (-I * w)) :=
  funext fun w => by unfold csin; grind

theorem alg_ccos (p q : Complex) : half * (I * p + -I * q) = -((-I * half) * (p - q)) := by grind

theorem alg_csin (p q : Complex) : (-I * half) * (I * p + -1 * (-I * q)) = half * (p + q) := by
  have := I_mul_I; grind

theorem alg_sq (p q : Complex) (e : p * q = 1) :
    (-I * half) * (p - q) * ((-I * half) * (p - q)) + half * (p + q) * (half * (p + q)) = 1 := by
  have := I_mul_I
  have hh := half_two
  have key : (-I * half) * (p - q) * ((-I * half) * (p - q)) + half * (p + q) * (half * (p + q))
      = (half * (1 + 1)) * (half * (1 + 1)) * (p * q) := by grind
  rw [key, hh, e]; grind

/-- **`(cos z)' = −sin z`**。 -/
theorem hasCDerivAt_ccos (z : Complex) : HasCDerivAt ccos z (-csin z) := by
  rw [ccos_eq]
  refine hasCDerivAt_congr (hasCDerivAt_const_mul half
    (hasCDerivAt_add (hasCDerivAt_cexp_mul I z) (hasCDerivAt_cexp_mul (-I) z))) ?_
  rw [alg_ccos]; rfl

/-- **`(sin z)' = cos z`**。 -/
theorem hasCDerivAt_csin (z : Complex) : HasCDerivAt csin z (ccos z) := by
  rw [csin_eq]
  refine hasCDerivAt_congr (hasCDerivAt_const_mul (-I * half)
    (hasCDerivAt_add (hasCDerivAt_cexp_mul I z) (hasCDerivAt_const_mul (-1) (hasCDerivAt_cexp_mul (-I) z)))) ?_
  rw [alg_csin]; rfl

/-- **`sin² z + cos² z = 1`**。 -/
theorem csin_sq_add_ccos_sq (z : Complex) : csin z * csin z + ccos z * ccos z = 1 := by
  have e : cexp (I * z) * cexp (-I * z) = 1 := by rw [← cexp_add, show I * z + -I * z = 0 by grind, cexp_zero]
  exact alg_sq _ _ e

end Complex

end Minilib
