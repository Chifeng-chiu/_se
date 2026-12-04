/-
# Minilib.RiemannLebesgue

**Riemann–Lebesgue 引理**（`C¹` 函數版）。**本層零公理**（用到完備性），依賴 `FourierOrtho`、`IntegralAbs`、`TrigIneq`。

對處處可微、導數在 `[a, b]` 上連續的 `f`，分部積分給出

`λ · |∫ₐᵇ f(x) sin(λx) dx| ≤ |f(a)| + |f(b)| + ∫ₐᵇ |f'|`（`λ > 0`），

所以 `λ → ∞` 時 `∫ₐᵇ f(x) sin(λx) dx → 0`：高頻振盪把積分「抵消」掉。

- `rl_bound`：上面的估計。
- **`riemann_lebesgue`**：`∀ ε > 0, ∃ L, ∀ λ ≥ L, |∫ₐᵇ f(x) sin(λx) dx| ≤ ε`。
-/

import Minilib.FourierOrtho
import Minilib.IntegralAbs
import Minilib.TrigIneq

set_option autoImplicit false

namespace Minilib

namespace FTC

open LinearOrderedField Ring CommRing Field Real RealAnalysis Integral Trig

/-- `|u · cos θ| ≤ |u|`。 -/
theorem abs_mul_cos_le (u θ : Real) : abs (u * cos θ) ≤ abs u := by
  rw [abs_mul]
  have h1 := abs_cos_le_one θ
  have h2 := abs_nonneg u
  have := mul_le_mul_right h1 h2
  grind

/-- `v(x) = −cos(λx)/λ` 的導數是 `sin(λx)`。 -/
theorem deriv_v {lam : Real} (hl : 0 < lam) (t : Real) :
    HasDerivAt (fun x => (-inv lam) * cos (lam * x)) t (sin (lam * t)) := by
  have il := mul_inv_cancel lam (fun e => hl.2 e.symm)
  refine deriv_eq_of (deriv_const_mul (-inv lam) (deriv_cos_mul lam t)) ?_
  have e : -inv lam * -(lam * sin (lam * t)) = (lam * inv lam) * sin (lam * t) := by grind
  rw [e, il, one_mul]

/-- 收尾的線性估計。 -/
theorem rl_lin (A B J P Q R lam I : Real)
    (h : lam * I = -B + A + J) (hA : abs A ≤ P) (hB : abs B ≤ Q) (hJ : abs J ≤ R) :
    abs (lam * I) ≤ P + Q + R := by
  rw [h]
  have t1 := abs_triangle (-B + A) J
  have t2 := abs_triangle (-B) A
  rw [abs_neg] at t2
  grind

/-- **Riemann–Lebesgue 估計**：`λ · |∫ₐᵇ f sin(λx)| ≤ |f(a)| + |f(b)| + ∫ₐᵇ |f'|`。 -/
theorem rl_bound {f f' : Real → Real} {a b lam : Real} (hab : a ≤ b) (hl : 0 < lam)
    (hf : ∀ t, HasDerivAt f t (f' t)) (hf' : ContinuousOn f' a b) :
    lam * abs (integral (fun x => f x * sin (lam * x)) a b)
      ≤ abs (f a) + abs (f b) + integral (fun x => abs (f' x)) a b := by
  have il := mul_inv_cancel lam (fun e => hl.2 e.symm)
  have hbp := integral_by_parts (u := f) (v := fun x => (-inv lam) * cos (lam * x))
    (u' := f') (v' := fun x => sin (lam * x)) hab hf (deriv_v hl) hf' (cont_sin_mul lam a b)
  have hc : ContinuousOn (fun x => f' x * cos (lam * x)) a b := continuousOn_mul hf' (cont_cos_mul lam a b)
  have e1 : (fun x => f' x * ((-inv lam) * cos (lam * x))) = fun x => (-inv lam) * (f' x * cos (lam * x)) :=
    funext fun x => by grind
  rw [e1, integral_const_mul _ hab hc] at hbp
  generalize hJ : integral (fun x => f' x * cos (lam * x)) a b = J at hbp
  generalize hI : integral (fun x => f x * sin (lam * x)) a b = I at hbp ⊢
  have key : lam * I = -(f b * cos (lam * b)) + f a * cos (lam * a) + J := by
    rw [hbp]
    have e : lam * (f b * (-inv lam * cos (lam * b)) - f a * (-inv lam * cos (lam * a)) - -inv lam * J)
        = (lam * inv lam) * (-(f b * cos (lam * b)) + f a * cos (lam * a) + J) := by grind
    rw [e, il, one_mul]
  have hJb : abs J ≤ integral (fun x => abs (f' x)) a b := by
    rw [← hJ]
    exact le_trans _ _ _ (abs_integral_le hab hc)
      (integral_mono hab (continuousOn_abs hc) (continuousOn_abs hf') (fun x _ _ => abs_mul_cos_le _ _))
  have := rl_lin _ _ _ _ _ _ lam I key (abs_mul_cos_le (f a) _) (abs_mul_cos_le (f b) _) hJb
  rw [abs_mul, show abs lam = lam from abs_of_nonneg (le_of_lt hl)] at this
  grind

/-- **Riemann–Lebesgue 引理**：`λ → ∞` 時 `∫ₐᵇ f(x) sin(λx) dx → 0`。 -/
theorem riemann_lebesgue {f f' : Real → Real} {a b : Real} (hab : a ≤ b)
    (hf : ∀ t, HasDerivAt f t (f' t)) (hf' : ContinuousOn f' a b) {ε : Real} (hε : 0 < ε) :
    ∃ L, 0 < L ∧ ∀ lam, L ≤ lam → abs (integral (fun x => f x * sin (lam * x)) a b) ≤ ε := by
  obtain ⟨C, hC⟩ : ∃ C, C = abs (f a) + abs (f b) + integral (fun x => abs (f' x)) a b := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    have i0 := integral_mono hab (fun x _ _ => continuousAt_const 0 x) (continuousOn_abs hf')
      (fun x _ _ => abs_nonneg (f' x))
    rw [integral_const] at i0
    have := abs_nonneg (f a); have := abs_nonneg (f b)
    grind
  have ie := mul_inv_cancel ε (fun e => hε.2 e.symm)
  have hie := inv_pos hε
  refine ⟨(C + 1) * inv ε, mul_pos (by grind) hie, fun lam hL => ?_⟩
  have hl : 0 < lam := lt_of_lt_of_le (mul_pos (by grind) hie) hL
  have hb := rl_bound hab hl hf hf'
  rw [← hC] at hb
  generalize abs (integral (fun x => f x * sin (lam * x)) a b) = X at hb ⊢
  have hX := abs_nonneg X
  -- `lam · X ≤ C` 且 `lam ≥ (C + 1)/ε`，所以 `ε · lam · X ≤ ε C`、`ε lam ≥ C + 1`
  have m1 := mul_le_mul_right hL (le_of_lt hε)
  have e1 : (C + 1) * inv ε * ε = C + 1 := by
    rw [show (C + 1) * inv ε * ε = (C + 1) * (ε * inv ε) by grind, ie, mul_one]
  rw [e1] at m1
  by_cases hx : X ≤ ε
  · exact hx
  · exfalso
    have hgt : ε < X := by grind
    have m2 := mul_le_mul_right (le_of_lt hgt) (le_of_lt hl)
    have m3 := mul_le_mul_right m1 (le_of_lt hε)
    grind

end FTC

end Minilib
