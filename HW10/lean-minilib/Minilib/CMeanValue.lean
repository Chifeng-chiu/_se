/-
# Minilib.CMeanValue

**整函數的均值性質**（圓心的 Cauchy 積分公式）。**本層零公理**（用到完備性），依賴 `CircleInt`。

- 差商 `dq f a d z = (f(z) − f(a))/(z − a)`（`z ≠ a`）、`dq f a d a = d`：當 `d = f'(a)` 時處處連續、
  在 `z ≠ a` 處複可微（`hasCDerivAt_local`：局部相等的函數有相同的導數）。
- 由例外點版 Goursat，`dq` 有原函數，所以 `∮_{|z−a|=r} dq = 0`；而 `dq(z)·dz = i(f(z) − f(a))dt`。
- **`mean_value`**：`∫₀^{2π} f(a + r e^{it}) dt = 2π f(a)`（實部、虛部分別）。
- **`circInt_cauchy_center`**：`∮_{|z−a|=r} f(z)/(z − a) dz = 2πi·f(a)`。
-/

import Minilib.CircleInt

set_option autoImplicit false

namespace Minilib

namespace Complex

open LinearOrderedField Ring CommRing Real RealAnalysis Integral FTC Trig

attribute [local instance] Classical.propDecidable

/-- 局部相等的函數有相同的導數。 -/
theorem hasCDerivAt_local {g h : Complex → Complex} {z d : Complex} {δ : Real} (hδ : 0 < δ)
    (he : ∀ w, abs (w - z) < δ → g w = h w) (hh : HasCDerivAt h z d) : HasCDerivAt g z d := fun ε hε => by
  obtain ⟨δ1, h1, b1⟩ := hh ε hε
  refine ⟨LinearOrderedField.min δ δ1, lt_min hδ h1, fun w hw => ?_⟩
  rw [he w (lt_of_lt_of_le hw (min_le_left _ _)), he z (by rw [show z - z = 0 by grind, abs_zero]; exact hδ)]
  exact b1 w (lt_of_lt_of_le hw (min_le_right _ _))

/-- 差商。 -/
noncomputable def dq (f : Complex → Complex) (a d : Complex) (z : Complex) : Complex :=
  if z = a then d else (f z - f a) * Field.inv (z - a)

/-- 差商在 `z ≠ a` 的導數。 -/
noncomputable def dq' (f f' : Complex → Complex) (a z : Complex) : Complex :=
  f' z * Field.inv (z - a) + (f z - f a) * (-(Field.inv (z - a) * Field.inv (z - a)) * 1)

theorem dq_deriv {f f' : Complex → Complex} (hd : ∀ z, HasCDerivAt f z (f' z)) (a : Complex) (d : Complex)
    {z : Complex} (hz : z ≠ a) : HasCDerivAt (dq f a d) z (dq' f f' a z) := by
  have hza : z - a ≠ 0 := fun e => hz (by grind)
  have hpos : 0 < abs (z - a) := ⟨abs_nonneg _, fun e => hza (abs_eq_zero e.symm)⟩
  have h1 : HasCDerivAt (fun w => f w + -f a) z (f' z + 0) := hasCDerivAt_add (hd z) (hasCDerivAt_const _ z)
  have h2 : HasCDerivAt (fun w => Field.inv (w + -a)) z (-(Field.inv (z + -a) * Field.inv (z + -a)) * (1 + 0)) :=
    hasCDerivAt_comp (f := fun w => Field.inv w) (hasCDerivAt_inv hza) (hasCDerivAt_add (hasCDerivAt_id z) (hasCDerivAt_const _ z))
  have h3 := hasCDerivAt_mul h1 h2
  refine hasCDerivAt_local hpos (h := fun w => (f w + -f a) * Field.inv (w + -a)) (fun w hw => ?_)
    (hasCDerivAt_congr h3 (by
      have hs : z - a = z + -a := rfl
      have hs2 : f z - f a = f z + -f a := rfl
      unfold dq'; rw [hs, hs2]; grind))
  have hwa : w ≠ a := fun e => by rw [e, abs_sub_swap'] at hw; exact (lt_irrefl _ hw)
  unfold dq; rw [ite_eq_right hwa]; rfl

/-- 差商處處連續（`d = f'(a)`）。 -/
theorem dq_cont {f f' : Complex → Complex} (hd : ∀ z, HasCDerivAt f z (f' z)) (a : Complex) :
    CCont (dq f a (f' a)) := fun z => by
  by_cases hz : z = a
  · subst hz
    intro ε hε
    obtain ⟨δ, hδ, hb⟩ := hd z (ε * rhalf) (mul_pos hε rhalf_pos)
    refine ⟨δ, hδ, fun w hw => ?_⟩
    unfold dq; rw [ite_eq_left rfl]
    by_cases hw' : w = z
    · rw [ite_eq_left hw', show f' z - f' z = 0 by grind, abs_zero]; exact hε
    · rw [ite_eq_right hw']
      have hwz : w - z ≠ 0 := fun e => hw' (by grind)
      have ai := abs_inv_mul _ hwz
      have e : (f w - f z) * Field.inv (w - z) - f' z = (f w - f z - f' z * (w - z)) * Field.inv (w - z) := by
        have := Field.mul_inv_cancel _ hwz; grind
      rw [e, abs_mul]
      have m := mul_le_mul_right (hb w hw) (abs_nonneg (Field.inv (w - z)))
      have e2 : ε * rhalf * abs (w - z) * abs (Field.inv (w - z)) = ε * rhalf := by
        rw [show ε * rhalf * abs (w - z) * abs (Field.inv (w - z)) = ε * rhalf * (abs (w - z) * abs (Field.inv (w - z))) by grind,
          ai, mul_one]
      have : ε * (rhalf + rhalf) = ε := by rw [rhalf_add, mul_one]
      have := mul_pos hε rhalf_pos
      grind
  · exact ccontAt_of_deriv (dq_deriv hd a (f' a) hz)

theorem circ_ne {a : Complex} {r : Real} (hr : r ≠ 0) (t : Real) : circ a r t - a ≠ 0 := by
  rw [show circ a r t - a = ofReal r * cis t by unfold circ; grind]
  intro e
  rcases Field.mul_eq_zero _ _ e with h | h
  · exact hr (congrArg Complex.re h)
  · have := abs_cis t; rw [h, abs_zero] at this; exact zero_ne_one this

theorem re_I_mul (z : Complex) : (I * z).re = -z.im := by show 0 * z.re - 1 * z.im = _; grind

theorem im_I_mul (z : Complex) : (I * z).im = z.re := by show 0 * z.im + 1 * z.re = _; grind

/-- **均值性質**：`∫₀^{2π} f(a + r e^{it}) dt = 2π f(a)`。 -/
theorem mean_value {f f' : Complex → Complex} (hd : ∀ z, HasCDerivAt f z (f' z)) (a : Complex) {r : Real}
    (hr : r ≠ 0) :
    integral (fun t => (f (circ a r t)).re) 0 (pi + pi) = (pi + pi) * (f a).re ∧
      integral (fun t => (f (circ a r t)).im) 0 (pi + pi) = (pi + pi) * (f a).im := by
  have hc := dq_cont hd a
  have hdq : ∀ z, z ≠ a → HasCDerivAt (dq f a (f' a)) z (dq' f f' a z) := fun z hz => dq_deriv hd a _ hz
  have h0 := circInt_primitive (F := fun w => segInt (dq f a (f' a)) a w) (a := a) (r := r)
    (fun t => hasCDerivAt_prim hc hdq _) (fun t => pcont_comp (hc _) (pcont_of_curve (curve_circ a r t)))
  have e : ∀ t, dq f a (f' a) (circ a r t) * dcirc r t = I * (f (circ a r t) - f a) := fun t => by
    have hne := circ_ne (a := a) hr t
    have hne' : circ a r t ≠ a := fun e => hne (by rw [e]; grind)
    unfold dq; rw [ite_eq_right hne']
    have := Field.mul_inv_cancel _ hne
    rw [show dcirc r t = I * (circ a r t - a) by unfold dcirc circ; grind]
    grind
  unfold circInt at h0
  simp only [e, re_I_mul, im_I_mul] at h0
  have h2 := le_of_lt (show (0 : Real) < pi + pi by have := pi_pos; grind)
  have cf : ∀ t, PCont (fun s => f (circ a r s)) t := fun t =>
    pcont_comp (ccont_of_deriv hd _) (pcont_of_curve (curve_circ a r t))
  have hre : (fun t => (f (circ a r t) - f a).re) = fun t => (f (circ a r t)).re + (-(f a).re) :=
    funext fun t => rfl
  have him : (fun t => -(f (circ a r t) - f a).im) = fun t => (-1) * (fun s => (f (circ a r s)).im) t + (f a).im :=
    funext fun t => by show -((f (circ a r t)).im + -(f a).im) = _; grind
  rw [hre, him] at h0
  have r1 := congrArg Complex.re h0
  have i1 := congrArg Complex.im h0
  simp only at r1 i1
  rw [integral_add (f := fun s => (-1) * (fun s => (f (circ a r s)).im) s) (g := fun _ => (f a).im) h2
      (continuousOn_const_mul _ (fun t _ _ => (pcont_re (cf t)).2)) (fun x _ _ => continuousAt_const _ x),
    integral_const_mul _ h2 (fun t _ _ => (pcont_re (cf t)).2), integral_const] at r1
  rw [integral_add (f := fun s => (f (circ a r s)).re) (g := fun _ => -(f a).re) h2
      (fun t _ _ => (pcont_re (cf t)).1) (fun x _ _ => continuousAt_const _ x), integral_const] at i1
  constructor
  · show _ = _; have : (0 : Complex).im = 0 := rfl; grind
  · have : (0 : Complex).re = 0 := rfl; grind

/-- **Cauchy 積分公式（圓心）**：`∮_{|z−a|=r} f(z)/(z − a) dz = 2πi·f(a)`。 -/
theorem circInt_cauchy_center {f f' : Complex → Complex} (hd : ∀ z, HasCDerivAt f z (f' z)) (a : Complex)
    {r : Real} (hr : r ≠ 0) :
    circInt (fun z => f z * Field.inv (z - a)) a r = ofReal (pi + pi) * I * f a := by
  obtain ⟨h1, h2⟩ := mean_value hd a hr
  have e : ∀ t, f (circ a r t) * Field.inv (circ a r t - a) * dcirc r t = I * f (circ a r t) := fun t => by
    have := Field.mul_inv_cancel _ (circ_ne (a := a) hr t)
    rw [show dcirc r t = I * (circ a r t - a) by unfold dcirc circ; grind]; grind
  unfold circInt; simp only [e, re_I_mul, im_I_mul]
  have h2pi := le_of_lt (show (0 : Real) < pi + pi by have := pi_pos; grind)
  have cf : ∀ t, PCont (fun s => f (circ a r s)) t := fun t =>
    pcont_comp (ccont_of_deriv hd _) (pcont_of_curve (curve_circ a r t))
  rw [show (fun t => -(f (circ a r t)).im) = fun t => (-1) * (fun s => (f (circ a r s)).im) t from funext fun t => by grind,
    integral_const_mul _ h2pi (fun t _ _ => (pcont_re (cf t)).2), h1, h2]
  apply ext
  · show _ = ((pi + pi) * 0 - 0 * 1) * (f a).re - ((pi + pi) * 1 + 0 * 0) * (f a).im; grind
  · show _ = ((pi + pi) * 0 - 0 * 1) * (f a).im + ((pi + pi) * 1 + 0 * 0) * (f a).re; grind

end Complex

end Minilib
