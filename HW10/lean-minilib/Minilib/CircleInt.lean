/-
# Minilib.CircleInt

**沿曲線與圓周的複積分**。**本層零公理**（用到完備性），依賴 `CPrimitive`、`Pi`。

- `PCont φ t`、**`HasCurveDeriv φ t v`**：實參數複值函數的連續與導數（`|φ(s) − φ(t) − (s − t)v| ≤ ε|s − t|`）。
- **鏈鎖律** `curve_comp`：`(F ∘ φ)' = F'(φ t)·φ'(t)`；`curve_re`：實部、虛部的實導數。
- 圓周 `circ a r t = a + r·cis t`，`(circ)' = r·i·cis t`；**`circInt f a r = ∮_{|z−a|=r} f dz`**。
- **`circInt_primitive`**：在圓周上有原函數 ⇒ `∮ f = 0`。
- **`hasCDerivAt_inv`**：`(1/z)' = −1/z²`（`z ≠ 0`）；**`circInt_inv_center`**：`∮ dz/(z − a) = 2πi`。
-/

import Minilib.CPrimitive
import Minilib.Pi

set_option autoImplicit false

namespace Minilib

namespace Complex

open LinearOrderedField Ring CommRing Real RealAnalysis Integral FTC Trig

/-- 實參數複值函數在 `t` 連續。 -/
def PCont (φ : Real → Complex) (t : Real) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ s, LinearOrderedField.abs (s - t) < δ → abs (φ s - φ t) < ε

/-- 實參數複值函數的導數。 -/
def HasCurveDeriv (φ : Real → Complex) (t : Real) (v : Complex) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ s, LinearOrderedField.abs (s - t) < δ →
    abs (φ s - φ t - ofReal (s - t) * v) ≤ ε * LinearOrderedField.abs (s - t)

/-- 複函數在一點連續。 -/
def CContAt (f : Complex → Complex) (z : Complex) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ w, abs (w - z) < δ → abs (f w - f z) < ε

theorem ccontAt_of_deriv {f : Complex → Complex} {z d : Complex} (h : HasCDerivAt f z d) : CContAt f z :=
  fun ε hε => by
    obtain ⟨δ, hδ, hl⟩ := cderiv_lip h
    obtain ⟨η, hη, _, hηc⟩ := small_mul (by have := abs_nonneg d; grind : (0 : Real) ≤ abs d + 1) hε
    refine ⟨LinearOrderedField.min δ η, lt_min hδ hη, fun w hw => ?_⟩
    have h1 := hl w (lt_of_lt_of_le hw (min_le_left _ _))
    have h2 := hηc _ (abs_nonneg _) (lt_of_lt_of_le hw (min_le_right _ _))
    grind

theorem curve_of_bound {φ : Real → Complex} {t : Real} {v : Complex} {K : Real} (hK : 0 < K)
    (h : ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ s, LinearOrderedField.abs (s - t) < δ →
      abs (φ s - φ t - ofReal (s - t) * v) ≤ K * ε * LinearOrderedField.abs (s - t)) :
    HasCurveDeriv φ t v := fun ε hε => by
  obtain ⟨δ, hδ, hb⟩ := h (ε * Field.inv K) (mul_pos hε (inv_pos hK))
  refine ⟨δ, hδ, fun s hs => ?_⟩
  have e : K * (ε * Field.inv K) = ε := by
    rw [show K * (ε * Field.inv K) = ε * (K * Field.inv K) by grind, Field.mul_inv_cancel K (fun e => hK.2 e.symm),
      mul_one]
  have := hb s hs; rw [e] at this; exact this

theorem curve_lip {φ : Real → Complex} {t : Real} {v : Complex} (h : HasCurveDeriv φ t v) :
    ∃ δ, 0 < δ ∧ ∀ s, LinearOrderedField.abs (s - t) < δ →
      abs (φ s - φ t) ≤ (abs v + 1) * LinearOrderedField.abs (s - t) := by
  obtain ⟨δ, hδ, hb⟩ := h 1 zero_lt_one
  refine ⟨δ, hδ, fun s hs => ?_⟩
  have h1 := hb s hs
  have t1 := abs_add (φ s - φ t - ofReal (s - t) * v) (ofReal (s - t) * v)
  rw [show φ s - φ t - ofReal (s - t) * v + ofReal (s - t) * v = φ s - φ t by grind, abs_mul, abs_ofReal] at t1
  grind

theorem pcont_of_curve {φ : Real → Complex} {t : Real} {v : Complex} (h : HasCurveDeriv φ t v) : PCont φ t :=
  fun ε hε => by
    obtain ⟨δ, hδ, hl⟩ := curve_lip h
    obtain ⟨η, hη, _, hηc⟩ := small_mul (by have := abs_nonneg v; grind : (0 : Real) ≤ abs v + 1) hε
    refine ⟨LinearOrderedField.min δ η, lt_min hδ hη, fun s hs => ?_⟩
    have h1 := hl s (lt_of_lt_of_le hs (min_le_left _ _))
    have h2 := hηc _ (LinearOrderedField.abs_nonneg _) (lt_of_lt_of_le hs (min_le_right _ _))
    grind

/-- 曲線的鏈鎖律：`(F ∘ φ)' = F'(φ t)·φ'(t)`。 -/
theorem curve_comp {F : Complex → Complex} {φ : Real → Complex} {t : Real} {d v : Complex}
    (hF : HasCDerivAt F (φ t) d) (hφ : HasCurveDeriv φ t v) : HasCurveDeriv (fun s => F (φ s)) t (d * v) := by
  have hP : 0 ≤ abs v + 1 := by have := abs_nonneg v; grind
  refine curve_of_bound (K := (abs v + 1) + abs d) (by have := abs_nonneg d; have := abs_nonneg v; grind) fun ε hε => ?_
  obtain ⟨δ1, h1, b1⟩ := hF ε hε
  obtain ⟨δ2, h2, b2⟩ := hφ ε hε
  obtain ⟨δ3, h3, l3⟩ := curve_lip hφ
  obtain ⟨η, hη, _, hηc⟩ := small_mul hP h1
  refine ⟨LinearOrderedField.min δ2 (LinearOrderedField.min δ3 η), lt_min h2 (lt_min h3 hη), fun s hs => ?_⟩
  have hs2 := lt_of_lt_of_le hs (min_le_left _ _)
  have hs3 := lt_of_lt_of_le hs (le_trans _ _ _ (min_le_right _ _) (min_le_left _ _))
  have hs4 := lt_of_lt_of_le hs (le_trans _ _ _ (min_le_right _ _) (min_le_right _ _))
  have lu := l3 s hs3
  have hu : abs (φ s - φ t) < δ1 := lt_of_le_of_lt (by grind) (hηc _ (LinearOrderedField.abs_nonneg _) hs4)
  have e : F (φ s) - F (φ t) - ofReal (s - t) * (d * v)
      = (F (φ s) - F (φ t) - d * (φ s - φ t)) + d * (φ s - φ t - ofReal (s - t) * v) := by grind
  rw [e]
  have t1 := abs_add (F (φ s) - F (φ t) - d * (φ s - φ t)) (d * (φ s - φ t - ofReal (s - t) * v))
  rw [abs_mul] at t1
  have q1 := b1 (φ s) hu
  have q2 := b2 s hs2
  have m1 := mul_le_mul_right lu (le_of_lt hε)
  have m2 := mul_le_mul_right q2 (abs_nonneg d)
  grind

/-- 曲線導數 ⇒ 實部、虛部的實導數。 -/
theorem curve_re {φ : Real → Complex} {t : Real} {v : Complex} (h : HasCurveDeriv φ t v) :
    HasDerivAt (fun s => (φ s).re) t v.re ∧ HasDerivAt (fun s => (φ s).im) t v.im := by
  constructor
  · refine hasDerivAt_of_bound fun ε hε => ?_
    obtain ⟨δ, hδ, hb⟩ := h ε hε
    refine ⟨δ, hδ, fun x hx => ?_⟩
    have := hb (t + x) (by rw [show t + x - t = x by grind]; exact hx)
    rw [show t + x - t = x by grind] at this
    refine le_trans _ _ _ ?_ this
    have := abs_re_le (φ (t + x) - φ t - ofReal x * v)
    rwa [show (φ (t + x) - φ t - ofReal x * v).re = (φ (t + x)).re - (φ t).re - v.re * x by
      show _ + -_ + -(ofReal x * v).re = _; rw [re_ofReal_mul]; grind] at this
  · refine hasDerivAt_of_bound fun ε hε => ?_
    obtain ⟨δ, hδ, hb⟩ := h ε hε
    refine ⟨δ, hδ, fun x hx => ?_⟩
    have := hb (t + x) (by rw [show t + x - t = x by grind]; exact hx)
    rw [show t + x - t = x by grind] at this
    refine le_trans _ _ _ ?_ this
    have := abs_im_le_abs (φ (t + x) - φ t - ofReal x * v)
    rwa [show (φ (t + x) - φ t - ofReal x * v).im = (φ (t + x)).im - (φ t).im - v.im * x by
      show _ + -_ + -(ofReal x * v).im = _; rw [im_ofReal_mul]; grind] at this

theorem pcont_re {φ : Real → Complex} {t : Real} (h : PCont φ t) :
    ContinuousAt (fun s => (φ s).re) t ∧ ContinuousAt (fun s => (φ s).im) t := by
  constructor
  · intro ε hε; obtain ⟨δ, hδ, hb⟩ := h ε hε
    exact ⟨δ, hδ, fun s _ hs => lt_of_le_of_lt (abs_re_sub_le _ _) (hb s hs)⟩
  · intro ε hε; obtain ⟨δ, hδ, hb⟩ := h ε hε
    exact ⟨δ, hδ, fun s _ hs => lt_of_le_of_lt (abs_im_sub_le _ _) (hb s hs)⟩

theorem pcont_comp {f : Complex → Complex} {φ : Real → Complex} {t : Real} (hf : CContAt f (φ t)) (hφ : PCont φ t) :
    PCont (fun s => f (φ s)) t := fun ε hε => by
  obtain ⟨δ1, h1, b1⟩ := hf ε hε
  obtain ⟨δ, hδ, b⟩ := hφ δ1 h1
  exact ⟨δ, hδ, fun s hs => b1 _ (b s hs)⟩

theorem pcont_const (c : Complex) (t : Real) : PCont (fun _ => c) t := fun _ hε =>
  ⟨1, zero_lt_one, fun s _ => by rw [show c - c = 0 by grind, abs_zero]; exact hε⟩

/-- 乘積的連續性。 -/
theorem pcont_mul {φ ψ : Real → Complex} {t : Real} (hφ : PCont φ t) (hψ : PCont ψ t) :
    PCont (fun s => φ s * ψ s) t := fun ε hε => by
  have hc : 0 < 1 + abs (ψ t) + abs (φ t) := by have := abs_nonneg (ψ t); have := abs_nonneg (φ t); grind
  obtain ⟨η1, hη1, hη1c, _⟩ := small_mul (le_of_lt hc) hε
  have hr := rhalf_pos
  have hηpos : 0 < LinearOrderedField.min 1 (η1 * rhalf) := lt_min zero_lt_one (mul_pos hη1 hr)
  obtain ⟨δ1, h1, b1⟩ := hφ _ hηpos
  obtain ⟨δ2, h2, b2⟩ := hψ _ hηpos
  refine ⟨LinearOrderedField.min δ1 δ2, lt_min h1 h2, fun s hs => ?_⟩
  obtain ⟨η, hη⟩ : ∃ η, η = LinearOrderedField.min 1 (η1 * rhalf) := ⟨_, rfl⟩
  rw [← hη] at b1 b2 hηpos
  have hη1' : η ≤ 1 := by rw [hη]; exact min_le_left _ _
  have hη2 : η ≤ η1 * rhalf := by rw [hη]; exact min_le_right _ _
  have hlt : η < η1 := by
    have e : η1 * (rhalf + rhalf) = η1 := by rw [rhalf_add, mul_one]
    have := mul_pos hη1 hr; grind
  have p1 := b1 s (lt_of_lt_of_le hs (min_le_left _ _))
  have p2 := b2 s (lt_of_lt_of_le hs (min_le_right _ _))
  have e : φ s * ψ s - φ t * ψ t = (φ s - φ t) * (ψ s - ψ t) + (φ s - φ t) * ψ t + φ t * (ψ s - ψ t) := by grind
  rw [e]
  have t1 := abs_add3 ((φ s - φ t) * (ψ s - ψ t)) ((φ s - φ t) * ψ t) (φ t * (ψ s - ψ t))
  rw [abs_mul, abs_mul, abs_mul] at t1
  have n1 := abs_nonneg (φ s - φ t); have n2 := abs_nonneg (ψ s - ψ t)
  have q1 := mul_le_mul_right (le_of_lt p1) n2
  have q2 := mul_le_mul_right (le_of_lt p2) (le_of_lt hηpos)
  have q3 := mul_le_mul_right hη1' (le_of_lt hηpos)
  have q4 := mul_le_mul_right (le_of_lt p1) (abs_nonneg (ψ t))
  have q5 := mul_le_mul_right (le_of_lt p2) (abs_nonneg (φ t))
  have q6 := mul_lt_mul_right hlt hc
  grind

/-! ## 圓周 -/

theorem curve_cis (t : Real) : HasCurveDeriv cis t (I * cis t) := by
  refine curve_of_bound (K := 1 + 1) (by grind) fun ε hε => ?_
  obtain ⟨δ1, h1, b1⟩ := Point.bound_of_hasDerivAt (deriv_cos t) ε hε
  obtain ⟨δ2, h2, b2⟩ := Point.bound_of_hasDerivAt (deriv_sin t) ε hε
  refine ⟨LinearOrderedField.min δ1 δ2, lt_min h1 h2, fun s hs => ?_⟩
  have q1 := b1 s (lt_of_lt_of_le hs (min_le_left _ _))
  have q2 := b2 s (lt_of_lt_of_le hs (min_le_right _ _))
  have t1 := abs_le_re_im (cis s - cis t - ofReal (s - t) * (I * cis t))
  have er : (cis s - cis t - ofReal (s - t) * (I * cis t)).re = cos s - cos t - -sin t * (s - t) := by
    show cos s + -cos t + -(ofReal (s - t) * (I * cis t)).re = _
    rw [re_ofReal_mul]; show _ = _ - _ - _ * _
    show cos s + -cos t + -((s - t) * (0 * cos t - 1 * sin t)) = _; grind
  have ei : (cis s - cis t - ofReal (s - t) * (I * cis t)).im = sin s - sin t - cos t * (s - t) := by
    show sin s + -sin t + -(ofReal (s - t) * (I * cis t)).im = _
    rw [im_ofReal_mul]
    show sin s + -sin t + -((s - t) * (0 * sin t + 1 * cos t)) = _; grind
  rw [er, ei] at t1
  grind

/-- 圓周 `a + r·cis t`。 -/
noncomputable def circ (a : Complex) (r t : Real) : Complex := a + ofReal r * cis t

/-- 圓周的切向量 `r·i·cis t`。 -/
noncomputable def dcirc (r t : Real) : Complex := ofReal r * (I * cis t)

theorem curve_circ (a : Complex) (r t : Real) : HasCurveDeriv (circ a r) t (dcirc r t) := by
  refine curve_of_bound (K := LinearOrderedField.abs r + 1) (by have := LinearOrderedField.abs_nonneg r; grind)
    fun ε hε => ?_
  obtain ⟨δ, hδ, hb⟩ := curve_cis t ε hε
  refine ⟨δ, hδ, fun s hs => ?_⟩
  rw [show circ a r s - circ a r t - ofReal (s - t) * dcirc r t
    = ofReal r * (cis s - cis t - ofReal (s - t) * (I * cis t)) by unfold circ dcirc; grind, abs_mul, abs_ofReal]
  have := mul_le_mul_right (hb s hs) (LinearOrderedField.abs_nonneg r)
  have := mul_nonneg (le_of_lt hε) (LinearOrderedField.abs_nonneg (s - t))
  grind

theorem pcont_dcirc (r t : Real) : PCont (dcirc r) t :=
  pcont_mul (pcont_const _ t) (pcont_mul (pcont_const I t) (pcont_of_curve (curve_cis t)))

theorem circ_two_pi (a : Complex) (r : Real) : circ a r (pi + pi) = circ a r 0 := by
  unfold circ; rw [show pi + pi = 0 + (pi + pi) by grind, cis_add_two_pi]

/-- **圓周積分** `∮_{|z − a| = r} f dz`。 -/
noncomputable def circInt (f : Complex → Complex) (a : Complex) (r : Real) : Complex :=
  ⟨integral (fun t => (f (circ a r t) * dcirc r t).re) 0 (pi + pi),
   integral (fun t => (f (circ a r t) * dcirc r t).im) 0 (pi + pi)⟩

/-- **在圓周上有原函數 ⇒ `∮ f = 0`**。 -/
theorem circInt_primitive {F f : Complex → Complex} {a : Complex} {r : Real}
    (hF : ∀ t, HasCDerivAt F (circ a r t) (f (circ a r t))) (hf : ∀ t, PCont (fun s => f (circ a r s)) t) :
    circInt f a r = 0 := by
  have hψ : ∀ t, HasCurveDeriv (fun s => F (circ a r s)) t (f (circ a r t) * dcirc r t) :=
    fun t => curve_comp (hF t) (curve_circ a r t)
  have hint : ∀ t, PCont (fun s => f (circ a r s) * dcirc r s) t := fun t => pcont_mul (hf t) (pcont_dcirc r t)
  have h2 := le_of_lt (show (0 : Real) < pi + pi by have := pi_pos; grind)
  have hr := ftc2 (F := fun s => (F (circ a r s)).re) h2
    (fun t _ _ => (pcont_re (pcont_of_curve (hψ t))).1) (fun t _ _ => (curve_re (hψ t)).1)
    (fun t _ _ => (pcont_re (hint t)).1)
  have hi := ftc2 (F := fun s => (F (circ a r s)).im) h2
    (fun t _ _ => (pcont_re (pcont_of_curve (hψ t))).2) (fun t _ _ => (curve_re (hψ t)).2)
    (fun t _ _ => (pcont_re (hint t)).2)
  rw [circ_two_pi] at hr hi
  exact ext (by show integral (fun t => (f (circ a r t) * dcirc r t).re) 0 (pi + pi) = (0 : Real); rw [hr]; grind)
    (by show integral (fun t => (f (circ a r t) * dcirc r t).im) 0 (pi + pi) = (0 : Real); rw [hi]; grind)

/-! ## `1/z` -/

theorem abs_inv_mul (z : Complex) (hz : z ≠ 0) : abs z * abs (Field.inv z) = 1 := by
  rw [← abs_mul, Field.mul_inv_cancel z hz]
  show Real.sqrt (1 * 1 + 0 * 0) = 1
  rw [show (1 : Real) * 1 + 0 * 0 = 1 * 1 by grind]
  exact Real.sqrt_mul_self (le_of_lt zero_lt_one)

/-- **`(1/z)' = −1/z²`**（`w ≠ 0`）。 -/
theorem hasCDerivAt_inv {w : Complex} (hw : w ≠ 0) :
    HasCDerivAt (fun z => Field.inv z) w (-(Field.inv w * Field.inv w)) := by
  have hA : 0 < abs w := ⟨abs_nonneg w, fun e => hw (abs_eq_zero e.symm)⟩
  have iw := Field.mul_inv_cancel w hw
  have aw := abs_inv_mul w hw
  have hr := rhalf_pos; have h2 := rhalf_add
  obtain ⟨B, hB⟩ : ∃ B, B = (1 + 1) * (abs (Field.inv w) * abs (Field.inv w) * abs (Field.inv w)) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; have := abs_nonneg (Field.inv w); have := mul_nonneg this this
                         have := mul_nonneg (mul_nonneg (abs_nonneg (Field.inv w)) (abs_nonneg (Field.inv w)))
                           (abs_nonneg (Field.inv w)); grind
  refine of_bound (K := B + 1) (by grind) fun ε hε => ?_
  refine ⟨LinearOrderedField.min (abs w * rhalf) ε, lt_min (mul_pos hA hr) hε, fun z hz => ?_⟩
  have hz1 : abs (z - w) < abs w * rhalf := lt_of_lt_of_le hz (min_le_left _ _)
  have hz2 : abs (z - w) < ε := lt_of_lt_of_le hz (min_le_right _ _)
  -- `|z| ≥ |w|/2`
  have hzw : abs w * rhalf ≤ abs z := by
    have t := abs_add (w - z) z; rw [show w - z + z = w by grind, abs_sub_swap'] at t
    have : abs w * (rhalf + rhalf) = abs w := by rw [h2, mul_one]
    grind
  have hz0 : z ≠ 0 := fun e => by rw [e, abs_zero] at hzw; have := mul_pos hA hr; grind
  have iz := Field.mul_inv_cancel z hz0
  have az := abs_inv_mul z hz0
  -- `|1/z| ≤ 2/|w|`
  have hiz : abs (Field.inv z) ≤ (1 + 1) * abs (Field.inv w) := by
    have m := mul_le_mul_right hzw (abs_nonneg (Field.inv z))
    have m2 := mul_le_mul_right m (le_of_lt (show (0 : Real) < (1 + 1) * abs (Field.inv w) by
      have : 0 < abs (Field.inv w) := ⟨abs_nonneg _, fun e => by rw [← e, mul_zero] at aw; exact zero_ne_one aw⟩
      grind))
    have e1 : abs w * rhalf * abs (Field.inv z) * ((1 + 1) * abs (Field.inv w))
        = (abs w * abs (Field.inv w)) * (rhalf * (1 + 1)) * abs (Field.inv z) := by grind
    rw [e1, aw, show rhalf * (1 + 1) = 1 by grind] at m2
    have e2 : abs z * abs (Field.inv z) * ((1 + 1) * abs (Field.inv w)) = (1 + 1) * abs (Field.inv w) := by
      rw [az, one_mul]
    grind
  have key : Field.inv z - Field.inv w - -(Field.inv w * Field.inv w) * (z - w)
      = (z - w) * (z - w) * (Field.inv z * Field.inv w * Field.inv w) := by grind
  rw [key, abs_mul, abs_mul, abs_mul, abs_mul]
  have n := abs_nonneg (z - w)
  have m1 := mul_le_mul_right hiz (mul_nonneg (abs_nonneg (Field.inv w)) (abs_nonneg (Field.inv w)))
  have m2 := mul_le_mul_right (le_of_lt hz2) n
  have p0 := mul_nonneg (mul_nonneg (abs_nonneg (Field.inv z)) (abs_nonneg (Field.inv w))) (abs_nonneg (Field.inv w))
  have m3 := mul_le_mul_right m2 p0
  have m4 := mul_le_mul_right m1 (mul_nonneg (le_of_lt hε) n)
  have : 0 ≤ ε * abs (z - w) := mul_nonneg (le_of_lt hε) n
  have hBm : B * (ε * abs (z - w)) = (1 + 1) * (abs (Field.inv w) * abs (Field.inv w) * abs (Field.inv w)) * (ε * abs (z - w)) := by
    rw [hB]
  grind

/-- **`∮_{|z − a| = r} dz/(z − a) = 2πi`**（`r ≠ 0`）。 -/
theorem circInt_inv_center (a : Complex) {r : Real} (hr : r ≠ 0) :
    circInt (fun z => Field.inv (z - a)) a r = ofReal (pi + pi) * I := by
  have hc : ∀ t, cis t ≠ 0 := fun t e => by
    have := abs_cis t; rw [e, abs_zero] at this; exact zero_ne_one this
  have hrc : ∀ t, ofReal r * cis t ≠ 0 := fun t e => by
    rcases Field.mul_eq_zero _ _ e with h | h
    · exact hr (by have := congrArg Complex.re h; exact this)
    · exact hc t h
  have e : ∀ t, Field.inv (circ a r t - a) * dcirc r t = I := fun t => by
    have := Field.mul_inv_cancel _ (hrc t)
    rw [show circ a r t - a = ofReal r * cis t by unfold circ; grind]
    unfold dcirc; grind
  unfold circInt
  simp only [e]
  rw [integral_const, integral_const]
  exact ext (by show (0 : Real) * _ = (pi + pi) * 0 - 0 * 1; grind)
    (by show (1 : Real) * _ = (pi + pi) * 1 + 0 * 0; grind)

end Complex

end Minilib
