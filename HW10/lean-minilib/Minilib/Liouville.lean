/-
# Minilib.Liouville

**Cauchy 積分公式、Liouville 定理、代數基本定理的第二個證明**。**本層零公理**（用到完備性），
依賴 `CMeanValue`、`FTA`。

- 圓周積分的線性（`circInt_add`、`circInt_cmul`、`circInt_congr`）與 **ML 估計** `circInt_ML`。
- **`J_const`**：`|w − a| < R` ⇒ `∮_{|z−a|=R} dz/(z − w) = 2πi`（`J(u + h) − J(u) = O(|h|²)`，
  把 `a → w` 切成 `n` 段，總誤差 `O(1/n)`）。
- **`cauchy_formula`**：整函數 `f`、`|w − a| < R` ⇒ `∮ f(z)/(z − w) dz = 2πi·f(w)`。
- **`liouville`**：有界整函數是常數。
- **`fta_liouville`**：非常數多項式有根（`1/p` 是有界整函數）。
-/

import Minilib.CMeanValue
import Minilib.FTA

set_option autoImplicit false

namespace Minilib

namespace Complex

open LinearOrderedField Ring CommRing Real RealAnalysis Integral FTC Trig

attribute [local instance] Classical.propDecidable

theorem sub_ne_of_ne {x u : Complex} (h : x ≠ u) : x + -u ≠ 0 := fun e => h (by grind)

theorem two_pi_pos : (0 : Real) < pi + pi := by have := pi_pos; grind

theorem abs_dcirc (r t : Real) : abs (dcirc r t) = LinearOrderedField.abs r := by
  unfold dcirc; rw [abs_mul, abs_mul, abs_ofReal, abs_I, abs_cis]; grind

theorem abs_circ_sub (a : Complex) (r t : Real) : abs (circ a r t - a) = LinearOrderedField.abs r := by
  rw [show circ a r t - a = ofReal r * cis t by unfold circ; grind, abs_mul, abs_ofReal, abs_cis]; grind

theorem circInt_congr {f g : Complex → Complex} {a : Complex} {r : Real} (h : ∀ t, f (circ a r t) = g (circ a r t)) :
    circInt f a r = circInt g a r := by
  unfold circInt; simp only [h]

theorem circInt_add {f g : Complex → Complex} {a : Complex} {r : Real}
    (hf : ∀ t, PCont (fun s => f (circ a r s)) t) (hg : ∀ t, PCont (fun s => g (circ a r s)) t) :
    circInt (fun z => f z + g z) a r = circInt f a r + circInt g a r := by
  have h2 := le_of_lt two_pi_pos
  have cf : ∀ t, PCont (fun s => f (circ a r s) * dcirc r s) t := fun t => pcont_mul (hf t) (pcont_dcirc r t)
  have cg : ∀ t, PCont (fun s => g (circ a r s) * dcirc r s) t := fun t => pcont_mul (hg t) (pcont_dcirc r t)
  have e : ∀ t, (f (circ a r t) + g (circ a r t)) * dcirc r t
      = f (circ a r t) * dcirc r t + g (circ a r t) * dcirc r t := fun t => by grind
  unfold circInt; simp only [e]
  show Complex.mk (integral (fun t => (f (circ a r t) * dcirc r t).re + (g (circ a r t) * dcirc r t).re) 0 (pi + pi))
    (integral (fun t => (f (circ a r t) * dcirc r t).im + (g (circ a r t) * dcirc r t).im) 0 (pi + pi)) = _
  rw [integral_add (f := fun t => (f (circ a r t) * dcirc r t).re) (g := fun t => (g (circ a r t) * dcirc r t).re) h2
      (fun t _ _ => (pcont_re (cf t)).1) (fun t _ _ => (pcont_re (cg t)).1),
    integral_add (f := fun t => (f (circ a r t) * dcirc r t).im) (g := fun t => (g (circ a r t) * dcirc r t).im) h2
      (fun t _ _ => (pcont_re (cf t)).2) (fun t _ _ => (pcont_re (cg t)).2)]
  rfl

theorem circInt_cmul (c : Complex) {f : Complex → Complex} {a : Complex} {r : Real}
    (hf : ∀ t, PCont (fun s => f (circ a r s)) t) : circInt (fun z => c * f z) a r = c * circInt f a r := by
  have h2 := le_of_lt two_pi_pos
  have cf : ∀ t, PCont (fun s => f (circ a r s) * dcirc r s) t := fun t => pcont_mul (hf t) (pcont_dcirc r t)
  have er : (fun t => (c * f (circ a r t) * dcirc r t).re)
      = fun t => c.re * (fun s => (f (circ a r s) * dcirc r s).re) t + (-c.im) * (fun s => (f (circ a r s) * dcirc r s).im) t :=
    funext fun t => by rw [show c * f (circ a r t) * dcirc r t = c * (f (circ a r t) * dcirc r t) by grind]
                       show c.re * _ - c.im * _ = _; grind
  have ei : (fun t => (c * f (circ a r t) * dcirc r t).im)
      = fun t => c.re * (fun s => (f (circ a r s) * dcirc r s).im) t + c.im * (fun s => (f (circ a r s) * dcirc r s).re) t :=
    funext fun t => by rw [show c * f (circ a r t) * dcirc r t = c * (f (circ a r t) * dcirc r t) by grind]
                       show c.re * _ + c.im * _ = _; grind
  have cr : ContinuousOn (fun s => (f (circ a r s) * dcirc r s).re) 0 (pi + pi) := fun t _ _ => (pcont_re (cf t)).1
  have ci : ContinuousOn (fun s => (f (circ a r s) * dcirc r s).im) 0 (pi + pi) := fun t _ _ => (pcont_re (cf t)).2
  unfold circInt
  rw [er, ei, integral_add h2 (continuousOn_const_mul _ cr) (continuousOn_const_mul _ ci),
    integral_add h2 (continuousOn_const_mul _ ci) (continuousOn_const_mul _ cr),
    integral_const_mul _ h2 cr, integral_const_mul _ h2 ci, integral_const_mul _ h2 ci, integral_const_mul _ h2 cr]
  apply ext
  · show _ = c.re * _ - c.im * _; grind
  · show _ = c.re * _ + c.im * _; grind

/-- **圓周積分的 ML 估計**。 -/
theorem circInt_ML {g : Complex → Complex} {a : Complex} {r : Real} (hg : ∀ t, PCont (fun s => g (circ a r s)) t)
    {M : Real} (hM : ∀ t, abs (g (circ a r t) * dcirc r t) ≤ M) :
    abs (circInt g a r) ≤ (1 + 1) * (M * (pi + pi)) := by
  have h2 := le_of_lt two_pi_pos
  have cf : ∀ t, PCont (fun s => g (circ a r s) * dcirc r s) t := fun t => pcont_mul (hg t) (pcont_dcirc r t)
  have cr : ContinuousOn (fun s => (g (circ a r s) * dcirc r s).re) 0 (pi + pi) := fun t _ _ => (pcont_re (cf t)).1
  have ci : ContinuousOn (fun s => (g (circ a r s) * dcirc r s).im) 0 (pi + pi) := fun t _ _ => (pcont_re (cf t)).2
  have ir := le_trans _ _ _ (abs_integral_le h2 cr) (integral_mono h2 (continuousOn_abs cr)
    (fun x _ _ => continuousAt_const M x) (fun t _ _ => le_trans _ _ _ (abs_re_le _) (hM t)))
  have ii := le_trans _ _ _ (abs_integral_le h2 ci) (integral_mono h2 (continuousOn_abs ci)
    (fun x _ _ => continuousAt_const M x) (fun t _ _ => le_trans _ _ _ (abs_im_le_abs _) (hM t)))
  rw [integral_const] at ir ii
  have := abs_le_re_im (circInt g a r)
  unfold circInt at this ⊢
  grind

/-- `|x| ≥ m > 0` ⇒ `|1/x| ≤ 1/m`。 -/
theorem abs_inv_le {x : Complex} {m : Real} (hm : 0 < m) (hx : m ≤ abs x) : abs (Field.inv x) ≤ Field.inv m := by
  have hx0 : x ≠ 0 := fun e => by rw [e, abs_zero] at hx; grind
  have ax := abs_inv_mul x hx0
  have im := Field.mul_inv_cancel m (fun e => hm.2 e.symm)
  have hi := inv_pos hm
  have m1 := mul_le_mul_right hx (mul_nonneg (abs_nonneg (Field.inv x)) (le_of_lt hi))
  have e1 : m * (abs (Field.inv x) * Field.inv m) = abs (Field.inv x) := by
    rw [show m * (abs (Field.inv x) * Field.inv m) = abs (Field.inv x) * (m * Field.inv m) by grind, im, mul_one]
  have e2 : abs x * (abs (Field.inv x) * Field.inv m) = Field.inv m := by
    rw [show abs x * (abs (Field.inv x) * Field.inv m) = (abs x * abs (Field.inv x)) * Field.inv m by grind, ax, one_mul]
  grind

theorem pcont_cmul (c : Complex) {φ : Real → Complex} {t : Real} (h : PCont φ t) : PCont (fun s => c * φ s) t :=
  pcont_mul (pcont_const c t) h

theorem pcont_add' {φ ψ : Real → Complex} {t : Real} (hφ : PCont φ t) (hψ : PCont ψ t) :
    PCont (fun s => φ s + ψ s) t := fun ε hε => by
  obtain ⟨δ1, h1, b1⟩ := hφ (ε * rhalf) (mul_pos hε rhalf_pos)
  obtain ⟨δ2, h2, b2⟩ := hψ (ε * rhalf) (mul_pos hε rhalf_pos)
  refine ⟨LinearOrderedField.min δ1 δ2, lt_min h1 h2, fun s hs => ?_⟩
  have := b1 s (lt_of_lt_of_le hs (min_le_left _ _)); have := b2 s (lt_of_lt_of_le hs (min_le_right _ _))
  have t1 := abs_add (φ s - φ t) (ψ s - ψ t)
  rw [show φ s - φ t + (ψ s - ψ t) = φ s + ψ s - (φ t + ψ t) by grind] at t1
  have : ε * (rhalf + rhalf) = ε := by rw [rhalf_add, mul_one]
  show abs (φ s + ψ s - (φ t + ψ t)) < ε
  grind

/-- `1/(z − u)` 沿圓周連續（`u` 不在圓周上）。 -/
theorem pcont_inv_sub {a u : Complex} {r : Real} (hu : ∀ t, circ a r t ≠ u) (t : Real) :
    PCont (fun s => Field.inv (circ a r s - u)) t :=
  pcont_comp (f := fun z => Field.inv (z - u)) (ccontAt_of_deriv (hasCDerivAt_comp (f := fun w => Field.inv w)
    (hasCDerivAt_inv (sub_ne_of_ne (hu t))) (hasCDerivAt_add (hasCDerivAt_id _) (hasCDerivAt_const (-u) _))))
    (pcont_of_curve (curve_circ a r t))

/-- `∮ dz/(z − u)² = 0`（`u` 不在圓周上）。 -/
theorem circInt_inv_sq {a u : Complex} {r : Real} (hu : ∀ t, circ a r t ≠ u) :
    circInt (fun z => Field.inv (z - u) * Field.inv (z - u)) a r = 0 := by
  refine circInt_primitive (F := fun z => -Field.inv (z + -u)) (fun t => ?_)
    (fun t => pcont_mul (pcont_inv_sub hu t) (pcont_inv_sub hu t))
  have hlin : HasCDerivAt (fun w => w + -u) (circ a r t) (1 + 0) :=
    hasCDerivAt_add (hasCDerivAt_id _) (hasCDerivAt_const _ _)
  have hinv := hasCDerivAt_inv (sub_ne_of_ne (hu t))
  have h := hasCDerivAt_const_mul (-1) (hasCDerivAt_comp (f := fun w => Field.inv w) (g := fun w => w + -u) hinv hlin)
  have hs : circ a r t - u = circ a r t + -u := rfl
  have hfun : (fun z => -Field.inv (z + -u)) = fun z => (-1) * Field.inv (z + -u) := funext fun z => by grind
  show HasCDerivAt (fun z => -Field.inv (z + -u)) _ _
  rw [hfun]; exact hasCDerivAt_congr h (by rw [hs]; grind)

theorem circ_dist {a u : Complex} {R : Real} (hR : 0 < R) (t : Real) : R - abs (u - a) ≤ abs (circ a R t - u) := by
  have h1 := abs_circ_sub a R t
  rw [abs_of_nonneg (le_of_lt hR)] at h1
  have t1 := abs_add (circ a R t - u) (u - a)
  rw [show circ a R t - u + (u - a) = circ a R t - a by grind] at t1
  grind

theorem ne_of_dist {z u : Complex} {m : Real} (hm : 0 < m) (h : m ≤ abs (z - u)) : z ≠ u := fun e => by
  rw [e, show u - u = 0 by grind, abs_zero] at h; grind

/-- **`J(u + h) − J(u) = O(|h|²)`**。 -/
theorem J_step {a u h : Complex} {R d : Real} (hd : 0 < d) (hR : 0 < R) (hu : abs (u - a) + d ≤ R)
    (hh : abs h * (1 + 1) ≤ d) :
    abs (circInt (fun z => Field.inv (z - (u + h))) a R - circInt (fun z => Field.inv (z - u)) a R)
      ≤ (1 + 1) * ((abs h * abs h * (Field.inv (d * rhalf) * (Field.inv d * Field.inv d) * R)) * (pi + pi)) := by
  have hr := rhalf_pos; have h2 := rhalf_add
  have hd2 : 0 < d * rhalf := mul_pos hd hr
  have dB : ∀ t, d ≤ abs (circ a R t - u) := fun t => by have := circ_dist (a := a) (u := u) hR t; grind
  have dA : ∀ t, d * rhalf ≤ abs (circ a R t - (u + h)) := fun t => by
    have t1 := abs_add (circ a R t - (u + h)) h
    rw [show circ a R t - (u + h) + h = circ a R t - u by grind] at t1
    have := dB t
    have : d * (rhalf + rhalf) = d := by rw [h2, mul_one]
    grind
  have nB : ∀ t, circ a R t ≠ u := fun t => fun e => by have := dB t; rw [e, show u - u = 0 by grind, abs_zero] at this; grind
  have nA : ∀ t, circ a R t ≠ u + h := fun t => fun e => by
    have := dA t; rw [e, show u + h - (u + h) = 0 by grind, abs_zero] at this; grind
  have cB := pcont_inv_sub nB
  have cA := pcont_inv_sub nA
  have cBB : ∀ t, PCont (fun s => Field.inv (circ a R s - u) * Field.inv (circ a R s - u)) t := fun t => pcont_mul (cB t) (cB t)
  have cABB : ∀ t, PCont (fun s => Field.inv (circ a R s - (u + h)) * (Field.inv (circ a R s - u) * Field.inv (circ a R s - u))) t :=
    fun t => pcont_mul (cA t) (cBB t)
  have eq : circInt (fun z => Field.inv (z - (u + h))) a R
      = circInt (fun z => Field.inv (z - u) + (h * (Field.inv (z - u) * Field.inv (z - u))
          + (h * h) * (Field.inv (z - (u + h)) * (Field.inv (z - u) * Field.inv (z - u))))) a R := by
    refine circInt_congr fun t => ?_
    have i1 := Field.mul_inv_cancel (circ a R t - u) (fun e => nB t (by grind))
    have i2 := Field.mul_inv_cancel (circ a R t - (u + h)) (fun e => nA t (by grind))
    generalize Field.inv (circ a R t - u) = B at i1 ⊢
    generalize Field.inv (circ a R t - (u + h)) = A at i2 ⊢
    show A = B + (h * (B * B) + h * h * (A * (B * B)))
    grind
  rw [eq, circInt_add (f := fun z => Field.inv (z - u))
      (g := fun z => h * (Field.inv (z - u) * Field.inv (z - u))
        + (h * h) * (Field.inv (z - (u + h)) * (Field.inv (z - u) * Field.inv (z - u))))
      (fun t => cB t) (fun t => pcont_add' (pcont_cmul h (cBB t)) (pcont_cmul (h * h) (cABB t))),
    circInt_add (f := fun z => h * (Field.inv (z - u) * Field.inv (z - u)))
      (g := fun z => (h * h) * (Field.inv (z - (u + h)) * (Field.inv (z - u) * Field.inv (z - u))))
      (fun t => pcont_cmul h (cBB t)) (fun t => pcont_cmul (h * h) (cABB t)),
    circInt_cmul h (f := fun z => Field.inv (z - u) * Field.inv (z - u)) cBB,
    circInt_cmul (h * h) (f := fun z => Field.inv (z - (u + h)) * (Field.inv (z - u) * Field.inv (z - u))) cABB,
    circInt_inv_sq nB]
  rw [show circInt (fun z => Field.inv (z - u)) a R + (h * 0 + h * h * circInt (fun z => Field.inv (z - (u + h)) *
      (Field.inv (z - u) * Field.inv (z - u))) a R) - circInt (fun z => Field.inv (z - u)) a R
      = h * h * circInt (fun z => Field.inv (z - (u + h)) * (Field.inv (z - u) * Field.inv (z - u))) a R by grind,
    abs_mul, abs_mul]
  have ml := circInt_ML (g := fun z => Field.inv (z - (u + h)) * (Field.inv (z - u) * Field.inv (z - u))) cABB (M := Field.inv (d * rhalf) * (Field.inv d * Field.inv d) * R) (fun t => by
    rw [abs_mul, abs_mul, abs_mul, abs_dcirc, abs_of_nonneg (le_of_lt hR)]
    have a1 := abs_inv_le hd2 (dA t)
    have b1 := abs_inv_le hd (dB t)
    have n1 := abs_nonneg (Field.inv (circ a R t - u))
    have bb : abs (Field.inv (circ a R t - u)) * abs (Field.inv (circ a R t - u)) ≤ Field.inv d * Field.inv d := by
      have := mul_le_mul_right b1 n1; have := mul_le_mul_right b1 (le_of_lt (inv_pos hd)); grind
    have abb : abs (Field.inv (circ a R t - (u + h))) * (abs (Field.inv (circ a R t - u)) * abs (Field.inv (circ a R t - u)))
        ≤ Field.inv (d * rhalf) * (Field.inv d * Field.inv d) := by
      have := mul_le_mul_right a1 (mul_nonneg n1 n1); have := mul_le_mul_right bb (le_of_lt (inv_pos hd2)); grind
    have := mul_le_mul_right abb (le_of_lt hR)
    grind)
  have := mul_le_mul_right ml (mul_nonneg (abs_nonneg h) (abs_nonneg h))
  grind

/-- **`|w − a| < R` ⇒ `∮_{|z−a|=R} dz/(z − w) = 2πi`**。 -/
theorem J_const {a w : Complex} {R : Real} (hR : 0 < R) (hw : abs (w - a) < R) :
    circInt (fun z => Field.inv (z - w)) a R = ofReal (pi + pi) * I := by
  rw [← circInt_inv_center a (fun e => hR.2 e.symm)]
  obtain ⟨d, hd⟩ : ∃ d, d = R - abs (w - a) := ⟨_, rfl⟩
  have hd0 : 0 < d := by rw [hd]; grind
  have hr := rhalf_pos
  have hd2 : 0 < d * rhalf := mul_pos hd0 hr
  obtain ⟨K, hK⟩ : ∃ K, K = Field.inv (d * rhalf) * (Field.inv d * Field.inv d) * R := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]; exact mul_nonneg (mul_nonneg (le_of_lt (inv_pos hd2)) (mul_nonneg (le_of_lt (inv_pos hd0))
      (le_of_lt (inv_pos hd0)))) (le_of_lt hR)
  have hpi := le_of_lt two_pi_pos
  have hv0 := abs_nonneg (w - a)
  suffices habs : abs (circInt (fun z => Field.inv (z - w)) a R - circInt (fun z => Field.inv (z - a)) a R) = 0 by
    have := abs_eq_zero habs; grind
  refine eq_zero_of_le_eps (abs_nonneg _) (C := (1 + 1) * (K * (pi + pi)) * abs (w - a))
    (mul_nonneg (mul_nonneg (by grind) (mul_nonneg hK0 hpi)) hv0) fun ε hε => ?_
  have hη : 0 < LinearOrderedField.min ε (d * rhalf) := lt_min hε hd2
  obtain ⟨η, hηd⟩ : ∃ η, η = LinearOrderedField.min ε (d * rhalf) := ⟨_, rfl⟩
  rw [← hηd] at hη
  have hηε : η ≤ ε := by rw [hηd]; exact min_le_left _ _
  have hηd2 : η ≤ d * rhalf := by rw [hηd]; exact min_le_right _ _
  obtain ⟨n, hn⟩ := archimedean (abs (w - a) * Field.inv η)
  have hiη := Field.mul_inv_cancel η (fun e => hη.2 e.symm)
  have hn1 : abs (w - a) < natCast n * η := by
    have := mul_lt_mul_right hn hη
    rw [show abs (w - a) * Field.inv η * η = abs (w - a) * (η * Field.inv η) by grind, hiη, mul_one] at this; exact this
  have hn0 : 0 < (natCast n : Real) := by
    rcases le_total (natCast n : Real) 0 with h | h
    · exfalso; have := mul_le_mul_right h (le_of_lt hη); grind
    · exact ⟨h, fun e => by rw [← e] at hn1; grind⟩
  have inn := Field.mul_inv_cancel (natCast n : Real) (fun e => hn0.2 e.symm)
  obtain ⟨h, hh⟩ : ∃ h, h = (w - a) * ofReal (Field.inv (natCast n)) := ⟨_, rfl⟩
  have habs : abs h * natCast n = abs (w - a) := by
    rw [hh, abs_mul, abs_ofReal, abs_of_nonneg (le_of_lt (inv_pos hn0))]
    have : Field.inv (natCast n) * (natCast n : Real) = 1 := by rw [CommRing.mul_comm]; exact inn
    rw [show abs (w - a) * Field.inv (natCast n) * natCast n = abs (w - a) * (Field.inv (natCast n) * natCast n) by grind,
      this, mul_one]
  have hhη : abs h < η := by
    rcases le_total η (abs h) with h1 | h1
    · exfalso; have := mul_le_mul_right h1 (le_of_lt hn0); grind
    · rcases em (abs h = η) with e | e
      · exfalso; rw [e] at habs; grind
      · exact ⟨h1, e⟩
  have hh2 : abs h * (1 + 1) ≤ d := by
    have : d * (rhalf + rhalf) = d := by rw [rhalf_add, mul_one]
    grind
  have claim : ∀ m, m ≤ n → abs (circInt (fun z => Field.inv (z - (a + ofReal (natCast m) * h))) a R
      - circInt (fun z => Field.inv (z - a)) a R) ≤ natCast m * ((1 + 1) * ((abs h * abs h * K) * (pi + pi))) := by
    intro m; induction m with
    | zero => intro _
              rw [show a + ofReal (natCast 0) * h = a by rw [show (natCast 0 : Real) = 0 from rfl, ofReal_zero]; grind,
                show circInt (fun z => Field.inv (z - a)) a R - circInt (fun z => Field.inv (z - a)) a R = 0 by grind,
                abs_zero]
              show (0 : Real) ≤ 0 * _; grind
    | succ m ih =>
      intro hm
      have ih' := ih (by omega)
      have hmn : (natCast m : Real) ≤ natCast n := by
        have := natCast_add m (n - m); rw [show m + (n - m) = n by omega] at this
        rw [this]; have := natCast_nonneg (n - m); grind
      have hu : abs (a + ofReal (natCast m) * h - a) + d ≤ R := by
        rw [show a + ofReal (natCast m) * h - a = ofReal (natCast m) * h by grind, abs_mul, abs_ofReal,
          abs_of_nonneg (natCast_nonneg m)]
        have := mul_le_mul_right hmn (abs_nonneg h); rw [hd]; grind
      have st := J_step (a := a) (u := a + ofReal (natCast m) * h) (h := h) hd0 hR hu hh2
      rw [← hK] at st
      rw [show a + ofReal (natCast (m + 1)) * h = a + ofReal (natCast m) * h + h by
        rw [show (natCast (m + 1) : Real) = natCast m + 1 from rfl, ofReal_add, ofReal_one]; grind]
      have t := abs_add (circInt (fun z => Field.inv (z - (a + ofReal (natCast m) * h + h))) a R
          - circInt (fun z => Field.inv (z - (a + ofReal (natCast m) * h))) a R)
        (circInt (fun z => Field.inv (z - (a + ofReal (natCast m) * h))) a R - circInt (fun z => Field.inv (z - a)) a R)
      show _ ≤ (natCast m + 1) * _
      grind
  have hfin := claim n (Nat.le_refl n)
  rw [show a + ofReal (natCast n) * h = w by
    have e1 : ofReal (natCast n) * ofReal (Field.inv (natCast n)) = 1 := by rw [← ofReal_mul, inn, ofReal_one]
    rw [hh]; grind] at hfin
  have e1 : (natCast n : Real) * ((1 + 1) * ((abs h * abs h * K) * (pi + pi)))
      = (1 + 1) * (K * (pi + pi)) * (abs h * natCast n) * abs h := by grind
  rw [e1, habs] at hfin
  have m := mul_le_mul_right (le_trans _ _ _ (le_of_lt hhη) hηε)
    (mul_nonneg (mul_nonneg (by grind : (0 : Real) ≤ 1 + 1) (mul_nonneg hK0 hpi)) hv0)
  grind

/-- **Cauchy 積分公式**：整函數 `f`、`|w − a| < R` ⇒ `∮_{|z−a|=R} f(z)/(z − w) dz = 2πi·f(w)`。 -/
theorem cauchy_formula {f f' : Complex → Complex} (hd : ∀ z, HasCDerivAt f z (f' z)) {a w : Complex} {R : Real}
    (hR : 0 < R) (hw : abs (w - a) < R) :
    circInt (fun z => f z * Field.inv (z - w)) a R = ofReal (pi + pi) * I * f w := by
  have nW : ∀ t, circ a R t ≠ w := fun t =>
    ne_of_dist (m := R - abs (w - a)) (by grind) (circ_dist hR t)
  have hc := dq_cont hd w
  have hdq : ∀ z, z ≠ w → HasCDerivAt (dq f w (f' w)) z (dq' f f' w z) := fun z hz => dq_deriv hd w _ hz
  have h0 := circInt_primitive (F := fun z => segInt (dq f w (f' w)) w z) (a := a) (r := R)
    (fun t => hasCDerivAt_prim hc hdq _) (fun t => pcont_comp (hc _) (pcont_of_curve (curve_circ a R t)))
  have cI := pcont_inv_sub nW
  have cF : ∀ t, PCont (fun s => f (circ a R s) * Field.inv (circ a R s - w)) t := fun t =>
    pcont_mul (pcont_comp (ccont_of_deriv hd _) (pcont_of_curve (curve_circ a R t))) (cI t)
  rw [circInt_congr (g := fun z => f z * Field.inv (z - w) + (-f w) * Field.inv (z - w)) (fun t => by
      unfold dq; rw [ite_eq_right (nW t)]; grind),
    circInt_add (f := fun z => f z * Field.inv (z - w)) (g := fun z => (-f w) * Field.inv (z - w)) cF
      (fun t => pcont_cmul _ (cI t)),
    circInt_cmul (-f w) (f := fun z => Field.inv (z - w)) cI, J_const hR hw] at h0
  grind

/-- `∀ R ≥ R₀, X·R ≤ K` 且 `X ≥ 0` ⇒ `X = 0`。 -/
theorem zero_of_mul_le {X K R0 : Real} (hX : 0 ≤ X) (h : ∀ R, R0 ≤ R → X * R ≤ K) : X = 0 := by
  rcases em (X = 0) with e | e
  · exact e
  · exfalso
    have hXp : 0 < X := ⟨hX, fun e' => e e'.symm⟩
    have iX := Field.mul_inv_cancel X e
    have hK := LinearOrderedField.abs_nonneg K; have hR0 := LinearOrderedField.abs_nonneg R0
    have hi := le_of_lt (inv_pos hXp)
    have := h ((LinearOrderedField.abs K + 1) * Field.inv X + LinearOrderedField.abs R0)
      (by have := mul_nonneg (by grind : (0 : Real) ≤ LinearOrderedField.abs K + 1) hi
          have := le_abs_self R0; grind)
    have e2 : X * ((LinearOrderedField.abs K + 1) * Field.inv X + LinearOrderedField.abs R0)
        = (LinearOrderedField.abs K + 1) + X * LinearOrderedField.abs R0 := by
      rw [show X * ((LinearOrderedField.abs K + 1) * Field.inv X + LinearOrderedField.abs R0)
        = (LinearOrderedField.abs K + 1) * (X * Field.inv X) + X * LinearOrderedField.abs R0 by grind, iX, mul_one]
    have := mul_nonneg hX hR0; have := le_abs_self K
    grind

theorem abs_two_pi_I : abs (ofReal (pi + pi) * I) = pi + pi := by
  rw [abs_mul, abs_ofReal, abs_I, abs_of_nonneg (le_of_lt two_pi_pos)]; grind

/-- **Liouville 定理**：有界整函數是常數。 -/
theorem liouville {f f' : Complex → Complex} (hd : ∀ z, HasCDerivAt f z (f' z)) {M : Real}
    (hM : ∀ z, abs (f z) ≤ M) (z w : Complex) : f z = f w := by
  have hM0 : 0 ≤ M := le_trans _ _ _ (abs_nonneg _) (hM 0)
  have key : ∀ R, abs (z - w) * (1 + 1) + 1 ≤ R →
      abs (f z - f w) * R ≤ (1 + 1) * (1 + 1) * M * abs (z - w) := fun R hR1 => by
    have hzw := abs_nonneg (z - w)
    have hR : 0 < R := by grind
    have hr := rhalf_pos; have h2 := rhalf_add
    have hRr : 0 < R * rhalf := mul_pos hR hr
    have hRe : R * (rhalf + rhalf) = R := by rw [h2, mul_one]
    have nZ : ∀ t, R * rhalf ≤ abs (circ w R t - z) := fun t => by
      have := circ_dist (a := w) (u := z) hR t; grind
    have nZ' : ∀ t, circ w R t ≠ z := fun t => ne_of_dist hRr (nZ t)
    have nW' : ∀ t, circ w R t ≠ w := fun t =>
      ne_of_dist hR (by have := abs_circ_sub w R t; rw [abs_of_nonneg (le_of_lt hR)] at this; rw [this]; exact LinearOrderedField.le_refl _)
    have Cz := cauchy_formula hd hR (show abs (z - w) < R by grind)
    have Cw := cauchy_formula hd hR (show abs (w - w) < R by rw [show w - w = 0 by grind, abs_zero]; exact hR)
    have cfc : ∀ t, PCont (fun s => f (circ w R s)) t := fun t =>
      pcont_comp (ccont_of_deriv hd _) (pcont_of_curve (curve_circ w R t))
    have cZ := pcont_inv_sub nZ'; have cW := pcont_inv_sub nW'
    have cQ : ∀ t, PCont (fun s => f (circ w R s) * Field.inv (circ w R s - z) * Field.inv (circ w R s - w)) t :=
      fun t => pcont_mul (pcont_mul (cfc t) (cZ t)) (cW t)
    rw [circInt_congr (g := fun ζ => f ζ * Field.inv (ζ - w)
        + (z - w) * (f ζ * Field.inv (ζ - z) * Field.inv (ζ - w))) (fun t => by
          have i1 := Field.mul_inv_cancel (circ w R t - z) (fun e => nZ' t (by grind))
          have i2 := Field.mul_inv_cancel (circ w R t - w) (fun e => nW' t (by grind))
          generalize Field.inv (circ w R t - z) = Z at i1 ⊢
          generalize Field.inv (circ w R t - w) = W at i2 ⊢
          grind),
      circInt_add (f := fun ζ => f ζ * Field.inv (ζ - w)) (g := fun ζ => (z - w) * (f ζ * Field.inv (ζ - z) * Field.inv (ζ - w)))
        (fun t => pcont_mul (cfc t) (cW t)) (fun t => pcont_cmul _ (cQ t)),
      circInt_cmul (z - w) (f := fun ζ => f ζ * Field.inv (ζ - z) * Field.inv (ζ - w)) cQ, Cw] at Cz
    have ml := circInt_ML (g := fun ζ => f ζ * Field.inv (ζ - z) * Field.inv (ζ - w)) cQ
      (M := M * Field.inv (R * rhalf)) (fun t => by
        rw [abs_mul, abs_mul, abs_mul, abs_dcirc, abs_of_nonneg (le_of_lt hR)]
        have hw1 : abs (Field.inv (circ w R t - w)) * R = 1 := by
          have := abs_inv_mul (circ w R t - w) (fun e => nW' t (by grind))
          rw [abs_circ_sub, abs_of_nonneg (le_of_lt hR)] at this; grind
        have a1 := abs_inv_le hRr (nZ t)
        have := mul_le_mul_right (hM (circ w R t)) (abs_nonneg (Field.inv (circ w R t - z)))
        have := mul_le_mul_right a1 hM0
        have e : abs (f (circ w R t)) * abs (Field.inv (circ w R t - z)) * abs (Field.inv (circ w R t - w)) * R
            = abs (f (circ w R t)) * abs (Field.inv (circ w R t - z)) * (abs (Field.inv (circ w R t - w)) * R) := by grind
        rw [e, hw1]; grind)
    -- `2π|f z − f w| = |z − w|·|Q|`
    have hq : ofReal (pi + pi) * I * (f z - f w)
        = (z - w) * circInt (fun ζ => f ζ * Field.inv (ζ - z) * Field.inv (ζ - w)) w R := by grind
    have ha := congrArg abs hq
    rw [abs_mul (ofReal (pi + pi) * I), abs_two_pi_I, abs_mul (z - w)] at ha
    have m1 := mul_le_mul_right ml hzw
    have hiR := Field.mul_inv_cancel (R * rhalf) (fun e => hRr.2 e.symm)
    -- `|f z − f w| ≤ 2M|z − w|/(R/2)`
    have h3 : (pi + pi) * abs (f z - f w) ≤ (pi + pi) * ((1 + 1) * (M * Field.inv (R * rhalf)) * abs (z - w)) := by
      grind
    have h4 : abs (f z - f w) ≤ (1 + 1) * (M * Field.inv (R * rhalf)) * abs (z - w) := by
      rcases le_total (abs (f z - f w)) ((1 + 1) * (M * Field.inv (R * rhalf)) * abs (z - w)) with h | h
      · exact h
      · rcases em (abs (f z - f w) = (1 + 1) * (M * Field.inv (R * rhalf)) * abs (z - w)) with e | e
        · rw [e]; exact LinearOrderedField.le_refl _
        · exfalso; have := mul_lt_mul_left ⟨h, fun e' => e e'.symm⟩ two_pi_pos; grind
    have m2 := mul_le_mul_right h4 (le_of_lt hRr)
    have e5 : (1 + 1) * (M * Field.inv (R * rhalf)) * abs (z - w) * (R * rhalf)
        = (1 + 1) * M * abs (z - w) * ((R * rhalf) * Field.inv (R * rhalf)) := by grind
    rw [e5, hiR, mul_one] at m2
    have : abs (f z - f w) * R = (abs (f z - f w) * (R * rhalf)) * (1 + 1) := by
      have : R * rhalf * (1 + 1) = R := by grind
      grind
    have := abs_nonneg (f z - f w)
    grind
  have := zero_of_mul_le (abs_nonneg _) key
  have := abs_eq_zero this; grind

/-- **代數基本定理的第二個證明**（Liouville）：若 `p` 沒有根，`1/p` 是有界整函數，故 `p` 為常數，矛盾。 -/
theorem fta_liouville {q : Poly Complex} {k : Complex} (hk : k ≠ 0) (hq : q ≠ []) :
    ∃ z, Poly.eval (q ++ [k]) z = 0 := by
  rcases em (∃ z, Poly.eval (q ++ [k]) z = 0) with h | h
  · exact h
  exfalso
  have hne : ∀ z, Poly.eval (q ++ [k]) z ≠ 0 := fun z e => h ⟨z, e⟩
  obtain ⟨R, hR0, hR⟩ := abs_eval_ge hk hq (abs (Poly.eval (q ++ [k]) 0) + 1)
  obtain ⟨x, y, hx1, hx2, hy1, hy2, hmin⟩ := exists_min_rect (show -R ≤ R by grind)
    (show -R ≤ R by grind) (unifOn2_abs_eval (q ++ [k]) (-R) R (-R) R)
  have hglob : ∀ z, abs (Poly.eval (q ++ [k]) ⟨x, y⟩) ≤ abs (Poly.eval (q ++ [k]) z) := fun z => by
    have h0 : abs (Poly.eval (q ++ [k]) ⟨x, y⟩) ≤ abs (Poly.eval (q ++ [k]) ⟨0, 0⟩) :=
      hmin 0 0 (by grind) (by grind) (by grind) (by grind)
    by_cases hin : -R ≤ z.re ∧ z.re ≤ R ∧ -R ≤ z.im ∧ z.im ≤ R
    · exact hmin z.re z.im hin.1 hin.2.1 hin.2.2.1 hin.2.2.2
    · have hzR : R ≤ abs z := by
        have := abs_re_le z; have := abs_im_le z
        refine le_of_not_lt fun hlt => hin ?_
        refine ⟨?_, ?_, ?_, ?_⟩ <;> grind [LinearOrderedField.abs]
      have := hR z hzR
      exact le_trans _ _ _ h0 (by show abs (Poly.eval (q ++ [k]) 0) ≤ _; grind)
  have hm : 0 < abs (Poly.eval (q ++ [k]) ⟨x, y⟩) := ⟨abs_nonneg _, fun e => hne _ (abs_eq_zero e.symm)⟩
  have hd : ∀ z, HasCDerivAt (fun z => Field.inv (Poly.eval (q ++ [k]) z)) z
      (-(Field.inv (Poly.eval (q ++ [k]) z) * Field.inv (Poly.eval (q ++ [k]) z)) * Poly.eval (Poly.derivPoly (q ++ [k])) z) :=
    fun z => hasCDerivAt_comp (f := fun w => Field.inv w) (g := fun w => Poly.eval (q ++ [k]) w)
      (hasCDerivAt_inv (hne z)) (hasCDerivAt_eval (q ++ [k]) z)
  have hc := liouville hd (fun z => abs_inv_le hm (hglob z))
  have hconst : ∀ z, Poly.eval (q ++ [k]) z = Poly.eval (q ++ [k]) 0 := fun z => by
    have e : Field.inv (Poly.eval (q ++ [k]) z) = Field.inv (Poly.eval (q ++ [k]) 0) := hc z 0
    have i1 := Field.mul_inv_cancel _ (hne z); have i2 := Field.mul_inv_cancel _ (hne 0)
    rw [e] at i1
    calc Poly.eval (q ++ [k]) z = Poly.eval (q ++ [k]) z * (Poly.eval (q ++ [k]) 0 * Field.inv (Poly.eval (q ++ [k]) 0)) := by
          rw [i2, mul_one]
      _ = Poly.eval (q ++ [k]) 0 * (Poly.eval (q ++ [k]) z * Field.inv (Poly.eval (q ++ [k]) 0)) := by grind
      _ = Poly.eval (q ++ [k]) 0 := by rw [i1, mul_one]
  have := hR (ofReal R) (by rw [abs_ofReal, abs_of_nonneg hR0]; exact LinearOrderedField.le_refl _)
  rw [hconst] at this; grind

end Complex

end Minilib
