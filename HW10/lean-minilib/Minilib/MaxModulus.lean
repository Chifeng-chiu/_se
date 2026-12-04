/-
# Minilib.MaxModulus

**最大模原理**（整函數）。**本層零公理**（用到完備性），依賴 `Liouville`、`Polar`。

- `integral_pos_of_pos`：非負連續函數在某內點為正 ⇒ 積分為正。
- **`max_on_circle`**：`|f| ≤ |f(a)|` 於圓周 `|z − a| = r` 上 ⇒ `f` 在這個圓周上恆等於 `f(a)`。
  證明：令 `c = conj f(a)`，`φ(t) = |f(a)|² − Re(c·f(a + re^{it})) ≥ 0`，由均值性質 `∫φ = 0`，故 `φ ≡ 0`，
  而 `|f − f(a)|² = |f|² − 2Re(c f) + |f(a)|² ≤ 0`。
- **`max_modulus`**：`|f|` 在閉圓盤 `|z − a| ≤ R` 上於圓心取最大值 ⇒ `f` 在圓盤上是常數。
-/

import Minilib.Liouville
import Minilib.Polar

set_option autoImplicit false

namespace Minilib

namespace Complex

open LinearOrderedField Ring CommRing Real RealAnalysis Integral FTC Trig

/-- 非負連續函數在內點為正 ⇒ 積分為正。 -/
theorem integral_pos_of_pos {g : Real → Real} {a b t : Real} (hg : ContinuousOn g a b)
    (h0 : ∀ x, a ≤ x → x ≤ b → 0 ≤ g x) (hat : a < t) (htb : t < b) (hpos : 0 < g t) : 0 < integral g a b := by
  have hr := rhalf_pos; have h2 := rhalf_add
  obtain ⟨δ, hδ, hc⟩ := hg t (le_of_lt hat) (le_of_lt htb) (g t * rhalf) (mul_pos hpos hr)
  have hm : 0 < LinearOrderedField.min δ (LinearOrderedField.min (t - a) (b - t)) :=
    lt_min hδ (lt_min (by grind) (by grind))
  obtain ⟨η, hη⟩ : ∃ η, η = LinearOrderedField.min δ (LinearOrderedField.min (t - a) (b - t)) * rhalf := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; exact mul_pos hm hr
  have hηδ : η < δ := by
    have := min_le_left δ (LinearOrderedField.min (t - a) (b - t))
    have e : LinearOrderedField.min δ (LinearOrderedField.min (t - a) (b - t)) * (rhalf + rhalf)
        = LinearOrderedField.min δ (LinearOrderedField.min (t - a) (b - t)) := by rw [h2, mul_one]
    have := mul_pos hm hr; grind
  have hηa : η < t - a := by
    have := le_trans _ _ _ (min_le_right δ _) (min_le_left (t - a) (b - t))
    have e : LinearOrderedField.min δ (LinearOrderedField.min (t - a) (b - t)) * (rhalf + rhalf)
        = LinearOrderedField.min δ (LinearOrderedField.min (t - a) (b - t)) := by rw [h2, mul_one]
    have := mul_pos hm hr; grind
  have hηb : η < b - t := by
    have := le_trans _ _ _ (min_le_right δ _) (min_le_right (t - a) (b - t))
    have e : LinearOrderedField.min δ (LinearOrderedField.min (t - a) (b - t)) * (rhalf + rhalf)
        = LinearOrderedField.min δ (LinearOrderedField.min (t - a) (b - t)) := by rw [h2, mul_one]
    have := mul_pos hm hr; grind
  have sub : ∀ c d, a ≤ c → d ≤ b → ContinuousOn g c d := fun c d hc hd x h1 h2 =>
    hg x (le_trans _ _ _ hc h1) (le_trans _ _ _ h2 hd)
  have hlow : ∀ y, t - η ≤ y → y ≤ t + η → g t * rhalf ≤ g y := fun y hy1 hy2 => by
    rcases em (y = t) with e | e
    · rw [e]; have := mul_pos hpos hr
      have : g t * (rhalf + rhalf) = g t := by rw [h2, mul_one]
      grind
    · have := hc y e (by rw [dist_eq_abs]; grind [LinearOrderedField.abs])
      have : g t * (rhalf + rhalf) = g t := by rw [h2, mul_one]
      grind [LinearOrderedField.abs]
  rw [integral_add_interval (show a ≤ t - η by grind) (show t - η ≤ b by grind) hg,
    integral_add_interval (show t - η ≤ t + η by grind) (show t + η ≤ b by grind) (sub _ _ (by grind) (le_refl _))]
  have i1 := integral_mono (show a ≤ t - η by grind) (fun x _ _ => continuousAt_const 0 x) (sub _ _ (le_refl _) (by grind))
    (fun x h1 h2 => h0 x h1 (by grind))
  have i2 := integral_mono (show t - η ≤ t + η by grind) (fun x _ _ => continuousAt_const (g t * rhalf) x)
    (sub _ _ (by grind) (by grind)) (fun x h1 h2 => hlow x h1 h2)
  have i3 := integral_mono (show t + η ≤ b by grind) (fun x _ _ => continuousAt_const 0 x) (sub _ _ (by grind) (le_refl _))
    (fun x h1 h2 => h0 x (by grind) h2)
  rw [integral_const] at i1 i2 i3
  have := mul_pos (mul_pos hpos hr) (show 0 < t + η - (t - η) by grind)
  grind

theorem normSq_sub (z w : Complex) :
    normSq (z - w) = normSq z - (1 + 1) * (conj w * z).re + normSq w := by
  unfold normSq conj; show (z.re + -w.re) * (z.re + -w.re) + (z.im + -w.im) * (z.im + -w.im)
    = _ - (1 + 1) * (w.re * z.re - -w.im * z.im) + _; grind

theorem re_le_abs (z : Complex) : z.re ≤ abs z := le_trans _ _ _ (le_abs_self _) (abs_re_le z)

/-- **圓周上的最大模**：`|f| ≤ |f(a)|` 於 `|z − a| = r` ⇒ `f(a + re^{it}) = f(a)`（`0 < t < 2π`）。 -/
theorem max_on_circle_open {f f' : Complex → Complex} (hd : ∀ z, HasCDerivAt f z (f' z)) (a : Complex) {r : Real}
    (hr : r ≠ 0) (hmax : ∀ t, abs (f (circ a r t)) ≤ abs (f a)) :
    ∀ t, 0 < t → t < pi + pi → f (circ a r t) = f a := by
  obtain ⟨h1, h2⟩ := mean_value hd a hr
  have h2p := le_of_lt two_pi_pos
  have cf : ∀ t, PCont (fun s => f (circ a r s)) t := fun t =>
    pcont_comp (ccont_of_deriv hd _) (pcont_of_curve (curve_circ a r t))
  have cre : ContinuousOn (fun s => (f (circ a r s)).re) 0 (pi + pi) := fun t _ _ => (pcont_re (cf t)).1
  have cim : ContinuousOn (fun s => (f (circ a r s)).im) 0 (pi + pi) := fun t _ _ => (pcont_re (cf t)).2
  -- `φ(t) = |f a|² − Re(conj(f a)·f(circ t))`
  have hφ : ∀ t, 0 ≤ normSq (f a) - (conj (f a) * f (circ a r t)).re := fun t => by
    have := re_le_abs (conj (f a) * f (circ a r t))
    rw [abs_mul, abs_conj] at this
    have m := mul_le_mul_right (hmax t) (abs_nonneg (f a))
    rw [← mul_self_abs (f a)]; grind
  have eφ : (fun t => normSq (f a) - (conj (f a) * f (circ a r t)).re)
      = fun t => (fun _ => normSq (f a)) t + ((-(f a).re) * (fun s => (f (circ a r s)).re) t
          + (-(f a).im) * (fun s => (f (circ a r s)).im) t) := funext fun t => by
    show _ - ((f a).re * (f (circ a r t)).re - -(f a).im * (f (circ a r t)).im) = _; grind
  have hint : integral (fun t => normSq (f a) - (conj (f a) * f (circ a r t)).re) 0 (pi + pi) = 0 := by
    rw [eφ, integral_add h2p (fun x _ _ => continuousAt_const _ x)
        (fun x h h' => continuousAt_add (continuousOn_const_mul _ cre x h h') (continuousOn_const_mul _ cim x h h')),
      integral_add h2p (continuousOn_const_mul _ cre) (continuousOn_const_mul _ cim),
      integral_const_mul _ h2p cre, integral_const_mul _ h2p cim, h1, h2, integral_const]
    unfold normSq; grind
  intro t ht0 ht1
  have hz : normSq (f a) - (conj (f a) * f (circ a r t)).re = 0 := by
    rcases em (normSq (f a) - (conj (f a) * f (circ a r t)).re = 0) with e | e
    · exact e
    · exfalso
      have hp : 0 < normSq (f a) - (conj (f a) * f (circ a r t)).re := ⟨hφ t, fun e' => e e'.symm⟩
      have := integral_pos_of_pos (g := fun t => normSq (f a) - (conj (f a) * f (circ a r t)).re)
        (fun x h h' => continuousAt_add (continuousAt_const _ x)
          (by rw [show (fun t => -(conj (f a) * f (circ a r t)).re) = fun t => (-(f a).re) * (f (circ a r t)).re
                + (-(f a).im) * (f (circ a r t)).im from funext fun s => by
                  show -((f a).re * (f (circ a r s)).re - -(f a).im * (f (circ a r s)).im) = _; grind]
              exact continuousAt_add (continuousOn_const_mul _ cre x h h') (continuousOn_const_mul _ cim x h h')))
        (fun x _ _ => hφ x) ht0 ht1 hp
      grind
  have hns := normSq_sub (f (circ a r t)) (f a)
  have hle : normSq (f (circ a r t)) ≤ normSq (f a) := by
    rw [← mul_self_abs, ← mul_self_abs]
    have := mul_le_mul_right (hmax t) (abs_nonneg (f (circ a r t)))
    have := mul_le_mul_right (hmax t) (abs_nonneg (f a)); grind
  have h0 : normSq (f (circ a r t) - f a) = 0 :=
    LinearOrderedField.le_antisymm _ _ (by grind) (normSq_nonneg _)
  have := normSq_eq_zero h0; grind

/-- **最大模原理**：`|f|` 在閉圓盤 `|z − a| ≤ R` 上於圓心取最大值 ⇒ `f` 在圓盤上恆為 `f(a)`。 -/
theorem max_modulus {f f' : Complex → Complex} (hd : ∀ z, HasCDerivAt f z (f' z)) (a : Complex) {R : Real}
    (hmax : ∀ z, abs (z - a) ≤ R → abs (f z) ≤ abs (f a)) : ∀ z, abs (z - a) ≤ R → f z = f a := by
  intro z hz
  rcases em (z = a) with e | e
  · rw [e]
  have hza : z - a ≠ 0 := fun h => e (by grind)
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := polar hza
  have hr : 0 < abs (z - a) := ⟨abs_nonneg _, fun h => hza (abs_eq_zero h.symm)⟩
  have onc : ∀ r t, LinearOrderedField.abs r = abs (z - a) → abs (circ a r t - a) ≤ R := fun r t h => by
    rw [abs_circ_sub, h]; exact hz
  have hz' : z = circ a (abs (z - a)) θ := by unfold circ; rw [← hθ]; grind
  rcases em (θ = 0) with h0 | h0
  · -- `z = a + r`：用半徑 `−r` 的圓周、`t = π`
    have hc := max_on_circle_open hd a (r := -abs (z - a)) (fun h => hr.2 (by grind))
      (fun t => hmax _ (onc _ t (by rw [abs_neg, abs_of_nonneg hr.1])))
      pi pi_pos (by have := pi_pos; grind)
    have e2 : circ a (-abs (z - a)) pi = circ a (abs (z - a)) 0 := by
      generalize abs (z - a) = r
      unfold circ
      rw [show cis pi = ofReal (-1) * cis 0 by
        apply ext
        · show cos pi = (-1) * cos 0 - 0 * sin 0; rw [cos_pi, cos_zero, sin_zero]; grind
        · show sin pi = (-1) * sin 0 + 0 * cos 0; rw [sin_pi, sin_zero, cos_zero]; grind]
      rw [ofReal_neg, ofReal_neg, ofReal_one]; grind
    rw [e2, ← h0, ← hz'] at hc
    exact hc
  · rw [hz']
    exact max_on_circle_open hd a (r := abs (z - a)) (fun h => hr.2 h.symm)
      (fun t => hmax _ (onc _ t (abs_of_nonneg hr.1))) θ ⟨hθ0, fun h => h0 h.symm⟩ hθ1

end Complex

end Minilib
