/-
# Minilib.TermwiseSeries

**一致收斂的級數**：Weierstrass M 判別法、逐項積分、逐項微分、冪級數。**本層零公理**（用到完備性），
依賴 `IntegralAbs`、`ExpPowBound`。

- `UnifOnI Fn f a b`：在 `[a, b]` 上一致收斂。
- **`mtest`**：`|uₙ(y)| ≤ Mₙ`、`Σ Mₙ` 收斂 ⇒ `Σ uₙ(y)` 在 `[a, b]` 上一致收斂。
- `continuousAt_of_unifOn`：連續函數的一致極限在內點連續。
- **`integral_unif`**：一致收斂 ⇒ 積分的極限 = 極限的積分（逐項積分）。
- **`deriv_of_unif`**：`Fₙ' = Gₙ` 連續、`Gₙ → g` 一致、`Fₙ → f` 逐點 ⇒ `f' = g`（逐項微分）。
- **`power_series`**：`Σ |aₙ| Rⁿ < ∞` ⇒ `Σ aₙxⁿ` 在 `[−R, R]` 上一致收斂、在 `(−R, R)` 連續；
  再加 `Σ n|aₙ|Rⁿ⁻¹ < ∞` ⇒ 可以逐項微分。
-/

import Minilib.IntegralAbs
import Minilib.ExpPowBound
import Minilib.FTC

set_option autoImplicit false

namespace Minilib

namespace RealAnalysis

open LinearOrderedField Ring CommRing Field Real Series Integral FTC

attribute [local instance] Classical.propDecidable

theorem abs_sub_swapR (x y : Real) : abs (x - y) = abs (y - x) := by grind [LinearOrderedField.abs]

/-- 在 `[a, b]` 上一致收斂。 -/
def UnifOnI (Fn : Nat → Real → Real) (f : Real → Real) (a b : Real) : Prop :=
  ∀ ε, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → ∀ y, a ≤ y → y ≤ b → abs (Fn n y - f y) < ε

theorem tail_bound {u : Nat → Real → Real} {M : Nat → Real} {a b : Real}
    (hM : ∀ n y, a ≤ y → y ≤ b → abs (u n y) ≤ M n) (n : Nat) : ∀ k y, a ≤ y → y ≤ b →
    abs (partialSum (fun i => u i y) (n + k) - partialSum (fun i => u i y) n) ≤ partialSum M (n + k) - partialSum M n
  | 0, y, _, _ => by rw [Nat.add_zero, show partialSum (fun i => u i y) n - partialSum (fun i => u i y) n = 0 by grind,
      abs_of_nonneg (LinearOrderedField.le_refl _)]; grind
  | k + 1, y, h1, h2 => by
    have ih := tail_bound hM n k y h1 h2
    have := hM (n + k) y h1 h2
    have t := abs_triangle (partialSum (fun i => u i y) (n + k) - partialSum (fun i => u i y) n) (u (n + k) y)
    show abs (partialSum (fun i => u i y) (n + k) + u (n + k) y - _) ≤ partialSum M (n + k) + M (n + k) - _
    rw [show partialSum (fun i => u i y) (n + k) + u (n + k) y - partialSum (fun i => u i y) n
      = partialSum (fun i => u i y) (n + k) - partialSum (fun i => u i y) n + u (n + k) y by grind]
    grind

/-- **Weierstrass M 判別法**。 -/
theorem mtest {u : Nat → Real → Real} {M : Nat → Real} {a b T : Real} (hM0 : ∀ n, 0 ≤ M n)
    (hM : ∀ n y, a ≤ y → y ≤ b → abs (u n y) ≤ M n) (hS : HasSum M T) :
    ∃ f : Real → Real, UnifOnI (fun n y => partialSum (fun i => u i y) n) f a b ∧
      ∀ y, a ≤ y → y ≤ b → HasSum (fun i => u i y) (f y) := by
  have hle : ∀ n, partialSum M n ≤ T := le_lim_of_mono (fun n => by show _ ≤ _ + _; have := hM0 n; grind) hS
  have hmono : ∀ n k, partialSum M n ≤ partialSum M (n + k) := fun n k => by
    induction k with
    | zero => exact LinearOrderedField.le_refl _
    | succ k ih => show _ ≤ partialSum M (n + k) + M (n + k); have := hM0 (n + k); grind
  have hcau : ∀ y, a ≤ y → y ≤ b → ∃ L, HasSum (fun i => u i y) L := fun y h1 h2 => by
    refine tendsTo_of_cauchy fun ε hε => ?_
    obtain ⟨N, hN⟩ := hS (ε * Field.inv (1 + 1)) (mul_pos hε (inv_pos (by grind)))
    refine ⟨N, fun m n hm hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hn
    have t1 := tail_bound hM N k y h1 h2
    have t2 := tail_bound hM N l y h1 h2
    have q1 := hN (N + k) (by omega); have q2 := hN (N + l) (by omega); have q3 := hN N (Nat.le_refl N)
    have t := abs_triangle (partialSum (fun i => u i y) (N + k) - partialSum (fun i => u i y) N)
      (partialSum (fun i => u i y) N - partialSum (fun i => u i y) (N + l))
    rw [show partialSum (fun i => u i y) (N + k) - partialSum (fun i => u i y) N
      + (partialSum (fun i => u i y) N - partialSum (fun i => u i y) (N + l))
      = partialSum (fun i => u i y) (N + k) - partialSum (fun i => u i y) (N + l) by grind, abs_sub_swapR
      (partialSum (fun i => u i y) N)] at t
    have e2 : ε * Field.inv (1 + 1) + ε * Field.inv (1 + 1) = ε := by
      have := Field.mul_inv_cancel (1 + 1 : Real) (fun e => (show (0 : Real) < 1 + 1 by grind).2 e.symm); grind
    grind [LinearOrderedField.abs]
  refine ⟨fun y => if h : (a ≤ y ∧ y ≤ b) then Classical.choose (hcau y h.1 h.2) else 0, ?_, fun y h1 h2 => ?_⟩
  · intro ε hε
    obtain ⟨N, hN⟩ := hS ε hε
    refine ⟨N, fun n hn y h1 h2 => ?_⟩
    dsimp only; rw [dite_eq_left (show a ≤ y ∧ y ≤ b from ⟨h1, h2⟩)]
    have hy := Classical.choose_spec (hcau y h1 h2)
    have ht : SeqTendsTo (fun k => partialSum (fun i => u i y) (n + k) - partialSum (fun i => u i y) n)
        (Classical.choose (hcau y h1 h2) - partialSum (fun i => u i y) n) := fun ε' hε' => by
      obtain ⟨K, hK⟩ := hy ε' hε'
      exact ⟨K, fun k hk => by
        have := hK (n + k) (by omega)
        rw [show partialSum (fun i => u i y) (n + k) - partialSum (fun i => u i y) n
          - (Classical.choose (hcau y h1 h2) - partialSum (fun i => u i y) n)
          = partialSum (fun i => u i y) (n + k) - Classical.choose (hcau y h1 h2) by grind]; exact this⟩
    have hb := abs_le_of_tendsTo ht (K := T - partialSum M n) (fun k => le_trans _ _ _ (tail_bound hM n k y h1 h2)
      (by have := hle (n + k); grind))
    have := hN n hn
    rw [abs_sub_swapR] at hb
    grind [LinearOrderedField.abs]
  · dsimp only; rw [dite_eq_left (show a ≤ y ∧ y ≤ b from ⟨h1, h2⟩)]
    exact Classical.choose_spec (hcau y h1 h2)

/-- 連續函數的一致極限在內點連續。 -/
theorem continuousAt_of_unifOn {Fn : Nat → Real → Real} {f : Real → Real} {c d x : Real}
    (hU : UnifOnI Fn f c d) (hc : ∀ n, ContinuousAt (Fn n) x) (hcx : c < x) (hxd : x < d) : ContinuousAt f x := by
  intro ε hε
  obtain ⟨η, hη, h3⟩ : ∃ η, 0 < η ∧ η + η + η = ε := ⟨ε * Field.inv (1 + 1 + 1), mul_pos hε (inv_pos (by grind)), by
    have := Field.mul_inv_cancel (1 + 1 + 1 : Real) (fun e => (show (0 : Real) < 1 + 1 + 1 by grind).2 e.symm); grind⟩
  obtain ⟨N, hN⟩ := hU η hη
  obtain ⟨δ, hδ, hb⟩ := hc N η hη
  refine ⟨LinearOrderedField.min δ (LinearOrderedField.min (x - c) (d - x)), lt_min hδ (lt_min (by grind) (by grind)),
    fun y hy hd => ?_⟩
  rw [dist_eq_abs] at hd
  have hd1 := lt_of_lt_of_le hd (min_le_left _ _)
  have hd2 := lt_of_lt_of_le hd (le_trans _ _ _ (min_le_right _ _) (min_le_left _ _))
  have hd3 := lt_of_lt_of_le hd (le_trans _ _ _ (min_le_right _ _) (min_le_right _ _))
  have a1 := hN N (Nat.le_refl N) y (by grind [LinearOrderedField.abs]) (by grind [LinearOrderedField.abs])
  have a2 := hN N (Nat.le_refl N) x (le_of_lt hcx) (le_of_lt hxd)
  have a3 := hb y hy (by rw [dist_eq_abs]; exact hd1)
  grind [LinearOrderedField.abs]

/-- **逐項積分**：一致收斂 ⇒ `∫ Fₙ → ∫ f`。 -/
theorem integral_unif {Fn : Nat → Real → Real} {f : Real → Real} {a b : Real} (hab : a ≤ b)
    (hc : ∀ n, ContinuousOn (Fn n) a b) (hf : ContinuousOn f a b) (hU : UnifOnI Fn f a b) :
    SeqTendsTo (fun n => integral (Fn n) a b) (integral f a b) := by
  intro ε hε
  have hK : 0 < b - a + 1 := by grind
  obtain ⟨N, hN⟩ := hU (ε * Field.inv (b - a + 1)) (mul_pos hε (inv_pos hK))
  refine ⟨N, fun n hn => ?_⟩
  have cd : ContinuousOn (fun y => Fn n y + -1 * f y) a b := fun y h1 h2 =>
    continuousAt_add (hc n y h1 h2) (continuousAt_mul (continuousAt_const _ y) (hf y h1 h2))
  have e : integral (Fn n) a b - integral f a b = integral (fun y => Fn n y + -1 * f y) a b := by
    rw [integral_add hab (hc n) (continuousOn_const_mul _ hf), integral_const_mul _ hab hf]; grind
  rw [e]
  have b1 := le_trans _ _ _ (abs_integral_le hab cd) (integral_mono hab (continuousOn_abs cd)
    (fun x _ _ => continuousAt_const (ε * Field.inv (b - a + 1)) x)
    (fun y h1 h2 => le_of_lt (by rw [show Fn n y + -1 * f y = Fn n y - f y by grind]; exact hN n hn y h1 h2)))
  rw [integral_const] at b1
  have ik := Field.mul_inv_cancel _ (fun e => hK.2 e.symm)
  have m := mul_le_mul_right (show b - a ≤ b - a + 1 by grind) (le_of_lt (mul_pos hε (inv_pos hK)))
  have e2 : ε * Field.inv (b - a + 1) * (b - a + 1) = ε := by
    rw [show ε * Field.inv (b - a + 1) * (b - a + 1) = ε * ((b - a + 1) * Field.inv (b - a + 1)) by grind, ik, mul_one]
  have : ε * Field.inv (b - a + 1) * (b - a) < ε := by
    rcases em (b - a = 0) with z | z
    · rw [z, mul_zero]; exact hε
    · have := mul_lt_mul_left (show b - a < b - a + 1 by grind) (mul_pos hε (inv_pos hK)); grind
  grind

/-- 局部相等的函數有相同的導數。 -/
theorem hasDerivAt_local {f g : Real → Real} {x L r : Real} (hr : 0 < r)
    (he : ∀ y, abs (y - x) < r → f y = g y) (hg : HasDerivAt g x L) : HasDerivAt f x L :=
  tendsTo_congr_near hr (fun y _ hd => by
    rw [dist_eq_abs] at hd
    show (g y - g x) / (y - x) = (f y - f x) / (y - x)
    rw [he y hd, he x (by rw [show x - x = 0 by grind, abs_of_nonneg (LinearOrderedField.le_refl _)]; exact hr)]) hg

theorem unifOn_restrict {Fn : Nat → Real → Real} {f : Real → Real} {a b c d : Real} (hU : UnifOnI Fn f a b)
    (hc : a ≤ c) (hd : d ≤ b) : UnifOnI Fn f c d := fun ε hε => by
  obtain ⟨N, hN⟩ := hU ε hε
  exact ⟨N, fun n hn y h1 h2 => hN n hn y (le_trans _ _ _ hc h1) (le_trans _ _ _ h2 hd)⟩

/-- **逐項微分**。 -/
theorem deriv_of_unif {Fn Gn : Nat → Real → Real} {f g : Real → Real} {c d : Real}
    (hF : ∀ n y, c < y → y < d → HasDerivAt (Fn n) y (Gn n y))
    (hG : ∀ n y, c < y → y < d → ContinuousAt (Gn n) y)
    (hGU : UnifOnI Gn g c d) (hFU : ∀ y, c < y → y < d → SeqTendsTo (fun n => Fn n y) (f y)) :
    ∀ x, c < x → x < d → HasDerivAt f x (g x) := by
  intro x hcx hxd
  have i2 := Field.mul_inv_cancel (1 + 1 : Real) (fun e => (show (0 : Real) < 1 + 1 by grind).2 e.symm)
  obtain ⟨c', hc'⟩ : ∃ c', c' = (c + x) * Field.inv (1 + 1) := ⟨_, rfl⟩
  obtain ⟨d', hd'⟩ : ∃ d', d' = (x + d) * Field.inv (1 + 1) := ⟨_, rfl⟩
  have hh : (0 : Real) < Field.inv (1 + 1) := inv_pos (by grind)
  have k1 : c < c' := by
    rw [hc']; have := mul_lt_mul_right (show c + c < c + x by grind) hh
    rw [show (c + c) * Field.inv (1 + 1) = c * ((1 + 1) * Field.inv (1 + 1)) by grind, i2, mul_one] at this; exact this
  have k2 : c' < x := by
    rw [hc']; have := mul_lt_mul_right (show c + x < x + x by grind) hh
    rw [show (x + x) * Field.inv (1 + 1) = x * ((1 + 1) * Field.inv (1 + 1)) by grind, i2, mul_one] at this; exact this
  have k3 : x < d' := by
    rw [hd']; have := mul_lt_mul_right (show x + x < x + d by grind) hh
    rw [show (x + x) * Field.inv (1 + 1) = x * ((1 + 1) * Field.inv (1 + 1)) by grind, i2, mul_one] at this; exact this
  have k4 : d' < d := by
    rw [hd']; have := mul_lt_mul_right (show x + d < d + d by grind) hh
    rw [show (d + d) * Field.inv (1 + 1) = d * ((1 + 1) * Field.inv (1 + 1)) by grind, i2, mul_one] at this; exact this
  have gc : ContinuousOn g c' d' := fun y h1 h2 =>
    continuousAt_of_unifOn hGU (fun n => hG n y (by grind) (by grind)) (by grind) (by grind)
  -- `f(y) − f(c') = ∫_{c'}^y g`
  have key : ∀ y, c' ≤ y → y ≤ d' → f y = f c' + integral g c' y := fun y h1 h2 => by
    have hn : ∀ n, Fn n y - Fn n c' = integral (Gn n) c' y := fun n =>
      (ftc2 h1 (fun t t1 t2 => continuousAt_of_deriv (hF n t (by grind) (by grind)))
        (fun t t1 t2 => hF n t (by grind) (by grind)) (fun t t1 t2 => hG n t (by grind) (by grind))).symm
    have l1 := seq_add (hFU y (by grind) (by grind)) (seq_neg (hFU c' k1 (by grind)))
    have l2 := integral_unif h1 (fun n t t1 t2 => hG n t (by grind) (by grind)) (fun t t1 t2 => gc t t1 (by grind))
      (unifOn_restrict hGU (le_of_lt k1) (by grind))
    have l1' : SeqTendsTo (fun n => integral (Gn n) c' y) (f y + -f c') := fun ε hε => by
      obtain ⟨N, hN⟩ := l1 ε hε
      exact ⟨N, fun n hm => by
        have := hN n hm; simp only at this
        show abs (integral (Gn n) c' y - (f y + -f c')) < ε
        rw [← hn n]; exact this⟩
    have := seq_unique l1' l2
    grind
  have hd : HasDerivAt (fun y => f c' + integral g c' y) x (0 + g x) :=
    deriv_add (deriv_const _ x) (ftc1 gc k2 k3)
  rw [show (0 : Real) + g x = g x by grind] at hd
  refine hasDerivAt_local (r := LinearOrderedField.min (x - c') (d' - x)) (lt_min (by grind) (by grind))
    (fun y hy => key y ?_ ?_) hd
  · have := lt_of_lt_of_le hy (min_le_left _ _); grind [LinearOrderedField.abs]
  · have := lt_of_lt_of_le hy (min_le_right _ _); grind [LinearOrderedField.abs]

/-! ## 冪級數 -/

theorem cont_poly (a : Nat → Real) (n : Nat) (x : Real) :
    ContinuousAt (fun y => partialSum (fun i => a i * npow y i) n) x := by
  induction n with
  | zero => exact continuousAt_const 0 x
  | succ n ih => exact continuousAt_add ih (continuousAt_mul (continuousAt_const _ x) (continuousAt_of_deriv (deriv_npow n x)))

theorem abs_pow_le {x R : Real} (h1 : -R ≤ x) (h2 : x ≤ R) (n : Nat) : abs (npow x n) ≤ npow R n := by
  rw [Series.abs_npow]; exact Log.npow_le_npow (LinearOrderedField.abs_nonneg x) (by grind [LinearOrderedField.abs]) n

/-- **冪級數**：`Σ |aₙ| Rⁿ < ∞` ⇒ `Σ aₙxⁿ` 在 `[−R, R]` 上一致收斂，且在 `(−R, R)` 連續。 -/
theorem power_series {a : Nat → Real} {R T : Real} (hR0 : 0 ≤ R) (hS : HasSum (fun n => abs (a n) * npow R n) T) :
    ∃ f : Real → Real, UnifOnI (fun n x => partialSum (fun i => a i * npow x i) n) f (-R) R ∧
      (∀ x, -R ≤ x → x ≤ R → HasSum (fun i => a i * npow x i) (f x)) ∧
      ∀ x, -R < x → x < R → ContinuousAt f x := by
  obtain ⟨f, hU, hs⟩ := mtest (a := -R) (b := R) (u := fun i x => a i * npow x i) (M := fun n => abs (a n) * npow R n)
    (fun n => mul_nonneg (LinearOrderedField.abs_nonneg _) (npow_nonneg hR0 n))
    (fun n y h1 h2 => by
      rw [LinearOrderedField.abs_mul]
      have := mul_le_mul_right (abs_pow_le h1 h2 n) (LinearOrderedField.abs_nonneg (a n)); grind) hS
  exact ⟨f, hU, hs, fun x h1 h2 => continuousAt_of_unifOn hU (fun n => cont_poly a n x) h1 h2⟩

theorem deriv_poly (a : Nat → Real) (n : Nat) (x : Real) :
    HasDerivAt (fun y => partialSum (fun i => a i * npow y i) n) x
      (partialSum (fun i => a i * (natCast i * npow x (i - 1))) n) := by
  induction n with
  | zero => exact deriv_const 0 x
  | succ n ih => exact deriv_add ih (deriv_const_mul (a n) (deriv_npow n x))

theorem cont_dpoly (a : Nat → Real) (n : Nat) (x : Real) :
    ContinuousAt (fun y => partialSum (fun i => a i * (natCast i * npow y (i - 1))) n) x := by
  induction n with
  | zero => exact continuousAt_const 0 x
  | succ n ih => exact continuousAt_add ih (continuousAt_mul (continuousAt_const _ x)
      (continuousAt_mul (continuousAt_const _ x) (continuousAt_of_deriv (deriv_npow (n - 1) x))))

/-- **冪級數可以逐項微分**：再加 `Σ n|aₙ|Rⁿ⁻¹ < ∞`。 -/
theorem power_deriv {a : Nat → Real} {R T T' : Real} (hR0 : 0 ≤ R) (hS : HasSum (fun n => abs (a n) * npow R n) T)
    (hS' : HasSum (fun n => abs (a n) * (natCast n * npow R (n - 1))) T') :
    ∃ f g : Real → Real, (∀ x, -R ≤ x → x ≤ R → HasSum (fun i => a i * npow x i) (f x)) ∧
      (∀ x, -R ≤ x → x ≤ R → HasSum (fun i => a i * (natCast i * npow x (i - 1))) (g x)) ∧
      ∀ x, -R < x → x < R → HasDerivAt f x (g x) := by
  obtain ⟨f, _, hs, _⟩ := power_series hR0 hS
  obtain ⟨g, hGU, hg⟩ := mtest (a := -R) (b := R) (u := fun i x => a i * (natCast i * npow x (i - 1)))
    (M := fun n => abs (a n) * (natCast n * npow R (n - 1)))
    (fun n => mul_nonneg (LinearOrderedField.abs_nonneg _) (mul_nonneg (natCast_nonneg n) (npow_nonneg hR0 _)))
    (fun n y h1 h2 => by
      rw [LinearOrderedField.abs_mul, LinearOrderedField.abs_mul, abs_of_nonneg (natCast_nonneg n)]
      have m1 := mul_le_mul_right (abs_pow_le h1 h2 (n - 1)) (natCast_nonneg n)
      have := mul_le_mul_right m1 (LinearOrderedField.abs_nonneg (a n)); grind) hS'
  refine ⟨f, g, hs, hg, deriv_of_unif (Fn := fun n x => partialSum (fun i => a i * npow x i) n)
    (Gn := fun n x => partialSum (fun i => a i * (natCast i * npow x (i - 1))) n)
    (fun n y _ _ => deriv_poly a n y) (fun n y _ _ => cont_dpoly a n y) hGU
    (fun y h1 h2 => hs y (le_of_lt h1) (le_of_lt h2))⟩

end RealAnalysis

end Minilib
