/-
# Minilib.Leibniz

**Leibniz 級數** `π/4 = 1 − 1/3 + 1/5 − 1/7 + ⋯`。**本層零公理**（用到完備性），依賴 `Polar`、`IntegralMVT`、`Green`。

- `qpi = π/4`：`sin(π/4) = cos(π/4)`；`tanR = sin/cos`，**`(tan x)' = 1/cos² x`**。
- `integral_subst_local`：局部的變數變換（原函數 `∫_c^y f` 只需在 `y > c` 可微）。
- **`integral_arctan_one`**：`∫₀¹ dt/(1 + t²) = π/4`（代換 `t = tan x`）。
- **`leibniz_error`**：`|π/4 − Σ_{k<n} (−1)ᵏ/(2k + 1)| ≤ 1/(2n + 1)`（幾何級數的餘項）；**`leibniz`**：收斂到 `π/4`。
-/

import Minilib.Polar
import Minilib.IntegralMVT
import Minilib.Green
import Minilib.IntegralAbs

set_option autoImplicit false

namespace Minilib

namespace Trig

open LinearOrderedField Ring CommRing Field Real RealAnalysis Integral Series FTC

/-- `π/4`。 -/
noncomputable def qpi : Real := halfPi * inv (1 + 1)

theorem two_inv : inv ((1 : Real) + 1) + inv (1 + 1) = 1 := by
  have := mul_inv_cancel ((1 : Real) + 1) (fun e => (show (0 : Real) < 1 + 1 by grind).2 e.symm); grind

theorem qpi_pos : 0 < qpi := mul_pos halfPi_pos (inv_pos (by grind))

theorem qpi_add : qpi + qpi = halfPi := by
  unfold qpi; have := two_inv
  rw [show halfPi * inv (1 + 1) + halfPi * inv (1 + 1) = halfPi * (inv (1 + 1) + inv (1 + 1)) by grind, this, mul_one]

theorem qpi_lt : qpi < halfPi := by have := qpi_add; have := qpi_pos; grind

theorem cos_qpi_pos : 0 < cos qpi := cos_pos_of_lt_halfPi (le_of_lt qpi_pos) qpi_lt

/-- `sin(π/4) = cos(π/4)`。 -/
theorem sin_qpi : sin qpi = cos qpi := by
  have h := (sin_add_cos_add qpi qpi).2
  rw [qpi_add, cos_halfPi] at h
  have hs := sin_nonneg_of_le_pi (le_of_lt qpi_pos) (by have := qpi_lt; have := halfPi_pos; unfold pi; grind)
  have hc := cos_qpi_pos
  have hf : (sin qpi - cos qpi) * (sin qpi + cos qpi) = 0 := by grind
  rcases mul_eq_zero _ _ hf with e | e
  · grind
  · grind

/-- `tan = sin/cos`。 -/
noncomputable def tanR (x : Real) : Real := sin x / cos x

theorem tan_qpi : tanR qpi = 1 := by
  unfold tanR; rw [sin_qpi]; exact div_self _ (fun e => cos_qpi_pos.2 e.symm)

theorem tan_zero : tanR 0 = 0 := by unfold tanR; rw [sin_zero]; show 0 * inv (cos 0) = 0; rw [zero_mul]

/-- **`(tan x)' = 1/cos² x`**。 -/
theorem deriv_tan {x : Real} (hx : cos x ≠ 0) : HasDerivAt tanR x (inv (cos x) * inv (cos x)) := by
  refine deriv_eq_of (deriv_div (deriv_sin x) (deriv_cos x) hx) ?_
  have := sin_sq_add_cos_sq x
  rw [show cos x * cos x - sin x * -sin x = 1 by grind, one_mul]

/-- `1/(1 + u²)`。 -/
noncomputable def atanD (u : Real) : Real := inv (1 + u * u)

theorem one_add_sq_pos (u : Real) : 0 < 1 + u * u := by have := sq_nonneg u; grind

theorem atanD_cont (u : Real) : ContinuousAt atanD u :=
  continuousAt_of_deriv (deriv_inv (deriv_add (deriv_const 1 u) (deriv_mul (deriv_id u) (deriv_id u)))
    (fun e => (one_add_sq_pos u).2 e.symm))

theorem atanD_le_one (u : Real) : atanD u ≤ 1 := by
  have h := one_add_sq_pos u
  have i := mul_inv_cancel _ (fun e => h.2 e.symm)
  have hi := inv_pos h
  have := mul_le_mul_right (show 1 ≤ 1 + u * u by have := sq_nonneg u; grind) (le_of_lt hi)
  unfold atanD; grind

theorem atanD_nonneg (u : Real) : 0 ≤ atanD u := le_of_lt (inv_pos (one_add_sq_pos u))

/-- `1/(1 + tan²) · 1/cos² = 1`。 -/
theorem atanD_tan {x : Real} (hx : cos x ≠ 0) : atanD (tanR x) * (inv (cos x) * inv (cos x)) = 1 := by
  have ic := mul_inv_cancel (cos x) hx
  have hs := sin_sq_add_cos_sq x
  have e1 : (1 + tanR x * tanR x) * (cos x * cos x) = 1 := by
    unfold tanR; show (1 + sin x * inv (cos x) * (sin x * inv (cos x))) * _ = _; grind
  have hp := one_add_sq_pos (tanR x)
  have i2 := mul_inv_cancel _ (fun e => hp.2 e.symm)
  unfold atanD
  have : inv (1 + tanR x * tanR x) = cos x * cos x := by
    calc inv (1 + tanR x * tanR x) = inv (1 + tanR x * tanR x) * ((1 + tanR x * tanR x) * (cos x * cos x)) := by
          rw [e1, mul_one]
      _ = ((1 + tanR x * tanR x) * inv (1 + tanR x * tanR x)) * (cos x * cos x) := by grind
      _ = cos x * cos x := by rw [i2, one_mul]
  rw [this]; grind

/-- **局部的變數變換**。 -/
theorem integral_subst_local {f g g' : Real → Real} (hf : ∀ x, ContinuousAt f x) {a b c : Real} (hab : a ≤ b)
    (hg : ∀ x, a ≤ x → x ≤ b → HasDerivAt g x (g' x)) (hgc : ∀ x, a ≤ x → x ≤ b → c < g x)
    (hcont : ContinuousOn (fun x => f (g x) * g' x) a b) :
    integral (fun x => f (g x) * g' x) a b = integral f c (g b) - integral f c (g a) := by
  have hF : ∀ y, c < y → HasDerivAt (fun y => integral f c y) y (f y) := fun y hy =>
    ftc1 (b := y + 1) (fun x _ _ => hf x) hy (by grind)
  have hd : ∀ x, a ≤ x → x ≤ b → HasDerivAt (fun x => integral f c (g x)) x (f (g x) * g' x) := fun x h1 h2 =>
    deriv_comp (g := fun y => integral f c y) (hg x h1 h2) (hF _ (hgc x h1 h2))
  exact ftc2 (F := fun x => integral f c (g x)) hab (fun x h1 h2 => continuousAt_of_deriv (hd x h1 h2))
    (fun x h1 h2 => hd x (le_of_lt h1) (le_of_lt h2)) hcont

/-- **`∫₀¹ dt/(1 + t²) = π/4`**。 -/
theorem integral_arctan_one : integral atanD 0 1 = qpi := by
  have hq := le_of_lt qpi_pos
  have hcos : ∀ x, 0 ≤ x → x ≤ qpi → 0 < cos x := fun x h0 h1 =>
    cos_pos_of_lt_halfPi h0 (lt_of_le_of_lt h1 qpi_lt)
  have hsin : ∀ x, 0 ≤ x → x ≤ qpi → 0 ≤ sin x := fun x h0 h1 =>
    sin_nonneg_of_le_pi h0 (by have := qpi_lt; have := halfPi_pos; unfold pi; grind)
  have hsub := integral_subst_local (f := atanD) (g := tanR) (g' := fun x => inv (cos x) * inv (cos x)) (c := -1)
    atanD_cont hq (fun x h0 h1 => deriv_tan (fun e => (hcos x h0 h1).2 e.symm))
    (fun x h0 h1 => by
      have := hcos x h0 h1; have := hsin x h0 h1
      have : 0 ≤ tanR x := by unfold tanR; show 0 ≤ sin x * inv (cos x); exact mul_nonneg (hsin x h0 h1) (le_of_lt (inv_pos (hcos x h0 h1)))
      grind)
    (fun x h0 h1 => continuousAt_mul (continuousAt_comp (continuousAt_of_deriv (deriv_tan (fun e => (hcos x h0 h1).2 e.symm)))
      (atanD_cont _)) (continuousAt_mul
        (continuousAt_of_deriv (deriv_inv (deriv_cos x) (fun e => (hcos x h0 h1).2 e.symm)))
        (continuousAt_of_deriv (deriv_inv (deriv_cos x) (fun e => (hcos x h0 h1).2 e.symm)))))
  rw [integral_congr hq (g := fun _ => (1 : Real)) (fun x h0 h1 => atanD_tan (fun e => (hcos x h0 h1).2 e.symm)),
    integral_const, tan_qpi, tan_zero,
    integral_add_interval (show (-1 : Real) ≤ 0 by grind) (show (0 : Real) ≤ 1 by grind) (fun x _ _ => atanD_cont x)] at hsub
  grind

/-! ## Leibniz 級數 -/

theorem npow_neg_sq (t : Real) : ∀ k : Nat, npow (-(t * t)) k = npow (-1) k * npow t (k + k)
  | 0 => by show (1 : Real) = 1 * 1; grind
  | k + 1 => by
    show npow (-(t * t)) k * -(t * t) = npow (-1) k * -1 * npow t (k + 1 + (k + 1))
    rw [npow_neg_sq t k, show k + 1 + (k + 1) = (k + k) + 1 + 1 by omega]
    show _ = npow (-1) k * -1 * (npow t (k + k) * t * t); grind

theorem npow_one_real : ∀ n : Nat, npow (1 : Real) n = 1
  | 0 => rfl
  | n + 1 => by show npow (1 : Real) n * 1 = 1; rw [npow_one_real n, mul_one]

theorem npow_zero_succ (n : Nat) : npow (0 : Real) (n + 1) = 0 := by show npow (0 : Real) n * 0 = 0; rw [mul_zero]

theorem cont_npow (n : Nat) (x : Real) : ContinuousAt (fun t => npow t n) x := continuousAt_of_deriv (deriv_npow n x)

theorem cont_neg_sq_pow (k : Nat) (x : Real) : ContinuousAt (fun t => npow (-(t * t)) k) x :=
  continuousAt_comp (f := fun t => -(t * t)) (g := fun y => npow y k)
    (continuousAt_of_deriv (deriv_neg (deriv_mul (deriv_id x) (deriv_id x)))) (cont_npow k _)

/-- `∫₀¹ (−t²)ᵏ dt = (−1)ᵏ/(2k + 1)`。 -/
theorem integral_neg_sq_pow (k : Nat) :
    integral (fun t => npow (-(t * t)) k) 0 1 = npow (-1) k * inv (natCast (k + k) + 1) := by
  have h01 : (0 : Real) ≤ 1 := le_of_lt zero_lt_one
  rw [show (fun t : Real => npow (-(t * t)) k) = fun t : Real => npow (-1) k * (fun t : Real => npow t (k + k)) t from
      funext fun t => npow_neg_sq t k,
    integral_const_mul _ h01 (fun x _ _ => cont_npow _ x), integral_npow h01, npow_one_real, npow_zero_succ]
  grind

/-- 有限和的積分。 -/
theorem integral_partialSum (n : Nat) :
    integral (fun t => partialSum (fun k => npow (-(t * t)) k) n) 0 1
      = partialSum (fun k => npow (-1) k * inv (natCast (k + k) + 1)) n := by
  have h01 : (0 : Real) ≤ 1 := le_of_lt zero_lt_one
  have cs : ∀ m x, ContinuousAt (fun t => partialSum (fun k => npow (-(t * t)) k) m) x := by
    intro m x; induction m with
    | zero => exact continuousAt_const 0 x
    | succ m ih => exact continuousAt_add ih (cont_neg_sq_pow m x)
  induction n with
  | zero => show integral (fun _ => (0 : Real)) 0 1 = 0; rw [integral_const]; grind
  | succ n ih =>
    show integral (fun t => partialSum (fun k => npow (-(t * t)) k) n + npow (-(t * t)) n) 0 1 = _
    rw [integral_add h01 (fun x _ _ => cs n x) (fun x _ _ => cont_neg_sq_pow n x), ih, integral_neg_sq_pow]; rfl

theorem cont_partialSum (m : Nat) (x : Real) :
    ContinuousAt (fun t => partialSum (fun k => npow (-(t * t)) k) m) x := by
  induction m with
  | zero => exact continuousAt_const 0 x
  | succ m ih => exact continuousAt_add ih (cont_neg_sq_pow m x)

theorem abs_npow_neg_one : ∀ n : Nat, abs (npow (-1 : Real) n) = 1
  | 0 => abs_of_nonneg (le_of_lt zero_lt_one)
  | n + 1 => by
    show abs (npow (-1 : Real) n * -1) = 1
    rw [LinearOrderedField.abs_mul, abs_npow_neg_one n, abs_neg, abs_of_nonneg (le_of_lt zero_lt_one), one_mul]

theorem npow_add_real (t : Real) (m : Nat) : ∀ k : Nat, npow t (m + k) = npow t m * npow t k
  | 0 => by show npow t m = npow t m * 1; rw [mul_one]
  | k + 1 => by show npow t (m + k) * t = npow t m * (npow t k * t); rw [npow_add_real t m k]; grind

theorem npow_even_nonneg (t : Real) (n : Nat) : 0 ≤ npow t (n + n) := by
  rw [npow_add_real]; exact sq_nonneg _

/-- **Leibniz 級數的誤差**：`|π/4 − Σ_{k<n} (−1)ᵏ/(2k + 1)| ≤ 1/(2n + 1)`。 -/
theorem leibniz_error (n : Nat) :
    abs (qpi - partialSum (fun k => npow (-1) k * inv (natCast (k + k) + 1)) n) ≤ inv (natCast (n + n) + 1) := by
  have h01 : (0 : Real) ≤ 1 := le_of_lt zero_lt_one
  -- `1/(1 + t²) = Σ_{k<n} (−t²)ᵏ + (−t²)ⁿ/(1 + t²)`
  have split : ∀ t, atanD t = partialSum (fun k => npow (-(t * t)) k) n + npow (-(t * t)) n * atanD t := fun t => by
    have g := partialSum_geom (-(t * t)) n
    have hp := one_add_sq_pos t
    have i := mul_inv_cancel _ (fun e => hp.2 e.symm)
    unfold atanD
    have e : 1 - -(t * t) = 1 + t * t := by grind
    rw [e] at g
    calc inv (1 + t * t) = (partialSum (fun k => npow (-(t * t)) k) n * (1 + t * t) + npow (-(t * t)) n) * inv (1 + t * t) := by
          rw [show partialSum (fun k => npow (-(t * t)) k) n * (1 + t * t) + npow (-(t * t)) n = 1 by grind, one_mul]
      _ = partialSum (fun k => npow (-(t * t)) k) n * ((1 + t * t) * inv (1 + t * t)) + npow (-(t * t)) n * inv (1 + t * t) := by
          grind
      _ = _ := by rw [i, mul_one]
  have cs := cont_partialSum n
  have cr : ∀ x, ContinuousAt (fun t => npow (-(t * t)) n * atanD t) x := fun x =>
    continuousAt_mul (cont_neg_sq_pow n x) (atanD_cont x)
  have hI := integral_congr h01 (f := atanD)
    (g := fun t => partialSum (fun k => npow (-(t * t)) k) n + npow (-(t * t)) n * atanD t) (fun t _ _ => split t)
  rw [integral_arctan_one, integral_add h01 (fun x _ _ => cs x) (fun x _ _ => cr x), integral_partialSum] at hI
  rw [hI, show partialSum (fun k => npow (-1) k * inv (natCast (k + k) + 1)) n
      + integral (fun t => npow (-(t * t)) n * atanD t) 0 1 - partialSum (fun k => npow (-1) k * inv (natCast (k + k) + 1)) n
      = integral (fun t => npow (-(t * t)) n * atanD t) 0 1 by grind]
  have hb : ∀ t, 0 ≤ t → t ≤ 1 → abs (npow (-(t * t)) n * atanD t) ≤ npow t (n + n) := fun t _ _ => by
    rw [npow_neg_sq, LinearOrderedField.abs_mul, LinearOrderedField.abs_mul, abs_npow_neg_one,
      abs_of_nonneg (npow_even_nonneg t n), abs_of_nonneg (atanD_nonneg t)]
    have := mul_le_mul_right (atanD_le_one t) (npow_even_nonneg t n); grind
  have := le_trans _ _ _ (abs_integral_le h01 (fun x _ _ => cr x))
    (integral_mono h01 (continuousOn_abs (fun x _ _ => cr x)) (fun x _ _ => cont_npow _ x) hb)
  rw [integral_npow h01, npow_one_real, npow_zero_succ] at this
  grind

/-- **Leibniz 級數**：`Σ (−1)ᵏ/(2k + 1) → π/4`。 -/
theorem leibniz : SeqTendsTo (fun n => partialSum (fun k => npow (-1) k * inv (natCast (k + k) + 1)) n) qpi := by
  intro ε hε
  obtain ⟨N, hN⟩ := archimedean (inv ε)
  refine ⟨N, fun n hn => ?_⟩
  have he := leibniz_error n
  rw [abs_sub_comm'] at he
  have hpos : 0 < natCast (n + n) + (1 : Real) := by have := natCast_nonneg (n + n); grind
  have i1 := mul_inv_cancel _ (fun e => hpos.2 e.symm)
  have ie := mul_inv_cancel ε (fun e => hε.2 e.symm)
  have hge : natCast N ≤ (natCast (n + n) : Real) := by
    have := natCast_add N (n + n - N); rw [show N + (n + n - N) = n + n by omega] at this
    rw [this]; have := natCast_nonneg (n + n - N); grind
  have m1 := mul_lt_mul_left (show inv ε < natCast (n + n) + 1 by grind) hε
  rw [ie] at m1
  rcases le_total ε (inv (natCast (n + n) + 1)) with h | h
  · exfalso
    have := mul_le_mul_right h (le_of_lt hpos)
    rw [show inv (natCast (n + n) + 1) * (natCast (n + n) + 1) = (1 : Real) by grind] at this
    grind
  · rcases em (ε = inv (natCast (n + n) + 1)) with e | e
    · exfalso; rw [e] at m1; grind
    · exact lt_of_le_of_lt he ⟨h, fun e' => e e'.symm⟩

end Trig

end Minilib
