/-
# Minilib.Basel

**Basel 問題** `Σ 1/n² = π²/6`（Matsuoka 的積分證明）。**本層零公理**（用到完備性），
依賴 `SinPowIntegral`、`Jordan`、`IntegralMVT`。

`h = π/2`、`Iₙ = ∫₀ʰ cos²ⁿ x dx`、`Jₙ = ∫₀ʰ x² cos²ⁿ x dx`：

- `I_succ`：`(2n + 2)Iₙ₊₁ = (2n + 1)Iₙ`（分部積分）。
- `key`：`Iₙ₊₁ = (n+1)(2n+1)Jₙ − (n+1)(2n+2)Jₙ₊₁`（分部積分兩次）。
- 由此 `1/(n+1)² = 2(Jₙ/Iₙ − Jₙ₊₁/Iₙ₊₁)`，伸縮得 `Σ_{k<n} 1/(k+1)² = π²/6 − 2Jₙ/Iₙ`。
- Jordan 不等式 `x ≤ h sin x` 給 `Jₙ ≤ h²(Iₙ − Iₙ₊₁) = h²Iₙ/(2n+2)`，所以 `Jₙ/Iₙ → 0`。
- **`basel`**：`Σ 1/n² = π²/6`。
-/

import Minilib.SinPowIntegral
import Minilib.Jordan
import Minilib.IntegralMVT

set_option autoImplicit false

namespace Minilib

namespace FTC

open LinearOrderedField Ring CommRing Field Real RealAnalysis Integral Trig

theorem deriv_cos_pow (k : Nat) (t : Real) :
    HasDerivAt (fun x => npow (cos x) k) t (natCast k * npow (cos t) (k - 1) * -sin t) :=
  deriv_eq_of (deriv_comp (g := fun y => npow y k) (deriv_cos t) (deriv_npow k (cos t))) (by grind)

theorem cont_cos_pow (k : Nat) (t : Real) : ContinuousAt (fun x => npow (cos x) k) t := continuousAt_of_deriv (deriv_cos_pow k t)

/-- `Iₙ = ∫₀ʰ cos²ⁿ`。 -/
noncomputable def II (n : Nat) : Real := integral (fun x => npow (cos x) (n + n)) 0 halfPi

/-- `Jₙ = ∫₀ʰ x² cos²ⁿ`。 -/
noncomputable def JJ (n : Nat) : Real := integral (fun x => x * x * npow (cos x) (n + n)) 0 halfPi

theorem npow_zero_s (k : Nat) : npow (0 : Real) (k + 1) = 0 := by show npow (0 : Real) k * 0 = 0; rw [mul_zero]

theorem cos_pow_succ (x : Real) (k : Nat) : npow (cos x) (k + 1) = npow (cos x) k * cos x := rfl

theorem halfPi_nonneg : 0 ≤ halfPi := le_of_lt halfPi_pos

theorem cS (t : Real) : ContinuousAt sin t := continuousAt_of_deriv (deriv_sin t)

theorem cC (t : Real) : ContinuousAt cos t := continuousAt_of_deriv (deriv_cos t)

/-- **`(2n + 2)Iₙ₊₁ = (2n + 1)Iₙ`**。 -/
theorem I_succ (n : Nat) : (natCast (n + n) + 1 + 1) * II (n + 1) = (natCast (n + n) + 1) * II n := by
  have hbp := integral_by_parts (u := fun x => npow (cos x) (n + n + 1)) (v := sin)
    (u' := fun x => natCast (n + n + 1) * npow (cos x) (n + n + 1 - 1) * -sin x) (v' := cos) halfPi_nonneg
    (deriv_cos_pow _) deriv_sin
    (fun t _ _ => continuousAt_mul (continuousAt_mul (continuousAt_const _ t) (cont_cos_pow _ t))
      (continuousAt_of_deriv (deriv_neg (deriv_sin t))))
    (fun t _ _ => cC t)
  have e1 : (fun x => npow (cos x) (n + n + 1) * cos x) = fun x => npow (cos x) ((n + 1) + (n + 1)) := funext fun x => by
    rw [show (n + 1) + (n + 1) = (n + n + 1) + 1 by omega]; rfl
  have e2 : (fun x => natCast (n + n + 1) * npow (cos x) (n + n + 1 - 1) * -sin x * sin x)
      = fun x => (-(natCast (n + n) + 1)) * npow (cos x) (n + n) + (natCast (n + n) + 1) * npow (cos x) ((n + 1) + (n + 1)) :=
    funext fun x => by
      rw [show n + n + 1 - 1 = n + n by omega, show (n + 1) + (n + 1) = (n + n) + 1 + 1 by omega]
      have := sin_sq_add_cos_sq x
      show (natCast (n + n) + 1) * npow (cos x) (n + n) * -sin x * sin x
        = -(natCast (n + n) + 1) * npow (cos x) (n + n) + (natCast (n + n) + 1) * (npow (cos x) (n + n) * cos x * cos x)
      grind
  have cp : ∀ k, ContinuousOn (fun x => npow (cos x) k) 0 halfPi := fun k t _ _ => cont_cos_pow k t
  rw [e1, e2, integral_add halfPi_nonneg (continuousOn_const_mul _ (cp _)) (continuousOn_const_mul _ (cp _)),
    integral_const_mul _ halfPi_nonneg (cp _), integral_const_mul _ halfPi_nonneg (cp _), cos_halfPi, npow_zero_s,
    sin_zero] at hbp
  unfold II
  grind

/-- `K = ∫₀ʰ sin x · cos²ⁿ⁺¹ x · x dx`。 -/
noncomputable def KK (n : Nat) : Real := integral (fun x => sin x * npow (cos x) (n + n + 1) * x) 0 halfPi

theorem cK (n : Nat) : ContinuousOn (fun x => sin x * npow (cos x) (n + n + 1) * x) 0 halfPi := fun t _ _ =>
  continuousAt_mul (continuousAt_mul (cS t) (cont_cos_pow _ t)) (continuousAt_id t)

theorem cJ (k : Nat) : ContinuousOn (fun x => x * x * npow (cos x) k) 0 halfPi := fun t _ _ =>
  continuousAt_mul (continuousAt_mul (continuousAt_id t) (continuousAt_id t)) (cont_cos_pow _ t)

/-- 第一次分部積分：`Iₙ₊₁ = (2n + 2)·K`。 -/
theorem I_K (n : Nat) : II (n + 1) = (natCast (n + n) + 1 + 1) * KK n := by
  have hbp := integral_by_parts (u := fun x => npow (cos x) (n + n + 1 + 1)) (v := fun x => x)
    (u' := fun x => natCast (n + n + 1 + 1) * npow (cos x) (n + n + 1 + 1 - 1) * -sin x) (v' := fun _ => 1) halfPi_nonneg
    (deriv_cos_pow _) deriv_id
    (fun t _ _ => continuousAt_mul (continuousAt_mul (continuousAt_const _ t) (cont_cos_pow _ t))
      (continuousAt_of_deriv (deriv_neg (deriv_sin t))))
    (fun t _ _ => continuousAt_const _ t)
  have e1 : (fun x => npow (cos x) (n + n + 1 + 1) * 1) = fun x => npow (cos x) ((n + 1) + (n + 1)) := funext fun x => by
    rw [mul_one, show (n + 1) + (n + 1) = n + n + 1 + 1 by omega]
  have e2 : (fun x => natCast (n + n + 1 + 1) * npow (cos x) (n + n + 1 + 1 - 1) * -sin x * x)
      = fun x => (-(natCast (n + n) + 1 + 1)) * (sin x * npow (cos x) (n + n + 1) * x) := funext fun x => by
    rw [show n + n + 1 + 1 - 1 = n + n + 1 by omega]
    show (natCast (n + n) + 1 + 1) * _ * -sin x * x = _; grind
  rw [e1, e2, integral_const_mul _ halfPi_nonneg (cK n), cos_halfPi, npow_zero_s] at hbp
  unfold II KK; grind

/-- 第二次分部積分：`2K = (2n + 1)Jₙ − (2n + 2)Jₙ₊₁`。 -/
theorem K_J (n : Nat) : (1 + 1) * KK n = (natCast (n + n) + 1) * JJ n - (natCast (n + n) + 1 + 1) * JJ (n + 1) := by
  have hbp := integral_by_parts (u := fun x => sin x * npow (cos x) (n + n + 1)) (v := fun x => x * x)
    (u' := fun x => cos x * npow (cos x) (n + n + 1) + sin x * (natCast (n + n + 1) * npow (cos x) (n + n + 1 - 1) * -sin x))
    (v' := fun x => 1 * x + x * 1) halfPi_nonneg
    (fun t => deriv_mul (deriv_sin t) (deriv_cos_pow _ t)) (fun t => deriv_mul (deriv_id t) (deriv_id t))
    (fun t _ _ => continuousAt_add (continuousAt_mul (cC t) (cont_cos_pow _ t))
      (continuousAt_mul (cS t) (continuousAt_mul (continuousAt_mul (continuousAt_const _ t) (cont_cos_pow _ t))
        (continuousAt_of_deriv (deriv_neg (deriv_sin t))))))
    (fun t _ _ => continuousAt_add (continuousAt_mul (continuousAt_const _ t) (continuousAt_id t))
      (continuousAt_mul (continuousAt_id t) (continuousAt_const _ t)))
  have e1 : (fun x => sin x * npow (cos x) (n + n + 1) * (1 * x + x * 1))
      = fun x => (1 + 1) * (sin x * npow (cos x) (n + n + 1) * x) := funext fun x => by grind
  have e2 : (fun x => (cos x * npow (cos x) (n + n + 1) + sin x * (natCast (n + n + 1) * npow (cos x) (n + n + 1 - 1) * -sin x))
        * (x * x))
      = fun x => (fun x => (-(natCast (n + n) + 1)) * (x * x * npow (cos x) (n + n))) x
          + (fun x => (natCast (n + n) + 1 + 1) * (x * x * npow (cos x) ((n + 1) + (n + 1)))) x := funext fun x => by
    rw [show n + n + 1 - 1 = n + n by omega, show (n + 1) + (n + 1) = n + n + 1 + 1 by omega]
    have := sin_sq_add_cos_sq x
    show (cos x * (npow (cos x) (n + n) * cos x) + sin x * ((natCast (n + n) + 1) * npow (cos x) (n + n) * -sin x)) * (x * x)
      = -(natCast (n + n) + 1) * (x * x * npow (cos x) (n + n))
        + (natCast (n + n) + 1 + 1) * (x * x * (npow (cos x) (n + n) * cos x * cos x))
    grind
  rw [e1, e2, integral_const_mul _ halfPi_nonneg (cK n),
    integral_add halfPi_nonneg (continuousOn_const_mul _ (cJ _)) (continuousOn_const_mul _ (cJ _)),
    integral_const_mul _ halfPi_nonneg (cJ _), integral_const_mul _ halfPi_nonneg (cJ _), cos_halfPi, npow_zero_s,
    sin_zero] at hbp
  unfold KK JJ; grind

theorem II_zero : II 0 = halfPi := by
  unfold II; rw [show (fun x => npow (cos x) (0 + 0)) = fun _ => (1 : Real) from funext fun x => rfl, integral_const]; grind

theorem II_pos : ∀ n, 0 < II n
  | 0 => by rw [II_zero]; exact halfPi_pos
  | n + 1 => by
    have h := I_succ n; have ih := II_pos n
    have hN := natCast_nonneg (n + n)
    rcases le_total (II (n + 1)) 0 with h' | h'
    · exfalso; have := mul_le_mul_left h' (natCast (n + n) + 1 + 1) (by grind)
      have := mul_pos (show (0 : Real) < natCast (n + n) + 1 by grind) ih; grind
    · rcases em (II (n + 1) = 0) with e | e
      · exfalso; rw [e] at h; have := mul_pos (show (0 : Real) < natCast (n + n) + 1 by grind) ih; grind
      · exact ⟨h', fun e' => e e'.symm⟩

/-- `aₙ = Jₙ/Iₙ`。 -/
noncomputable def aa (n : Nat) : Real := JJ n * inv (II n)

/-- **伸縮**：`1/(n+1)² = 2(aₙ − aₙ₊₁)`。 -/
theorem tele (n : Nat) : inv (natCast (n + 1) * natCast (n + 1)) = (1 + 1) * (aa n - aa (n + 1)) := by
  have hA := II_pos n; have hB := II_pos (n + 1)
  have iA := mul_inv_cancel _ (fun e => hA.2 e.symm); have iB := mul_inv_cancel _ (fun e => hB.2 e.symm)
  have h1 := I_succ n; have h2 := I_K n; have h3 := K_J n
  have hN : (natCast (n + n) : Real) = natCast (n + 1) + natCast (n + 1) - 1 - 1 := by
    rw [natCast_add, natCast_add, natCast_one]; grind
  -- `(N+1)·iB = (N+2)·iA`
  have r1 : (natCast (n + n) + 1) * inv (II (n + 1)) = (natCast (n + n) + 1 + 1) * inv (II n) := by
    have := congrArg (fun t => t * (inv (II n) * inv (II (n + 1)))) h1
    rw [show (natCast (n + n) + 1 + 1) * II (n + 1) * (inv (II n) * inv (II (n + 1)))
        = (natCast (n + n) + 1 + 1) * inv (II n) * (II (n + 1) * inv (II (n + 1))) by grind, iB,
      show (natCast (n + n) + 1) * II n * (inv (II n) * inv (II (n + 1)))
        = (natCast (n + n) + 1) * inv (II (n + 1)) * (II n * inv (II n)) by grind, iA] at this
    grind
  -- `2 = (N+2)²·(Jₙ iA − Jₙ₊₁ iB)`
  have r2 : (1 + 1) = (natCast (n + n) + 1 + 1) * (natCast (n + n) + 1 + 1) * (aa n - aa (n + 1)) := by
    have e : (1 + 1) * II (n + 1) = (natCast (n + n) + 1 + 1) * ((natCast (n + n) + 1) * JJ n - (natCast (n + n) + 1 + 1) * JJ (n + 1)) := by
      rw [h2, ← h3]; grind
    have := congrArg (fun t => t * inv (II (n + 1))) e
    rw [show (1 + 1) * II (n + 1) * inv (II (n + 1)) = (1 + 1) * (II (n + 1) * inv (II (n + 1))) by grind, iB] at this
    unfold aa
    have r1' := congrArg (fun t => (natCast (n + n) + 1 + 1) * JJ n * t) r1
    grind
  -- `(N + 2) = 2(n + 1)`
  have hq : (0 : Real) < natCast (n + 1) * natCast (n + 1) := mul_pos (natCast_pos _ (by omega)) (natCast_pos _ (by omega))
  have iq := mul_inv_cancel _ (fun e => hq.2 e.symm)
  have hN2 : natCast (n + n) + 1 + 1 = (1 + 1) * (natCast (n + 1) : Real) := by rw [hN]; grind
  rw [hN2] at r2
  -- `(1+1)·D·(n+1)² = 1`
  have : (1 + 1) * (aa n - aa (n + 1)) * (natCast (n + 1) * natCast (n + 1)) = 1 := by
    have : (1 + 1) * ((1 + 1) * (aa n - aa (n + 1)) * (natCast (n + 1) * natCast (n + 1))) = (1 + 1) * 1 := by grind
    grind
  calc inv (natCast (n + 1) * natCast (n + 1))
      = inv (natCast (n + 1) * natCast (n + 1)) * ((1 + 1) * (aa n - aa (n + 1)) * (natCast (n + 1) * natCast (n + 1))) := by
        rw [this, mul_one]
    _ = (1 + 1) * (aa n - aa (n + 1)) * ((natCast (n + 1) * natCast (n + 1)) * inv (natCast (n + 1) * natCast (n + 1))) := by grind
    _ = _ := by rw [iq, mul_one]

theorem partial_eq : ∀ n, Series.partialSum (fun k => inv (natCast (k + 1) * natCast (k + 1))) n = (1 + 1) * (aa 0 - aa n)
  | 0 => by show (0 : Real) = _; grind
  | n + 1 => by
    show Series.partialSum _ n + inv (natCast (n + 1) * natCast (n + 1)) = _
    rw [partial_eq n, tele n]; grind

theorem npow_even (t : Real) : ∀ n : Nat, npow t (n + n) = npow t n * npow t n
  | 0 => by show (1 : Real) = 1 * 1; grind
  | n + 1 => by
    rw [show n + 1 + (n + 1) = n + n + 1 + 1 by omega]
    show npow t (n + n) * t * t = npow t n * t * (npow t n * t)
    rw [npow_even t n]; grind

theorem aa_zero : aa 0 = halfPi * halfPi * inv (1 + 1 + 1) := by
  have hh := halfPi_pos
  have ih := mul_inv_cancel halfPi (fun e => hh.2 e.symm)
  have hJ : JJ 0 = halfPi * halfPi * halfPi * inv (1 + 1 + 1) := by
    unfold JJ
    rw [show (fun x => x * x * npow (cos x) (0 + 0)) = fun x => npow x 2 from funext fun x => by
      show x * x * 1 = 1 * x * x; grind, integral_npow halfPi_nonneg 2]
    show (1 * halfPi * halfPi * halfPi - 1 * 0 * 0 * 0) * inv (natCast 2 + 1) = _
    rw [show (natCast 2 : Real) + 1 = 1 + 1 + 1 by
      show natCast 1 + 1 + 1 = (1 : Real) + 1 + 1; rw [natCast_one]]
    grind
  unfold aa; rw [hJ, II_zero]
  rw [show halfPi * halfPi * halfPi * inv (1 + 1 + 1) * inv halfPi
    = halfPi * halfPi * inv (1 + 1 + 1) * (halfPi * inv halfPi) by grind, ih, mul_one]

theorem aa_bound (n : Nat) : 0 ≤ aa n ∧ aa n * (natCast (n + n) + 1 + 1) ≤ halfPi * halfPi := by
  have hA := II_pos n
  have iA := mul_inv_cancel _ (fun e => hA.2 e.symm)
  have cp : ∀ k, ContinuousOn (fun x => npow (cos x) k) 0 halfPi := fun k t _ _ => cont_cos_pow k t
  have hJ0 : 0 ≤ JJ n := by
    have := integral_mono halfPi_nonneg (fun x _ _ => continuousAt_const 0 x) (cJ (n + n))
      (fun x _ _ => by rw [npow_even]; exact mul_nonneg (sq_nonneg x) (sq_nonneg _))
    rw [integral_const] at this; unfold JJ; grind
  -- `Jₙ ≤ h²(Iₙ − Iₙ₊₁)`
  have hJle : JJ n ≤ halfPi * halfPi * (II n - II (n + 1)) := by
    have e : (fun x => halfPi * halfPi * (sin x * sin x * npow (cos x) (n + n)))
        = fun x => (halfPi * halfPi) * (fun x => npow (cos x) (n + n)) x + (-(halfPi * halfPi)) * (fun x => npow (cos x) ((n + 1) + (n + 1))) x :=
      funext fun x => by
        rw [show (n + 1) + (n + 1) = n + n + 1 + 1 by omega]
        have := sin_sq_add_cos_sq x
        show _ = halfPi * halfPi * npow (cos x) (n + n) + -(halfPi * halfPi) * (npow (cos x) (n + n) * cos x * cos x); grind
    have hm := integral_mono (f := fun x => x * x * npow (cos x) (n + n))
      (g := fun x => halfPi * halfPi * (sin x * sin x * npow (cos x) (n + n))) halfPi_nonneg (cJ (n + n))
      (fun t _ _ => continuousAt_mul (continuousAt_const _ t) (continuousAt_mul (continuousAt_mul (cS t) (cS t)) (cont_cos_pow _ t)))
      (fun x h0 h1 => by
        have j := jordan h0 h1
        have s0 : 0 ≤ npow (cos x) (n + n) := by rw [npow_even]; exact sq_nonneg _
        have sq := mul_le_mul_right j h0
        have sq2 := mul_le_mul_left j (halfPi * sin x) (le_trans _ _ _ h0 j)
        have := mul_le_mul_right (le_trans _ _ _ sq sq2) s0
        show x * x * npow (cos x) (n + n) ≤ halfPi * halfPi * (sin x * sin x * npow (cos x) (n + n))
        grind)
    rw [e, integral_add halfPi_nonneg (continuousOn_const_mul _ (cp _)) (continuousOn_const_mul _ (cp _)),
      integral_const_mul _ halfPi_nonneg (cp _), integral_const_mul _ halfPi_nonneg (cp _)] at hm
    unfold JJ II; grind
  have h1 := I_succ n
  -- `(Iₙ − Iₙ₊₁)(N + 2) = Iₙ`
  have hdiff : (II n - II (n + 1)) * (natCast (n + n) + 1 + 1) = II n := by grind
  constructor
  · unfold aa; exact mul_nonneg hJ0 (le_of_lt (inv_pos hA))
  · unfold aa
    have hN := natCast_nonneg (n + n)
    have m := mul_le_mul_right hJle (show (0 : Real) ≤ (natCast (n + n) + 1 + 1) * inv (II n) by
      exact mul_nonneg (by grind) (le_of_lt (inv_pos hA)))
    rw [show halfPi * halfPi * (II n - II (n + 1)) * ((natCast (n + n) + 1 + 1) * inv (II n))
      = halfPi * halfPi * ((II n - II (n + 1)) * (natCast (n + n) + 1 + 1)) * inv (II n) by grind, hdiff,
      show halfPi * halfPi * II n * inv (II n) = halfPi * halfPi * (II n * inv (II n)) by grind, iA, mul_one] at m
    grind

/-- **Basel 問題**：`Σ_{k≥1} 1/k² = π²/6`。 -/
theorem basel : Series.HasSum (fun k => inv (natCast (k + 1) * natCast (k + 1))) (pi * pi * inv (1 + 1 + 1 + 1 + 1 + 1)) := by
  have hpi : pi * pi * inv (1 + 1 + 1 + 1 + 1 + 1) = (1 + 1) * aa 0 := by
    rw [aa_zero]
    have i3 := mul_inv_cancel (1 + 1 + 1 : Real) (fun e => (show (0 : Real) < 1 + 1 + 1 by grind).2 e.symm)
    have i6 := mul_inv_cancel (1 + 1 + 1 + 1 + 1 + 1 : Real) (fun e => (show (0 : Real) < 1 + 1 + 1 + 1 + 1 + 1 by grind).2 e.symm)
    unfold pi
    -- `inv 6 = inv 3 · inv 2`
    have : inv (1 + 1 + 1 + 1 + 1 + 1 : Real) * (1 + 1) = inv (1 + 1 + 1) := by
      calc inv (1 + 1 + 1 + 1 + 1 + 1 : Real) * (1 + 1)
          = inv (1 + 1 + 1 + 1 + 1 + 1 : Real) * (1 + 1) * ((1 + 1 + 1) * inv (1 + 1 + 1)) := by rw [i3, mul_one]
        _ = ((1 + 1 + 1 + 1 + 1 + 1) * inv (1 + 1 + 1 + 1 + 1 + 1 : Real)) * inv (1 + 1 + 1) := by grind
        _ = _ := by rw [i6, one_mul]
    grind
  rw [hpi]
  intro ε hε
  obtain ⟨N, hN⟩ := archimedean (halfPi * halfPi * inv ε)
  refine ⟨N, fun n hn => ?_⟩
  rw [partial_eq, show (1 + 1) * (aa 0 - aa n) - (1 + 1) * aa 0 = -((1 + 1) * aa n) by grind, abs_neg]
  obtain ⟨b0, b1⟩ := aa_bound n
  rw [abs_of_nonneg (by grind)]
  have ie := mul_inv_cancel ε (fun e => hε.2 e.symm)
  have hnn : (natCast (n + n) : Real) = natCast n + natCast n := natCast_add n n
  have hNn := natCast_le_natCast hn
  have m := mul_lt_mul_left hN hε
  rw [show ε * (halfPi * halfPi * inv ε) = halfPi * halfPi * (ε * inv ε) by grind, ie, mul_one] at m
  -- `2aₙ(n+1) ≤ h² < ε·N ≤ ε(n + 1)`
  have b1' : (1 + 1) * aa n * (natCast n + 1) ≤ halfPi * halfPi := by rw [hnn] at b1; grind
  have := natCast_nonneg n
  generalize (natCast n : Real) = A at *
  generalize (natCast N : Real) = B at *
  rcases le_total ε ((1 + 1) * aa n) with h | h
  · exfalso
    have m2 := mul_le_mul_right h (show (0 : Real) ≤ A + 1 by grind)
    have m3 := mul_le_mul_left hNn ε (le_of_lt hε)
    grind
  · rcases em ((1 + 1) * aa n = ε) with e | e
    · exfalso
      have m2 := mul_le_mul_right (le_of_eq e.symm) (show (0 : Real) ≤ A + 1 by grind)
      have m3 := mul_le_mul_left hNn ε (le_of_lt hε)
      grind
    · exact ⟨h, e⟩

end FTC

end Minilib
