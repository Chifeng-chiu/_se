/-
# Minilib.FourierBessel

**Fourier 係數的 Bessel 不等式**。**本層零公理**（用到完備性），依賴 `FourierOrtho`、`InnerProduct`。

- `CFun`：處處連續的函數；以 `⟨f, g⟩ = ∫₀^{2π} fg` 成為**內積空間**。
- 標準正交系 `e₂ₘ = sin((m+1)x)/√π`、`e₂ₘ₊₁ = cos((m+1)x)/√π`（v1.120 的正交關係＋`∫ cos² = π`）。
- **`fourier_bessel`**：`Σ_{k<n} ⟨f, eₖ⟩² ≤ ∫₀^{2π} f²`。
-/

import Minilib.FourierOrtho
import Minilib.InnerProduct

set_option autoImplicit false

namespace Minilib

namespace FTC

open LinearOrderedField Ring CommRing Field Real RealAnalysis Integral Trig Functional

/-- 處處連續的實函數。 -/
def CFun : Type := {f : Real → Real // ∀ x, ContinuousAt f x}

theorem CFun.ext {f g : CFun} (h : ∀ x, f.1 x = g.1 x) : f = g := Subtype.ext (funext h)

theorem cfun_on (f : CFun) (a b : Real) : ContinuousOn f.1 a b := fun x _ _ => f.2 x

/-- **連續函數構成內積空間**（`⟨f, g⟩ = ∫₀^{2π} fg`）。 -/
noncomputable instance cfunInner : InnerVS CFun where
  add f g := ⟨fun x => f.1 x + g.1 x, fun x => continuousAt_add (f.2 x) (g.2 x)⟩
  zero := ⟨fun _ => 0, fun x => continuousAt_const 0 x⟩
  smul c f := ⟨fun x => c * f.1 x, fun x => continuousAt_const_mul c (f.2 x)⟩
  inner f g := integral (fun x => f.1 x * g.1 x) 0 (pi + pi)
  add_assoc _ _ _ := CFun.ext fun _ => by grind
  add_comm _ _ := CFun.ext fun _ => by grind
  add_zero _ := CFun.ext fun _ => by grind
  inner_comm f g := by congr 1; funext x; exact CommRing.mul_comm _ _
  inner_add_left f g h := by
    show integral (fun x => (f.1 x + g.1 x) * h.1 x) 0 (pi + pi) = _
    rw [show (fun x => (f.1 x + g.1 x) * h.1 x) = fun x => f.1 x * h.1 x + g.1 x * h.1 x from
      funext fun x => by grind]
    exact integral_add two_pi_nonneg (continuousOn_mul (cfun_on f _ _) (cfun_on h _ _))
      (continuousOn_mul (cfun_on g _ _) (cfun_on h _ _))
  inner_smul_left c f g := by
    show integral (fun x => c * f.1 x * g.1 x) 0 (pi + pi) = _
    rw [show (fun x => c * f.1 x * g.1 x) = fun x => c * (f.1 x * g.1 x) from funext fun x => by grind]
    exact integral_const_mul c two_pi_nonneg (continuousOn_mul (cfun_on f _ _) (cfun_on g _ _))
  inner_self_nonneg f := by
    have := integral_mono (f := fun _ => (0 : Real)) (g := fun x => f.1 x * f.1 x) two_pi_nonneg
      (fun x _ _ => continuousAt_const 0 x) (continuousOn_mul (cfun_on f _ _) (cfun_on f _ _))
      (fun x _ _ => sq_nonneg _)
    rw [integral_const, zero_mul] at this; exact this

attribute [local instance] Classical.propDecidable

/-- **`∫₀^{2π} cos²(nx) = π`**（`n ≥ 1`）。 -/
theorem integral_cos_sq_nat {n : Nat} (hn : 0 < n) :
    integral (fun t => cos (natCast n * t) * cos (natCast n * t)) 0 (pi + pi) = pi := by
  have e : (fun t => cos (natCast n * t) * cos (natCast n * t))
      = fun t => 1 * (fun _ => (1 : Real)) t + (-1) * (fun t => sin (natCast n * t) * sin (natCast n * t)) t :=
    funext fun t => by have := sin_sq_add_cos_sq (natCast n * t); grind
  rw [e, integral_lin2 two_pi_nonneg (fun x _ _ => continuousAt_const 1 x)
    (continuousOn_mul (cont_sin_mul _ _ _) (cont_sin_mul _ _ _)), integral_const, integral_sin_sq_nat hn]
  grind

theorem sqrt_pi_pos : 0 < Real.sqrt pi := by
  refine ⟨Real.sqrt_nonneg pi, fun e => ?_⟩
  have := Real.mul_self_sqrt (le_of_lt pi_pos); rw [← e, zero_mul] at this; exact pi_pos.2 this

/-- 三角基底的「形狀」：偶數下標 `sin((m+1)x)`、奇數下標 `cos((m+1)x)`。 -/
noncomputable def trigShape (k : Nat) (x : Real) : Real :=
  if k % 2 = 0 then sin (natCast (k / 2 + 1) * x) else cos (natCast (k / 2 + 1) * x)

theorem trigShape_cont (k : Nat) (x : Real) : ContinuousAt (trigShape k) x := by
  unfold trigShape; split
  · exact continuousAt_of_deriv (deriv_sin_mul _ x)
  · exact continuousAt_of_deriv (deriv_cos_mul _ x)

/-- 標準正交的三角函數系 `eₖ = trigShape k / √π`。 -/
noncomputable def trigBasis (k : Nat) : CFun :=
  ⟨fun x => trigShape k x * inv (Real.sqrt pi), fun x => continuousAt_mul (trigShape_cont k x) (continuousAt_const _ x)⟩

/-- 形狀的正交關係：`∫ trigShape i · trigShape j = π·[i = j]`。 -/
theorem integral_shape (i j : Nat) :
    integral (fun x => trigShape i x * trigShape j x) 0 (pi + pi) = if i = j then pi else 0 := by
  unfold trigShape
  rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;> rcases Nat.mod_two_eq_zero_or_one j with hj | hj
  · simp only [hi, hj, ite_true]
    by_cases h : i = j
    · subst h; rw [ite_eq_left rfl]; exact integral_sin_sq_nat (by omega)
    · rw [ite_eq_right h]; exact integral_sin_sin (fun e => h (by omega))
  · simp only [hi, hj, ite_true, show (1 : Nat) ≠ 0 by decide, ite_false]
    rw [ite_eq_right (fun e => by subst e; omega)]; exact integral_sin_cos _ _
  · simp only [hi, hj, ite_true, show (1 : Nat) ≠ 0 by decide, ite_false]
    rw [ite_eq_right (fun e => by subst e; omega),
      show (fun x => cos (natCast (i / 2 + 1) * x) * sin (natCast (j / 2 + 1) * x))
        = fun x => sin (natCast (j / 2 + 1) * x) * cos (natCast (i / 2 + 1) * x) from funext fun x => CommRing.mul_comm _ _]
    exact integral_sin_cos _ _
  · simp only [hi, hj, show (1 : Nat) ≠ 0 by decide, ite_false]
    by_cases h : i = j
    · subst h; rw [ite_eq_left rfl]; exact integral_cos_sq_nat (by omega)
    · rw [ite_eq_right h]; exact integral_cos_cos (fun e => h (by omega))

/-- **三角函數系是標準正交的**。 -/
theorem trigBasis_orth (i j : Nat) :
    InnerVS.inner (trigBasis i) (trigBasis j) = if i = j then 1 else 0 := by
  show integral (fun x => trigShape i x * inv (Real.sqrt pi) * (trigShape j x * inv (Real.sqrt pi))) 0 (pi + pi) = _
  have hs := sqrt_pi_pos
  have ss := Real.mul_self_sqrt (le_of_lt pi_pos)
  rw [show (fun x => trigShape i x * inv (Real.sqrt pi) * (trigShape j x * inv (Real.sqrt pi)))
      = fun x => (inv (Real.sqrt pi) * inv (Real.sqrt pi)) * (trigShape i x * trigShape j x) from
    funext fun x => by grind,
    integral_const_mul _ two_pi_nonneg (continuousOn_mul (fun x _ _ => trigShape_cont i x) (fun x _ _ => trigShape_cont j x)),
    integral_shape]
  have key : inv (Real.sqrt pi) * inv (Real.sqrt pi) * pi = 1 := by
    generalize Real.sqrt pi = s at hs ss ⊢
    rw [← ss]
    have i1 := mul_inv_cancel s (fun e => hs.2 e.symm)
    calc inv s * inv s * (s * s) = (s * inv s) * (s * inv s) := by grind
      _ = 1 := by rw [i1, one_mul]
  by_cases h : i = j
  · rw [ite_eq_left h, ite_eq_left h, key]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- **Fourier 係數的 Bessel 不等式**：`Σ_{k<n} ⟨f, eₖ⟩² ≤ ∫₀^{2π} f²`。 -/
theorem fourier_bessel (f : CFun) (n : Nat) :
    Series.partialSum (fun k => InnerVS.inner f (trigBasis k) * InnerVS.inner f (trigBasis k)) n
      ≤ integral (fun x => f.1 x * f.1 x) 0 (pi + pi) :=
  InnerVS.bessel trigBasis trigBasis_orth f n

end FTC

end Minilib
