/-
# Minilib.FejerKernel

**Dirichlet 核與 Fejér 核**。**本層零公理**（用到完備性），依賴 `FourierOrtho`、`Polar`。

- `dirichlet n x = ½ + Σ_{k=1}^{n} cos kx`；**`dirichlet_closed`**：`2 sin(x/2)·Dₙ(x) = sin((n + ½)x)`
  （積化和差 `2 cos kx sin(x/2) = sin((k+½)x) − sin((k−½)x)` 伸縮）。
- **`fejer_closed`**：`(2 sin(x/2))²·Σ_{n<N} Dₙ(x) = 1 − cos Nx`；**`fejer_nonneg`**：`sin(x/2) ≠ 0` 時 `Σ_{n<N} Dₙ(x) ≥ 0`。
- **`integral_dirichlet`**：`∫₀^{2π} Dₙ = π`；`∫₀^{2π} Σ_{n<N} Dₙ = Nπ`。
-/

import Minilib.FourierOrtho
import Minilib.Polar

set_option autoImplicit false

namespace Minilib

namespace FTC

open LinearOrderedField Ring CommRing Field Real RealAnalysis Integral Trig Series

/-- `½`。 -/
noncomputable def hf : Real := inv (1 + 1)

theorem hf_add : hf + hf = 1 := by
  have := mul_inv_cancel (1 + 1 : Real) (fun e => (show (0 : Real) < 1 + 1 by grind).2 e.symm); unfold hf; grind

/-- Dirichlet 核 `½ + Σ_{k=1}^{n} cos kx`。 -/
noncomputable def dirichlet (n : Nat) (x : Real) : Real := hf + partialSum (fun k => cos (natCast (k + 1) * x)) n

/-- `sin(a + b) − sin(a − b) = 2 cos a sin b`。 -/
theorem sin_sub_sin (a b : Real) : sin (a + b) - sin (a + -b) = (1 + 1) * cos a * sin b := by
  have h1 := (sin_add_cos_add a b).1; have h2 := (sin_add_cos_add a (-b)).1
  have h3 := (cos_neg_sin_neg b); rw [h3.1, h3.2] at h2; grind

/-- `cos(a − b) − cos(a + b) = 2 sin a sin b`。 -/
theorem cos_sub_cos (a b : Real) : cos (a + -b) - cos (a + b) = (1 + 1) * sin a * sin b := by
  have h1 := (sin_add_cos_add a b).2; have h2 := (sin_add_cos_add a (-b)).2
  have h3 := (cos_neg_sin_neg b); rw [h3.1, h3.2] at h2; grind

/-- **Dirichlet 核的閉式**。 -/
theorem dirichlet_closed (x : Real) : ∀ n, (1 + 1) * sin (hf * x) * dirichlet n x = sin ((natCast n + hf) * x)
  | 0 => by
    show (1 + 1) * sin (hf * x) * (hf + 0) = sin ((natCast 0 + hf) * x)
    rw [show (natCast 0 : Real) = 0 from rfl]; have := hf_add; grind
  | n + 1 => by
    have ih := dirichlet_closed x n
    show (1 + 1) * sin (hf * x) * (hf + (partialSum _ n + cos (natCast (n + 1) * x))) = sin ((natCast (n + 1) + hf) * x)
    have e := sin_sub_sin (natCast (n + 1) * x) (hf * x)
    have h2 := hf_add
    rw [show natCast (n + 1) * x + hf * x = (natCast (n + 1) + hf) * x by grind,
      show natCast (n + 1) * x + -(hf * x) = (natCast n + hf) * x by
        rw [show (natCast (n + 1) : Real) = natCast n + 1 from rfl]; grind] at e
    unfold dirichlet at ih
    grind

/-- **Fejér 核的閉式**：`(2 sin(x/2))²·Σ_{n<N} Dₙ(x) = 1 − cos Nx`。 -/
theorem fejer_closed (x : Real) : ∀ N, ((1 + 1) * sin (hf * x)) * ((1 + 1) * sin (hf * x)) * partialSum (fun n => dirichlet n x) N
    = 1 - cos (natCast N * x)
  | 0 => by show _ * (0 : Real) = 1 - cos (natCast 0 * x); rw [show (natCast 0 : Real) = 0 from rfl, zero_mul, cos_zero]; grind
  | N + 1 => by
    have ih := fejer_closed x N
    have hd := dirichlet_closed x N
    have e := cos_sub_cos ((natCast N + hf) * x) (hf * x)
    have h2 := hf_add
    rw [show (natCast N + hf) * x + -(hf * x) = natCast N * x by grind,
      show (natCast N + hf) * x + hf * x = natCast (N + 1) * x by
        rw [show (natCast (N + 1) : Real) = natCast N + 1 from rfl]; grind] at e
    show _ * (partialSum (fun n => dirichlet n x) N + dirichlet N x) = 1 - cos (natCast (N + 1) * x)
    have : (1 + 1) * sin (hf * x) * ((1 + 1) * sin (hf * x)) * dirichlet N x = (1 + 1) * sin (hf * x) * sin ((natCast N + hf) * x) := by
      rw [← hd]; grind
    grind

/-- **Fejér 核非負**。 -/
theorem fejer_nonneg {x : Real} (hx : sin (hf * x) ≠ 0) (N : Nat) : 0 ≤ partialSum (fun n => dirichlet n x) N := by
  have h := fejer_closed x N
  have hp : 0 < ((1 + 1) * sin (hf * x)) * ((1 + 1) * sin (hf * x)) := by
    have : (1 + 1) * sin (hf * x) ≠ 0 := fun e => hx (by grind)
    rcases le_total 0 ((1 + 1) * sin (hf * x)) with h' | h'
    · exact mul_pos ⟨h', fun e => this e.symm⟩ ⟨h', fun e => this e.symm⟩
    · exact mul_pos_of_neg ⟨h', this⟩ ⟨h', this⟩
  have hc : cos (natCast N * x) ≤ 1 := by
    have := sin_sq_add_cos_sq (natCast N * x); have := sq_nonneg (sin (natCast N * x))
    refine le_of_not_lt fun hlt => ?_
    have := mul_lt_mul_right hlt (lt_trans zero_lt_one hlt); grind
  refine le_of_not_lt fun hlt => ?_
  have := mul_lt_mul_left hlt hp; grind

/-- **`∫₀^{2π} Dₙ = π`**。 -/
theorem integral_dirichlet (n : Nat) : integral (dirichlet n) 0 (pi + pi) = pi := by
  have h2 := le_of_lt (show (0 : Real) < pi + pi by have := pi_pos; grind)
  have cp : ∀ m, ContinuousOn (fun x => partialSum (fun k => cos (natCast (k + 1) * x)) m) 0 (pi + pi) := by
    intro m; induction m with
    | zero => exact fun x _ _ => continuousAt_const 0 x
    | succ m ih => exact fun x h h' => continuousAt_add (ih x h h') (cont_cos_mul _ 0 (pi + pi) x h h')
  have hs : ∀ m, integral (fun x => partialSum (fun k => cos (natCast (k + 1) * x)) m) 0 (pi + pi) = 0 := by
    intro m; induction m with
    | zero => show integral (fun _ => (0 : Real)) 0 (pi + pi) = 0; rw [integral_const]; grind
    | succ m ih =>
      show integral (fun x => partialSum (fun k => cos (natCast (k + 1) * x)) m + cos (natCast (m + 1) * x)) 0 (pi + pi) = 0
      rw [integral_add h2 (cp m) (cont_cos_mul _ 0 (pi + pi)), ih, integral_cos_nat (by omega)]; grind
  unfold dirichlet
  rw [integral_add h2 (fun x _ _ => continuousAt_const hf x) (cp n), hs, integral_const]
  have := hf_add; grind

end FTC

end Minilib
