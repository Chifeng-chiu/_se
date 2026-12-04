/-
# Minilib.IntegralCS

**積分的 Cauchy–Schwarz 不等式** `(∫ fg)² ≤ ∫ f² · ∫ g²`（`f, g` 在 `[a, b]` 上連續）。**本層零公理**，依賴 `Integral`。

- `quad_nonneg`：`Q(s, t) = ∫ (s f + t g)² = s²A + 2st B + t²C ≥ 0`（`A = ∫ f²`、`B = ∫ fg`、`C = ∫ g²`；
  積分的線性與單調）。
- **`integral_cauchy_schwarz`**：不用除法——`Q(C, −B) = C(AC − B²)`、`Q(B, −A) = A(AC − B²)`；
  `A = C = 0` 時由 `Q(1, ±1) ≥ 0` 得 `B = 0`。
-/

import Minilib.Integral

set_option autoImplicit false

namespace Minilib

namespace Integral

open LinearOrderedField Ring CommRing Field Real RealAnalysis

theorem continuousOn_mul {f g : Real → Real} {a b : Real} (hf : ContinuousOn f a b) (hg : ContinuousOn g a b) :
    ContinuousOn (fun x => f x * g x) a b := fun x h1 h2 => continuousAt_mul (hf x h1 h2) (hg x h1 h2)

theorem continuousOn_const_mul (c : Real) {f : Real → Real} {a b : Real} (hf : ContinuousOn f a b) :
    ContinuousOn (fun x => c * f x) a b := fun x h1 h2 => continuousAt_const_mul c (hf x h1 h2)

theorem continuousOn_add {f g : Real → Real} {a b : Real} (hf : ContinuousOn f a b) (hg : ContinuousOn g a b) :
    ContinuousOn (fun x => f x + g x) a b := fun x h1 h2 => continuousAt_add (hf x h1 h2) (hg x h1 h2)

/-- `∫ (s f + t g)² ≥ 0`，展開成 `A`、`B`、`C` 的二次式。 -/
theorem quad_nonneg {f g : Real → Real} {a b : Real} (hab : a ≤ b) (hf : ContinuousOn f a b)
    (hg : ContinuousOn g a b) (s t : Real) :
    0 ≤ s * s * integral (fun x => f x * f x) a b + (s * t + s * t) * integral (fun x => f x * g x) a b
      + t * t * integral (fun x => g x * g x) a b := by
  have cA := continuousOn_const_mul (s * s) (continuousOn_mul hf hf)
  have cB := continuousOn_const_mul (s * t + s * t) (continuousOn_mul hf hg)
  have cC := continuousOn_const_mul (t * t) (continuousOn_mul hg hg)
  have hm := integral_mono (f := fun _ => 0)
    (g := fun x => s * s * (f x * f x) + (s * t + s * t) * (f x * g x) + t * t * (g x * g x)) hab
    (fun x _ _ => continuousAt_const 0 x) (continuousOn_add (continuousOn_add cA cB) cC)
    (fun x _ _ => by have := sq_nonneg (s * f x + t * g x); grind)
  rw [integral_const, zero_mul, integral_add hab (continuousOn_add cA cB) cC, integral_add hab cA cB,
    integral_const_mul _ hab (continuousOn_mul hf hf), integral_const_mul _ hab (continuousOn_mul hf hg),
    integral_const_mul _ hab (continuousOn_mul hg hg)] at hm
  exact hm

theorem nonneg_of_pos_mul {c x : Real} (hc : 0 < c) (h : 0 ≤ c * x) : 0 ≤ x := by
  by_cases hx : x < 0
  · have := mul_lt_mul_left hx hc; grind
  · grind

/-- **積分的 Cauchy–Schwarz 不等式** `(∫ fg)² ≤ ∫ f² · ∫ g²`。 -/
theorem integral_cauchy_schwarz {f g : Real → Real} {a b : Real} (hab : a ≤ b) (hf : ContinuousOn f a b)
    (hg : ContinuousOn g a b) :
    integral (fun x => f x * g x) a b * integral (fun x => f x * g x) a b
      ≤ integral (fun x => f x * f x) a b * integral (fun x => g x * g x) a b := by
  generalize hA : integral (fun x => f x * f x) a b = A
  generalize hB : integral (fun x => f x * g x) a b = B
  generalize hC : integral (fun x => g x * g x) a b = C
  have Q := quad_nonneg hab hf hg; rw [hA, hB, hC] at Q
  have q1 := Q C (-B); have q2 := Q B (-A); have q3 := Q 1 1; have q4 := Q 1 (-1)
  have q5 := Q 1 0; have q6 := Q 0 1
  by_cases hCp : 0 < C
  · exact (by
      have := nonneg_of_pos_mul hCp (x := A * C - B * B) (by grind); grind)
  · by_cases hAp : 0 < A
    · have := nonneg_of_pos_mul hAp (x := A * C - B * B) (by grind); grind
    · have : B = 0 := by grind
      subst this; grind

end Integral

end Minilib
