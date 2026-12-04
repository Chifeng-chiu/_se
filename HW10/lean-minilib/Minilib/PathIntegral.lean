/-
# Minilib.PathIntegral

**沿線段與折線的複路徑積分**。**本層零公理**（用到完備性），依賴 `ComplexRules`、`FTC`。

- `CCont f`：`f : ℂ → ℂ` 處處連續；`seg a b t = a + t(b − a)`。
- **`segInt f a b`** `= ∫₀¹ f(a + t(b − a))·(b − a) dt`（實部、虛部分別積分）。
- **路徑積分的基本定理**（`segInt_primitive`）：若 `F' = f` 且 `f` 連續，則 `∫_{[a,b]} f dz = F(b) − F(a)`。
- **`polyInt`**（折線 `z₀ → z₁ → ⋯`）伸縮成 `F(終點) − F(起點)`；**有原函數 ⇒ 沿閉折線的積分為 0**。
-/

import Minilib.ComplexRules
import Minilib.FTC

set_option autoImplicit false

namespace Minilib

namespace Complex

open LinearOrderedField Ring CommRing Real RealAnalysis Integral FTC

/-- 複函數處處連續。 -/
def CCont (f : Complex → Complex) : Prop :=
  ∀ z ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ w, abs (w - z) < δ → abs (f w - f z) < ε

/-- 線段的參數化 `a + t(b − a)`。 -/
noncomputable def seg (a b : Complex) (t : Real) : Complex := a + ofReal t * (b - a)

theorem seg_zero (a b : Complex) : seg a b 0 = a := by unfold seg; rw [ofReal_zero]; grind

theorem seg_one (a b : Complex) : seg a b 1 = b := by unfold seg; rw [ofReal_one]; grind

theorem seg_sub (a b : Complex) (s t : Real) : seg a b s - seg a b t = ofReal (s - t) * (b - a) := by
  unfold seg; rw [show s - t = s + -t from rfl, ofReal_add, ofReal_neg]; grind

theorem abs_seg_sub (a b : Complex) (s t : Real) :
    abs (seg a b s - seg a b t) = LinearOrderedField.abs (s - t) * abs (b - a) := by
  rw [seg_sub, abs_mul, abs_ofReal]

/-- `η = ε/(c + 1)`：`x < η ⇒ x·c < ε`，且 `η·c ≤ ε`。 -/
theorem small_mul {c ε : Real} (hc : 0 ≤ c) (hε : 0 < ε) :
    ∃ η, 0 < η ∧ η * c ≤ ε ∧ ∀ x, 0 ≤ x → x < η → x * c < ε := by
  have hc1 : 0 < c + 1 := by grind
  have i1 := Field.mul_inv_cancel (c + 1) (fun e => hc1.2 e.symm)
  refine ⟨ε * Field.inv (c + 1), mul_pos hε (inv_pos hc1), ?_, fun x hx hxη => ?_⟩
  · have e : ε * Field.inv (c + 1) * (c + 1) = ε := by
      rw [show ε * Field.inv (c + 1) * (c + 1) = ε * ((c + 1) * Field.inv (c + 1)) by grind, i1, mul_one]
    have := mul_nonneg (le_of_lt hε) (le_of_lt (inv_pos hc1)); grind
  · have e : ε * Field.inv (c + 1) * (c + 1) = ε := by
      rw [show ε * Field.inv (c + 1) * (c + 1) = ε * ((c + 1) * Field.inv (c + 1)) by grind, i1, mul_one]
    have m := mul_lt_mul_right hxη hc1
    have := mul_nonneg hx hc; grind

theorem abs_re_sub_le (z w : Complex) : LinearOrderedField.abs (z.re - w.re) ≤ abs (z - w) := by
  have := abs_re_le (z - w); exact this

theorem abs_im_sub_le (z w : Complex) : LinearOrderedField.abs (z.im - w.im) ≤ abs (z - w) := by
  have := abs_im_le_abs (z - w); exact this

/-- 連續的 `f` 沿線段：`t ↦ f(seg t)·(b − a)` 的實部、虛部連續。 -/
theorem seg_cont {f : Complex → Complex} (hf : CCont f) (a b : Complex) (t : Real) :
    ContinuousAt (fun s => (f (seg a b s) * (b - a)).re) t ∧ ContinuousAt (fun s => (f (seg a b s) * (b - a)).im) t := by
  have key : ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ s, LinearOrderedField.abs (s - t) < δ →
      abs (f (seg a b s) * (b - a) - f (seg a b t) * (b - a)) < ε := fun ε hε => by
    obtain ⟨η, hη, hηc, _⟩ := small_mul (abs_nonneg (b - a)) hε
    obtain ⟨δ1, hδ1, h1⟩ := hf (seg a b t) η hη
    obtain ⟨δ, hδ, _, hδc⟩ := small_mul (abs_nonneg (b - a)) hδ1
    refine ⟨δ, hδ, fun s hs => ?_⟩
    have hw := h1 (seg a b s) (by rw [abs_seg_sub]; exact hδc _ (LinearOrderedField.abs_nonneg _) hs)
    rw [show f (seg a b s) * (b - a) - f (seg a b t) * (b - a) = (f (seg a b s) - f (seg a b t)) * (b - a) by grind,
      abs_mul]
    have := mul_le_mul_right (le_of_lt hw) (abs_nonneg (b - a))
    rcases le_total (abs (b - a)) 0 with h0 | h0
    · have : abs (b - a) = 0 := LinearOrderedField.le_antisymm _ _ h0 (abs_nonneg _)
      rw [this, mul_zero]; exact hε
    · have hpos : 0 < abs (b - a) ∨ abs (b - a) = 0 := by
        rcases em (abs (b - a) = 0) with e | e
        · exact Or.inr e
        · exact Or.inl ⟨h0, fun e' => e e'.symm⟩
      rcases hpos with hp | e
      · have := mul_lt_mul_right hw hp; grind
      · rw [e, mul_zero]; exact hε
  constructor
  · intro ε hε
    obtain ⟨δ, hδ, h⟩ := key ε hε
    exact ⟨δ, hδ, fun s _ hs => lt_of_le_of_lt (abs_re_sub_le _ _) (h s hs)⟩
  · intro ε hε
    obtain ⟨δ, hδ, h⟩ := key ε hε
    exact ⟨δ, hδ, fun s _ hs => lt_of_le_of_lt (abs_im_sub_le _ _) (h s hs)⟩

/-- 沿線段 `[a, b]` 的積分 `∫ f dz`。 -/
noncomputable def segInt (f : Complex → Complex) (a b : Complex) : Complex :=
  ⟨integral (fun t => (f (seg a b t) * (b - a)).re) 0 1, integral (fun t => (f (seg a b t) * (b - a)).im) 0 1⟩

/-- 複可微 `F` 沿線段的實導數。 -/
theorem deriv_along_seg {F : Complex → Complex} {d : Complex} (a b : Complex) (t : Real)
    (hF : HasCDerivAt F (seg a b t) d) :
    HasDerivAt (fun s => (F (seg a b s)).re) t (d * (b - a)).re ∧
      HasDerivAt (fun s => (F (seg a b s)).im) t (d * (b - a)).im := by
  have key : ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ h, LinearOrderedField.abs h < δ →
      abs (F (seg a b (t + h)) - F (seg a b t) - d * (b - a) * ofReal h) ≤ ε * LinearOrderedField.abs h := fun ε hε => by
    obtain ⟨η, hη, hηc, _⟩ := small_mul (abs_nonneg (b - a)) hε
    obtain ⟨δ1, hδ1, h1⟩ := hF η hη
    obtain ⟨δ, hδ, _, hδc⟩ := small_mul (abs_nonneg (b - a)) hδ1
    refine ⟨δ, hδ, fun h hh => ?_⟩
    have hs : abs (seg a b (t + h) - seg a b t) = LinearOrderedField.abs h * abs (b - a) := by
      rw [abs_seg_sub, show t + h - t = h by grind]
    have hw := h1 (seg a b (t + h)) (by rw [hs]; exact hδc _ (LinearOrderedField.abs_nonneg _) hh)
    rw [show d * (seg a b (t + h) - seg a b t) = d * (b - a) * ofReal h by
      rw [seg_sub, show t + h - t = h by grind]; grind, hs] at hw
    have := mul_le_mul_right hηc (LinearOrderedField.abs_nonneg h)
    have := mul_nonneg (le_of_lt hη) (mul_nonneg (LinearOrderedField.abs_nonneg h) (abs_nonneg (b - a)))
    grind
  constructor
  · refine hasDerivAt_of_bound fun ε hε => ?_
    obtain ⟨δ, hδ, h⟩ := key ε hε
    refine ⟨δ, hδ, fun s hs => le_trans _ _ _ ?_ (h s hs)⟩
    have := abs_re_le (F (seg a b (t + s)) - F (seg a b t) - d * (b - a) * ofReal s)
    have e : (F (seg a b (t + s)) - F (seg a b t) - d * (b - a) * ofReal s).re
        = (F (seg a b (t + s))).re - (F (seg a b t)).re - (d * (b - a)).re * s := by
      show _ + -_ + -((d * (b - a)).re * s - (d * (b - a)).im * 0) = _; grind
    rwa [e] at this
  · refine hasDerivAt_of_bound fun ε hε => ?_
    obtain ⟨δ, hδ, h⟩ := key ε hε
    refine ⟨δ, hδ, fun s hs => le_trans _ _ _ ?_ (h s hs)⟩
    have := abs_im_le_abs (F (seg a b (t + s)) - F (seg a b t) - d * (b - a) * ofReal s)
    have e : (F (seg a b (t + s)) - F (seg a b t) - d * (b - a) * ofReal s).im
        = (F (seg a b (t + s))).im - (F (seg a b t)).im - (d * (b - a)).im * s := by
      show _ + -_ + -((d * (b - a)).re * 0 + (d * (b - a)).im * s) = _; grind
    rwa [e] at this

/-- **路徑積分的基本定理**：`F' = f` 連續 ⇒ `∫_{[a,b]} f dz = F(b) − F(a)`。 -/
theorem segInt_primitive {F f : Complex → Complex} (hF : ∀ z, HasCDerivAt F z (f z)) (hf : CCont f)
    (a b : Complex) : segInt f a b = F b - F a := by
  have h01 : (0 : Real) ≤ 1 := le_of_lt zero_lt_one
  have hr := ftc2 (F := fun s => (F (seg a b s)).re) h01
    (fun t _ _ => continuousAt_of_deriv (deriv_along_seg a b t (hF _)).1)
    (fun t _ _ => (deriv_along_seg a b t (hF _)).1) (fun t _ _ => (seg_cont hf a b t).1)
  have hi := ftc2 (F := fun s => (F (seg a b s)).im) h01
    (fun t _ _ => continuousAt_of_deriv (deriv_along_seg a b t (hF _)).2)
    (fun t _ _ => (deriv_along_seg a b t (hF _)).2) (fun t _ _ => (seg_cont hf a b t).2)
  simp only [seg_zero, seg_one] at hr hi
  exact ext hr hi

/-- 折線 `z₀ → z₁ → ⋯ → zₙ` 上的積分。 -/
noncomputable def polyInt (f : Complex → Complex) : List Complex → Complex
  | a :: b :: l => segInt f a b + polyInt f (b :: l)
  | _ => 0

/-- 折線的終點。 -/
def endpt : Complex → List Complex → Complex
  | a, [] => a
  | _, b :: l => endpt b l

/-- **伸縮**：有原函數時，折線積分 `= F(終點) − F(起點)`。 -/
theorem polyInt_primitive {F f : Complex → Complex} (hF : ∀ z, HasCDerivAt F z (f z)) (hf : CCont f) :
    ∀ (l : List Complex) (a : Complex), polyInt f (a :: l) = F (endpt a l) - F a
  | [], a => by show (0 : Complex) = F a - F a; grind
  | b :: l, a => by
    show segInt f a b + polyInt f (b :: l) = F (endpt b l) - F a
    rw [segInt_primitive hF hf, polyInt_primitive hF hf l b]; grind

/-- **有原函數 ⇒ 沿閉折線的積分為 0**。 -/
theorem polyInt_closed {F f : Complex → Complex} (hF : ∀ z, HasCDerivAt F z (f z)) (hf : CCont f)
    (l : List Complex) (a : Complex) (hc : endpt a l = a) : polyInt f (a :: l) = 0 := by
  rw [polyInt_primitive hF hf, hc]; grind

/-- 例：三角形 `a → b → c → a`。 -/
theorem triangle_zero {F f : Complex → Complex} (hF : ∀ z, HasCDerivAt F z (f z)) (hf : CCont f)
    (a b c : Complex) : polyInt f [a, b, c, a] = 0 :=
  polyInt_closed hF hf [b, c, a] a rfl

end Complex

end Minilib
