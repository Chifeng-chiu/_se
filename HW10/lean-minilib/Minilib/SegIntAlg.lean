/-
# Minilib.SegIntAlg

**線段積分的代數**：反向、在中點分割、ML 估計、三角形的四分。**本層零公理**（用到完備性），
依賴 `PathIntegral`。這是 Goursat 定理（v1.138）的準備。

- `integral_affine`：仿射代換 `∫ₐᵇ g(αt + β)·α dt = ∫_{αa+β}^{αb+β} g`（`α > 0`，`g` 處處連續）；
  `integral_reflect`：`∫₀¹ g(1 − t) dt = ∫₀¹ g`。
- **`segInt_rev`**：`∫_{[b,a]} f = −∫_{[a,b]} f`；**`segInt_split`**：`∫_{[a,b]} = ∫_{[a,m]} + ∫_{[m,b]}`（`m` 為中點）。
- **`segInt_ML`**：`|f| ≤ M` 於線段上 ⇒ `|∫_{[a,b]} f| ≤ 2M|b − a|`。
- `tri f a b c`：沿三角形 `a → b → c → a` 的積分；**`tri_subdiv`**：等於四個中點子三角形的積分之和。
-/

import Minilib.PathIntegral
import Minilib.IntegralAbs
import Minilib.PolyEst

set_option autoImplicit false

namespace Minilib

namespace Integral

open LinearOrderedField Ring CommRing Real RealAnalysis FTC

/-- 仿射代換的反導數形式。 -/
theorem integral_affine_prim {g : Real → Real} (hg : ∀ x, ContinuousAt g x) {α β a b c d : Real} (hab : a ≤ b)
    (hcd : ∀ t, a ≤ t → t ≤ b → c < α * t + β ∧ α * t + β < d) :
    integral (fun t => g (α * t + β) * α) a b = integral g c (α * b + β) - integral g c (α * a + β) := by
  have hgc : ContinuousOn g c d := fun x _ _ => hg x
  have hφ : ∀ t, HasDerivAt (fun t => α * t + β) t α := fun t =>
    deriv_eq_of (deriv_add (deriv_eq_of (deriv_const_mul α (deriv_id t)) (mul_one α)) (deriv_const β t)) (by grind)
  have hd : ∀ t, a ≤ t → t ≤ b → HasDerivAt (fun t => integral g c (α * t + β)) t (g (α * t + β) * α) :=
    fun t h1 h2 => deriv_comp (g := fun y => integral g c y) (hφ t) (ftc1 hgc (hcd t h1 h2).1 (hcd t h1 h2).2)
  exact ftc2 (F := fun t => integral g c (α * t + β)) hab (fun t h1 h2 => continuousAt_of_deriv (hd t h1 h2))
    (fun t h1 h2 => hd t (le_of_lt h1) (le_of_lt h2))
    (fun t _ _ => continuousAt_mul (continuousAt_comp (continuousAt_of_deriv (hφ t)) (hg _)) (continuousAt_const α t))

/-- **仿射代換**（`α > 0`）。 -/
theorem integral_affine {g : Real → Real} (hg : ∀ x, ContinuousAt g x) {α β a b : Real} (hα : 0 < α) (hab : a ≤ b) :
    integral (fun t => g (α * t + β) * α) a b = integral g (α * a + β) (α * b + β) := by
  have hmono : α * a + β ≤ α * b + β := by have := mul_le_mul_right hab (le_of_lt hα); grind
  rw [integral_affine_prim hg (c := α * a + β - 1) (d := α * b + β + 1) hab (fun t h1 h2 => by
      have := mul_le_mul_right h1 (le_of_lt hα); have := mul_le_mul_right h2 (le_of_lt hα)
      constructor <;> grind),
    integral_add_interval (show α * a + β - 1 ≤ α * a + β by grind) hmono (fun x _ _ => hg x)]
  grind

theorem cont_one_sub (t : Real) : ContinuousAt (fun x : Real => 1 - x) t := by
  show ContinuousAt (fun x : Real => 1 + -x) t
  exact continuousAt_of_deriv (deriv_add (deriv_const 1 t) (deriv_neg (deriv_id t)))

/-- **反射**：`∫₀¹ g(1 − t) dt = ∫₀¹ g`。 -/
theorem integral_reflect {g : Real → Real} (hg : ∀ x, ContinuousAt g x) :
    integral (fun t => g (1 - t)) 0 1 = integral g 0 1 := by
  have h01 : (0 : Real) ≤ 1 := le_of_lt zero_lt_one
  have hc : ContinuousOn (fun t => g (1 - t)) 0 1 := fun t _ _ =>
    continuousAt_comp (cont_one_sub t) (hg _)
  have hp := integral_affine_prim hg (α := -1) (β := 1) (c := -1) (d := 1 + 1) h01 (fun t h1 h2 => by
    constructor <;> grind)
  have e : (fun t => g (-1 * t + 1) * -1) = fun t => (-1) * (fun t => g (1 - t)) t :=
    funext fun t => by simp only; rw [show -1 * t + 1 = 1 - t by grind]; grind
  rw [e, integral_const_mul _ h01 hc, show (-1 : Real) * 1 + 1 = 0 by grind, show (-1 : Real) * 0 + 1 = 1 by grind,
    integral_add_interval (show (-1 : Real) ≤ 0 by grind) h01 (fun x _ _ => hg x)] at hp
  grind

/-- 中點分割的實數版：`∫₀¹ g(t/2)/2 + ∫₀¹ g(t/2 + 1/2)/2 = ∫₀¹ g`。 -/
theorem integral_halves {g : Real → Real} (hg : ∀ x, ContinuousAt g x) {h : Real} (hh : 0 < h) (h2 : h + h = 1) :
    integral (fun t => g (h * t + 0) * h) 0 1 + integral (fun t => g (h * t + h) * h) 0 1 = integral g 0 1 := by
  have h01 : (0 : Real) ≤ 1 := le_of_lt zero_lt_one
  rw [integral_affine hg hh h01, integral_affine hg hh h01, show h * 0 + 0 = 0 by grind, show h * 1 + 0 = h by grind,
    show h * 0 + h = h by grind, show h * 1 + h = 1 by grind]
  exact (integral_add_interval (le_of_lt hh) (by grind) (fun x _ _ => hg x)).symm

end Integral

namespace Complex

open LinearOrderedField Ring CommRing Real RealAnalysis Integral FTC

theorem re_ofReal_mul (r : Real) (z : Complex) : (ofReal r * z).re = r * z.re := by
  show r * z.re - 0 * z.im = _; grind

theorem im_ofReal_mul (r : Real) (z : Complex) : (ofReal r * z).im = r * z.im := by
  show r * z.im + 0 * z.re = _; grind

/-- 沿線段的被積函數（實部、虛部）。 -/
noncomputable def segRe (f : Complex → Complex) (a b : Complex) (t : Real) : Real := (f (seg a b t) * (b - a)).re
noncomputable def segIm (f : Complex → Complex) (a b : Complex) (t : Real) : Real := (f (seg a b t) * (b - a)).im

theorem segInt_eq (f : Complex → Complex) (a b : Complex) :
    segInt f a b = ⟨integral (segRe f a b) 0 1, integral (segIm f a b) 0 1⟩ := rfl

theorem seg_rev (a b : Complex) (t : Real) : seg b a t = seg a b (1 - t) := by
  unfold seg; rw [show (1 : Real) - t = 1 + -t from rfl, ofReal_add, ofReal_neg, ofReal_one]; grind

/-- **反向**：`∫_{[b,a]} f = −∫_{[a,b]} f`。 -/
theorem segInt_rev {f : Complex → Complex} (hf : CCont f) (a b : Complex) : segInt f b a = -segInt f a b := by
  have h01 : (0 : Real) ≤ 1 := le_of_lt zero_lt_one
  have cr : ∀ t, ContinuousAt (segRe f a b) t := fun t => (seg_cont hf a b t).1
  have ci : ∀ t, ContinuousAt (segIm f a b) t := fun t => (seg_cont hf a b t).2
  have er : segRe f b a = fun t => (-1) * (fun s => segRe f a b (1 - s)) t := funext fun t => by
    unfold segRe; rw [seg_rev, show f (seg a b (1 - t)) * (a - b) = -(f (seg a b (1 - t)) * (b - a)) by grind]
    show -(_ : Real) = _; grind
  have ei : segIm f b a = fun t => (-1) * (fun s => segIm f a b (1 - s)) t := funext fun t => by
    unfold segIm; rw [seg_rev, show f (seg a b (1 - t)) * (a - b) = -(f (seg a b (1 - t)) * (b - a)) by grind]
    show -(_ : Real) = _; grind
  have cr' : ContinuousOn (fun s => segRe f a b (1 - s)) 0 1 := fun t _ _ =>
    continuousAt_comp (cont_one_sub t) (cr _)
  have ci' : ContinuousOn (fun s => segIm f a b (1 - s)) 0 1 := fun t _ _ =>
    continuousAt_comp (cont_one_sub t) (ci _)
  rw [segInt_eq, segInt_eq, er, ei, integral_const_mul _ h01 cr', integral_const_mul _ h01 ci',
    integral_reflect cr, integral_reflect ci]
  exact ext (by show _ = -_; grind) (by show _ = -_; grind)

/-- `1/2`（實數）。 -/
noncomputable def rhalf : Real := Field.inv (1 + 1)

theorem rhalf_pos : 0 < rhalf := inv_pos (by grind)

theorem rhalf_add : rhalf + rhalf = 1 := by
  have := Field.mul_inv_cancel (1 + 1 : Real) (fun e => (show (0 : Real) < 1 + 1 by grind).2 e.symm)
  unfold rhalf; grind

/-- 中點。 -/
noncomputable def mid (a b : Complex) : Complex := seg a b rhalf

theorem ofReal_rhalf : ofReal rhalf + ofReal rhalf = 1 := by rw [← ofReal_add, rhalf_add, ofReal_one]

/-- **中點分割**：`∫_{[a,b]} f = ∫_{[a,m]} f + ∫_{[m,b]} f`。 -/
theorem segInt_split {f : Complex → Complex} (hf : CCont f) (a b : Complex) :
    segInt f a b = segInt f a (mid a b) + segInt f (mid a b) b := by
  have cr : ∀ t, ContinuousAt (segRe f a b) t := fun t => (seg_cont hf a b t).1
  have ci : ∀ t, ContinuousAt (segIm f a b) t := fun t => (seg_cont hf a b t).2
  have oh := ofReal_rhalf
  have s1 : ∀ t, seg a (mid a b) t = seg a b (rhalf * t + 0) := fun t => by
    unfold mid seg; rw [ofReal_add, ofReal_mul, ofReal_zero]; grind
  have s2 : ∀ t, seg (mid a b) b t = seg a b (rhalf * t + rhalf) := fun t => by
    unfold mid seg; rw [ofReal_add, ofReal_mul]; grind
  have d1 : mid a b - a = ofReal rhalf * (b - a) := by unfold mid seg; grind
  have d2 : b - mid a b = ofReal rhalf * (b - a) := by unfold mid seg; grind
  have e1r : segRe f a (mid a b) = fun t => segRe f a b (rhalf * t + 0) * rhalf := funext fun t => by
    unfold segRe; rw [s1, d1, show f (seg a b (rhalf * t + 0)) * (ofReal rhalf * (b - a))
      = ofReal rhalf * (f (seg a b (rhalf * t + 0)) * (b - a)) by grind, re_ofReal_mul]; grind
  have e2r : segRe f (mid a b) b = fun t => segRe f a b (rhalf * t + rhalf) * rhalf := funext fun t => by
    unfold segRe; rw [s2, d2, show f (seg a b (rhalf * t + rhalf)) * (ofReal rhalf * (b - a))
      = ofReal rhalf * (f (seg a b (rhalf * t + rhalf)) * (b - a)) by grind, re_ofReal_mul]; grind
  have e1i : segIm f a (mid a b) = fun t => segIm f a b (rhalf * t + 0) * rhalf := funext fun t => by
    unfold segIm; rw [s1, d1, show f (seg a b (rhalf * t + 0)) * (ofReal rhalf * (b - a))
      = ofReal rhalf * (f (seg a b (rhalf * t + 0)) * (b - a)) by grind, im_ofReal_mul]; grind
  have e2i : segIm f (mid a b) b = fun t => segIm f a b (rhalf * t + rhalf) * rhalf := funext fun t => by
    unfold segIm; rw [s2, d2, show f (seg a b (rhalf * t + rhalf)) * (ofReal rhalf * (b - a))
      = ofReal rhalf * (f (seg a b (rhalf * t + rhalf)) * (b - a)) by grind, im_ofReal_mul]; grind
  rw [segInt_eq, segInt_eq, segInt_eq, e1r, e2r, e1i, e2i]
  exact ext (integral_halves cr rhalf_pos rhalf_add).symm (integral_halves ci rhalf_pos rhalf_add).symm

/-- **ML 估計**：`|f| ≤ M` 於線段上 ⇒ `|∫_{[a,b]} f| ≤ 2M|b − a|`。 -/
theorem segInt_ML {f : Complex → Complex} (hf : CCont f) (a b : Complex) {M : Real}
    (hM : ∀ t, 0 ≤ t → t ≤ 1 → abs (f (seg a b t)) ≤ M) :
    abs (segInt f a b) ≤ (1 + 1) * M * abs (b - a) := by
  have h01 : (0 : Real) ≤ 1 := le_of_lt zero_lt_one
  have cr : ContinuousOn (segRe f a b) 0 1 := fun t _ _ => (seg_cont hf a b t).1
  have ci : ContinuousOn (segIm f a b) 0 1 := fun t _ _ => (seg_cont hf a b t).2
  have bnd : ∀ t, 0 ≤ t → t ≤ 1 → abs (f (seg a b t) * (b - a)) ≤ M * abs (b - a) := fun t h1 h2 => by
    rw [abs_mul]; exact mul_le_mul_right (hM t h1 h2) (abs_nonneg _)
  have ir := le_trans _ _ _ (abs_integral_le h01 cr) (integral_mono h01 (continuousOn_abs cr)
    (fun x _ _ => continuousAt_const (M * abs (b - a)) x)
    (fun t h1 h2 => le_trans _ _ _ (abs_re_le _) (bnd t h1 h2)))
  have ii := le_trans _ _ _ (abs_integral_le h01 ci) (integral_mono h01 (continuousOn_abs ci)
    (fun x _ _ => continuousAt_const (M * abs (b - a)) x)
    (fun t h1 h2 => le_trans _ _ _ (abs_im_le_abs _) (bnd t h1 h2)))
  rw [integral_const] at ir ii
  have := abs_le_re_im (segInt f a b)
  rw [segInt_eq] at this ⊢
  grind

/-- 沿三角形 `a → b → c → a` 的積分。 -/
noncomputable def tri (f : Complex → Complex) (a b c : Complex) : Complex :=
  segInt f a b + segInt f b c + segInt f c a

/-- **四分**：大三角形的積分 = 四個中點子三角形的積分之和。 -/
theorem tri_subdiv {f : Complex → Complex} (hf : CCont f) (a b c : Complex) :
    tri f a b c = tri f a (mid a b) (mid c a) + tri f (mid a b) b (mid b c)
      + tri f (mid c a) (mid b c) c + tri f (mid b c) (mid c a) (mid a b) := by
  unfold tri
  rw [segInt_split hf a b, segInt_split hf b c, segInt_split hf c a,
    segInt_rev hf (mid a b) (mid c a), segInt_rev hf (mid b c) (mid a b), segInt_rev hf (mid c a) (mid b c)]
  grind

end Complex

end Minilib
