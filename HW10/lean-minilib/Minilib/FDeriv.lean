/-
# Minilib.FDeriv

平面上的**全微分**（Fréchet 導數）`f : Point → Real`。**本層零公理**。

- 定義 `HasFDerivAt f p g`：`|f q − f p − g·(q − p)| ≤ ε · boxDist q p`（`q` 夠靠近 `p`）。
  用「誤差 ≤ ε·距離」而不用除法；距離是方框距離 `boxDist`（`VectorCalculus`）。
- 基本性質：全微分 ⇒ 偏導存在且等於梯度（`fderiv_partialX`／`Y`、`fderiv_grad`）、
  全微分 ⇒ 連續（`fderiv_continuousAt`）、線性法則。
- **C¹ 判準**（`fderiv_of_continuous_partials`）：偏導在鄰域存在且在 `p` 連續 ⇒ 全微分存在。
- **曲線上的鏈式法則**（`fderiv_comp_curve`）：`d/dt f(γ(t)) = ∇f(γ(t)) · γ'(t)`。
- 例：`xy` 的全微分是 `(y, x)`（`fderiv_xy`，用 C¹ 判準得到）。

刻意不做：一般 `ℝⁿ`、全微分的乘積法則、二階全微分。
-/

import Minilib.VectorCalculus

set_option autoImplicit false

namespace Minilib

namespace Point

open Ring CommRing Field LinearOrderedField

/-! ## 一維輔助：導數 ⇔ 線性誤差界 -/

/-- `|A| ≤ c·|t|`、`t ≠ 0` ⇒ `|A / t| ≤ c`。 -/
theorem abs_div_le {A t c : Real} (ht : t ≠ 0) (h : abs A ≤ c * abs t) : abs (A / t) ≤ c := by
  rw [div_eq_mul_inv, abs_mul]
  have h1 := mul_le_mul_right h (abs_nonneg (inv t))
  rwa [mul_assoc, ← abs_mul t (inv t), Field.mul_inv_cancel t ht,
    abs_of_nonneg zero_le_one, mul_one] at h1

/-- 差商與線性誤差的換算：`(A/t) − d = (A − d·t)/t`。 -/
theorem div_sub_eq {A t d : Real} (ht : t ≠ 0) : A / t - d = (A - d * t) / t := by
  rw [div_eq_mul_inv, div_eq_mul_inv, Ring.sub_mul, mul_assoc d t (inv t),
    Field.mul_inv_cancel t ht, mul_one]

/-- **線性誤差界 ⇒ 導數**：`|φ x − φ a − d(x − a)| ≤ ε|x − a|` ⇒ `φ'(a) = d`。 -/
theorem hasDerivAt_of_bound {φ : Real → Real} {a d : Real}
    (h : ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ x, abs (x - a) < δ →
      abs (φ x - φ a - d * (x - a)) ≤ ε * abs (x - a)) : HasDerivAt φ a d := by
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := h (half ε) (half_pos hε)
  refine ⟨δ, hδ, fun x hx hd => ?_⟩
  have ht : x - a ≠ 0 := fun h0 => hx (sub_eq_zero h0)
  show abs ((φ x - φ a) / (x - a) - d) < ε
  rw [div_sub_eq ht]
  exact lt_of_le_of_lt (abs_div_le ht (hb x hd)) (half_lt_self hε)

/-- **導數 ⇒ 線性誤差界**（`x = a` 時兩邊都是 0）。 -/
theorem bound_of_hasDerivAt {φ : Real → Real} {a d : Real} (h : HasDerivAt φ a d) :
    ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ x, abs (x - a) < δ →
      abs (φ x - φ a - d * (x - a)) ≤ ε * abs (x - a) := by
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := h ε hε
  refine ⟨δ, hδ, fun x hx => ?_⟩
  cases em (x = a) with
  | inl he =>
    rw [he, sub_self, sub_self, mul_zero, sub_self, abs_of_nonneg (le_refl 0), mul_zero]
    exact le_refl 0
  | inr hne =>
    have ht : x - a ≠ 0 := fun h0 => hne (sub_eq_zero h0)
    have hq : abs ((φ x - φ a) / (x - a) - d) < ε := hb x hne hx
    rw [div_sub_eq ht, div_eq_mul_inv, abs_mul] at hq
    have hpos : 0 < abs (x - a) := ⟨abs_nonneg _, fun h0 => ht (by
      cases le_total 0 (x - a) with
      | inl hn => rw [abs_of_nonneg hn] at h0; exact h0.symm
      | inr hn => rw [abs_of_nonpos hn] at h0; rw [← neg_neg (x - a), ← h0, neg_zero])⟩
    have h1 := mul_le_mul_right (le_of_lt hq) (le_of_lt hpos)
    rwa [mul_assoc, ← abs_mul (inv (x - a)) (x - a), inv_mul_cancel _ ht, abs_of_nonneg zero_le_one,
      mul_one] at h1

/-- **均值定理（不限大小順序）**：`g(y) − g(x) = g'(c)(y − x)`，`c` 在 `x` 與 `y` 之間。 -/
theorem mvt_between {g g' : Real → Real} {x y : Real}
    (hd : ∀ s, abs (s - x) ≤ abs (y - x) → HasDerivAt g s (g' s)) :
    ∃ c, abs (c - x) ≤ abs (y - x) ∧ g y - g x = g' c * (y - x) := by
  cases em (x = y) with
  | inl he =>
    refine ⟨x, ?_, ?_⟩
    · rw [sub_self, abs_of_nonneg (le_refl 0)]; exact abs_nonneg _
    · rw [he, sub_self, sub_self, mul_zero]
  | inr hne =>
    cases le_total x y with
    | inl hxy =>
      have hlt : x < y := ⟨hxy, hne⟩
      have hyx : abs (y - x) = y - x := abs_of_nonneg (sub_nonneg hxy)
      obtain ⟨c, h1, h2, hc⟩ := mvt_mul hlt (fun s h1 h2 => hd s (by
        rw [hyx, abs_of_nonneg (sub_nonneg h1)]
        exact add_le_add_right h2 (-x)))
      refine ⟨c, ?_, hc⟩
      rw [hyx, abs_of_nonneg (sub_nonneg (le_of_lt h1))]
      exact add_le_add_right (le_of_lt h2) (-x)
    | inr hyx' =>
      have hlt : y < x := ⟨hyx', fun e => hne e.symm⟩
      have hyx : abs (y - x) = x - y := abs_sub_of_le hyx'
      obtain ⟨c, h1, h2, hc⟩ := mvt_mul hlt (fun s h1 h2 => hd s (by
        rw [hyx, abs_sub_of_le h2]
        exact add_le_add_left (neg_le_neg h1) x))
      refine ⟨c, ?_, ?_⟩
      · rw [hyx, abs_sub_of_le (le_of_lt h2)]
        exact add_le_add_left (neg_le_neg (le_of_lt h1)) x
      · have e1 : g y - g x = -(g x - g y) := sub_swap _ _
        have e2 : y - x = -(x - y) := sub_swap _ _
        rw [e1, e2, hc, mul_neg]

/-! ## 全微分的定義與基本性質 -/

/-- 方框距離非負。 -/
theorem boxDist_nonneg (q p : Point) : 0 ≤ boxDist q p :=
  le_trans _ _ _ (abs_nonneg _) (le_max_left _ _)

/-- 線性部分的估計：`|g·(q − p)| ≤ (|g₁| + |g₂|)·boxDist q p`。 -/
theorem abs_dot_le (g q p : Point) :
    abs (dot g (subP q p)) ≤ (abs g.1 + abs g.2) * boxDist q p := by
  show abs (g.1 * (q.1 - p.1) + g.2 * (q.2 - p.2)) ≤ _
  refine le_trans _ _ _ (abs_triangle _ _) ?_
  rw [abs_mul, abs_mul, Ring.right_distrib]
  exact add_le_add (mul_le_mul_left (le_max_left _ _) _ (abs_nonneg _))
    (mul_le_mul_left (le_max_right _ _) _ (abs_nonneg _))

/-- **全微分**：`f` 在 `p` 可微，梯度為 `g`。 -/
def HasFDerivAt (f : Point → Real) (p : Point) (g : Point) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ q, boxDist q p < δ →
    abs (f q - f p - dot g (subP q p)) ≤ ε * boxDist q p

/-- 只動 `x` 時方框距離就是 `|x − p₁|`。 -/
theorem boxDist_x (x : Real) (p : Point) : boxDist (x, p.2) p = abs (x - p.1) := by
  show max (abs (x - p.1)) (abs (p.2 - p.2)) = _
  rw [sub_self, abs_of_nonneg (le_refl 0)]
  exact max_eq_left (abs_nonneg _)

/-- 只動 `y` 時方框距離就是 `|y − p₂|`。 -/
theorem boxDist_y (y : Real) (p : Point) : boxDist (p.1, y) p = abs (y - p.2) := by
  show max (abs (p.1 - p.1)) (abs (y - p.2)) = _
  rw [sub_self, abs_of_nonneg (le_refl 0)]
  exact max_eq_right (abs_nonneg _)

/-- 全微分 ⇒ 對 `x` 的偏導數是 `g₁`。 -/
theorem fderiv_partialX {f : Point → Real} {p g : Point} (hf : HasFDerivAt f p g) :
    HasPartialX f p g.1 := by
  apply hasDerivAt_of_bound
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := hf ε hε
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have h := hb (x, p.2) (by rw [boxDist_x]; exact hx)
  have hdot : dot g (subP (x, p.2) p) = g.1 * (x - p.1) := by
    show g.1 * (x - p.1) + g.2 * (p.2 - p.2) = _
    rw [sub_self, mul_zero, add_zero]
  rw [boxDist_x, hdot] at h
  exact h

/-- 全微分 ⇒ 對 `y` 的偏導數是 `g₂`。 -/
theorem fderiv_partialY {f : Point → Real} {p g : Point} (hf : HasFDerivAt f p g) :
    HasPartialY f p g.2 := by
  apply hasDerivAt_of_bound
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := hf ε hε
  refine ⟨δ, hδ, fun y hy => ?_⟩
  have h := hb (p.1, y) (by rw [boxDist_y]; exact hy)
  have hdot : dot g (subP (p.1, y) p) = g.2 * (y - p.2) := by
    show g.1 * (p.1 - p.1) + g.2 * (y - p.2) = _
    rw [sub_self, mul_zero, zero_add]
  rw [boxDist_y, hdot] at h
  exact h

/-- **全微分 ⇒ 梯度存在且就是 `g`**。 -/
theorem fderiv_grad {f : Point → Real} {p g : Point} (hf : HasFDerivAt f p g) :
    HasGrad f p g :=
  ⟨fderiv_partialX hf, fderiv_partialY hf⟩

/-- **全微分 ⇒ 連續**。 -/
theorem fderiv_continuousAt {f : Point → Real} {p g : Point} (hf : HasFDerivAt f p g) :
    ContinuousAt f p := by
  intro ε hε
  have hK : 0 < 1 + (abs g.1 + abs g.2) :=
    lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (add_nonneg (abs_nonneg _) (abs_nonneg _)))
  obtain ⟨δ, hδ, hb⟩ := hf 1 zero_lt_one
  refine ⟨min δ (ε / (1 + (abs g.1 + abs g.2))), lt_min hδ (div_pos hε hK), fun q _ hq => ?_⟩
  have hq1 : boxDist q p < δ := lt_of_lt_of_le hq (min_le_left _ _)
  have hq2 : boxDist q p < ε / (1 + (abs g.1 + abs g.2)) := lt_of_lt_of_le hq (min_le_right _ _)
  have hsplit : f q - f p = (f q - f p - dot g (subP q p)) + dot g (subP q p) := by
    grind
  show abs (f q - f p) < ε
  rw [hsplit]
  refine lt_of_le_of_lt (abs_triangle _ _) ?_
  have h1 := add_le_add (hb q hq1) (abs_dot_le g q p)
  rw [← Ring.right_distrib] at h1
  refine lt_of_le_of_lt h1 ?_
  have h2 := mul_lt_mul_left hq2 hK
  rwa [mul_comm (1 + (abs g.1 + abs g.2)) (ε / _), div_mul_cancel _ _ (Ne.symm hK.right)] at h2

/-! ## 線性法則 -/

/-- 常數函數的全微分是 `0`。 -/
theorem fderiv_const (c : Real) (p : Point) : HasFDerivAt (fun _ => c) p zero := by
  intro ε hε
  refine ⟨1, zero_lt_one, fun q _ => ?_⟩
  show abs (c - c - ((0 : Real) * (q.1 - p.1) + 0 * (q.2 - p.2))) ≤ ε * boxDist q p
  rw [sub_self, zero_mul, zero_mul, add_zero, sub_self, abs_of_nonneg (le_refl 0)]
  exact mul_nonneg (le_of_lt hε) (boxDist_nonneg q p)

/-- 座標函數 `x` 的全微分是 `(1, 0)`。 -/
theorem fderiv_fst (p : Point) : HasFDerivAt (fun q => q.1) p (1, 0) := by
  intro ε hε
  refine ⟨1, zero_lt_one, fun q _ => ?_⟩
  show abs (q.1 - p.1 - (1 * (q.1 - p.1) + 0 * (q.2 - p.2))) ≤ ε * boxDist q p
  rw [one_mul, zero_mul, add_zero, sub_self, abs_of_nonneg (le_refl 0)]
  exact mul_nonneg (le_of_lt hε) (boxDist_nonneg q p)

/-- 座標函數 `y` 的全微分是 `(0, 1)`。 -/
theorem fderiv_snd (p : Point) : HasFDerivAt (fun q => q.2) p (0, 1) := by
  intro ε hε
  refine ⟨1, zero_lt_one, fun q _ => ?_⟩
  show abs (q.2 - p.2 - (0 * (q.1 - p.1) + 1 * (q.2 - p.2))) ≤ ε * boxDist q p
  rw [one_mul, zero_mul, zero_add, sub_self, abs_of_nonneg (le_refl 0)]
  exact mul_nonneg (le_of_lt hε) (boxDist_nonneg q p)

/-- 全微分對加法線性。 -/
theorem fderiv_add {f h : Point → Real} {p a b : Point}
    (hf : HasFDerivAt f p a) (hh : HasFDerivAt h p b) :
    HasFDerivAt (fun q => f q + h q) p (a + b) := by
  intro ε hε
  obtain ⟨δ1, hδ1, h1⟩ := hf (half ε) (half_pos hε)
  obtain ⟨δ2, hδ2, h2⟩ := hh (half ε) (half_pos hε)
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun q hq => ?_⟩
  have e : f q + h q - (f p + h p) - dot (a + b) (subP q p)
      = (f q - f p - dot a (subP q p)) + (h q - h p - dot b (subP q p)) := by
    show _ - ((a.1 + b.1) * (q.1 - p.1) + (a.2 + b.2) * (q.2 - p.2)) = _ - (a.1 * (q.1 - p.1) + a.2 * (q.2 - p.2)) + (_ - (b.1 * (q.1 - p.1) + b.2 * (q.2 - p.2)))
    grind
  show abs (f q + h q - (f p + h p) - dot (a + b) (subP q p)) ≤ ε * boxDist q p
  rw [e]
  refine le_trans _ _ _ (abs_triangle _ _) ?_
  have hs := add_le_add (h1 q (lt_of_lt_of_le hq (min_le_left _ _)))
    (h2 q (lt_of_lt_of_le hq (min_le_right _ _)))
  rwa [← Ring.right_distrib, half_add] at hs

/-- 全微分對常數倍線性。 -/
theorem fderiv_const_mul (c : Real) {f : Point → Real} {p a : Point}
    (hf : HasFDerivAt f p a) : HasFDerivAt (fun q => c * f q) p (scale c a) := by
  intro ε hε
  have hK : 0 < abs c + 1 := lt_of_le_of_lt (abs_nonneg c) (lt_add_one _)
  obtain ⟨δ, hδ, hb⟩ := hf (ε / (abs c + 1)) (div_pos hε hK)
  refine ⟨δ, hδ, fun q hq => ?_⟩
  have e : c * f q - c * f p - dot (scale c a) (subP q p) = c * (f q - f p - dot a (subP q p)) := by
    show _ - (c * a.1 * (q.1 - p.1) + c * a.2 * (q.2 - p.2)) = c * (_ - (a.1 * (q.1 - p.1) + a.2 * (q.2 - p.2)))
    grind
  show abs (c * f q - c * f p - dot (scale c a) (subP q p)) ≤ ε * boxDist q p
  rw [e, abs_mul]
  have h1 := mul_le_mul_left (hb q hq) (abs c) (abs_nonneg c)
  refine le_trans _ _ _ h1 ?_
  rw [← mul_assoc]
  refine mul_le_mul_right ?_ (boxDist_nonneg q p)
  have h2 := mul_le_mul_right (le_of_lt (lt_add_one (abs c))) (le_of_lt (div_pos hε hK))
  rwa [mul_comm (abs c + 1), div_mul_cancel _ _ (Ne.symm hK.right)] at h2

/-! ## C¹ 判準：偏導連續 ⇒ 全微分 -/

/-- 連續的 `≤` 版本（含 `q = p`）。 -/
theorem continuousAt_le {g : Point → Real} {p : Point} (hg : ContinuousAt g p)
    {ε : Real} (hε : 0 < ε) : ∃ δ, 0 < δ ∧ ∀ q, boxDist q p < δ → abs (g q - g p) ≤ ε := by
  obtain ⟨δ, hδ, hb⟩ := hg ε hε
  refine ⟨δ, hδ, fun q hq => ?_⟩
  cases em (q = p) with
  | inl he => rw [he, sub_self, abs_of_nonneg (le_refl 0)]; exact le_of_lt hε
  | inr hne => exact le_of_lt (hb q hne hq)

/-- `|0| < r`（`r > 0`），方框估計的常用片段。 -/
theorem abs_sub_self_lt' (a : Real) {r : Real} (hr : 0 < r) : abs (a - a) < r :=
  abs_sub_self_lt hr

/-- **C¹ 判準**：`f_x`、`f_y` 在 `p` 的鄰域存在且在 `p` 連續 ⇒ `f` 在 `p` 全微分，梯度 `(f_x(p), f_y(p))`。
    證明：`f(q) − f(p)` 拆成先沿 `x`、再沿 `y` 的兩段，各用一次均值定理。 -/
theorem fderiv_of_continuous_partials {f fx fy : Point → Real} {p : Point} {r : Real}
    (hr : 0 < r)
    (hfx : ∀ q, boxDist q p < r → HasPartialX f q (fx q))
    (hfy : ∀ q, boxDist q p < r → HasPartialY f q (fy q))
    (hcx : ContinuousAt fx p) (hcy : ContinuousAt fy p) :
    HasFDerivAt f p (fx p, fy p) := by
  intro ε hε
  obtain ⟨δx, hδx, hx⟩ := continuousAt_le hcx (half_pos hε)
  obtain ⟨δy, hδy, hy⟩ := continuousAt_le hcy (half_pos hε)
  refine ⟨min (min δx δy) r, lt_min (lt_min hδx hδy) hr, fun q hq => ?_⟩
  have hqx : boxDist q p < δx :=
    lt_of_lt_of_le hq (le_trans _ _ _ (min_le_left _ _) (min_le_left _ _))
  have hqy : boxDist q p < δy :=
    lt_of_lt_of_le hq (le_trans _ _ _ (min_le_left _ _) (min_le_right _ _))
  have hqr : boxDist q p < r := lt_of_lt_of_le hq (min_le_right _ _)
  have hd1 : abs (q.1 - p.1) ≤ boxDist q p := le_max_left _ _
  have hd2 : abs (q.2 - p.2) ≤ boxDist q p := le_max_right _ _
  -- 沿 y = q₂ 從 p₁ 走到 q₁
  obtain ⟨c1, hc1, e1⟩ := mvt_between (g := fun s => f (s, q.2)) (g' := fun s => fx (s, q.2))
    (x := p.1) (y := q.1) (fun s hs => hfx (s, q.2)
      (boxDist_lt (lt_of_le_of_lt (le_trans _ _ _ hs hd1) hqr) (lt_of_le_of_lt hd2 hqr)))
  -- 沿 x = p₁ 從 p₂ 走到 q₂
  obtain ⟨c2, hc2, e2⟩ := mvt_between (g := fun t => f (p.1, t)) (g' := fun t => fy (p.1, t))
    (x := p.2) (y := q.2) (fun t ht => hfy (p.1, t)
      (boxDist_lt (abs_sub_self_lt' p.1 hr) (lt_of_le_of_lt (le_trans _ _ _ ht hd2) hqr)))
  have b1 : abs (fx (c1, q.2) - fx p) ≤ half ε := hx _
    (boxDist_lt (lt_of_le_of_lt (le_trans _ _ _ hc1 hd1) hqx) (lt_of_le_of_lt hd2 hqx))
  have b2 : abs (fy (p.1, c2) - fy p) ≤ half ε := hy _
    (boxDist_lt (abs_sub_self_lt' p.1 hδy) (lt_of_le_of_lt (le_trans _ _ _ hc2 hd2) hqy))
  have hsplit : f q - f p - dot (fx p, fy p) (subP q p)
      = (fx (c1, q.2) - fx p) * (q.1 - p.1) + (fy (p.1, c2) - fy p) * (q.2 - p.2) := by
    have e1' : f q - f (p.1, q.2) = fx (c1, q.2) * (q.1 - p.1) := e1
    have e2' : f (p.1, q.2) - f p = fy (p.1, c2) * (q.2 - p.2) := e2
    have e3 : f q - f p = (f q - f (p.1, q.2)) + (f (p.1, q.2) - f p) := by
      grind
    rw [e3, e1', e2']
    show _ - (fx p * (q.1 - p.1) + fy p * (q.2 - p.2)) = _
    grind
  rw [hsplit]
  refine le_trans _ _ _ (abs_triangle _ _) ?_
  rw [abs_mul, abs_mul]
  have hh : 0 ≤ half ε := le_of_lt (half_pos hε)
  have t1 := le_trans _ _ _ (mul_le_mul_right b1 (abs_nonneg _)) (mul_le_mul_left hd1 _ hh)
  have t2 := le_trans _ _ _ (mul_le_mul_right b2 (abs_nonneg _)) (mul_le_mul_left hd2 _ hh)
  have ts := add_le_add t1 t2
  rwa [← Ring.right_distrib, half_add] at ts

/-- 座標函數 `x` 連續（方框距離下）。 -/
theorem continuousAt_fst (p : Point) : ContinuousAt (fun q : Point => q.1) p :=
  fderiv_continuousAt (fderiv_fst p)

/-- 座標函數 `y` 連續（方框距離下）。 -/
theorem continuousAt_snd (p : Point) : ContinuousAt (fun q : Point => q.2) p :=
  fderiv_continuousAt (fderiv_snd p)

/-- 例（C¹ 判準的用法）：`xy` 的全微分是 `(y, x)`。 -/
theorem fderiv_xy (p : Point) : HasFDerivAt (fun q => q.1 * q.2) p (p.2, p.1) :=
  fderiv_of_continuous_partials (fx := fun q => q.2) (fy := fun q => q.1) zero_lt_one
    (fun q _ => (grad_xy q).left) (fun q _ => (grad_xy q).right)
    (continuousAt_snd p) (continuousAt_fst p)

/-! ## 曲線上的鏈式法則 -/

/-- 一維：導數存在 ⇒ 局部 Lipschitz：`|φ s − φ t| ≤ (|d| + 1)·|s − t|`。 -/
theorem lip_of_hasDerivAt {φ : Real → Real} {t d : Real} (h : HasDerivAt φ t d) :
    ∃ δ, 0 < δ ∧ ∀ s, abs (s - t) < δ → abs (φ s - φ t) ≤ (abs d + 1) * abs (s - t) := by
  obtain ⟨δ, hδ, hb⟩ := bound_of_hasDerivAt h 1 zero_lt_one
  refine ⟨δ, hδ, fun s hs => ?_⟩
  have e : φ s - φ t = (φ s - φ t - d * (s - t)) + d * (s - t) := by
    grind
  rw [e]
  refine le_trans _ _ _ (abs_triangle _ _) ?_
  rw [abs_mul, Ring.right_distrib, one_mul, add_comm (abs d * abs (s - t))]
  exact add_le_add_right (by have := hb s hs; rwa [one_mul] at this) _

/-- 曲線局部 Lipschitz：`boxDist (γ s) (γ t) ≤ B·|s − t|`，`B = |v₁| + |v₂| + 2`。 -/
theorem curve_lip {γ : Real → Point} {t : Real} {v : Point} (hγ : HasCurveDeriv γ t v) :
    ∃ δ, 0 < δ ∧ ∀ s, abs (s - t) < δ →
      boxDist (γ s) (γ t) ≤ (abs v.1 + abs v.2 + (1 + 1)) * abs (s - t) := by
  obtain ⟨δ1, hδ1, h1⟩ := lip_of_hasDerivAt hγ.left
  obtain ⟨δ2, hδ2, h2⟩ := lip_of_hasDerivAt hγ.right
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun s hs => ?_⟩
  have k1 := h1 s (lt_of_lt_of_le hs (min_le_left _ _))
  have k2 := h2 s (lt_of_lt_of_le hs (min_le_right _ _))
  have hst := abs_nonneg (s - t)
  have hv1 := abs_nonneg v.1
  have hv2 := abs_nonneg v.2
  have hB1 : abs v.1 + 1 ≤ abs v.1 + abs v.2 + (1 + 1) := by
    have e : abs v.1 + abs v.2 + (1 + 1) = (abs v.1 + 1) + (abs v.2 + 1) := by grind
    rw [e]; exact le_add_of_nonneg_right (add_nonneg hv2 zero_le_one)
  have hB2 : abs v.2 + 1 ≤ abs v.1 + abs v.2 + (1 + 1) := by
    have e : abs v.1 + abs v.2 + (1 + 1) = (abs v.1 + 1) + (abs v.2 + 1) := by grind
    rw [e]; exact le_add_of_nonneg_left (add_nonneg hv1 zero_le_one)
  exact max_le (le_trans _ _ _ k1 (mul_le_mul_right hB1 hst))
    (le_trans _ _ _ k2 (mul_le_mul_right hB2 hst))

/-- 曲線的線性近似：`|g·(γ s − γ t) − (g·v)(s − t)| ≤ (|g₁| + |g₂|)·η·|s − t|`。 -/
theorem curve_lin {γ : Real → Point} {t : Real} {v : Point} (hγ : HasCurveDeriv γ t v)
    (g : Point) {η : Real} (hη : 0 < η) :
    ∃ δ, 0 < δ ∧ ∀ s, abs (s - t) < δ →
      abs (dot g (subP (γ s) (γ t)) - dot g v * (s - t))
        ≤ (abs g.1 + abs g.2) * η * abs (s - t) := by
  obtain ⟨δ1, hδ1, h1⟩ := bound_of_hasDerivAt hγ.left η hη
  obtain ⟨δ2, hδ2, h2⟩ := bound_of_hasDerivAt hγ.right η hη
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun s hs => ?_⟩
  have k1 := h1 s (lt_of_lt_of_le hs (min_le_left _ _))
  have k2 := h2 s (lt_of_lt_of_le hs (min_le_right _ _))
  have e : dot g (subP (γ s) (γ t)) - dot g v * (s - t)
      = g.1 * ((γ s).1 - (γ t).1 - v.1 * (s - t)) + g.2 * ((γ s).2 - (γ t).2 - v.2 * (s - t)) := by
    show g.1 * ((γ s).1 - (γ t).1) + g.2 * ((γ s).2 - (γ t).2) - (g.1 * v.1 + g.2 * v.2) * (s - t) = _
    grind
  rw [e]
  refine le_trans _ _ _ (abs_triangle _ _) ?_
  rw [abs_mul, abs_mul]
  have t1 := mul_le_mul_left k1 _ (abs_nonneg g.1)
  have t2 := mul_le_mul_left k2 _ (abs_nonneg g.2)
  have ts := add_le_add t1 t2
  have e2 : abs g.1 * (η * abs (s - t)) + abs g.2 * (η * abs (s - t))
      = (abs g.1 + abs g.2) * η * abs (s - t) := by grind
  rwa [e2] at ts

/-- **曲線上的鏈式法則**：`f` 在 `γ(t)` 全微分、`γ` 在 `t` 可微 ⇒
    `(f ∘ γ)'(t) = ∇f(γ(t)) · γ'(t)`。 -/
theorem fderiv_comp_curve {f : Point → Real} {γ : Real → Point} {t : Real} {g v : Point}
    (hf : HasFDerivAt f (γ t) g) (hγ : HasCurveDeriv γ t v) :
    HasDerivAt (fun s => f (γ s)) t (dot g v) := by
  apply hasDerivAt_of_bound
  intro ε hε
  have hh := half_pos hε
  let B : Real := abs v.1 + abs v.2 + (1 + 1)
  let G : Real := abs g.1 + abs g.2 + 1
  have hB : 0 < B := lt_of_lt_of_le one_add_one_pos
    (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _)))
  have hG : 0 < G := lt_of_lt_of_le zero_lt_one
    (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _)))
  obtain ⟨δf, hδf, hbf⟩ := hf (half ε / B) (div_pos hh hB)
  obtain ⟨δl, hδl, hl⟩ := curve_lip hγ
  obtain ⟨δc, hδc, hc⟩ := curve_lin hγ g (div_pos hh hG)
  refine ⟨min (min δl δc) (δf / B), lt_min (lt_min hδl hδc) (div_pos hδf hB), fun s hs => ?_⟩
  have hsl : abs (s - t) < δl :=
    lt_of_lt_of_le hs (le_trans _ _ _ (min_le_left _ _) (min_le_left _ _))
  have hsc : abs (s - t) < δc :=
    lt_of_lt_of_le hs (le_trans _ _ _ (min_le_left _ _) (min_le_right _ _))
  have hsf : abs (s - t) < δf / B := lt_of_lt_of_le hs (min_le_right _ _)
  have hlip := hl s hsl
  -- γ s 夠靠近 γ t
  have hnear : boxDist (γ s) (γ t) < δf := by
    have h1 := mul_lt_mul_left hsf hB
    rw [mul_comm B (δf / B), div_mul_cancel _ _ (Ne.symm hB.right)] at h1
    exact lt_of_le_of_lt hlip h1
  -- 第一項：全微分的誤差
  have hR : abs (f (γ s) - f (γ t) - dot g (subP (γ s) (γ t))) ≤ half ε * abs (s - t) := by
    refine le_trans _ _ _ (hbf (γ s) hnear) ?_
    have h1 := mul_le_mul_left hlip (half ε / B) (le_of_lt (div_pos hh hB))
    rwa [← mul_assoc, div_mul_cancel _ _ (Ne.symm hB.right)] at h1
  -- 第二項：曲線的線性近似
  have hS : abs (dot g (subP (γ s) (γ t)) - dot g v * (s - t)) ≤ half ε * abs (s - t) := by
    refine le_trans _ _ _ (hc s hsc) ?_
    refine mul_le_mul_right ?_ (abs_nonneg _)
    have hle : abs g.1 + abs g.2 ≤ G := le_add_of_nonneg_right zero_le_one
    have h1 := mul_le_mul_right hle (le_of_lt (div_pos hh hG))
    rwa [mul_comm G, div_mul_cancel _ _ (Ne.symm hG.right)] at h1
  have e : f (γ s) - f (γ t) - dot g v * (s - t)
      = (f (γ s) - f (γ t) - dot g (subP (γ s) (γ t)))
        + (dot g (subP (γ s) (γ t)) - dot g v * (s - t)) := by
    grind
  show abs (f (γ s) - f (γ t) - dot g v * (s - t)) ≤ ε * abs (s - t)
  rw [e]
  refine le_trans _ _ _ (abs_triangle _ _) ?_
  have ts := add_le_add hR hS
  rwa [← Ring.right_distrib, half_add] at ts

end Point

end Minilib
