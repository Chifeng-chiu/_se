/-
# Minilib.VectorCalculus

平面向量微積分的**微分部分**。**本層零公理**。

- **平面曲線** `γ : Real → Point`：逐分量求導（`HasCurveDeriv`），重用一維的 `HasDerivAt`；
  直線、和、縮放、內積的乘積法則；**圓上的切向量垂直於半徑**（`tangent_perp_radius`）。
- **偏導數** `f : Point → Real`：固定一個座標就是一維導數（`HasPartialX`、`HasPartialY`）；
  梯度 `HasGrad`、散度 `HasDiv`、二維旋度 `HasCurl`。
- **方框距離** `boxDist`：`Point` 帶有距離（`DistSpace Point Real`），
  所以 `Limits` 的泛型 `ContinuousAt` 直接用於 `Point → Real`。
- **Schwarz 定理**（`schwarz`）：混合偏導在鄰域存在且在該點連續，則 `f_xy = f_yx`；
  推論：梯度場的旋度為零（`curl_grad`）。

刻意的範圍（見 `doc/roadmap.md`）：只做固定維度 `ℝ²`、只做微分；
全微分與多變數鏈式法則需要另一套 `Point → Real` 的極限，積分定理（Green、Stokes）需要積分，都不做。
-/

import Minilib.Geometry
import Minilib.RealAnalysis

set_option autoImplicit false

namespace Minilib

namespace Point

open Ring CommRing Field LinearOrderedField

/-! ## 平面曲線 -/

/-- 曲線 `γ` 在 `t` 的速度向量為 `v`：兩個分量各自可微。 -/
def HasCurveDeriv (γ : Real → Point) (t : Real) (v : Point) : Prop :=
  HasDerivAt (fun s => (γ s).1) t v.1 ∧ HasDerivAt (fun s => (γ s).2) t v.2

/-- 常數曲線速度為零。 -/
theorem curve_const (p : Point) (t : Real) : HasCurveDeriv (fun _ => p) t zero :=
  ⟨deriv_const p.1 t, deriv_const p.2 t⟩

/-- 直線 `s ↦ p + s·v` 的速度是 `v`。 -/
theorem curve_line (p v : Point) (t : Real) :
    HasCurveDeriv (fun s => p + scale s v) t v := by
  refine ⟨?_, ?_⟩
  · exact deriv_eq_of (deriv_add (deriv_const p.1 t) (deriv_mul (deriv_id t) (deriv_const v.1 t)))
      (by grind)
  · exact deriv_eq_of (deriv_add (deriv_const p.2 t) (deriv_mul (deriv_id t) (deriv_const v.2 t)))
      (by grind)

/-- 速度對加法線性。 -/
theorem curve_add {γ η : Real → Point} {t : Real} {v w : Point}
    (hγ : HasCurveDeriv γ t v) (hη : HasCurveDeriv η t w) :
    HasCurveDeriv (fun s => γ s + η s) t (v + w) :=
  ⟨deriv_add hγ.left hη.left, deriv_add hγ.right hη.right⟩

/-- 速度對常數縮放線性。 -/
theorem curve_scale (c : Real) {γ : Real → Point} {t : Real} {v : Point}
    (hγ : HasCurveDeriv γ t v) : HasCurveDeriv (fun s => scale c (γ s)) t (scale c v) :=
  ⟨deriv_const_mul c hγ.left, deriv_const_mul c hγ.right⟩

/-- **內積的乘積法則**：`(γ·η)' = γ'·η + γ·η'`。 -/
theorem curve_dot {γ η : Real → Point} {t : Real} {v w : Point}
    (hγ : HasCurveDeriv γ t v) (hη : HasCurveDeriv η t w) :
    HasDerivAt (fun s => dot (γ s) (η s)) t (dot v (η t) + dot (γ t) w) :=
  deriv_eq_of (deriv_add (deriv_mul hγ.left hη.left) (deriv_mul hγ.right hη.right))
    (by simp only [dot]; grind)

/-- 導數唯一。 -/
theorem deriv_unique {f : Real → Real} {a d d' : Real} (h : HasDerivAt f a d)
    (h' : HasDerivAt f a d') : d = d' := lim_unique h h'

/-- **圓上的切向量垂直於半徑**：若 `|γ(s)|²` 恆為常數，則 `γ(t) · γ'(t) = 0`。 -/
theorem tangent_perp_radius {γ : Real → Point} {t R : Real} {v : Point}
    (hR : ∀ s, dot (γ s) (γ s) = R) (hγ : HasCurveDeriv γ t v) : dot (γ t) v = 0 := by
  have hconst : (fun s => dot (γ s) (γ s)) = fun _ => R := funext hR
  have h1 := curve_dot hγ hγ
  rw [hconst] at h1
  have h2 := deriv_unique (deriv_const R t) h1
  rw [dot_comm v (γ t)] at h2
  exact eq_zero_of_add_self h2.symm

/-! ## 偏導數、梯度、散度、旋度 -/

/-- 對 `x` 的偏導數：固定 `y = p.2`。 -/
def HasPartialX (f : Point → Real) (p : Point) (d : Real) : Prop :=
  HasDerivAt (fun x => f (x, p.2)) p.1 d

/-- 對 `y` 的偏導數：固定 `x = p.1`。 -/
def HasPartialY (f : Point → Real) (p : Point) (d : Real) : Prop :=
  HasDerivAt (fun y => f (p.1, y)) p.2 d

/-- 梯度 `∇f(p) = (∂f/∂x, ∂f/∂y)`。 -/
def HasGrad (f : Point → Real) (p : Point) (g : Point) : Prop :=
  HasPartialX f p g.1 ∧ HasPartialY f p g.2

/-- 散度 `div F = ∂F₁/∂x + ∂F₂/∂y`。 -/
def HasDiv (F : Point → Point) (p : Point) (d : Real) : Prop :=
  ∃ a b, HasPartialX (fun q => (F q).1) p a ∧ HasPartialY (fun q => (F q).2) p b ∧ d = a + b

/-- 二維旋度（純量）`curl F = ∂F₂/∂x − ∂F₁/∂y`。 -/
def HasCurl (F : Point → Point) (p : Point) (c : Real) : Prop :=
  ∃ a b, HasPartialX (fun q => (F q).2) p a ∧ HasPartialY (fun q => (F q).1) p b ∧ c = a - b

/-- 座標函數 `x` 的梯度是 `(1, 0)`。 -/
theorem grad_fst (p : Point) : HasGrad (fun q => q.1) p (1, 0) :=
  ⟨deriv_id p.1, deriv_const p.1 p.2⟩

/-- 座標函數 `y` 的梯度是 `(0, 1)`。 -/
theorem grad_snd (p : Point) : HasGrad (fun q => q.2) p (0, 1) :=
  ⟨deriv_const p.2 p.1, deriv_id p.2⟩

/-- 梯度對加法線性。 -/
theorem grad_add {f g : Point → Real} {p a b : Point} (hf : HasGrad f p a) (hg : HasGrad g p b) :
    HasGrad (fun q => f q + g q) p (a + b) :=
  ⟨deriv_add hf.left hg.left, deriv_add hf.right hg.right⟩

/-- 梯度的乘積法則：`∇(fg) = g·∇f + f·∇g`。 -/
theorem grad_mul {f g : Point → Real} {p a b : Point} (hf : HasGrad f p a) (hg : HasGrad g p b) :
    HasGrad (fun q => f q * g q) p (scale (g p) a + scale (f p) b) :=
  ⟨deriv_eq_of (deriv_mul hf.left hg.left) (by show _ = g (p.1, p.2) * a.1 + f (p.1, p.2) * b.1; grind),
    deriv_eq_of (deriv_mul hf.right hg.right) (by show _ = g (p.1, p.2) * a.2 + f (p.1, p.2) * b.2; grind)⟩

/-- 例：`∇(xy) = (y, x)`。 -/
theorem grad_xy (p : Point) : HasGrad (fun q => q.1 * q.2) p (p.2, p.1) := by
  have h := grad_mul (grad_fst p) (grad_snd p)
  exact ⟨deriv_eq_of h.left (by show p.2 * 1 + p.1 * 0 = p.2; grind),
    deriv_eq_of h.right (by show p.2 * 0 + p.1 * 1 = p.1; grind)⟩

/-- 例：恆等場 `F(q) = q` 的散度是 `2`。 -/
theorem div_id (p : Point) : HasDiv (fun q => q) p (1 + 1) :=
  ⟨1, 1, deriv_id p.1, deriv_id p.2, rfl⟩

/-- 例：旋轉場 `F(x, y) = (−y, x)` 的旋度是 `2`。 -/
theorem curl_rot (p : Point) : HasCurl (fun q => (-q.2, q.1)) p (1 + 1) :=
  ⟨1, -1, deriv_id p.1, deriv_neg (deriv_id p.2), by grind⟩

/-! ## Schwarz 定理（混合偏導可交換） -/

/-- 均值定理的乘法形式：`g(b) − g(a) = g'(c)·(b − a)`。 -/
theorem mvt_mul {g g' : Real → Real} {a b : Real} (hab : a < b)
    (hd : ∀ x, a ≤ x → x ≤ b → HasDerivAt g x (g' x)) :
    ∃ c, a < c ∧ c < b ∧ g b - g a = g' c * (b - a) := by
  obtain ⟨c, hac, hcb, hc⟩ := RealAnalysis.MVT hab
    (fun x h1 h2 => continuousAt_of_deriv (hd x h1 h2))
    (fun x h1 h2 => hd x (le_of_lt h1) (le_of_lt h2))
  refine ⟨c, hac, hcb, ?_⟩
  rw [hc, div_mul_cancel _ _ (Ne.symm (sub_pos hab).right)]

/-- `c ≤ x ≤ c + h ⇒ |x − c| ≤ h`。 -/
theorem abs_sub_le_of_mem {x c h : Real} (h1 : c ≤ x) (h2 : x ≤ c + h) : abs (x - c) ≤ h := by
  rw [abs_of_nonneg (sub_nonneg h1)]
  have hh := add_le_add_right h2 (-c)
  rwa [add_comm c h, add_assoc, add_right_neg, add_zero, ← sub_eq_add_neg] at hh

/-! ### 方框距離：讓 `Point → Real` 使用泛型極限 -/

/-- 方框距離 `max(|Δx|, |Δy|)`（不需開方；與歐氏距離 `dist` 定義同樣的鄰域）。 -/
noncomputable def boxDist (p q : Point) : Real := max (abs (p.1 - q.1)) (abs (p.2 - q.2))

/-- 兩個座標差都 `< δ` ⇒ 方框距離 `< δ`。 -/
theorem boxDist_lt {p q : Point} {δ : Real} (h1 : abs (p.1 - q.1) < δ)
    (h2 : abs (p.2 - q.2) < δ) : boxDist p q < δ := max_lt h1 h2

/-- 平面以方框距離作為 `DistSpace`，因此 `Limits` 的極限與連續直接適用於 `Point → Real`。 -/
noncomputable instance instDistSpaceBox : DistSpace Point Real where
  dist := boxDist

/-- 二階差分 `Δ(h) = f(x+h, y+h) − f(x+h, y) − (f(x, y+h) − f(x, y))`。 -/
noncomputable def secondDiff (f : Point → Real) (p : Point) (h : Real) : Real :=
  f (p.1 + h, p.2 + h) - f (p.1 + h, p.2) - (f (p.1, p.2 + h) - f (p.1, p.2))

/-- 先對 `x` 再對 `y` 用兩次均值定理：`Δ(h) = f_xy(ξ, η)·h·h`。 -/
theorem secondDiff_xy {f fx fxy : Point → Real} {p : Point} {r h : Real}
    (hh : 0 < h) (hhr : h < r)
    (hfx : ∀ q, boxDist q p < r → HasPartialX f q (fx q))
    (hfxy : ∀ q, boxDist q p < r → HasPartialY fx q (fxy q)) :
    ∃ ξ η, p.1 < ξ ∧ ξ < p.1 + h ∧ p.2 < η ∧ η < p.2 + h ∧
      secondDiff f p h = fxy (ξ, η) * h * h := by
  have hlt : ∀ c : Real, c < c + h := fun c => lt_add_of_pos hh
  have box : ∀ x y, p.1 ≤ x → x ≤ p.1 + h → p.2 ≤ y → y ≤ p.2 + h → boxDist (x, y) p < r :=
    fun x y h1 h2 h3 h4 => boxDist_lt (lt_of_le_of_lt (abs_sub_le_of_mem h1 h2) hhr)
      (lt_of_le_of_lt (abs_sub_le_of_mem h3 h4) hhr)
  have hy0 : p.2 ≤ p.2 := le_refl _
  have hyh : p.2 ≤ p.2 + h := le_of_lt (hlt p.2)
  -- φ(s) = f(s, y+h) − f(s, y)
  obtain ⟨ξ, hξ1, hξ2, hφ⟩ := mvt_mul (g := fun s => f (s, p.2 + h) - f (s, p.2))
    (g' := fun s => fx (s, p.2 + h) - fx (s, p.2)) (hlt p.1)
    (fun x h1 h2 => deriv_sub (hfx (x, p.2 + h) (box x _ h1 h2 hyh (le_refl _)))
      (hfx (x, p.2) (box x _ h1 h2 hy0 hyh)))
  -- ψ(t) = f_x(ξ, t)
  have hξ1' := le_of_lt hξ1
  have hξ2' := le_of_lt hξ2
  obtain ⟨η, hη1, hη2, hψ⟩ := mvt_mul (g := fun t => fx (ξ, t)) (g' := fun t => fxy (ξ, t))
    (hlt p.2) (fun y h1 h2 => hfxy (ξ, y) (box ξ y hξ1' hξ2' h1 h2))
  refine ⟨ξ, η, hξ1, hξ2, hη1, hη2, ?_⟩
  have e1 : p.1 + h - p.1 = h := by grind
  have e2 : p.2 + h - p.2 = h := by grind
  rw [e1] at hφ
  rw [e2] at hψ
  have hD : secondDiff f p h
      = (f (p.1 + h, p.2 + h) - f (p.1 + h, p.2)) - (f (p.1, p.2 + h) - f (p.1, p.2)) := rfl
  rw [hD, hφ]
  show (fx (ξ, p.2 + h) - fx (ξ, p.2)) * h = _
  rw [hψ]

/-- 先對 `y` 再對 `x`：`Δ(h) = f_yx(ξ, η)·h·h`。 -/
theorem secondDiff_yx {f fy fyx : Point → Real} {p : Point} {r h : Real}
    (hh : 0 < h) (hhr : h < r)
    (hfy : ∀ q, boxDist q p < r → HasPartialY f q (fy q))
    (hfyx : ∀ q, boxDist q p < r → HasPartialX fy q (fyx q)) :
    ∃ ξ η, p.1 < ξ ∧ ξ < p.1 + h ∧ p.2 < η ∧ η < p.2 + h ∧
      secondDiff f p h = fyx (ξ, η) * h * h := by
  have hlt : ∀ c : Real, c < c + h := fun c => lt_add_of_pos hh
  have box : ∀ x y, p.1 ≤ x → x ≤ p.1 + h → p.2 ≤ y → y ≤ p.2 + h → boxDist (x, y) p < r :=
    fun x y h1 h2 h3 h4 => boxDist_lt (lt_of_le_of_lt (abs_sub_le_of_mem h1 h2) hhr)
      (lt_of_le_of_lt (abs_sub_le_of_mem h3 h4) hhr)
  have hx0 : p.1 ≤ p.1 := le_refl _
  have hxh : p.1 ≤ p.1 + h := le_of_lt (hlt p.1)
  -- φ(t) = f(x+h, t) − f(x, t)
  obtain ⟨η, hη1, hη2, hφ⟩ := mvt_mul (g := fun t => f (p.1 + h, t) - f (p.1, t))
    (g' := fun t => fy (p.1 + h, t) - fy (p.1, t)) (hlt p.2)
    (fun y h1 h2 => deriv_sub (hfy (p.1 + h, y) (box _ y hxh (le_refl _) h1 h2))
      (hfy (p.1, y) (box _ y hx0 hxh h1 h2)))
  -- ψ(s) = f_y(s, η)
  have hη1' := le_of_lt hη1
  have hη2' := le_of_lt hη2
  obtain ⟨ξ, hξ1, hξ2, hψ⟩ := mvt_mul (g := fun s => fy (s, η)) (g' := fun s => fyx (s, η))
    (hlt p.1) (fun x h1 h2 => hfyx (x, η) (box x η h1 h2 hη1' hη2'))
  refine ⟨ξ, η, hξ1, hξ2, hη1, hη2, ?_⟩
  have e1 : p.1 + h - p.1 = h := by grind
  have e2 : p.2 + h - p.2 = h := by grind
  rw [e2] at hφ
  rw [e1] at hψ
  have hD : secondDiff f p h
      = (f (p.1 + h, p.2 + h) - f (p.1, p.2 + h)) - (f (p.1 + h, p.2) - f (p.1, p.2)) := by
    unfold secondDiff; grind
  rw [hD, hφ]
  show (fy (p.1 + h, η) - fy (p.1, η)) * h = _
  rw [hψ]

/-- 任意小則相等：`∀ ε > 0, |a − b| < ε ⇒ a = b`。 -/
theorem eq_of_abs_sub_lt {a b : Real} (h : ∀ ε, 0 < ε → abs (a - b) < ε) : a = b := by
  refine by_contra fun hne => ?_
  have hpos : 0 < abs (a - b) := by
    refine ⟨abs_nonneg _, fun h0 => hne ?_⟩
    cases le_total 0 (a - b) with
    | inl hn => rw [abs_of_nonneg hn] at h0; exact sub_eq_zero h0.symm
    | inr hn =>
      rw [abs_of_nonpos hn] at h0
      exact sub_eq_zero (by rw [← neg_neg (a - b), ← h0, neg_zero])
  exact lt_irrefl _ (h _ hpos)

/-- **Schwarz 定理**：若 `f_x, f_y, f_xy, f_yx` 在 `p` 的方框鄰域內存在，
    且 `f_xy`、`f_yx` 在 `p` 連續，則 `f_xy(p) = f_yx(p)`。 -/
theorem schwarz {f fx fy fxy fyx : Point → Real} {p : Point} {r : Real} (hr : 0 < r)
    (hfx : ∀ q, boxDist q p < r → HasPartialX f q (fx q))
    (hfy : ∀ q, boxDist q p < r → HasPartialY f q (fy q))
    (hfxy : ∀ q, boxDist q p < r → HasPartialY fx q (fxy q))
    (hfyx : ∀ q, boxDist q p < r → HasPartialX fy q (fyx q))
    (hc1 : ContinuousAt fxy p) (hc2 : ContinuousAt fyx p) : fxy p = fyx p := by
  refine eq_of_abs_sub_lt fun ε hε => ?_
  obtain ⟨δ1, hδ1, h1⟩ := hc1 (half ε) (half_pos hε)
  obtain ⟨δ2, hδ2, h2⟩ := hc2 (half ε) (half_pos hε)
  have hm : 0 < min (min δ1 δ2) r := lt_min (lt_min hδ1 hδ2) hr
  let h := half (min (min δ1 δ2) r)
  have hh : 0 < h := half_pos hm
  have hlt : h < min (min δ1 δ2) r := half_lt_self hm
  have hhr : h < r := lt_of_lt_of_le hlt (min_le_right _ _)
  have hh1 : h < δ1 := lt_of_lt_of_le hlt (le_trans _ _ _ (min_le_left _ _) (min_le_left _ _))
  have hh2 : h < δ2 := lt_of_lt_of_le hlt (le_trans _ _ _ (min_le_left _ _) (min_le_right _ _))
  obtain ⟨ξ, η, a1, a2, a3, a4, hA⟩ := secondDiff_xy hh hhr hfx hfxy
  obtain ⟨ξ', η', b1, b2, b3, b4, hB⟩ := secondDiff_yx hh hhr hfy hfyx
  have hne : h ≠ 0 := Ne.symm hh.right
  have heq : fxy (ξ, η) = fyx (ξ', η') :=
    mul_right_cancel hne (mul_right_cancel hne (by rw [← hA, ← hB]))
  have near : ∀ x y δ, p.1 < x → x < p.1 + h → p.2 < y → y < p.2 + h → h < δ →
      boxDist (x, y) p < δ := fun x y δ h1 h2 h3 h4 hδ =>
    boxDist_lt (lt_of_le_of_lt (abs_sub_le_of_mem (le_of_lt h1) (le_of_lt h2)) hδ)
      (lt_of_le_of_lt (abs_sub_le_of_mem (le_of_lt h3) (le_of_lt h4)) hδ)
  have ne : ∀ x y, p.1 < x → ((x, y) : Point) ≠ p := fun x y hx heq =>
    hx.right (congrArg Prod.fst heq).symm
  have e1 := h1 _ (ne ξ η a1) (near ξ η δ1 a1 a2 a3 a4 hh1)
  have e2 := h2 _ (ne ξ' η' b1) (near ξ' η' δ2 b1 b2 b3 b4 hh2)
  have hsplit : fxy p - fyx p = -(fxy (ξ, η) - fxy p) + (fyx (ξ', η') - fyx p) := by
    rw [heq]; grind
  rw [hsplit]
  refine lt_of_le_of_lt (abs_triangle _ _) ?_
  rw [abs_neg]
  have hs := add_lt_add_of_lt_of_le e1 (le_of_lt e2)
  rwa [half_add] at hs

/-- **梯度場的旋度為零**：`F = ∇f` 且混合偏導滿足 Schwarz 定理的條件，則 `curl F = 0`。 -/
theorem curl_grad {f fx fy fxy fyx : Point → Real} {p : Point} {r : Real} (hr : 0 < r)
    (hfx : ∀ q, boxDist q p < r → HasPartialX f q (fx q))
    (hfy : ∀ q, boxDist q p < r → HasPartialY f q (fy q))
    (hfxy : ∀ q, boxDist q p < r → HasPartialY fx q (fxy q))
    (hfyx : ∀ q, boxDist q p < r → HasPartialX fy q (fyx q))
    (hc1 : ContinuousAt fxy p) (hc2 : ContinuousAt fyx p) :
    HasCurl (fun q => (fx q, fy q)) p 0 := by
  have hp : boxDist p p < r := boxDist_lt (abs_sub_self_lt hr) (abs_sub_self_lt hr)
  refine ⟨fyx p, fxy p, hfyx p hp, hfxy p hp, ?_⟩
  rw [schwarz hr hfx hfy hfxy hfyx hc1 hc2, sub_self]

end Point

end Minilib
