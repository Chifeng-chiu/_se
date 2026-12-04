/-
# Minilib.FTC

**微積分基本定理**。**本層零公理**。

- **第二部分**（`ftc2`）：`F' = f` 於 `(a, b)`、`F` 在 `[a, b]` 連續、`f` 在 `[a, b]` 連續 ⇒
  `∫ₐᵇ f = F(b) − F(a)`。在每個小區間上用 MVT：`F(xᵢ₊₁) − F(xᵢ) = f(ξᵢ)Δxᵢ`，
  與左端點 Riemann 和只差 `ε(b − a)`。
- **第一部分**（`ftc1`）：`f` 在 `[a, b]` 連續、`a < x < b` ⇒ `(∫ₐˣ f)' = f(x)`。
  由對區間可加性，`∫ₐʸ f − ∫ₐˣ f = ∫ₓʸ f`，再用 `f(x) ± ε` 夾住。
- **分部積分**（`integral_by_parts`）：對 `u·v` 用第二部分，再用線性。
-/

import Minilib.Integral

set_option autoImplicit false

namespace Minilib

namespace FTC

open LinearOrderedField Ring CommRing Field Real RealAnalysis Integral

/-! ## 第二部分 -/

/-- 沿分割累加 MVT：`|F(終點) − F(起點) − S(f)| ≤ ε·(終點 − 起點)`。 -/
theorem rsum_mvt {F f : Real → Real} {lo hi ε δ : Real}
    (hF : ContinuousOn F lo hi) (hd : ∀ t, lo < t → t < hi → HasDerivAt F t (f t))
    (hu : ∀ p q, lo ≤ p → p ≤ hi → lo ≤ q → q ≤ hi → abs (p - q) < δ → abs (f p - f q) ≤ ε) :
    ∀ (a : Real) (ps : List Real), List.Pairwise (· ≤ ·) (a :: ps) → Fine δ a ps →
    (∀ p, p ∈ a :: ps → lo ≤ p ∧ p ≤ hi) →
    abs (F (lastPt a ps) - F a - rsum f a ps) ≤ ε * (lastPt a ps - a)
  | a, [], _, _, _ => by
    show abs (F a - F a - 0) ≤ ε * (a - a)
    rw [sub_self, sub_self, sub_self, mul_zero, abs_of_nonneg (le_refl 0)]; exact le_refl 0
  | a, y :: t, h, hfine, hbd => by
    have h' := List.pairwise_cons.mp h
    have hay : a ≤ y := h'.1 y List.mem_cons_self
    have hbd' : ∀ p, p ∈ y :: t → lo ≤ p ∧ p ≤ hi := fun p hp => hbd p (List.mem_cons_of_mem _ hp)
    have ih := rsum_mvt hF hd hu y t h'.2 hfine.2 hbd'
    have ha := hbd a List.mem_cons_self
    have hy := hbd y (List.mem_cons_of_mem _ List.mem_cons_self)
    -- 第一段：`|F y − F a − f(a)(y − a)| ≤ ε(y − a)`
    have hstep : abs (F y - F a - f a * (y - a)) ≤ ε * (y - a) := by
      by_cases e : a = y
      · rw [← e]; grind [abs]
      · have hlt : a < y := ⟨hay, e⟩
        obtain ⟨c, hac, hcy, hc⟩ := MVT hlt
          (fun t h1 h2 => hF t (le_trans _ _ _ ha.1 h1) (le_trans _ _ _ h2 hy.2))
          (fun t h1 h2 => hd t (lt_of_le_of_lt ha.1 h1) (lt_of_lt_of_le h2 hy.2))
        have hya : y - a ≠ 0 := Ne.symm (sub_pos hlt).right
        have e : F y - F a = f c * (y - a) := by
          rw [hc, div_eq_mul_inv, mul_assoc, Field.inv_mul_cancel _ hya, mul_one]
        rw [e, show f c * (y - a) - f a * (y - a) = (f c - f a) * (y - a) by grind,
          abs_mul, abs_of_nonneg (sub_nonneg hay)]
        refine mul_le_mul_right (hu c a (le_trans _ _ _ ha.1 (le_of_lt hac))
          (le_trans _ _ _ (le_of_lt hcy) hy.2) ha.1 ha.2 ?_) (sub_nonneg hay)
        rw [abs_of_nonneg (sub_nonneg (le_of_lt hac))]
        exact lt_of_lt_of_le (add_lt_add_right hcy (-a)) (le_of_lt hfine.1)
    show abs (F (lastPt y t) - F a - (f a * (y - a) + rsum f y t)) ≤ ε * (lastPt y t - a)
    have e : F (lastPt y t) - F a - (f a * (y - a) + rsum f y t)
        = (F y - F a - f a * (y - a)) + (F (lastPt y t) - F y - rsum f y t) := by
      grind
    have e2 : ε * (lastPt y t - a) = ε * (y - a) + ε * (lastPt y t - y) := by
      grind
    rw [e, e2]
    exact le_trans _ _ _ (abs_triangle _ _) (add_le_add hstep ih)

/-- **微積分基本定理（第二部分）**：`∫ₐᵇ f = F(b) − F(a)`。 -/
theorem ftc2 {F f : Real → Real} {a b : Real} (hab : a ≤ b) (hF : ContinuousOn F a b)
    (hd : ∀ t, a < t → t < b → HasDerivAt F t (f t)) (hf : ContinuousOn f a b) :
    integral f a b = F b - F a := by
  have key := eq_zero_of_abs_le (sub_nonneg hab) (fun ε hε => by
    obtain ⟨δ, hδ, hu⟩ := heine_cantor hab hf ε hε
    obtain ⟨N, hN⟩ := step_small a b hδ
    have hlim := seq_add (seq_const (F b - F a)) (seq_neg (seq_shift' N (R_tendsTo hab hf)))
    refine abs_le_of_tendsTo hlim (fun n => ?_)
    have h := rsum_mvt hF hd (fun p q h1 h2 h3 h4 h5 => le_of_lt (hu p q h1 h2 h3 h4 h5)) a
      (unif a b (n + N)) (unif_sorted' hab _)
      (unif_fine (lt_of_le_of_lt (le_abs_self _) (hN _ (Nat.le_add_left N n))) a _)
      (unif_bounds hab _)
    rw [unif_last] at h
    exact h)
  have := congrArg (· + integral f a b) key
  rw [zero_add] at this
  rw [← this]; grind

/-! ## 第一部分 -/

theorem abs_sub_comm' (a b : Real) : abs (a - b) = abs (b - a) := by rw [sub_swap, abs_neg]

/-- 線性誤差 ⇒ 可微：`|F(y) − F(x) − L(y − x)| ≤ ε|y − x|`（`y` 夠近）⇒ `F'(x) = L`。 -/
theorem deriv_of_little_o {F : Real → Real} {x L : Real}
    (h : ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ y, y ≠ x → abs (y - x) < δ →
      abs (F y - F x - L * (y - x)) ≤ ε * abs (y - x)) :
    HasDerivAt F x L := by
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := h (half ε) (half_pos hε)
  refine ⟨δ, hδ, fun y hy hd => ?_⟩
  have hne : y - x ≠ 0 := fun h => hy (sub_eq_zero h)
  have hpos : 0 < abs (y - x) := abs_pos_of_ne hne
  have e : (F y - F x) / (y - x) - L = (F y - F x - L * (y - x)) * inv (y - x) := by
    rw [div_eq_mul_inv]
    show _ = (F y - F x + -(L * (y - x))) * inv (y - x)
    rw [right_distrib, neg_mul, mul_assoc L, Field.mul_inv_cancel _ hne, mul_one]; rfl
  show abs ((F y - F x) / (y - x) - L) < ε
  rw [e, abs_mul, abs_inv hne]
  have h1 := mul_le_mul_right (hb y hy hd) (le_of_lt (inv_pos hpos))
  rw [mul_assoc, Field.mul_inv_cancel _ (Ne.symm hpos.right), mul_one] at h1
  exact lt_of_le_of_lt h1 (half_lt_self hε)

/-- `[x, y]` 上 `|f − c| ≤ ε` ⇒ `|∫ₓʸ f − c(y − x)| ≤ ε(y − x)`。 -/
theorem integral_near {f : Real → Real} {x y c ε : Real} (hxy : x ≤ y) (hf : ContinuousOn f x y)
    (hb : ∀ t, x ≤ t → t ≤ y → abs (f t - c) ≤ ε) :
    abs (integral f x y - c * (y - x)) ≤ ε * (y - x) := by
  obtain ⟨h1, h2⟩ := integral_bounds (m := c - ε) (M := c + ε) hxy hf
    (fun t h1 h2 => by have := hb t h1 h2; grind [abs])
    (fun t h1 h2 => by have := hb t h1 h2; grind [abs])
  grind [abs]

/-- **微積分基本定理（第一部分）**：`f` 在 `[a, b]` 連續、`a < x < b` ⇒ `(∫ₐˣ f)' = f(x)`。 -/
theorem ftc1 {f : Real → Real} {a b x : Real} (hf : ContinuousOn f a b) (hax : a < x) (hxb : x < b) :
    HasDerivAt (fun t => integral f a t) x (f x) := by
  apply deriv_of_little_o
  intro ε hε
  obtain ⟨δ₁, hδ₁, hc⟩ := hf x (le_of_lt hax) (le_of_lt hxb) ε hε
  refine ⟨min δ₁ (min (x - a) (b - x)), lt_min hδ₁ (lt_min (sub_pos hax) (sub_pos hxb)), ?_⟩
  intro y hy hd
  have hd₁ : abs (y - x) < δ₁ := lt_of_lt_of_le hd (min_le_left _ _)
  have hd₂ : abs (y - x) < x - a := lt_of_lt_of_le hd (le_trans _ _ _ (min_le_right _ _) (min_le_left _ _))
  have hd₃ : abs (y - x) < b - x := lt_of_lt_of_le hd (le_trans _ _ _ (min_le_right _ _) (min_le_right _ _))
  have hay : a < y := by grind [abs]
  have hyb : y < b := by grind [abs]
  -- `[min, max]` 上 `|f t − f x| ≤ ε`
  have hnear : ∀ t, abs (t - x) < δ₁ → abs (f t - f x) ≤ ε := fun t ht => by
    by_cases e : t = x
    · rw [e]; grind [abs]
    · exact le_of_lt (hc t e ht)
  have hsub : ∀ u v, a ≤ u → v ≤ b → ContinuousOn f u v := fun u v hu hv t h1 h2 =>
    hf t (le_trans _ _ _ hu h1) (le_trans _ _ _ h2 hv)
  rcases le_total x y with hxy | hyx
  · rw [integral_add_interval (le_of_lt hax) hxy (hsub a y (le_refl a) (le_of_lt hyb)),
      show integral f a x + integral f x y - integral f a x = integral f x y by
        grind,
      abs_of_nonneg (sub_nonneg hxy)]
    exact integral_near hxy (hsub x y (le_of_lt hax) (le_of_lt hyb)) (fun t h1 h2 => hnear t (by
      rw [abs_of_nonneg (sub_nonneg h1)]
      exact lt_of_le_of_lt (add_le_add_right h2 (-x)) (lt_of_le_of_lt (le_abs_self _) hd₁)))
  · rw [integral_add_interval (le_of_lt hay) hyx (hsub a x (le_refl a) (le_of_lt hxb)),
      show integral f a y - (integral f a y + integral f y x) - f x * (y - x)
        = -(integral f y x - f x * (x - y)) by grind,
      abs_neg, abs_sub_comm' y x, abs_of_nonneg (sub_nonneg hyx)]
    exact integral_near hyx (hsub y x (le_of_lt hay) (le_of_lt hxb)) (fun t h1 h2 => hnear t (by
      rw [abs_sub_comm' t x, abs_of_nonneg (sub_nonneg h2)]
      refine lt_of_le_of_lt (add_le_add_left (neg_le_neg h1) x) ?_
      rw [abs_sub_comm' y x] at hd₁
      exact lt_of_le_of_lt (le_abs_self _) hd₁))

/-! ## 分部積分 -/

/-- **分部積分**：`∫ₐᵇ u·v' = u(b)v(b) − u(a)v(a) − ∫ₐᵇ u'·v`。 -/
theorem integral_by_parts {u v u' v' : Real → Real} {a b : Real} (hab : a ≤ b)
    (hu : ∀ t, HasDerivAt u t (u' t)) (hv : ∀ t, HasDerivAt v t (v' t))
    (hu' : ContinuousOn u' a b) (hv' : ContinuousOn v' a b) :
    integral (fun x => u x * v' x) a b = u b * v b - u a * v a - integral (fun x => u' x * v x) a b := by
  have c1 : ContinuousOn (fun x => u' x * v x) a b := fun t h1 h2 =>
    continuousAt_mul (hu' t h1 h2) (continuousAt_of_deriv (hv t))
  have c2 : ContinuousOn (fun x => u x * v' x) a b := fun t h1 h2 =>
    continuousAt_mul (continuousAt_of_deriv (hu t)) (hv' t h1 h2)
  have h := ftc2 (F := fun x => u x * v x) (f := fun x => u' x * v x + u x * v' x) hab
    (fun t _ _ => continuousAt_of_deriv (deriv_mul (hu t) (hv t)))
    (fun t _ _ => deriv_mul (hu t) (hv t))
    (fun t h1 h2 => continuousAt_add (c1 t h1 h2) (c2 t h1 h2))
  rw [integral_add hab c1 c2] at h
  generalize integral (fun x => u' x * v x) a b = A at h ⊢
  generalize integral (fun x => u x * v' x) a b = B at h ⊢
  rw [← h]; grind

end FTC

end Minilib
