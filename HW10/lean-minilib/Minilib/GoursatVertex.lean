/-
# Minilib.GoursatVertex

**例外點版的 Goursat 定理**：`g` 處處連續、除了一點 `e` 之外處處複可微，則以 `e` 為頂點的三角形上
`∫_△ g = 0`。**本層零公理**（用到完備性），依賴 `Goursat`。

1. **凸包**：`inHull T p`（`p = a + s(b − a) + u(c − a)`，`s, u ≥ 0`、`s + u ≤ 1`）；子三角形、套疊三角形的
   凸包都在原三角形的凸包內。**`goursat_avoid`**：凸包與 `e` 保持正距離 ⇒ 積分為 0。
2. **外積** `cross z w = Re z·Im w − Im z·Re w`，`|cross z w| ≤ |z||w|`；`e` 不在兩個「側三角形」的凸包附近。
3. **共線**時直接以直線的參數化化成實積分而伸縮為 0。
4. **`tri_vertex`**：反覆把靠近 `e` 的小三角形對半縮小，兩側三角形的積分為 0，小三角形的積分 → 0。
-/

import Minilib.Goursat

set_option autoImplicit false

namespace Minilib

namespace Complex

open LinearOrderedField Ring CommRing Real RealAnalysis Integral FTC

attribute [local instance] Classical.propDecidable

/-! ## 凸包 -/

/-- `p` 在三角形 `T` 的凸包內。 -/
def inHull (T : Tri) (p : Complex) : Prop :=
  ∃ s u : Real, 0 ≤ s ∧ 0 ≤ u ∧ s + u ≤ 1 ∧ p = T.a + ofReal s * (T.b - T.a) + ofReal u * (T.c - T.a)

theorem hull_a (T : Tri) : inHull T T.a :=
  ⟨0, 0, LinearOrderedField.le_refl _, LinearOrderedField.le_refl _, by grind, by rw [ofReal_zero]; grind⟩

theorem hull_sub {T : Tri} {p : Complex} (h : inHull (sub1 T) p ∨ inHull (sub2 T) p ∨ inHull (sub3 T) p ∨ inHull (sub4 T) p) :
    inHull T p := by
  have oh := ofReal_rhalf
  have hr := rhalf_pos; have hr2 := rhalf_add
  rcases h with ⟨s, u, hs, hu, hsu, rfl⟩ | ⟨s, u, hs, hu, hsu, rfl⟩ | ⟨s, u, hs, hu, hsu, rfl⟩ | ⟨s, u, hs, hu, hsu, rfl⟩
  · refine ⟨rhalf * s, rhalf * u, mul_nonneg (le_of_lt hr) hs, mul_nonneg (le_of_lt hr) hu, ?_, ?_⟩
    · have := mul_le_mul_right hsu (le_of_lt hr); grind
    · unfold sub1; simp only; rw [ofReal_mul, ofReal_mul, mid_eq, mid_eq]; grind
  · refine ⟨rhalf + rhalf * s, rhalf * u, by have := mul_nonneg (le_of_lt hr) hs; grind,
      mul_nonneg (le_of_lt hr) hu, ?_, ?_⟩
    · have := mul_le_mul_right hsu (le_of_lt hr); grind
    · unfold sub2; simp only; rw [ofReal_add, ofReal_mul, ofReal_mul, mid_eq, mid_eq]; grind
  · refine ⟨rhalf * s, rhalf + rhalf * u, mul_nonneg (le_of_lt hr) hs,
      by have := mul_nonneg (le_of_lt hr) hu; grind, ?_, ?_⟩
    · have := mul_le_mul_right hsu (le_of_lt hr); grind
    · unfold sub3; simp only; rw [ofReal_add, ofReal_mul, ofReal_mul, mid_eq, mid_eq]; grind
  · have h1 := mul_le_mul_right (show s ≤ 1 by grind) (le_of_lt hr)
    have h2 := mul_le_mul_right (show u ≤ 1 by grind) (le_of_lt hr)
    refine ⟨rhalf - rhalf * s, rhalf - rhalf * u, by grind, by grind, ?_, ?_⟩
    · have := mul_nonneg (le_of_lt hr) hs; have := mul_nonneg (le_of_lt hr) hu; grind
    · unfold sub4; simp only
      rw [show rhalf - rhalf * s = rhalf + -(rhalf * s) from rfl, show rhalf - rhalf * u = rhalf + -(rhalf * u) from rfl,
        ofReal_add, ofReal_add, ofReal_neg, ofReal_neg, ofReal_mul, ofReal_mul, mid_eq, mid_eq, mid_eq]; grind

theorem pick_cases (f : Complex → Complex) (T : Tri) :
    pick f T = sub1 T ∨ pick f T = sub2 T ∨ pick f T = sub3 T ∨ pick f T = sub4 T := by
  unfold pick
  by_cases h1 : abs (triOf f T) ≤ (1 + 1 + 1 + 1) * abs (triOf f (sub1 T))
  · rw [ite_eq_left h1]; exact Or.inl rfl
  rw [ite_eq_right h1]
  by_cases h2 : abs (triOf f T) ≤ (1 + 1 + 1 + 1) * abs (triOf f (sub2 T))
  · rw [ite_eq_left h2]; exact Or.inr (Or.inl rfl)
  rw [ite_eq_right h2]
  by_cases h3 : abs (triOf f T) ≤ (1 + 1 + 1 + 1) * abs (triOf f (sub3 T))
  · rw [ite_eq_left h3]; exact Or.inr (Or.inr (Or.inl rfl))
  rw [ite_eq_right h3]; exact Or.inr (Or.inr (Or.inr rfl))

theorem hull_nest (f : Complex → Complex) (T : Tri) : ∀ n p, inHull (nest f T n) p → inHull T p
  | 0, _, h => h
  | n + 1, p, h => by
    refine hull_nest f T n p (hull_sub ?_)
    rcases pick_cases f (nest f T n) with e | e | e | e <;> rw [show nest f T (n + 1) = pick f (nest f T n) from rfl, e] at h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

/-- **避開例外點的 Goursat**。 -/
theorem goursat_avoid {f f' : Complex → Complex} {e : Complex} (hf : CCont f)
    (hd : ∀ z, z ≠ e → HasCDerivAt f z (f' z)) (T : Tri) {ρ : Real} (hρ : 0 < ρ)
    (hT : ∀ p, inHull T p → ρ ≤ abs (p - e)) : triOf f T = 0 := by
  refine goursat_core hf T (fun z0 hz0 => hd z0 (fun he => ?_))
  obtain ⟨N, hN⟩ := perim_small hf T (c := 1 + 1 + 1 + 1) (by grind) hρ
  have h1 := hT _ (hull_nest f T N _ (hull_a _))
  have h2 := hz0 N
  rw [he] at h2
  grind

/-! ## 外積 -/

/-- 外積。 -/
noncomputable def cross (z w : Complex) : Real := z.re * w.im - z.im * w.re

theorem abs_cross_le (z w : Complex) : LinearOrderedField.abs (cross z w) ≤ abs z * abs w := by
  refine le_of_mul_self_le (mul_nonneg (abs_nonneg z) (abs_nonneg w)) ?_
  rw [← LinearOrderedField.abs_mul, abs_of_nonneg (sq_nonneg _),
    show abs z * abs w * (abs z * abs w) = (abs z * abs z) * (abs w * abs w) by grind, mul_self_abs, mul_self_abs]
  unfold cross normSq
  have := sq_nonneg (z.re * w.re + z.im * w.im)
  grind

theorem cross_lin (z v1 v2 : Complex) (α β : Real) :
    cross z (ofReal α * v1 + ofReal β * v2) = α * cross z v1 + β * cross z v2 := by
  unfold cross; show z.re * ((α * v1.im + 0 * v1.re) + (β * v2.im + 0 * v2.re))
    - z.im * ((α * v1.re - 0 * v1.im) + (β * v2.re - 0 * v2.im)) = _; grind

/-- 由外積給出的距離下界：`κ ≤ |α|·|D|` 或 `κ ≤ |β|·|D|` ⇒ `κ ≤ K·|αv₁ + βv₂|`（`K = |v₁| + |v₂| + 1`）。 -/
theorem lower_bound {v1 v2 : Complex} {α β κ : Real} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h : κ ≤ α * LinearOrderedField.abs (cross v1 v2) ∨ κ ≤ β * LinearOrderedField.abs (cross v1 v2)) :
    κ ≤ (abs v1 + abs v2 + 1) * abs (ofReal α * v1 + ofReal β * v2) := by
  have c1 := abs_cross_le v1 (ofReal α * v1 + ofReal β * v2)
  have c2 := abs_cross_le v2 (ofReal α * v1 + ofReal β * v2)
  rw [cross_lin] at c1 c2
  have s1 : cross v1 v1 = 0 := by unfold cross; grind
  have s2 : cross v2 v2 = 0 := by unfold cross; grind
  have s3 : cross v2 v1 = -cross v1 v2 := by unfold cross; grind
  rw [s1] at c1; rw [s2, s3] at c2
  rw [show α * 0 + β * cross v1 v2 = β * cross v1 v2 by grind, LinearOrderedField.abs_mul, abs_of_nonneg hβ] at c1
  rw [show α * -cross v1 v2 + β * 0 = -(α * cross v1 v2) by grind, abs_neg, LinearOrderedField.abs_mul,
    abs_of_nonneg hα] at c2
  have n0 := abs_nonneg (ofReal α * v1 + ofReal β * v2)
  have n1 := mul_nonneg (abs_nonneg v1) n0; have n2 := mul_nonneg (abs_nonneg v2) n0
  rcases h with h | h <;> grind

/-- 以 `|D|/8 ≤ K·|p − e|` 得到 `ρ`。 -/
theorem rho_of {D K : Real} (hD : 0 < D) (hK : 0 < K) :
    ∃ ρ, 0 < ρ ∧ ∀ x, D * rhalf * rhalf * rhalf ≤ K * x → ρ ≤ x := by
  have hr := rhalf_pos
  have h8 : 0 < D * rhalf * rhalf * rhalf := mul_pos (mul_pos (mul_pos hD hr) hr) hr
  refine ⟨D * rhalf * rhalf * rhalf * Field.inv K, mul_pos h8 (inv_pos hK), fun x hx => ?_⟩
  have ik := Field.mul_inv_cancel K (fun e => hK.2 e.symm)
  rcases le_total (D * rhalf * rhalf * rhalf * Field.inv K) x with h | h
  · exact h
  · rcases em (x = D * rhalf * rhalf * rhalf * Field.inv K) with hx' | hx'
    · rw [hx']; exact LinearOrderedField.le_refl _
    · exfalso
      have m := mul_lt_mul_right ⟨h, hx'⟩ hK
      have e : D * rhalf * rhalf * rhalf * Field.inv K * K = D * rhalf * rhalf * rhalf := by
        rw [show D * rhalf * rhalf * rhalf * Field.inv K * K = D * rhalf * rhalf * rhalf * (K * Field.inv K) by grind,
          ik, mul_one]
      have : K * x = x * K := CommRing.mul_comm _ _
      grind

theorem rhalf_val : rhalf + rhalf = 1 := rhalf_add

/-- 側三角形一：`⟨mid e u, u, v⟩` 的凸包離 `e` 有正距離（`cross ≠ 0`）。 -/
theorem side1_far (e u v : Complex) (hD : cross (u - e) (v - e) ≠ 0) :
    ∃ ρ, 0 < ρ ∧ ∀ p, inHull ⟨mid e u, u, v⟩ p → ρ ≤ abs (p - e) := by
  have hDp : 0 < LinearOrderedField.abs (cross (u - e) (v - e)) := abs_pos_of_ne hD
  obtain ⟨ρ, hρ, hρx⟩ := rho_of hDp (show 0 < abs (u - e) + abs (v - e) + 1 by
    have := abs_nonneg (u - e); have := abs_nonneg (v - e); grind)
  refine ⟨ρ, hρ, fun p ⟨s, w, hs, hw, hsw, hp⟩ => hρx _ ?_⟩
  have hr := rhalf_pos; have h2 := rhalf_add; have oh := ofReal_rhalf
  have ep : p - e = ofReal (rhalf + rhalf * s - rhalf * w) * (u - e) + ofReal w * (v - e) := by
    rw [show rhalf + rhalf * s - rhalf * w = rhalf + rhalf * s + -(rhalf * w) from rfl]
    simp only at hp; subst hp; simp only [ofReal_add, ofReal_neg, ofReal_mul, mid_eq]; grind
  rw [ep]
  have hw1 := mul_le_mul_right (show w ≤ 1 by grind) (le_of_lt hr)
  have hs0 := mul_nonneg (le_of_lt hr) hs
  refine lower_bound (by grind) hw ?_
  generalize LinearOrderedField.abs (cross (u - e) (v - e)) = D at hDp ⊢
  rcases le_total (rhalf * rhalf) w with h | h
  · right
    have := mul_le_mul_right h hDp.1
    have := mul_nonneg (mul_nonneg hDp.1 (le_of_lt hr)) (le_of_lt hr)
    have := mul_le_mul_right (show rhalf ≤ 1 by grind) (mul_nonneg (mul_nonneg hDp.1 (le_of_lt hr)) (le_of_lt hr))
    grind
  · left
    have hrr : rhalf * rhalf ≤ rhalf := by have := mul_le_mul_right (show rhalf ≤ 1 by grind) (le_of_lt hr); grind
    have hw' := mul_le_mul_right h (le_of_lt hr)
    have e1 : rhalf * rhalf * rhalf + rhalf * rhalf * rhalf = rhalf * rhalf := by
      have : rhalf * rhalf * (rhalf + rhalf) = rhalf * rhalf := by rw [h2, mul_one]
      grind
    -- `α = ½ + s/2 − w/2 ≥ ½ − 1/8 ≥ 1/8`
    have := mul_le_mul_right (show rhalf * rhalf * rhalf ≤ rhalf + rhalf * s - rhalf * w by
      have : rhalf * rhalf * rhalf ≤ rhalf * rhalf := by
        have := mul_le_mul_right (show rhalf ≤ 1 by grind) (mul_nonneg (le_of_lt hr) (le_of_lt hr)); grind
      grind) (le_of_lt hDp)
    grind

/-- 側三角形二：`⟨mid e u, v, mid v e⟩`。 -/
theorem side2_far (e u v : Complex) (hD : cross (u - e) (v - e) ≠ 0) :
    ∃ ρ, 0 < ρ ∧ ∀ p, inHull ⟨mid e u, v, mid v e⟩ p → ρ ≤ abs (p - e) := by
  have hDp : 0 < LinearOrderedField.abs (cross (u - e) (v - e)) := abs_pos_of_ne hD
  obtain ⟨ρ, hρ, hρx⟩ := rho_of hDp (show 0 < abs (u - e) + abs (v - e) + 1 by
    have := abs_nonneg (u - e); have := abs_nonneg (v - e); grind)
  refine ⟨ρ, hρ, fun p ⟨s, w, hs, hw, hsw, hp⟩ => hρx _ ?_⟩
  have hr := rhalf_pos; have h2 := rhalf_add; have oh := ofReal_rhalf
  have ep : p - e = ofReal (rhalf - rhalf * s - rhalf * w) * (u - e) + ofReal (s + rhalf * w) * (v - e) := by
    rw [show rhalf - rhalf * s - rhalf * w = rhalf + -(rhalf * s) + -(rhalf * w) from rfl]
    simp only at hp; subst hp; simp only [ofReal_add, ofReal_neg, ofReal_mul, mid_eq]; grind
  rw [ep]
  have hsw' := mul_le_mul_right hsw (le_of_lt hr)
  have hw0 := mul_nonneg (le_of_lt hr) hw
  refine lower_bound (by grind) (by grind) ?_
  generalize LinearOrderedField.abs (cross (u - e) (v - e)) = D at hDp ⊢
  have r3 : rhalf * rhalf * rhalf ≤ rhalf * rhalf := by
    have := mul_le_mul_right (show rhalf ≤ 1 by grind) (mul_nonneg (le_of_lt hr) (le_of_lt hr)); grind
  have r2 : rhalf * rhalf ≤ rhalf := by have := mul_le_mul_right (show rhalf ≤ 1 by grind) (le_of_lt hr); grind
  rcases le_total (rhalf * rhalf) (s + rhalf * w) with h | h
  · right
    have := mul_le_mul_right (show rhalf * rhalf * rhalf ≤ s + rhalf * w by grind) (le_of_lt hDp)
    grind
  · left
    -- `s ≤ 1/4`、`w/2 ≤ 1/4` ⇒ `α = (1 − s − w)/2 ≥ 1/8`
    have hs4 : s ≤ rhalf * rhalf := by grind
    have hw4 : rhalf * w ≤ rhalf * rhalf := by grind
    have hs2 := mul_le_mul_right hs4 (le_of_lt hr)
    have e1 : rhalf * rhalf * rhalf + rhalf * rhalf * rhalf = rhalf * rhalf := by
      have : rhalf * rhalf * (rhalf + rhalf) = rhalf * rhalf := by rw [h2, mul_one]
      grind
    have e2 : rhalf * rhalf + rhalf * rhalf = rhalf := by
      have : rhalf * (rhalf + rhalf) = rhalf := by rw [h2, mul_one]
      grind
    have := mul_le_mul_right (show rhalf * rhalf * rhalf ≤ rhalf - rhalf * s - rhalf * w by grind) (le_of_lt hDp)
    grind

/-! ## 共線的情形 -/

/-- 沿直線 `t ↦ e + t(w − e)` 的線段積分化成實積分之差。 -/
theorem segInt_line {g : Complex → Complex} (hc : CCont g) (e w : Complex) {L x y : Real}
    (hx : LinearOrderedField.abs x ≤ L) (hy : LinearOrderedField.abs y ≤ L) :
    segInt g (seg e w x) (seg e w y) =
      ⟨integral (segRe g e w) (-(L + 1)) y - integral (segRe g e w) (-(L + 1)) x,
       integral (segIm g e w) (-(L + 1)) y - integral (segIm g e w) (-(L + 1)) x⟩ := by
  have h01 : (0 : Real) ≤ 1 := le_of_lt zero_lt_one
  have hs : ∀ t, seg (seg e w x) (seg e w y) t = seg e w ((y - x) * t + x) := fun t => by
    unfold seg; rw [show y - x = y + -x from rfl]; simp only [ofReal_add, ofReal_mul, ofReal_neg]; grind
  have hd : seg e w y - seg e w x = ofReal (y - x) * (w - e) := seg_sub e w y x
  have bnd : ∀ t, 0 ≤ t → t ≤ 1 → -(L + 1) < (y - x) * t + x ∧ (y - x) * t + x < L + 1 := fun t h0 h1 => by
    have a1 := mul_le_mul_right (show x ≤ L by grind [LinearOrderedField.abs]) (show (0 : Real) ≤ 1 - t by grind)
    have a2 := mul_le_mul_right (show y ≤ L by grind [LinearOrderedField.abs]) h0
    have a3 := mul_le_mul_right (show -L ≤ x by grind [LinearOrderedField.abs]) (show (0 : Real) ≤ 1 - t by grind)
    have a4 := mul_le_mul_right (show -L ≤ y by grind [LinearOrderedField.abs]) h0
    constructor <;> grind
  have er : segRe g (seg e w x) (seg e w y) = fun t => segRe g e w ((y - x) * t + x) * (y - x) := funext fun t => by
    unfold segRe; rw [hs, hd, show g (seg e w ((y - x) * t + x)) * (ofReal (y - x) * (w - e))
      = ofReal (y - x) * (g (seg e w ((y - x) * t + x)) * (w - e)) by grind, re_ofReal_mul]; grind
  have ei : segIm g (seg e w x) (seg e w y) = fun t => segIm g e w ((y - x) * t + x) * (y - x) := funext fun t => by
    unfold segIm; rw [hs, hd, show g (seg e w ((y - x) * t + x)) * (ofReal (y - x) * (w - e))
      = ofReal (y - x) * (g (seg e w ((y - x) * t + x)) * (w - e)) by grind, im_ofReal_mul]; grind
  rw [segInt_eq, er, ei, integral_affine_prim (g := segRe g e w) (fun t => (seg_cont hc e w t).1) h01 bnd,
    integral_affine_prim (g := segIm g e w) (fun t => (seg_cont hc e w t).2) h01 bnd,
    show (y - x) * 1 + x = y by grind, show (y - x) * 0 + x = x by grind]

theorem segInt_self {g : Complex → Complex} (hc : CCont g) (e : Complex) : segInt g e e = 0 := by
  have h := segInt_line hc e e (L := 0) (x := 0) (y := 0) (by rw [abs_of_nonneg (LinearOrderedField.le_refl _)]; exact LinearOrderedField.le_refl _)
    (by rw [abs_of_nonneg (LinearOrderedField.le_refl _)]; exact LinearOrderedField.le_refl _)
  rw [seg_zero] at h; rw [h]; exact ext (by show _ - _ = (0 : Real); grind) (by show _ - _ = (0 : Real); grind)

/-- **共線三角形**：`v = e + λ(u − e)` ⇒ `∫_△ g = 0`。 -/
theorem tri_collinear {g : Complex → Complex} (hc : CCont g) (e u : Complex) (lam : Real) :
    tri g e u (seg e u lam) = 0 := by
  have hL0 : LinearOrderedField.abs (0 : Real) ≤ LinearOrderedField.abs lam + 1 := by
    rw [abs_of_nonneg (LinearOrderedField.le_refl _)]; have := LinearOrderedField.abs_nonneg lam; grind
  have hL1 : LinearOrderedField.abs (1 : Real) ≤ LinearOrderedField.abs lam + 1 := by
    rw [abs_of_nonneg (le_of_lt zero_lt_one)]; have := LinearOrderedField.abs_nonneg lam; grind
  have hLl : LinearOrderedField.abs lam ≤ LinearOrderedField.abs lam + 1 := by grind
  have h : tri g (seg e u 0) (seg e u 1) (seg e u lam) = 0 := by
    unfold tri
    rw [segInt_line hc e u hL0 hL1, segInt_line hc e u hL1 hLl, segInt_line hc e u hLl hL0]
    exact ext (by show _ + _ + _ = (0 : Real); grind) (by show _ + _ + _ = (0 : Real); grind)
  rwa [seg_zero, seg_one] at h

/-- 外積為 0 且 `u ≠ e` ⇒ `v` 在直線 `eu` 上。 -/
theorem collinear_of_cross {e u v : Complex} (hu : u ≠ e) (h : cross (u - e) (v - e) = 0) :
    ∃ lam, v = seg e u lam := by
  have hN : normSq (u - e) ≠ 0 := normSq_ne_zero (fun h' => hu (by grind))
  have iN := Field.mul_inv_cancel _ hN
  obtain ⟨U, hU⟩ : ∃ U, U = u - e := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = v - e := ⟨_, rfl⟩
  rw [← hU, ← hV] at h; rw [← hU] at hN iN
  unfold cross at h; unfold normSq at hN iN
  generalize Field.inv (U.re * U.re + U.im * U.im) = iv at iN
  refine ⟨(U.re * V.re + U.im * V.im) * iv, ?_⟩
  have key : V = ofReal ((U.re * V.re + U.im * V.im) * iv) * U := by
    apply ext
    · rw [re_ofReal_mul]
      have h1 : V.re = V.re * ((U.re * U.re + U.im * U.im) * iv) := by rw [iN, mul_one]
      have h2 : U.im * V.re * (U.im * iv) = U.re * V.im * (U.im * iv) := by rw [show U.im * V.re = U.re * V.im by grind]
      grind
    · rw [im_ofReal_mul]
      have h1 : V.im = V.im * ((U.re * U.re + U.im * U.im) * iv) := by rw [iN, mul_one]
      have h2 : U.re * V.im * (U.re * iv) = U.im * V.re * (U.re * iv) := by rw [show U.re * V.im = U.im * V.re by grind]
      grind
  unfold seg; rw [← hU]; grind

/-! ## 例外頂點 -/

/-- `2⁻ᵏ`。 -/
noncomputable def qh : Nat → Real
  | 0 => 1
  | k + 1 => rhalf * qh k

theorem qh_pos : ∀ k, 0 < qh k
  | 0 => zero_lt_one
  | k + 1 => mul_pos rhalf_pos (qh_pos k)

theorem qh_pw : ∀ k, qh k * pw2 k = 1
  | 0 => by show (1 : Real) * 1 = 1; grind
  | k + 1 => by
    show rhalf * qh k * ((1 + 1) * pw2 k) = 1
    rw [show rhalf * qh k * ((1 + 1) * pw2 k) = ((1 + 1) * rhalf) * (qh k * pw2 k) by grind, rhalf_two, qh_pw k, one_mul]

theorem qh_small {η : Real} (hη : 0 < η) : ∃ k, qh k < η := by
  obtain ⟨k, hk⟩ := archimedean (Field.inv η)
  refine ⟨k, ?_⟩
  have hpw := pw2_pos k; have hge := pw2_ge k; have hq := qh_pw k
  have ie := Field.mul_inv_cancel η (fun e => hη.2 e.symm)
  have m := mul_lt_mul_left (show Field.inv η < pw2 k by grind) hη
  rw [ie] at m
  rcases le_total η (qh k) with h | h
  · exfalso; have := mul_le_mul_right h (le_of_lt hpw); grind
  · rcases em (qh k = η) with e | e
    · exfalso; rw [e] at hq; grind
    · exact ⟨h, e⟩

/-- 靠近 `e` 的分解：`△(e, b, c) = △(e, b', c') + 兩個側三角形`。 -/
theorem tri_decomp {g : Complex → Complex} (hc : CCont g) (e b c : Complex) :
    tri g e b c = tri g e (mid e b) (mid c e) + triOf g ⟨mid e b, b, c⟩ + triOf g ⟨mid e b, c, mid c e⟩ := by
  unfold triOf tri; simp only
  rw [segInt_split hc e b, segInt_split hc c e, segInt_rev hc (mid c e) (mid e b), segInt_rev hc c (mid e b)]
  grind

theorem mid_seg_left (e u : Complex) (q : Real) : mid e (seg e u q) = seg e u (rhalf * q) := by
  have := ofReal_rhalf; rw [mid_eq]; unfold seg; rw [ofReal_mul]; grind

theorem mid_seg_right (e v : Complex) (q : Real) : mid (seg e v q) e = seg e v (rhalf * q) := by
  have := ofReal_rhalf; rw [mid_eq]; unfold seg; rw [ofReal_mul]; grind

theorem cross_scale (e u v : Complex) (q : Real) :
    cross (seg e u q - e) (seg e v q - e) = q * q * cross (u - e) (v - e) := by
  rw [show seg e u q - e = ofReal q * (u - e) by unfold seg; grind, show seg e v q - e = ofReal q * (v - e) by unfold seg; grind]
  unfold cross; rw [re_ofReal_mul, im_ofReal_mul, re_ofReal_mul, im_ofReal_mul]; grind

/-- **例外點版的 Goursat**：`g` 連續、除了頂點 `e` 外可微 ⇒ `∫_{△(e,u,v)} g = 0`。 -/
theorem tri_vertex {g g' : Complex → Complex} {e : Complex} (hc : CCont g)
    (hd : ∀ z, z ≠ e → HasCDerivAt g z (g' z)) (u v : Complex) : tri g e u v = 0 := by
  by_cases hD : cross (u - e) (v - e) = 0
  · by_cases hu : u = e
    · subst hu; unfold tri; rw [segInt_self hc, segInt_rev hc u v]; grind
    · obtain ⟨lam, rfl⟩ := collinear_of_cross hu hD; exact tri_collinear hc e u lam
  have step : ∀ k, tri g e u v = tri g e (seg e u (qh k)) (seg e v (qh k)) := by
    intro k; induction k with
    | zero => show _ = tri g e (seg e u 1) (seg e v 1); rw [seg_one, seg_one]
    | succ k ih =>
      have hDk : cross (seg e u (qh k) - e) (seg e v (qh k) - e) ≠ 0 := by
        rw [cross_scale]; have := qh_pos k; exact fun h0 => hD (by
          have hq : qh k * qh k ≠ 0 := fun h' => (mul_pos this this).2 h'.symm
          rcases Field.mul_eq_zero _ _ h0 with h1 | h1
          · exact absurd h1 hq
          · exact h1)
      obtain ⟨ρ1, hρ1, f1⟩ := side1_far e (seg e u (qh k)) (seg e v (qh k)) hDk
      obtain ⟨ρ2, hρ2, f2⟩ := side2_far e (seg e u (qh k)) (seg e v (qh k)) hDk
      rw [ih, tri_decomp hc, goursat_avoid hc hd _ hρ1 f1, goursat_avoid hc hd _ hρ2 f2, mid_seg_left, mid_seg_right]
      show _ = tri g e (seg e u (rhalf * qh k)) (seg e v (rhalf * qh k)); grind
  -- 估計
  obtain ⟨δ, hδ, hcont⟩ := hc e 1 zero_lt_one
  obtain ⟨P, hP⟩ : ∃ P, P = abs (u - e) + abs (v - u) + abs (e - v) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; have := abs_nonneg (u - e); have := abs_nonneg (v - u); have := abs_nonneg (e - v); grind
  obtain ⟨M, hM⟩ : ∃ M, M = abs (g e) + 1 := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; have := abs_nonneg (g e); grind
  refine abs_eq_zero (eq_zero_of_le_eps (abs_nonneg _) (C := (1 + 1) * M * P)
    (mul_nonneg (mul_nonneg (by grind) hM0) hP0) fun ε hε => ?_)
  have h2P : 0 < (1 + 1) * P + 1 := by grind
  obtain ⟨k, hk⟩ := qh_small (lt_min hε (mul_pos hδ (inv_pos h2P)))
  have hq := qh_pos k
  have hqε : qh k ≤ ε := le_of_lt (lt_of_lt_of_le hk (min_le_left _ _))
  have hqδ : (1 + 1) * (qh k * P) < δ := by
    have m := mul_lt_mul_right (lt_of_lt_of_le hk (min_le_right _ _)) h2P
    have ie := Field.mul_inv_cancel _ (fun e => h2P.2 e.symm)
    rw [show δ * Field.inv ((1 + 1) * P + 1) * ((1 + 1) * P + 1) = δ * (((1 + 1) * P + 1) * Field.inv ((1 + 1) * P + 1)) by grind,
      ie, mul_one] at m
    grind
  obtain ⟨S, hS⟩ : ∃ S : Tri, S = ⟨e, seg e u (qh k), seg e v (qh k)⟩ := ⟨_, rfl⟩
  have hper : perim S = qh k * P := by
    rw [hS, hP]; unfold perim; simp only
    rw [show seg e u (qh k) - e = ofReal (qh k) * (u - e) by unfold seg; grind,
      show seg e v (qh k) - seg e u (qh k) = ofReal (qh k) * (v - u) by unfold seg; grind,
      show e - seg e v (qh k) = ofReal (qh k) * (e - v) by unfold seg; grind,
      abs_mul, abs_mul, abs_mul, abs_ofReal, abs_of_nonneg (le_of_lt hq)]; grind
  have hK : ∀ z, abs (z - S.a) ≤ (1 + 1) * perim S → abs (g z) ≤ M := fun z hz => by
    rw [hper] at hz
    have := hcont z (by rw [hS] at hz; exact lt_of_le_of_lt hz hqδ)
    have t := abs_add (g z - g e) (g e); rw [show g z - g e + g e = g z by grind] at t
    grind
  obtain ⟨e1, e2, e3⟩ := edges_le S
  have hSa : S.a = e := by rw [hS]
  have hSb : S.b = seg e u (qh k) := by rw [hS]
  have hSc : S.c = seg e v (qh k) := by rw [hS]
  simp only [hSa, hSb, hSc] at e1 e2 e3
  have b1 := edge_bound hc (z0 := e) (S := S) hK (u := e) (v := seg e u (qh k))
    (by rw [hSa, show e - e = 0 by grind, abs_zero]; exact perim_nonneg S) e1
  have b2 := edge_bound hc (z0 := e) (S := S) hK (u := seg e u (qh k)) (v := seg e v (qh k))
    (by rw [hSa]; exact e1) e2
  have b3 := edge_bound hc (z0 := e) (S := S) hK (u := seg e v (qh k)) (v := e)
    (by rw [hSa, abs_sub_swap']; exact e3) e3
  rw [step k]
  unfold tri
  have t := abs_add3 (segInt g e (seg e u (qh k))) (segInt g (seg e u (qh k)) (seg e v (qh k))) (segInt g (seg e v (qh k)) e)
  have hsum : abs (seg e u (qh k) - e) + abs (seg e v (qh k) - seg e u (qh k)) + abs (e - seg e v (qh k)) = qh k * P := by
    rw [← hper, hS]; rfl
  have m1 := mul_le_mul_right hqε (mul_nonneg (mul_nonneg (by grind : (0 : Real) ≤ 1 + 1) hM0) hP0)
  have q := mul_le_mul_right (le_of_eq hsum) (mul_nonneg (by grind : (0 : Real) ≤ 1 + 1) hM0)
  grind

end Complex

end Minilib
