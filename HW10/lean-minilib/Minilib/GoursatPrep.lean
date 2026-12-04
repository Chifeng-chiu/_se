/-
# Minilib.GoursatPrep

**Goursat 定理的準備**：線性函數沿三角形積分為 0、三角形的周長減半、套疊三角形序列。
**本層零公理**（用到完備性），依賴 `SegIntAlg`、`CExpDeriv`。

- `ccont_of_deriv`：處處複可微 ⇒ 連續。`segInt_add`、`tri_add`：積分對被積函數線性。
- **`tri_linear`**：`∫_△ (p + qz) dz = 0`（有原函數 `pz + qz²/2`）。
- `Tri`、`perim`、四個中點子三角形 `sub1`–`sub4`：**每個子三角形的周長是一半**；頂點跳動 `≤` 周長；
  三角形邊上的點離頂點 `a` 不超過 `2·周長`。
- `pick`：選出 `|∫| ≥ |∫_△|/4` 的子三角形；**`nest`**：套疊序列，`|∫_{△₀}| ≤ 4ⁿ|∫_{△ₙ}|`、`2ⁿ·perim △ₙ = perim △₀`。
-/

import Minilib.SegIntAlg
import Minilib.CExpDeriv

set_option autoImplicit false

namespace Minilib

namespace Complex

open LinearOrderedField Ring CommRing Real RealAnalysis Integral FTC

attribute [local instance] Classical.propDecidable

/-- **處處複可微 ⇒ 連續**。 -/
theorem ccont_of_deriv {f f' : Complex → Complex} (hd : ∀ z, HasCDerivAt f z (f' z)) : CCont f := fun z ε hε => by
  obtain ⟨δ, hδ, hl⟩ := cderiv_lip (hd z)
  obtain ⟨η, hη, _, hηc⟩ := small_mul (by have := abs_nonneg (f' z); grind : (0 : Real) ≤ abs (f' z) + 1) hε
  refine ⟨LinearOrderedField.min δ η, lt_min hδ hη, fun w hw => ?_⟩
  have h1 := hl w (lt_of_lt_of_le hw (min_le_left _ _))
  have h2 := hηc _ (abs_nonneg _) (lt_of_lt_of_le hw (min_le_right _ _))
  grind

theorem segInt_add {f g : Complex → Complex} (hf : CCont f) (hg : CCont g) (a b : Complex) :
    segInt (fun z => f z + g z) a b = segInt f a b + segInt g a b := by
  have h01 : (0 : Real) ≤ 1 := le_of_lt zero_lt_one
  have er : segRe (fun z => f z + g z) a b = fun t => segRe f a b t + segRe g a b t := funext fun t => by
    unfold segRe; rw [show (f (seg a b t) + g (seg a b t)) * (b - a)
      = f (seg a b t) * (b - a) + g (seg a b t) * (b - a) by grind]; rfl
  have ei : segIm (fun z => f z + g z) a b = fun t => segIm f a b t + segIm g a b t := funext fun t => by
    unfold segIm; rw [show (f (seg a b t) + g (seg a b t)) * (b - a)
      = f (seg a b t) * (b - a) + g (seg a b t) * (b - a) by grind]; rfl
  rw [segInt_eq, segInt_eq, segInt_eq, er, ei,
    integral_add (f := segRe f a b) (g := segRe g a b) h01 (fun t _ _ => (seg_cont hf a b t).1)
      (fun t _ _ => (seg_cont hg a b t).1),
    integral_add (f := segIm f a b) (g := segIm g a b) h01 (fun t _ _ => (seg_cont hf a b t).2)
      (fun t _ _ => (seg_cont hg a b t).2)]
  rfl

theorem tri_add {f g : Complex → Complex} (hf : CCont f) (hg : CCont g) (a b c : Complex) :
    tri (fun z => f z + g z) a b c = tri f a b c + tri g a b c := by
  unfold tri; rw [segInt_add hf hg, segInt_add hf hg, segInt_add hf hg]; grind

/-- 線性函數 `p + qz` 有原函數 `pz + q·z²/2`。 -/
theorem hasCDerivAt_lin_prim (p q z : Complex) :
    HasCDerivAt (fun w => p * w + q * (half * (w * w))) z (p + q * z) := by
  have h := hasCDerivAt_add (hasCDerivAt_const_mul p (hasCDerivAt_id z))
    (hasCDerivAt_const_mul q (hasCDerivAt_const_mul half (hasCDerivAt_sq z)))
  refine hasCDerivAt_congr h ?_
  have := half_two
  have e : half * (z + z) = z := by
    rw [show half * (z + z) = half * (1 + 1) * z by grind, this, one_mul]
  rw [e]; grind

/-- **線性函數沿三角形積分為 0**。 -/
theorem tri_linear (p q a b c : Complex) : tri (fun z => p + q * z) a b c = 0 := by
  have hd := fun z => hasCDerivAt_lin_prim p q z
  have hc := ccont_of_deriv (f' := fun z => q) (fun z =>
    hasCDerivAt_congr (hasCDerivAt_add (hasCDerivAt_const p z) (hasCDerivAt_const_mul q (hasCDerivAt_id z)))
      (by grind))
  unfold tri
  rw [segInt_primitive hd hc, segInt_primitive hd hc, segInt_primitive hd hc]; grind

/-! ## 三角形、周長、子三角形 -/

/-- 三角形（三個頂點）。 -/
structure Tri where
  a : Complex
  b : Complex
  c : Complex

/-- 周長。 -/
noncomputable def perim (T : Tri) : Real := abs (T.b - T.a) + abs (T.c - T.b) + abs (T.a - T.c)

noncomputable def triOf (f : Complex → Complex) (T : Tri) : Complex := tri f T.a T.b T.c

noncomputable def sub1 (T : Tri) : Tri := ⟨T.a, mid T.a T.b, mid T.c T.a⟩
noncomputable def sub2 (T : Tri) : Tri := ⟨mid T.a T.b, T.b, mid T.b T.c⟩
noncomputable def sub3 (T : Tri) : Tri := ⟨mid T.c T.a, mid T.b T.c, T.c⟩
noncomputable def sub4 (T : Tri) : Tri := ⟨mid T.b T.c, mid T.c T.a, mid T.a T.b⟩

theorem triOf_subdiv {f : Complex → Complex} (hf : CCont f) (T : Tri) :
    triOf f T = triOf f (sub1 T) + triOf f (sub2 T) + triOf f (sub3 T) + triOf f (sub4 T) :=
  tri_subdiv hf T.a T.b T.c

theorem mid_eq (x y : Complex) : mid x y = ofReal rhalf * x + ofReal rhalf * y := by
  have := ofReal_rhalf; unfold mid seg; grind

theorem abs_half_mul (z : Complex) : abs (ofReal rhalf * z) = rhalf * abs z := by
  rw [abs_mul, abs_ofReal, abs_of_nonneg (le_of_lt rhalf_pos)]

theorem abs_sub_swap' (x y : Complex) : abs (x - y) = abs (y - x) := by
  rw [show x - y = -(y - x) by grind, abs_neg']

/-- 子三角形各邊都是原三角形某邊的一半。 -/
theorem perim_of {S : Tri} {u1 u2 u3 : Complex} (e1 : S.b - S.a = ofReal rhalf * u1)
    (e2 : S.c - S.b = ofReal rhalf * u2) (e3 : S.a - S.c = ofReal rhalf * u3) :
    perim S = rhalf * (abs u1 + abs u2 + abs u3) := by
  unfold perim; rw [e1, e2, e3, abs_half_mul, abs_half_mul, abs_half_mul]; grind

theorem perim_sub1 (T : Tri) : perim (sub1 T) = rhalf * perim T := by
  have := ofReal_rhalf
  rw [perim_of (S := sub1 T) (u1 := T.b - T.a) (u2 := T.c - T.b) (u3 := T.a - T.c)
    (by show mid T.a T.b - T.a = _; rw [mid_eq]; grind) (by show mid T.c T.a - mid T.a T.b = _; rw [mid_eq, mid_eq]; grind)
    (by show T.a - mid T.c T.a = _; rw [mid_eq]; grind)]; rfl

theorem perim_sub2 (T : Tri) : perim (sub2 T) = rhalf * perim T := by
  have := ofReal_rhalf
  rw [perim_of (S := sub2 T) (u1 := T.b - T.a) (u2 := T.c - T.b) (u3 := T.a - T.c)
    (by show T.b - mid T.a T.b = _; rw [mid_eq]; grind) (by show mid T.b T.c - T.b = _; rw [mid_eq]; grind)
    (by show mid T.a T.b - mid T.b T.c = _; rw [mid_eq, mid_eq]; grind)]; rfl

theorem perim_sub3 (T : Tri) : perim (sub3 T) = rhalf * perim T := by
  have := ofReal_rhalf
  rw [perim_of (S := sub3 T) (u1 := T.b - T.a) (u2 := T.c - T.b) (u3 := T.a - T.c)
    (by show mid T.b T.c - mid T.c T.a = _; rw [mid_eq, mid_eq]; grind) (by show T.c - mid T.b T.c = _; rw [mid_eq]; grind)
    (by show mid T.c T.a - T.c = _; rw [mid_eq]; grind)]; rfl

theorem perim_sub4 (T : Tri) : perim (sub4 T) = rhalf * perim T := by
  have := ofReal_rhalf
  rw [perim_of (S := sub4 T) (u1 := T.a - T.b) (u2 := T.b - T.c) (u3 := T.c - T.a)
    (by show mid T.c T.a - mid T.b T.c = _; rw [mid_eq, mid_eq]; grind)
    (by show mid T.a T.b - mid T.c T.a = _; rw [mid_eq, mid_eq]; grind)
    (by show mid T.b T.c - mid T.a T.b = _; rw [mid_eq, mid_eq]; grind),
    abs_sub_swap' T.a T.b, abs_sub_swap' T.b T.c, abs_sub_swap' T.c T.a]
  unfold perim; grind

theorem perim_nonneg (T : Tri) : 0 ≤ perim T := by
  unfold perim; have := abs_nonneg (T.b - T.a); have := abs_nonneg (T.c - T.b); have := abs_nonneg (T.a - T.c); grind

/-- 三邊都不超過周長。 -/
theorem edges_le (T : Tri) : abs (T.b - T.a) ≤ perim T ∧ abs (T.c - T.b) ≤ perim T ∧ abs (T.a - T.c) ≤ perim T := by
  unfold perim; have := abs_nonneg (T.b - T.a); have := abs_nonneg (T.c - T.b); have := abs_nonneg (T.a - T.c)
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- 子三角形的頂點 `a` 離原頂點 `a` 不超過周長。 -/
theorem jump_le (T : Tri) :
    abs ((sub1 T).a - T.a) ≤ perim T ∧ abs ((sub2 T).a - T.a) ≤ perim T ∧
      abs ((sub3 T).a - T.a) ≤ perim T ∧ abs ((sub4 T).a - T.a) ≤ perim T := by
  have := ofReal_rhalf
  obtain ⟨e1, e2, e3⟩ := edges_le T
  have hr := rhalf_pos
  have hr1 : rhalf ≤ 1 := by have := rhalf_add; grind
  have n1 := abs_nonneg (T.b - T.a); have n3 := abs_nonneg (T.a - T.c); have n2 := abs_nonneg (T.c - T.b)
  have m1 := mul_le_mul_right hr1 n1; have m3 := mul_le_mul_right hr1 n3
  unfold sub1 sub2 sub3 sub4; simp only
  refine ⟨by rw [show T.a - T.a = 0 by grind, abs_zero]; exact perim_nonneg T, ?_, ?_, ?_⟩
  · rw [show mid T.a T.b - T.a = ofReal rhalf * (T.b - T.a) by rw [mid_eq]; grind, abs_half_mul]; grind
  · rw [show mid T.c T.a - T.a = ofReal rhalf * (T.c - T.a) by rw [mid_eq]; grind, abs_half_mul,
      abs_sub_swap' T.c T.a]; grind
  · have t := abs_add (ofReal rhalf * (T.b - T.a)) (ofReal rhalf * (T.c - T.a))
    rw [abs_half_mul, abs_half_mul, abs_sub_swap' T.c T.a,
      show ofReal rhalf * (T.b - T.a) + ofReal rhalf * (T.c - T.a) = mid T.b T.c - T.a by rw [mid_eq]; grind] at t
    unfold perim at e1 e3 ⊢; grind

/-- 邊上的點：`|seg u v t − a| ≤ 2·周長`（`u, v` 是頂點）。 -/
theorem seg_near {T : Tri} {u v : Complex} (hu : abs (u - T.a) ≤ perim T) (huv : abs (v - u) ≤ perim T)
    {t : Real} (h0 : 0 ≤ t) (h1 : t ≤ 1) : abs (seg u v t - T.a) ≤ (1 + 1) * perim T := by
  have t1 := abs_add (u - T.a) (ofReal t * (v - u))
  rw [show u - T.a + ofReal t * (v - u) = seg u v t - T.a by unfold seg; grind, abs_mul, abs_ofReal,
    abs_of_nonneg h0] at t1
  have := mul_le_mul_right h1 (abs_nonneg (v - u)); grind

/-! ## 選取與套疊 -/

/-- 選出 `4|∫| ≥ |∫_△|` 的子三角形。 -/
noncomputable def pick (f : Complex → Complex) (T : Tri) : Tri :=
  if abs (triOf f T) ≤ (1 + 1 + 1 + 1) * abs (triOf f (sub1 T)) then sub1 T
  else if abs (triOf f T) ≤ (1 + 1 + 1 + 1) * abs (triOf f (sub2 T)) then sub2 T
  else if abs (triOf f T) ≤ (1 + 1 + 1 + 1) * abs (triOf f (sub3 T)) then sub3 T
  else sub4 T

theorem pick_spec {f : Complex → Complex} (hf : CCont f) (T : Tri) :
    abs (triOf f T) ≤ (1 + 1 + 1 + 1) * abs (triOf f (pick f T)) ∧ perim (pick f T) = rhalf * perim T ∧
      abs ((pick f T).a - T.a) ≤ perim T := by
  obtain ⟨j1, j2, j3, j4⟩ := jump_le T
  unfold pick
  by_cases h1 : abs (triOf f T) ≤ (1 + 1 + 1 + 1) * abs (triOf f (sub1 T))
  · rw [ite_eq_left h1]; exact ⟨h1, perim_sub1 T, j1⟩
  rw [ite_eq_right h1]
  by_cases h2 : abs (triOf f T) ≤ (1 + 1 + 1 + 1) * abs (triOf f (sub2 T))
  · rw [ite_eq_left h2]; exact ⟨h2, perim_sub2 T, j2⟩
  rw [ite_eq_right h2]
  by_cases h3 : abs (triOf f T) ≤ (1 + 1 + 1 + 1) * abs (triOf f (sub3 T))
  · rw [ite_eq_left h3]; exact ⟨h3, perim_sub3 T, j3⟩
  rw [ite_eq_right h3]
  refine ⟨?_, perim_sub4 T, j4⟩
  have hs := triOf_subdiv hf T
  have t1 := abs_add (triOf f (sub1 T) + triOf f (sub2 T) + triOf f (sub3 T)) (triOf f (sub4 T))
  have t2 := abs_add (triOf f (sub1 T) + triOf f (sub2 T)) (triOf f (sub3 T))
  have t3 := abs_add (triOf f (sub1 T)) (triOf f (sub2 T))
  rw [← hs] at t1
  rcases le_total (abs (triOf f T)) ((1 + 1 + 1 + 1) * abs (triOf f (sub4 T))) with h | h
  · exact h
  · exfalso
    have n1 : ¬ abs (triOf f T) ≤ (1 + 1 + 1 + 1) * abs (triOf f (sub1 T)) := h1
    grind

/-- 套疊序列 `△ₙ`。 -/
noncomputable def nest (f : Complex → Complex) (T : Tri) : Nat → Tri
  | 0 => T
  | n + 1 => pick f (nest f T n)

/-- `2ⁿ`（實數）。 -/
noncomputable def pw2 : Nat → Real
  | 0 => 1
  | n + 1 => (1 + 1) * pw2 n

theorem pw2_pos : ∀ n, 0 < pw2 n
  | 0 => zero_lt_one
  | n + 1 => mul_pos (by grind) (pw2_pos n)

theorem pw2_ge : ∀ n, natCast n + 1 ≤ pw2 n
  | 0 => by show natCast 0 + 1 ≤ (1 : Real); rw [show natCast 0 = (0 : Real) from rfl]; grind
  | n + 1 => by
    show natCast n + 1 + 1 ≤ (1 + 1) * pw2 n
    have := pw2_ge n; have := natCast_nonneg n; grind

theorem rhalf_two : (1 + 1) * rhalf = 1 := by have := rhalf_add; grind

/-- **套疊序列的性質**。 -/
theorem nest_spec {f : Complex → Complex} (hf : CCont f) (T : Tri) : ∀ n,
    abs (triOf f T) ≤ pw2 n * pw2 n * abs (triOf f (nest f T n)) ∧ pw2 n * perim (nest f T n) = perim T
  | 0 => by
    show abs (triOf f T) ≤ 1 * 1 * abs (triOf f T) ∧ 1 * perim T = perim T
    constructor <;> grind
  | n + 1 => by
    obtain ⟨ih1, ih2⟩ := nest_spec hf T n
    obtain ⟨p1, p2, _⟩ := pick_spec hf (nest f T n)
    show _ ≤ (1 + 1) * pw2 n * ((1 + 1) * pw2 n) * abs (triOf f (pick f (nest f T n)))
      ∧ (1 + 1) * pw2 n * perim (pick f (nest f T n)) = perim T
    have hq := mul_nonneg (le_of_lt (pw2_pos n)) (le_of_lt (pw2_pos n))
    have m := mul_le_mul_right p1 hq
    have hr := rhalf_two
    constructor
    · grind
    · rw [p2]
      have e : (1 + 1) * pw2 n * (rhalf * perim (nest f T n)) = ((1 + 1) * rhalf) * (pw2 n * perim (nest f T n)) := by
        grind
      rw [e, hr, one_mul, ih2]

theorem nest_jump {f : Complex → Complex} (hf : CCont f) (T : Tri) (n : Nat) :
    abs ((nest f T (n + 1)).a - (nest f T n).a) ≤ perim (nest f T n) ∧
      perim (nest f T n) = (1 + 1) * perim (nest f T (n + 1)) := by
  obtain ⟨_, p2, p3⟩ := pick_spec hf (nest f T n)
  refine ⟨p3, ?_⟩
  show _ = (1 + 1) * perim (pick f (nest f T n))
  rw [p2, show (1 + 1) * (rhalf * perim (nest f T n)) = ((1 + 1) * rhalf) * perim (nest f T n) by grind, rhalf_two,
    one_mul]

end Complex

end Minilib
