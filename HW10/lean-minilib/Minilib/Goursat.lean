/-
# Minilib.Goursat

**Goursat 定理**：處處複可微（整函數）`f` 沿任何三角形的積分為 0——不假設導數連續。
**本層零公理**（用到完備性），依賴 `GoursatPrep`。

證明（教科書的四分法）：

1. 套疊三角形 `△ₙ`：`|∫_{△₀}| ≤ 4ⁿ|∫_{△ₙ}|`，周長 `pₙ = p₀/2ⁿ`。
2. 頂點 `aₙ` 是 Cauchy 數列（`|aₙ₊ₖ − aₙ| ≤ 2pₙ`），收斂到 `z₀`，且 `|aₙ − z₀| ≤ 4pₙ`。
3. 在 `z₀` 可微：`f(z) = f(z₀) + f'(z₀)(z − z₀) + E(z)`，`|E(z)| ≤ ε|z − z₀|`；線性部分沿三角形積分為 0。
4. ML 估計：`|∫_{△ₙ} f| = |∫_{△ₙ} E| ≤ 12ε pₙ²`，所以 `|∫_{△₀} f| ≤ 12ε p₀²`；`ε` 任意 ⇒ 0。
-/

import Minilib.GoursatPrep

set_option autoImplicit false

namespace Minilib

namespace Complex

open LinearOrderedField Ring CommRing Real RealAnalysis Integral FTC

/-- `|aₙ₊ₖ − aₙ| ≤ 2pₙ − 2pₙ₊ₖ`。 -/
theorem nest_cauchy {f : Complex → Complex} (hf : CCont f) (T : Tri) (n : Nat) : ∀ k,
    abs ((nest f T (n + k)).a - (nest f T n).a) ≤ (1 + 1) * perim (nest f T n) - (1 + 1) * perim (nest f T (n + k))
  | 0 => by rw [show (nest f T (n + 0)).a - (nest f T n).a = 0 by rw [Nat.add_zero]; grind, abs_zero, Nat.add_zero]; grind
  | k + 1 => by
    have ih := nest_cauchy hf T n k
    obtain ⟨j, e⟩ := nest_jump hf T (n + k)
    have t := abs_add ((nest f T (n + k + 1)).a - (nest f T (n + k)).a) ((nest f T (n + k)).a - (nest f T n).a)
    rw [show (nest f T (n + k + 1)).a - (nest f T (n + k)).a + ((nest f T (n + k)).a - (nest f T n).a)
      = (nest f T (n + k + 1)).a - (nest f T n).a by grind] at t
    show _ ≤ _ - (1 + 1) * perim (nest f T (n + k + 1))
    grind

theorem perim_anti {f : Complex → Complex} (hf : CCont f) (T : Tri) (n k : Nat) :
    perim (nest f T (n + k)) ≤ perim (nest f T n) := by
  have := nest_cauchy hf T n k; have := abs_nonneg ((nest f T (n + k)).a - (nest f T n).a); grind

/-- 周長可以任意小：`c·pₙ < ε`。 -/
theorem perim_small {f : Complex → Complex} (hf : CCont f) (T : Tri) {c ε : Real} (hc : 0 ≤ c) (hε : 0 < ε) :
    ∃ N, c * perim (nest f T N) < ε := by
  obtain ⟨N, hN⟩ := archimedean (c * perim T * Field.inv ε)
  refine ⟨N, ?_⟩
  have ie := Field.mul_inv_cancel ε (fun e => hε.2 e.symm)
  have hp := (nest_spec hf T N).2
  have hpw := pw2_pos N
  have hge := pw2_ge N
  have m1 := mul_lt_mul_left hN hε
  have e1 : ε * (c * perim T * Field.inv ε) = c * perim T := by
    rw [show ε * (c * perim T * Field.inv ε) = c * perim T * (ε * Field.inv ε) by grind, ie, mul_one]
  rw [e1] at m1
  have m2 := mul_le_mul_right (show natCast N ≤ pw2 N by grind) (le_of_lt hε)
  -- `c·p₀ < ε·2ᴺ`，而 `p₀ = 2ᴺ·p_N`
  rcases le_total ε (c * perim (nest f T N)) with h | h
  · exfalso
    have m3 := mul_le_mul_right h (le_of_lt hpw)
    have e2 : c * perim (nest f T N) * pw2 N = c * perim T := by rw [← hp]; grind
    grind
  · rcases em (c * perim (nest f T N) = ε) with e | e
    · exfalso
      have e2 : c * perim (nest f T N) * pw2 N = c * perim T := by rw [← hp]; grind
      rw [e] at e2; grind
    · exact ⟨h, e⟩

/-- 頂點序列的實部、虛部的極限。 -/
theorem nest_limit {f : Complex → Complex} (hf : CCont f) (T : Tri) :
    ∃ z0 : Complex, ∀ n, abs ((nest f T n).a - z0) ≤ (1 + 1 + 1 + 1) * perim (nest f T n) := by
  have key : ∀ (g : Complex → Real), (∀ z w, LinearOrderedField.abs (g z - g w) ≤ abs (z - w)) →
      ∃ x, ∀ n, LinearOrderedField.abs (g (nest f T n).a - x) ≤ (1 + 1) * perim (nest f T n) := fun g hg => by
    have hcau : IsCauchy (fun n => g (nest f T n).a) := fun ε hε => by
      obtain ⟨N, hN⟩ := perim_small hf T (c := 1 + 1 + 1 + 1) (by grind) hε
      refine ⟨N, fun m n hm hn => ?_⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hn
      have h1 := le_trans _ _ _ (hg _ _) (nest_cauchy hf T N k)
      have h2 := le_trans _ _ _ (hg _ _) (nest_cauchy hf T N l)
      have := perim_nonneg (nest f T (N + k)); have := perim_nonneg (nest f T (N + l))
      have t := abs_triangle (g (nest f T (N + k)).a - g (nest f T N).a) (g (nest f T N).a - g (nest f T (N + l)).a)
      rw [show g (nest f T (N + k)).a - g (nest f T N).a + (g (nest f T N).a - g (nest f T (N + l)).a)
        = g (nest f T (N + k)).a - g (nest f T (N + l)).a by grind,
        abs_sub_comm' (g (nest f T N).a)] at t
      grind
    obtain ⟨x, hx⟩ := tendsTo_of_cauchy hcau
    refine ⟨x, fun n => ?_⟩
    have ht : SeqTendsTo (fun k => g (nest f T (n + k)).a - g (nest f T n).a) (x - g (nest f T n).a) :=
      fun ε hε => by
        obtain ⟨N, hN⟩ := hx ε hε
        exact ⟨N, fun k hk => by
          have := hN (n + k) (by omega); simp only at this ⊢
          rw [show g (nest f T (n + k)).a - g (nest f T n).a - (x - g (nest f T n).a) = g (nest f T (n + k)).a - x by grind]
          exact this⟩
    have hb := abs_le_of_tendsTo ht (fun k => le_trans _ _ _ (hg _ _) (le_trans _ _ _ (nest_cauchy hf T n k)
      (by have := perim_nonneg (nest f T (n + k)); grind : (1 + 1) * perim (nest f T n) - (1 + 1) * perim (nest f T (n + k))
        ≤ (1 + 1) * perim (nest f T n))))
    rw [abs_sub_comm'] at hb; exact hb
  obtain ⟨x, hx⟩ := key (fun z => z.re) (fun z w => abs_re_sub_le z w)
  obtain ⟨y, hy⟩ := key (fun z => z.im) (fun z w => abs_im_sub_le z w)
  refine ⟨⟨x, y⟩, fun n => ?_⟩
  have := abs_le_re_im ((nest f T n).a - ⟨x, y⟩)
  have h1 := hx n; have h2 := hy n
  have e1 : ((nest f T n).a - ⟨x, y⟩).re = (nest f T n).a.re - x := rfl
  have e2 : ((nest f T n).a - ⟨x, y⟩).im = (nest f T n).a.im - y := rfl
  rw [e1, e2] at this; grind

/-- 收尾：`∀ ε > 0, x ≤ εC` 且 `x ≥ 0` ⇒ `x = 0`。 -/
theorem eq_zero_of_le_eps {x C : Real} (hx : 0 ≤ x) (hC : 0 ≤ C) (h : ∀ ε, 0 < ε → x ≤ ε * C) : x = 0 := by
  rcases em (x = 0) with e | e
  · exact e
  · exfalso
    have hxp : 0 < x := ⟨hx, fun e' => e e'.symm⟩
    have hC1 : 0 < C + 1 := by grind
    have hi := inv_pos hC1
    have h1 := h (x * Field.inv (C + 1)) (mul_pos hxp hi)
    have ie := Field.mul_inv_cancel (C + 1) (fun e => hC1.2 e.symm)
    have e2 : x * Field.inv (C + 1) * (C + 1) = x := by
      rw [show x * Field.inv (C + 1) * (C + 1) = x * ((C + 1) * Field.inv (C + 1)) by grind, ie, mul_one]
    have := mul_pos hxp hi
    grind

/-- 每條邊的 ML 估計：邊上 `|E| ≤ K` ⇒ `|∫| ≤ 2K·邊長`。 -/
theorem edge_bound {E : Complex → Complex} (hE : CCont E) {S : Tri} {z0 : Complex} {K : Real}
    (hK : ∀ z, abs (z - S.a) ≤ (1 + 1) * perim S → abs (E z) ≤ K)
    {u v : Complex} (hu : abs (u - S.a) ≤ perim S) (huv : abs (v - u) ≤ perim S) :
    abs (segInt E u v) ≤ (1 + 1) * K * abs (v - u) :=
  segInt_ML hE u v (fun t h0 h1 => hK _ (seg_near hu huv h0 h1))

theorem ccont_add {f g : Complex → Complex} (hf : CCont f) (hg : CCont g) : CCont (fun z => f z + g z) :=
  fun z ε hε => by
    obtain ⟨η, hη, h2⟩ : ∃ η, 0 < η ∧ η + η = ε := ⟨ε * rhalf, mul_pos hε rhalf_pos, by have := rhalf_add; grind⟩
    obtain ⟨δ1, h1, b1⟩ := hf z η hη
    obtain ⟨δ2, h2', b2⟩ := hg z η hη
    refine ⟨LinearOrderedField.min δ1 δ2, lt_min h1 h2', fun w hw => ?_⟩
    have := b1 w (lt_of_lt_of_le hw (min_le_left _ _)); have := b2 w (lt_of_lt_of_le hw (min_le_right _ _))
    have t := abs_add (f w - f z) (g w - g z)
    rw [show f w - f z + (g w - g z) = f w + g w - (f z + g z) by grind] at t
    grind

/-- **Goursat 的核心**：`f` 連續，且在套疊三角形頂點的極限點可微 ⇒ 沿 `T` 的積分為 0。 -/
theorem goursat_core {f f' : Complex → Complex} (hf : CCont f) (T : Tri)
    (hd0 : ∀ z0, (∀ n, abs ((nest f T n).a - z0) ≤ (1 + 1 + 1 + 1) * perim (nest f T n)) → HasCDerivAt f z0 (f' z0)) :
    triOf f T = 0 := by
  obtain ⟨z0, hz0⟩ := nest_limit hf T
  refine abs_eq_zero (eq_zero_of_le_eps (abs_nonneg _)
    (C := (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) * (perim T * perim T))
    (by have := perim_nonneg T; have := mul_nonneg this this; grind) fun ε hε => ?_)
  obtain ⟨δ, hδ, hb⟩ := hd0 z0 hz0 ε hε
  obtain ⟨n, hn⟩ := perim_small hf T (c := 1 + 1 + 1 + 1 + 1 + 1) (by grind) hδ
  -- 記號
  obtain ⟨S, hS⟩ : ∃ S, S = nest f T n := ⟨_, rfl⟩
  rw [← hS] at hn
  have hz := hz0 n; rw [← hS] at hz
  obtain ⟨h1, h2⟩ := nest_spec hf T n; rw [← hS] at h1 h2
  obtain ⟨p, hp⟩ : ∃ p, p = perim S := ⟨_, rfl⟩
  rw [← hp] at hn hz h2
  have hp0 : 0 ≤ p := by rw [hp]; exact perim_nonneg S
  -- 誤差函數 `E` 與線性部分
  have hEc : CCont (fun z => f z + (-(f z0 - f' z0 * z0) + -f' z0 * z)) :=
    ccont_add hf (ccont_of_deriv (f' := fun _ => 0 + -f' z0 * 1) (fun z =>
      hasCDerivAt_add (hasCDerivAt_const _ z) (hasCDerivAt_const_mul _ (hasCDerivAt_id z))))
  have hL : ∀ z, HasCDerivAt (fun z => (f z0 - f' z0 * z0) + f' z0 * z) z (0 + f' z0 * 1) :=
    fun z => hasCDerivAt_add (hasCDerivAt_const _ z) (hasCDerivAt_const_mul _ (hasCDerivAt_id z))
  have hLc := ccont_of_deriv hL
  have split : triOf f S = triOf (fun z => f z + (-(f z0 - f' z0 * z0) + -f' z0 * z)) S := by
    have e : f = fun z => (fun z => f z + (-(f z0 - f' z0 * z0) + -f' z0 * z)) z + (fun z => (f z0 - f' z0 * z0) + f' z0 * z) z :=
      funext fun z => by grind
    unfold triOf
    conv => lhs; rw [e]
    rw [tri_add hEc hLc, tri_linear]; grind
  -- 邊上的估計 `|E z| ≤ 6εp`
  have hK : ∀ z, abs (z - S.a) ≤ (1 + 1) * perim S →
      abs (f z + (-(f z0 - f' z0 * z0) + -f' z0 * z)) ≤ ε * ((1 + 1 + 1 + 1 + 1 + 1) * p) := fun z hzS => by
    rw [← hp] at hzS
    have t := abs_add (z - S.a) (S.a - z0)
    rw [show z - S.a + (S.a - z0) = z - z0 by grind] at t
    have hzz : abs (z - z0) < δ := by grind
    have := hb z hzz
    rw [show f z - f z0 - f' z0 * (z - z0) = f z + (-(f z0 - f' z0 * z0) + -f' z0 * z) by grind] at this
    have := mul_le_mul_right (show abs (z - z0) ≤ (1 + 1 + 1 + 1 + 1 + 1) * p by grind) (le_of_lt hε)
    grind
  obtain ⟨e1, e2, e3⟩ := edges_le S
  rw [← hp] at e1 e2 e3
  have b1 := edge_bound hEc (z0 := z0) hK (u := S.a) (v := S.b)
    (by rw [show S.a - S.a = 0 by grind, abs_zero]; exact perim_nonneg S) (by rw [← hp]; exact e1)
  have b2 := edge_bound hEc (z0 := z0) hK (u := S.b) (v := S.c) (by rw [← hp]; exact e1) (by rw [← hp]; exact e2)
  have b3 := edge_bound hEc (z0 := z0) hK (u := S.c) (v := S.a)
    (by rw [abs_sub_swap', ← hp]; exact e3) (by rw [← hp]; exact e3)
  have hsum : abs (triOf f S) ≤ (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) * ε * (p * p) := by
    rw [split]
    unfold triOf tri
    have t1 := abs_add3 (segInt (fun z => f z + (-(f z0 - f' z0 * z0) + -f' z0 * z)) S.a S.b)
      (segInt (fun z => f z + (-(f z0 - f' z0 * z0) + -f' z0 * z)) S.b S.c)
      (segInt (fun z => f z + (-(f z0 - f' z0 * z0) + -f' z0 * z)) S.c S.a)
    have hpp : abs (S.b - S.a) + abs (S.c - S.b) + abs (S.a - S.c) = p := by rw [hp]; rfl
    have q := mul_le_mul_right (le_of_eq hpp) (mul_nonneg (le_of_lt hε) hp0)
    grind
  have hpw := mul_nonneg (le_of_lt (pw2_pos n)) (le_of_lt (pw2_pos n))
  have m := mul_le_mul_right hsum hpw
  have e : ε * (pw2 n * p * (pw2 n * p)) = ε * (perim T * perim T) := by rw [h2]
  grind

/-- **Goursat 定理**：整函數沿三角形的積分為 0。 -/
theorem goursat {f f' : Complex → Complex} (hd : ∀ z, HasCDerivAt f z (f' z)) (T : Tri) : triOf f T = 0 :=
  goursat_core (ccont_of_deriv hd) T (fun z0 _ => hd z0)

end Complex

end Minilib
