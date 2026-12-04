/-
# Minilib.Fubini

**Fubini 定理**（矩形上一致連續的函數，累次積分可交換順序）。**本層零公理**，只依賴 `Integral` 與 `PowerSeries`
（用其中的 `sumRange_comm` 交換雙重和）。

本庫的 `ContinuousOn f a b` 要求端點處的**雙側**連續，只在矩形上給定的函數不適用，所以這裡改用
**一致連續模** `UnifOn`（`[a, b]` 上）與 `UnifOn2`（矩形上），並直接處理等分 Riemann 和：

- `R_tendsTo'`：有一致連續模 ⇒ 等分 Riemann 和收斂到積分；`R_approx`：步長 `< δ` 時與積分相差 `≤ 2ε(b − a)`。
- `R_eq_sum`：等分 Riemann 和寫成有限和 `Σᵢ f(a + i h)·h`。
- **Fubini**（`fubini`）：兩個累次積分都與雙重 Riemann 和 `Σᵢ Σⱼ f(xᵢ, yⱼ) h k` 相差 `≤ 4ε(b − a)(d − c)`，
  而雙重和可以交換求和順序，所以 `|I₁ − I₂| ≤ 8ε(b − a)(d − c)` 對每個 `ε > 0` 成立。
-/

import Minilib.Integral
import Minilib.PowerSeries

set_option autoImplicit false

namespace Minilib

namespace Integral

open LinearOrderedField Ring CommRing Field Real RealAnalysis Binomial

/-- `f` 在 `[a, b]` 上一致連續（給出一致連續模）。 -/
def UnifOn (f : Real → Real) (a b : Real) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ p q, a ≤ p → p ≤ b → a ≤ q → q ≤ b → abs (p - q) < δ →
    abs (f p - f q) ≤ ε

/-- 有一致連續模 ⇒ 等分 Riemann 和是 Cauchy 數列。 -/
theorem R_cauchy' {f : Real → Real} {a b : Real} (hab : a ≤ b) (hu : UnifOn f a b) :
    ∃ L, SeqTendsTo (R f a b) L := by
  apply tendsTo_of_cauchy
  intro ε hε
  have hK : 0 < (b - a + 1) + (b - a + 1) := by grind
  obtain ⟨ε₀, hε₀e⟩ : ∃ ε₀, ε₀ = ε * inv ((b - a + 1) + (b - a + 1)) := ⟨_, rfl⟩
  have hε₀ : 0 < ε₀ := by rw [hε₀e]; exact mul_pos hε (inv_pos hK)
  obtain ⟨δ, hδ, hmod⟩ := hu ε₀ hε₀
  obtain ⟨N, hN⟩ := step_small a b hδ
  refine ⟨N, fun m n hm hn => lt_of_le_of_lt (rsum_close (le_of_lt hε₀) hmod
    (unif_sorted' hab m) (unif_sorted' hab n)
    (unif_fine (lt_of_le_of_lt (le_abs_self _) (hN m hm)) a (m + 1))
    (unif_fine (lt_of_le_of_lt (le_abs_self _) (hN n hn)) a (n + 1))
    (unif_last a b m) (unif_last a b n)) ?_⟩
  have hk := Field.mul_inv_cancel _ (Ne.symm hK.right)
  have : ε₀ * ((b - a + 1) + (b - a + 1)) = ε := by rw [hε₀e]; grind
  have := mul_le_mul_left (show b - a ≤ b - a + 1 by grind) ε₀ (le_of_lt hε₀)
  grind

theorem R_tendsTo' {f : Real → Real} {a b : Real} (hab : a ≤ b) (hu : UnifOn f a b) :
    SeqTendsTo (R f a b) (integral f a b) := by
  have h := R_cauchy' hab hu
  unfold integral
  simp only [h, ↓reduceDIte]
  exact Classical.choose_spec h

/-- 步長 `< δ`（`δ` 是 `ε` 的一致連續模）⇒ `|R f a b n − ∫ₐᵇ f| ≤ 2ε(b − a)`。 -/
theorem R_approx {f : Real → Real} {a b ε δ : Real} (hab : a ≤ b) (hu : UnifOn f a b) (hε : 0 ≤ ε)
    (hmod : ∀ p q, a ≤ p → p ≤ b → a ≤ q → q ≤ b → abs (p - q) < δ → abs (f p - f q) ≤ ε)
    (hδ : 0 < δ) {n : Nat} (hn : step a b n < δ) :
    abs (R f a b n - integral f a b) ≤ (ε + ε) * (b - a) := by
  obtain ⟨N, hN⟩ := step_small a b hδ
  have hlim := seq_add (seq_const (R f a b n)) (seq_neg (seq_shift' N (R_tendsTo' hab hu)))
  refine abs_le_of_tendsTo hlim (fun m => ?_)
  exact rsum_close hε hmod (unif_sorted' hab n) (unif_sorted' hab (m + N))
    (unif_fine hn a (n + 1)) (unif_fine (lt_of_le_of_lt (le_abs_self _) (hN (m + N) (Nat.le_add_left N m))) a _)
    (unif_last a b n) (unif_last a b _)

/-- 等分點上的 Riemann 和寫成有限和。 -/
theorem rsum_unifPts (f : Real → Real) (h : Real) : ∀ (a : Real) (n : Nat),
    rsum f a (unifPts a h n) = sumRange (fun i => f (a + natCast i * h) * h) n
  | _, 0 => rfl
  | a, n + 1 => by
    show f a * (a + h - a) + rsum f (a + h) (unifPts (a + h) h n) = _
    rw [rsum_unifPts f h (a + h) n, sumRange_shift]
    congr 1
    · show _ = f (a + (0 : Real) * h) * h; rw [show a + (0 : Real) * h = a by grind]; grind
    · exact sumRange_congr fun i _ => by
        rw [show a + natCast (i + 1) * h = a + h + natCast i * h by
          show a + (natCast i + 1) * h = _; grind]

theorem R_eq_sum (f : Real → Real) (a b : Real) (n : Nat) :
    R f a b n = sumRange (fun i => f (a + natCast i * step a b n) * step a b n) (n + 1) :=
  rsum_unifPts f _ a (n + 1)

/-- `(n + 1)·step = b − a`。 -/
theorem step_mul (a b : Real) (n : Nat) : natCast (n + 1) * step a b n = b - a := by
  have := unif_last a b n
  unfold unif at this; rw [unif_lastPt] at this; grind

/-- 有限和的估計：`|uᵢ| ≤ B`、`h ≥ 0` ⇒ `|Σ_{i<N} uᵢ h| ≤ B·(N h)`。 -/
theorem abs_sum_le {u : Nat → Real} {B h : Real} (hh : 0 ≤ h) :
    ∀ N : Nat, (∀ i, i < N → abs (u i) ≤ B) → abs (sumRange (fun i => u i * h) N) ≤ B * (natCast N * h)
  | 0, _ => by show abs (0 : Real) ≤ B * ((0 : Real) * h); grind [abs]
  | N + 1, hb => by
    have ih := abs_sum_le hh N (fun i hi => hb i (by omega))
    have h1 := abs_triangle (sumRange (fun i => u i * h) N) (u N * h)
    rw [abs_mul, abs_of_nonneg hh] at h1
    have h2 := mul_le_mul_right (hb N (by omega)) hh
    show abs (sumRange _ N + u N * h) ≤ B * ((natCast N + 1) * h)
    grind

theorem sumRange_neg' (u : Nat → Real) (N : Nat) : sumRange (fun i => -u i) N = -sumRange u N := by
  induction N with
  | zero => show (0 : Real) = -0; grind
  | succ N ih => rw [sumRange_succ, sumRange_succ, ih]; grind

/-- 等分點 `a + i·h`（`i ≤ n + 1`）都在 `[a, b]` 內。 -/
theorem unif_pt_mem {a b : Real} (hab : a ≤ b) (n i : Nat) (hi : i ≤ n + 1) :
    a ≤ a + natCast i * step a b n ∧ a + natCast i * step a b n ≤ b := by
  have hs := step_nonneg hab n
  have h1 := mul_nonneg (natCast_nonneg i) hs
  have h2 := mul_le_mul_right (natCast_le_natCast hi) hs
  have h3 := step_mul a b n
  constructor <;> grind

/-- 點點相差 `≤ ε` ⇒ 等分 Riemann 和相差 `≤ ε(b − a)`。 -/
theorem abs_R_sub_le {f g : Real → Real} {a b ε : Real} (hab : a ≤ b)
    (h : ∀ x, a ≤ x → x ≤ b → abs (f x - g x) ≤ ε) (n : Nat) :
    abs (R f a b n - R g a b n) ≤ ε * (b - a) := by
  have hs := step_nonneg hab n
  rw [R_eq_sum, R_eq_sum]
  have e : sumRange (fun i => f (a + natCast i * step a b n) * step a b n) (n + 1)
      - sumRange (fun i => g (a + natCast i * step a b n) * step a b n) (n + 1)
      = sumRange (fun i => (f (a + natCast i * step a b n) - g (a + natCast i * step a b n))
          * step a b n) (n + 1) := by
    rw [show ∀ x y : Real, x - y = x + -y from fun _ _ => rfl, ← sumRange_neg', ← sumRange_add]
    exact sumRange_congr fun i _ => by grind
  rw [e, ← step_mul a b n]
  exact abs_sum_le hs (n + 1) fun i hi =>
    h _ (unif_pt_mem hab n i (by omega)).1 (unif_pt_mem hab n i (by omega)).2

theorem abs_sub_swap (x y : Real) : abs (x - y) = abs (y - x) := by grind [abs]

/-- 四段估計串起來。 -/
theorem abs_chain {I₁ A S B I₂ p q r s : Real} (h1 : abs (A - I₁) ≤ p) (h2 : abs (A - S) ≤ q)
    (h3 : abs (S - B) ≤ r) (h4 : abs (B - I₂) ≤ s) : abs (I₁ - I₂) ≤ p + q + r + s := by
  have := abs_le.mp h1; have := abs_le.mp h2; have := abs_le.mp h3; have := abs_le.mp h4
  exact abs_le.mpr ⟨by grind, by grind⟩

/-! ## 矩形上的一致連續與 Fubini -/

/-- `f` 在矩形 `[a, b] × [c, d]` 上一致連續。 -/
def UnifOn2 (f : Real → Real → Real) (a b c d : Real) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ x x' y y', a ≤ x → x ≤ b → a ≤ x' → x' ≤ b →
    c ≤ y → y ≤ d → c ≤ y' → y' ≤ d → abs (x - x') < δ → abs (y - y') < δ →
    abs (f x y - f x' y') ≤ ε

theorem UnifOn2.swap {f : Real → Real → Real} {a b c d : Real} (hu : UnifOn2 f a b c d) :
    UnifOn2 (fun y x => f x y) c d a b := fun ε hε => by
  obtain ⟨δ, hδ, h⟩ := hu ε hε
  exact ⟨δ, hδ, fun y y' x x' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => h x x' y y' h5 h6 h7 h8 h1 h2 h3 h4 h10 h9⟩

/-- 固定 `x`，對 `y` 一致連續（同一個模）。 -/
theorem UnifOn2.slice {f : Real → Real → Real} {a b c d x : Real} (_hu : UnifOn2 f a b c d)
    (hx1 : a ≤ x) (hx2 : x ≤ b) {ε δ : Real}
    (hmod : ∀ x x' y y', a ≤ x → x ≤ b → a ≤ x' → x' ≤ b → c ≤ y → y ≤ d → c ≤ y' → y' ≤ d →
      abs (x - x') < δ → abs (y - y') < δ → abs (f x y - f x' y') ≤ ε) (hδ : 0 < δ) :
    ∀ p q, c ≤ p → p ≤ d → c ≤ q → q ≤ d → abs (p - q) < δ → abs (f x p - f x q) ≤ ε :=
  fun p q h1 h2 h3 h4 h5 => hmod x x p q hx1 hx2 hx1 hx2 h1 h2 h3 h4 (by grind [abs]) h5

theorem UnifOn2.unifOn {f : Real → Real → Real} {a b c d x : Real} (hu : UnifOn2 f a b c d)
    (hx1 : a ≤ x) (hx2 : x ≤ b) : UnifOn (f x) c d := fun ε hε => by
  obtain ⟨δ, hδ, h⟩ := hu ε hε
  exact ⟨δ, hδ, hu.slice hx1 hx2 h hδ⟩

/-- 對 `y` 積分之後關於 `x` 一致連續。 -/
theorem UnifOn2.integral_unifOn {f : Real → Real → Real} {a b c d : Real} (hcd : c ≤ d)
    (hu : UnifOn2 f a b c d) : UnifOn (fun x => integral (f x) c d) a b := fun ε hε => by
  have hK : 0 < d - c + 1 := by grind
  obtain ⟨ε', hε'e⟩ : ∃ ε', ε' = ε * inv (d - c + 1) := ⟨_, rfl⟩
  have hε' : 0 < ε' := by rw [hε'e]; exact mul_pos hε (inv_pos hK)
  have hk := Field.mul_inv_cancel _ (Ne.symm hK.right)
  have hbd : ε' * (d - c) ≤ ε := by
    have := mul_le_mul_left (show d - c ≤ d - c + 1 by grind) ε' (le_of_lt hε')
    rw [hε'e] at this ⊢; grind
  obtain ⟨δ, hδ, h⟩ := hu ε' hε'
  refine ⟨δ, hδ, fun p q h1 h2 h3 h4 h5 => ?_⟩
  have hlim := seq_add (R_tendsTo' hcd (hu.unifOn h1 h2)) (seq_neg (R_tendsTo' hcd (hu.unifOn h3 h4)))
  refine le_trans _ _ _ (abs_le_of_tendsTo hlim fun n => ?_) hbd
  exact abs_R_sub_le hcd (fun y hy1 hy2 => h p q y y h1 h2 h3 h4 hy1 hy2 hy1 hy2 h5 (by grind [abs])) n

/-- 雙重 Riemann 和可以交換求和順序。 -/
theorem R_R_comm (f : Real → Real → Real) (a b c d : Real) (n : Nat) :
    R (fun x => R (f x) c d n) a b n = R (fun y => R (fun x => f x y) a b n) c d n := by
  rw [R_eq_sum, R_eq_sum]
  simp only [R_eq_sum, sumRange_mul]
  rw [sumRange_comm]
  exact sumRange_congr fun j _ => sumRange_congr fun i _ => by grind

/-- **Fubini 定理**：`f` 在矩形上一致連續 ⇒ `∫ₐᵇ ∫_cᵈ f dy dx = ∫_cᵈ ∫ₐᵇ f dx dy`。 -/
theorem fubini {f : Real → Real → Real} {a b c d : Real} (hab : a ≤ b) (hcd : c ≤ d)
    (hu : UnifOn2 f a b c d) :
    integral (fun x => integral (f x) c d) a b = integral (fun y => integral (fun x => f x y) a b) c d := by
  have hF := hu.integral_unifOn hcd
  have hG := hu.swap.integral_unifOn hab
  have hba : 0 ≤ b - a := by grind
  have hdc : 0 ≤ d - c := by grind
  refine sub_eq_zero (eq_zero_of_abs_le (K := (d - c + 1 + (d - c)) * (b - a) + (b - a + 1 + (b - a)) * (d - c)
    + ((d - c + 1 + (d - c)) * (b - a) + (b - a + 1 + (b - a)) * (d - c)))
    (by have := mul_nonneg (show 0 ≤ d - c + 1 + (d - c) by grind) hba
        have := mul_nonneg (show 0 ≤ b - a + 1 + (b - a) by grind) hdc
        grind) fun ε hε => ?_)
  obtain ⟨δ, hδ, hmod⟩ := hu ε hε
  obtain ⟨δF, hδF, hmodF⟩ := hF (ε * (d - c + 1)) (mul_pos hε (by grind))
  obtain ⟨δG, hδG, hmodG⟩ := hG (ε * (b - a + 1)) (mul_pos hε (by grind))
  obtain ⟨N1, hN1⟩ := step_small a b (lt_min hδ hδF)
  obtain ⟨N2, hN2⟩ := step_small c d (lt_min hδ hδG)
  have hs1 := lt_of_le_of_lt (le_abs_self _) (hN1 (N1 + N2) (Nat.le_add_right _ _))
  have hs2 := lt_of_le_of_lt (le_abs_self _) (hN2 (N1 + N2) (Nat.le_add_left _ _))
  have hs1a := lt_of_lt_of_le hs1 (min_le_left _ _)
  have hs1b := lt_of_lt_of_le hs1 (min_le_right _ _)
  have hs2a := lt_of_lt_of_le hs2 (min_le_left _ _)
  have hs2b := lt_of_lt_of_le hs2 (min_le_right _ _)
  -- 外層積分 ≈ 外層 Riemann 和
  have e1 := R_approx hab hF (le_of_lt (mul_pos hε (by grind))) hmodF hδF hs1b
  have e4 := R_approx hcd hG (le_of_lt (mul_pos hε (by grind))) hmodG hδG hs2b
  -- 內層積分 ≈ 內層 Riemann 和（同一個步長）
  have e2 := abs_R_sub_le (f := fun x => integral (f x) c d) (g := fun x => R (f x) c d (N1 + N2)) hab
    (fun x hx1 hx2 => by
      have := R_approx hcd (hu.unifOn hx1 hx2) (le_of_lt hε) (hu.slice hx1 hx2 hmod hδ) hδ hs2a
      rwa [abs_sub_swap] at this) (N1 + N2)
  have e3 := abs_R_sub_le (f := fun y => R (fun x => f x y) a b (N1 + N2))
    (g := fun y => integral (fun x => f x y) a b) hcd
    (fun y hy1 hy2 => R_approx hab (hu.swap.unifOn hy1 hy2) (le_of_lt hε)
      (hu.swap.slice hy1 hy2 (fun x x' y y' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
        hmod y y' x x' h5 h6 h7 h8 h1 h2 h3 h4 h10 h9) hδ) hδ hs1a) (N1 + N2)
  rw [R_R_comm] at e2
  refine le_trans _ _ _ (abs_chain e1 e2 e3 e4) (le_of_eq ?_)
  grind

end Integral

end Minilib
