/-
# Minilib.FTA

**代數基本定理**：每個次數 `≥ 1` 的複係數多項式都有複數根。**本層零公理**（用到完備性），
依賴 `PolyEst`、`Polar` 與 `Log`。

- **平移**（`shift`）：`p(z₀ + h)` 是 `h` 的多項式；把它寫成 `p(z₀) + hᵏ (c + h·E(h))`，`c ≠ 0`、`k ≥ 1`
  （`eval_zeros_cons`：前面的係數都是 0）。
- **`k` 次方根**（`exists_npow_eq`）：`w ≠ 0` ⇒ 有 `u` 使 `uᵏ = w`——極座標 `w = |w| cis θ`，
  取 `u = e^{(log|w|)/k} cis(θ/k)`（De Moivre）。
- **d'Alembert 引理**（`dalembert`）：`p(z₀) ≠ 0` 且 `p` 不是常數 ⇒ 有 `z` 使 `|p(z)| < |p(z₀)|`——
  沿方向 `u`（`c·uᵏ = −p(z₀)`）走一小步 `t`：`|p| ≤ (1 − tᵏ)|p(z₀)| + t^{k+1} C`。
- **代數基本定理**（`fta`）：`|p|` 在大矩形上取得最小值（`exists_min_rect`）；矩形外 `|p| > |p(0)|`
  （`abs_eval_ge`），所以是全域最小值；由 d'Alembert 引理最小值為 0。
-/

import Minilib.PolyEst
import Minilib.Polar
import Minilib.Log

set_option autoImplicit false

namespace Minilib

namespace Complex

open LinearOrderedField Ring CommRing Field Real RealAnalysis Poly Integral Trig Series Exp Log

/-! ## 冪的補充 -/

theorem npow_add' {R : Type} [CommRing R] (a : R) (m : Nat) : ∀ n : Nat, npow a (m + n) = npow a m * npow a n
  | 0 => by show npow a m = npow a m * One.one; rw [show (One.one : R) = 1 from rfl]; grind
  | n + 1 => by show npow a (m + n) * a = npow a m * (npow a n * a); rw [npow_add' a m n]; grind

theorem npow_mul_distrib {R : Type} [CommRing R] (a b : R) : ∀ n : Nat, npow (a * b) n = npow a n * npow b n
  | 0 => by show (One.one : R) = One.one * One.one; rw [show (One.one : R) = 1 from rfl]; grind
  | n + 1 => by show npow (a * b) n * (a * b) = npow a n * a * (npow b n * b); rw [npow_mul_distrib a b n]; grind

theorem npow_ofReal (r : Real) : ∀ n : Nat, npow (ofReal r) n = ofReal (npow r n)
  | 0 => rfl
  | n + 1 => by show npow (ofReal r) n * ofReal r = ofReal (npow r n * r); rw [npow_ofReal r n, ofReal_mul]

theorem exp_npow (x : Real) : ∀ n : Nat, npow (exp x) n = exp (natCast n * x)
  | 0 => by show (One.one : Real) = exp ((0 : Real) * x); rw [show (0 : Real) * x = 0 by grind, Series.exp_zero]; rfl
  | n + 1 => by
    show npow (exp x) n * exp x = exp ((natCast n + 1) * x)
    rw [exp_npow x n, ← exp_add]; congr 1; grind

/-- **`k` 次方根**：`w ≠ 0`、`k ≥ 1` ⇒ 有 `u` 使 `uᵏ = w`。 -/
theorem exists_npow_eq {w : Complex} (hw : w ≠ 0) (k : Nat) (hk : 0 < k) : ∃ u, npow u k = w := by
  obtain ⟨θ, -, -, hθ⟩ := polar hw
  have hK : (0 : Real) < natCast k := natCast_pos k hk
  have hKi := Field.mul_inv_cancel _ (Ne.symm hK.right)
  have ha : 0 < abs w := ⟨abs_nonneg w, fun e => hw (abs_eq_zero e.symm)⟩
  refine ⟨ofReal (exp (log (abs w) * Field.inv (natCast k))) * cis (θ * Field.inv (natCast k)), ?_⟩
  rw [npow_mul_distrib, npow_ofReal, exp_npow, ← de_moivre,
    show natCast k * (log (abs w) * Field.inv (natCast k)) = log (abs w) by grind,
    show natCast k * (θ * Field.inv (natCast k)) = θ by grind, exp_log ha, ← hθ]

/-! ## 平移與第一個非零係數 -/

/-- 平移：`eval (shift z₀ p) h = eval p (z₀ + h)`。 -/
noncomputable def shift (z0 : Complex) : Poly Complex → Poly Complex
  | [] => []
  | a :: p => Poly.add [a] (Poly.mul [z0, 1] (shift z0 p))

theorem eval_shift (z0 : Complex) : ∀ (p : Poly Complex) (h : Complex), eval (shift z0 p) h = eval p (z0 + h)
  | [], _ => rfl
  | a :: p, h => by
    show eval (Poly.add [a] (Poly.mul [z0, 1] (shift z0 p))) h = a + (z0 + h) * eval p (z0 + h)
    rw [Poly.eval_add, Poly.eval_mul, eval_shift z0 p h]
    simp only [eval_cons, eval_nil]; grind

/-- 串列要嘛全是 0，要嘛是「若干個 0、一個非零的 `c`、其餘」。 -/
theorem zeros_or : ∀ t : List Complex,
    (∀ x, x ∈ t → x = 0) ∨ ∃ j c r, c ≠ 0 ∧ t = List.replicate j 0 ++ c :: r
  | [] => Or.inl (fun x hx => absurd hx List.not_mem_nil)
  | a :: t => by
    by_cases ha : a = 0
    · rcases zeros_or t with h | ⟨j, c, r, hc, e⟩
      · exact Or.inl fun x hx => by
          rcases List.mem_cons.mp hx with e | e
          · rw [e, ha]
          · exact h x e
      · exact Or.inr ⟨j + 1, c, r, hc, by rw [e, ha]; rfl⟩
    · exact Or.inr ⟨0, a, t, ha, rfl⟩

theorem eval_all_zero : ∀ (t : List Complex), (∀ x, x ∈ t → x = 0) → ∀ h, eval t h = 0
  | [], _, _ => rfl
  | a :: t, ht, h => by
    show a + h * eval t h = 0
    rw [ht a List.mem_cons_self, eval_all_zero t (fun x hx => ht x (List.mem_cons_of_mem _ hx)) h]; grind

theorem eval_zeros_cons (c : Complex) (r : List Complex) (h : Complex) :
    ∀ j : Nat, eval (List.replicate j 0 ++ c :: r) h = npow h j * (c + h * eval r h)
  | 0 => by show c + h * eval r h = One.one * _; rw [show (One.one : Complex) = 1 from rfl]; grind
  | j + 1 => by
    show 0 + h * eval (List.replicate j 0 ++ c :: r) h = npow h j * h * _
    rw [eval_zeros_cons c r h j]; grind

theorem npow_pos' {t : Real} (ht : 0 < t) : ∀ n : Nat, 0 < npow t n
  | 0 => zero_lt_one
  | n + 1 => mul_pos (npow_pos' ht n) ht

theorem npow_le_one' {t : Real} (h0 : 0 ≤ t) (h1 : t ≤ 1) : ∀ n : Nat, npow t n ≤ 1
  | 0 => le_refl _
  | n + 1 => by
    have := npow_le_one' h0 h1 n
    have := mul_le_mul_right this h0
    show npow t n * t ≤ 1; grind

/-! ## d'Alembert 引理 -/

/-- **d'Alembert 引理**：`p(z₀) ≠ 0`、`p` 不是常數 ⇒ 有 `z` 使 `|p(z)| < |p(z₀)|`。 -/
theorem dalembert {p : Poly Complex} {z0 : Complex} (hz0 : eval p z0 ≠ 0)
    (hnc : ∃ z, eval p z ≠ eval p z0) : ∃ z, abs (eval p z) < abs (eval p z0) := by
  have hb := eval_shift z0 p
  cases hbs : shift z0 p with
  | nil =>
    exfalso; have := hb 0; rw [hbs, show z0 + 0 = z0 by grind] at this
    exact hz0 this.symm
  | cons b0 t =>
    have hb0 : b0 = eval p z0 := by
      have := hb 0; rw [hbs, show z0 + 0 = z0 by grind] at this
      have e : eval (b0 :: t) (0 : Complex) = b0 := by show b0 + 0 * _ = b0; grind
      rw [← e, this]
    rcases zeros_or t with hz | ⟨j, c, r, hc, ht⟩
    · -- 其餘係數全為 0：`p` 是常數，矛盾
      exfalso
      obtain ⟨z, hz'⟩ := hnc
      have := hb (z - z0)
      rw [hbs, show z0 + (z - z0) = z by grind] at this
      have e : eval (b0 :: t) (z - z0) = b0 := by
        show b0 + _ * eval t _ = b0; rw [eval_all_zero t hz]; grind
      exact hz' (by rw [← this, e, hb0])
    · -- `p(z₀ + h) = b₀ + h^{j+1}(c + h·E(h))`
      have hP : ∀ h, eval p (z0 + h) = b0 + npow h (j + 1) * (c + h * eval r h) := fun h => by
        rw [← hb h, hbs, ht]
        show b0 + h * eval (List.replicate j 0 ++ c :: r) h = b0 + npow h j * h * _
        rw [eval_zeros_cons]; grind
      -- 方向 `u`：`c·u^{j+1} = −b₀`
      have hci := Field.mul_inv_cancel c hc
      have hw : -b0 * Field.inv c ≠ 0 := fun e => by
        have : -b0 * Field.inv c * c = 0 := by rw [e]; grind
        apply hz0; rw [← hb0]; grind
      obtain ⟨u, hu⟩ := exists_npow_eq hw (j + 1) (Nat.succ_pos j)
      have hcu : c * npow u (j + 1) = -b0 := by rw [hu]; grind
      -- 步長 `t = B/(C + B)`
      obtain ⟨B, hB⟩ : ∃ B, B = abs b0 := ⟨_, rfl⟩
      have hBpos : 0 < B := by rw [hB, hb0]; exact ⟨abs_nonneg _, fun e => hz0 (abs_eq_zero e.symm)⟩
      obtain ⟨C, hC⟩ : ∃ C, C = npow (abs u) (j + 1) * abs u * bnd r (abs u) := ⟨_, rfl⟩
      have hC0 : 0 ≤ C := by
        rw [hC]; exact mul_nonneg (mul_nonneg (npow_nonneg (abs_nonneg u) _) (abs_nonneg u))
          (bnd_nonneg r (abs_nonneg u))
      have hCB : 0 < C + B := by grind
      have hinv := Field.mul_inv_cancel _ (Ne.symm hCB.right)
      obtain ⟨t, htd⟩ : ∃ t, t = B * Field.inv (C + B) := ⟨_, rfl⟩
      have ht0 : 0 < t := by rw [htd]; exact mul_pos hBpos (inv_pos hCB)
      have htCB : t * (C + B) = B := by rw [htd]; grind
      have ht1 : t ≤ 1 := le_of_mul_le_mul_left' hCB (by grind)
      have htC : t * C < B := by have := mul_pos ht0 hBpos; grind
      obtain ⟨T, hT⟩ : ∃ T, T = npow t (j + 1) := ⟨_, rfl⟩
      have hTpos : 0 < T := hT ▸ npow_pos' ht0 _
      have hT1 : T ≤ 1 := hT ▸ npow_le_one' (le_of_lt ht0) ht1 _
      refine ⟨z0 + ofReal t * u, ?_⟩
      rw [hP]
      -- `p(z₀ + tu) = (1 − T)·b₀ + T t·u^{j+2} E(tu)`
      have hexp : b0 + npow (ofReal t * u) (j + 1) * (c + ofReal t * u * eval r (ofReal t * u))
          = ofReal (1 - T) * b0 + ofReal (T * t) * (npow u (j + 1) * u * eval r (ofReal t * u)) := by
        rw [npow_mul_distrib, npow_ofReal, ← hT, show (1 : Real) - T = 1 + -T from rfl, ofReal_add,
          ofReal_neg, ofReal_one, ofReal_mul]
        grind
      rw [hexp]
      have h1 := abs_add (ofReal (1 - T) * b0) (ofReal (T * t) * (npow u (j + 1) * u * eval r (ofReal t * u)))
      rw [abs_mul, abs_mul, abs_ofReal, abs_ofReal, abs_mul, abs_mul, abs_npow,
        abs_of_nonneg (show 0 ≤ 1 - T by grind), abs_of_nonneg (le_of_lt (mul_pos hTpos ht0))] at h1
      have hE : abs (eval r (ofReal t * u)) ≤ bnd r (abs u) := abs_eval_le r (by
        rw [abs_mul, abs_ofReal, abs_of_nonneg (le_of_lt ht0)]
        have := mul_le_mul_right ht1 (abs_nonneg u); grind)
      have h2 : npow (abs u) (j + 1) * abs u * abs (eval r (ofReal t * u)) ≤ C := by
        rw [hC]; exact mul_le_mul_left hE _ (mul_nonneg (npow_nonneg (abs_nonneg u) _) (abs_nonneg u))
      have h3 := mul_le_mul_left h2 (T * t) (le_of_lt (mul_pos hTpos ht0))
      have h4 := mul_lt_mul_left htC hTpos
      rw [← hb0, ← hB]
      rw [← hB] at h1
      grind

/-! ## 代數基本定理 -/

/-- **代數基本定理**：`p = q ++ [k]`（首項係數 `k ≠ 0`、次數 `= |q| ≥ 1`）有複數根。 -/
theorem fta {q : Poly Complex} {k : Complex} (hk : k ≠ 0) (hq : q ≠ []) :
    ∃ z, eval (q ++ [k]) z = 0 := by
  obtain ⟨R, hR0, hR⟩ := abs_eval_ge hk hq (abs (eval (q ++ [k]) 0) + 1)
  -- `|p|` 在 `[−R, R]²` 上取得最小值
  obtain ⟨x, y, hx1, hx2, hy1, hy2, hmin⟩ := exists_min_rect (show -R ≤ R by grind)
    (show -R ≤ R by grind) (unifOn2_abs_eval (q ++ [k]) (-R) R (-R) R)
  -- 那是全域最小值：矩形外 `|p| ≥ |p(0)| + 1`
  have hglob : ∀ z, abs (eval (q ++ [k]) ⟨x, y⟩) ≤ abs (eval (q ++ [k]) z) := fun z => by
    have h0 : abs (eval (q ++ [k]) ⟨x, y⟩) ≤ abs (eval (q ++ [k]) ⟨0, 0⟩) :=
      hmin 0 0 (by grind) (by grind) (by grind) (by grind)
    by_cases hin : -R ≤ z.re ∧ z.re ≤ R ∧ -R ≤ z.im ∧ z.im ≤ R
    · exact hmin z.re z.im hin.1 hin.2.1 hin.2.2.1 hin.2.2.2
    · have hzR : R ≤ abs z := by
        have := abs_re_le z; have := abs_im_le z
        refine le_of_not_lt fun hlt => hin ?_
        refine ⟨?_, ?_, ?_, ?_⟩ <;> grind [LinearOrderedField.abs]
      have := hR z hzR
      exact le_trans _ _ _ h0 (by show abs (eval (q ++ [k]) 0) ≤ _; grind)
  refine ⟨⟨x, y⟩, by_contra fun hne => ?_⟩
  -- 不是常數：`|z|` 夠大時 `|p(z)| > |p(z₀)|`
  obtain ⟨R', hR'0, hR'⟩ := abs_eval_ge hk hq (abs (eval (q ++ [k]) ⟨x, y⟩) + 1)
  have hnc : ∃ z, eval (q ++ [k]) z ≠ eval (q ++ [k]) ⟨x, y⟩ := ⟨ofReal R', fun e => by
    have := hR' (ofReal R') (by rw [abs_ofReal, abs_of_nonneg hR'0]; exact le_refl _)
    rw [e] at this; grind⟩
  obtain ⟨z, hz⟩ := dalembert hne hnc
  exact lt_irrefl _ (lt_of_le_of_lt (hglob z) hz)

end Complex

end Minilib
