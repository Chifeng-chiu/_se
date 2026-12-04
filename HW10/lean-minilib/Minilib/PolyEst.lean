/-
# Minilib.PolyEst

複係數多項式的**估計**（代數基本定理的前置）。**本層零公理**，只依賴 `EVT2` 與 `Complex`。

- `bnd p R = Σ |aᵢ| Rⁱ`：`|z| ≤ R` ⇒ `|p(z)| ≤ bnd p R`（`abs_eval_le`）。
- `lip p R`：`|z|, |w| ≤ R` ⇒ `|p(z) − p(w)| ≤ lip p R · |z − w|`（`abs_eval_sub_le`，由 Horner 形式歸納，
  不需要綜合除法）。因此 `(x, y) ↦ |p(x + iy)|` 在任何矩形上一致連續（`unifOn2_abs_eval`）。
- **趨於無窮**（`abs_eval_ge`）：`p = q ++ [k]`、`k ≠ 0`、`q ≠ []` ⇒ 對任何 `M`，`|z|` 夠大時 `|p(z)| ≥ M`。
-/

import Minilib.EVT2
import Minilib.Complex

set_option autoImplicit false

namespace Minilib

namespace Complex

open LinearOrderedField Ring CommRing Field Real Poly Integral

/-! ## 模長的補充 -/

theorem abs_neg' (w : Complex) : abs (-w) = abs w := by
  unfold abs; congr 1
  show (-w.re) * (-w.re) + (-w.im) * (-w.im) = w.re * w.re + w.im * w.im; grind

theorem abs_sub_abs_le (u v : Complex) : LinearOrderedField.abs (abs u - abs v) ≤ abs (u - v) := by
  have h1 := abs_add (u - v) v
  have h2 := abs_add (v - u) u
  rw [show u - v + v = u by grind] at h1
  rw [show v - u + u = v by grind] at h2
  have h3 : abs (v - u) = abs (u - v) := by rw [show v - u = -(u - v) by grind, abs_neg']
  exact abs_le.mpr ⟨by grind, by grind⟩

theorem abs_le_re_im (z : Complex) : abs z ≤ LinearOrderedField.abs z.re + LinearOrderedField.abs z.im := by
  have h := abs_add (ofReal z.re) (ofReal z.im * I)
  rw [← re_add_im, abs_mul, abs_ofReal, abs_ofReal, abs_I] at h
  grind

theorem abs_im_le (z : Complex) : LinearOrderedField.abs z.im ≤ abs z := by
  refine le_of_mul_self_le (abs_nonneg z) ?_
  rw [mul_self_abs, ← LinearOrderedField.abs_mul, abs_of_nonneg (sq_nonneg _)]; unfold normSq
  have := sq_nonneg z.re
  grind

/-! ## 係數的界 -/

/-- `bnd p R = Σ |aᵢ| Rⁱ`（Horner 形式）。 -/
noncomputable def bnd : Poly Complex → Real → Real
  | [], _ => 0
  | a :: p, R => abs a + R * bnd p R

theorem bnd_nonneg : ∀ (p : Poly Complex) {R : Real}, 0 ≤ R → 0 ≤ bnd p R
  | [], _, _ => le_refl 0
  | a :: p, _, hR => by
    have := abs_nonneg a; have := mul_nonneg hR (bnd_nonneg p hR)
    show 0 ≤ abs a + _ * bnd p _; grind

/-- `|z| ≤ R` ⇒ `|p(z)| ≤ bnd p R`。 -/
theorem abs_eval_le : ∀ (p : Poly Complex) {z : Complex} {R : Real}, abs z ≤ R →
    abs (eval p z) ≤ bnd p R
  | [], _, _, _ => by show abs 0 ≤ 0; rw [abs_zero]; exact le_refl 0
  | a :: p, z, R, hz => by
    have ih := abs_eval_le p hz
    have h1 := abs_add a (z * eval p z)
    rw [abs_mul] at h1
    have h2 := mul_le_mul_right hz (abs_nonneg (eval p z))
    have h3 := mul_le_mul_left ih R (le_trans _ _ _ (abs_nonneg z) hz)
    show abs (a + z * eval p z) ≤ abs a + R * bnd p R
    grind

/-- Lipschitz 常數。 -/
noncomputable def lip : Poly Complex → Real → Real
  | [], _ => 0
  | _ :: p, R => bnd p R + R * lip p R

theorem lip_nonneg : ∀ (p : Poly Complex) {R : Real}, 0 ≤ R → 0 ≤ lip p R
  | [], _, _ => le_refl 0
  | _ :: p, _, hR => by
    have := bnd_nonneg p hR; have := mul_nonneg hR (lip_nonneg p hR)
    show 0 ≤ bnd p _ + _ * lip p _; grind

/-- **Lipschitz 估計**：`|p(z) − p(w)| ≤ lip p R · |z − w|`。 -/
theorem abs_eval_sub_le : ∀ (p : Poly Complex) {z w : Complex} {R : Real}, abs z ≤ R → abs w ≤ R →
    abs (eval p z - eval p w) ≤ lip p R * abs (z - w)
  | [], _, _, _, _, _ => by
    show abs (0 - 0) ≤ 0 * _; rw [show (0 : Complex) - 0 = 0 from ext (by simp) (by simp), abs_zero]; grind
  | a :: p, z, w, R, hz, hw => by
    have ih := abs_eval_sub_le p hz hw
    have e : eval (a :: p) z - eval (a :: p) w = (z - w) * eval p z + w * (eval p z - eval p w) := by
      show a + z * eval p z - (a + w * eval p w) = _; grind
    rw [e]
    have h1 := abs_add ((z - w) * eval p z) (w * (eval p z - eval p w))
    rw [abs_mul, abs_mul] at h1
    have h2 := mul_le_mul_left (abs_eval_le p hz) (abs (z - w)) (abs_nonneg _)
    have h3 := mul_le_mul_right hw (abs_nonneg (eval p z - eval p w))
    have hR : 0 ≤ R := le_trans _ _ _ (abs_nonneg z) hz
    have h4 := mul_le_mul_left ih R hR
    show _ ≤ (bnd p R + R * lip p R) * abs (z - w)
    grind

/-- **`|p(x + iy)|` 在矩形上一致連續**。 -/
theorem unifOn2_abs_eval (p : Poly Complex) (a b c d : Real) :
    UnifOn2 (fun x y => abs (eval p ⟨x, y⟩)) a b c d := fun ε hε => by
  obtain ⟨R, hR⟩ : ∃ R, R = LinearOrderedField.abs a + LinearOrderedField.abs b
      + (LinearOrderedField.abs c + LinearOrderedField.abs d) := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hR]; grind [LinearOrderedField.abs]
  have hL := lip_nonneg p hR0
  have hK : 0 < lip p R + lip p R + 1 := by grind
  have hk := Field.mul_inv_cancel _ (Ne.symm hK.right)
  obtain ⟨δ, hδe⟩ : ∃ δ, δ = ε * Field.inv (lip p R + lip p R + 1) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδe]; exact mul_pos hε (inv_pos hK)
  have hδε : (lip p R + lip p R) * δ ≤ ε := by
    have := mul_le_mul_left (show lip p R + lip p R ≤ lip p R + lip p R + 1 by grind) δ (le_of_lt hδ)
    rw [hδe] at this ⊢; grind
  refine ⟨δ, hδ, fun x x' y y' h1 h2 h3 h4 h5 h6 h7 h8 hx hy => ?_⟩
  have hz : ∀ u v : Real, a ≤ u → u ≤ b → c ≤ v → v ≤ d → abs (⟨u, v⟩ : Complex) ≤ R := fun u v e1 e2 e3 e4 => by
    have := abs_le_re_im ⟨u, v⟩
    simp only at this
    rw [hR]; grind [LinearOrderedField.abs]
  have hl := abs_eval_sub_le p (hz x y h1 h2 h5 h6) (hz x' y' h3 h4 h7 h8)
  have hd := abs_le_re_im ((⟨x, y⟩ : Complex) - ⟨x', y'⟩)
  have hre : ((⟨x, y⟩ : Complex) - ⟨x', y'⟩).re = x - x' := rfl
  have him : ((⟨x, y⟩ : Complex) - ⟨x', y'⟩).im = y - y' := rfl
  rw [hre, him] at hd
  have h9 := mul_le_mul_left hd (lip p R) hL
  have h10 := abs_sub_abs_le (eval p ⟨x, y⟩) (eval p ⟨x', y'⟩)
  have h11 := mul_le_mul_left (show LinearOrderedField.abs (x - x') + LinearOrderedField.abs (y - y') ≤ δ + δ
    from by grind) (lip p R) hL
  show LinearOrderedField.abs (abs (eval p ⟨x, y⟩) - abs (eval p ⟨x', y'⟩)) ≤ ε
  grind

/-! ## 趨於無窮 -/

theorem eval_append_single : ∀ (q : Poly Complex) (k z : Complex),
    eval (q ++ [k]) z = eval q z + k * npow z q.length
  | [], k, z => by show k + z * 0 = 0 + k * One.one; rw [show (One.one : Complex) = 1 from rfl]; grind
  | a :: q, k, z => by
    show a + z * eval (q ++ [k]) z = (a + z * eval q z) + k * (npow z q.length * z)
    rw [eval_append_single q k z]; grind

theorem abs_npow (z : Complex) : ∀ n : Nat, abs (npow z n) = npow (abs z) n
  | 0 => by
    show abs (One.one : Complex) = One.one
    rw [show (One.one : Complex) = ofReal 1 from rfl, abs_ofReal]; show _ = (1 : Real); grind [LinearOrderedField.abs]
  | n + 1 => by show abs (npow z n * z) = npow (abs z) n * abs z; rw [abs_mul, abs_npow z n]

theorem one_le_npow {r : Real} (hr : 1 ≤ r) : ∀ n : Nat, 1 ≤ npow r n
  | 0 => le_refl _
  | n + 1 => by
    have := one_le_npow hr n
    have := mul_le_mul_left hr (npow r n) (by grind)
    show 1 ≤ npow r n * r; grind

theorem le_npow_succ {r : Real} (hr : 1 ≤ r) (n : Nat) : r ≤ npow r (n + 1) := by
  have := mul_le_mul_right (one_le_npow hr n) (show (0 : Real) ≤ r by grind)
  show r ≤ npow r n * r; grind

/-- `r ≥ 1` ⇒ `r · bnd q r ≤ bnd q 1 · r^{|q|}`。 -/
theorem bnd_mul_le : ∀ (q : Poly Complex) {r : Real}, 1 ≤ r → r * bnd q r ≤ bnd q 1 * npow r q.length
  | [], _, _ => by show _ * 0 ≤ 0 * _; grind
  | a :: q, r, hr => by
    have ih := bnd_mul_le q hr
    have h1 := mul_le_mul_left ih r (by grind)
    have h2 := mul_le_mul_left (one_le_npow hr q.length) (abs a * r)
      (mul_nonneg (abs_nonneg a) (by grind))
    show r * (abs a + r * bnd q r) ≤ (abs a + 1 * bnd q 1) * (npow r q.length * r)
    grind

theorem le_of_mul_le_mul_left' {r x y : Real} (hr : 0 < r) (h : r * x ≤ r * y) : x ≤ y :=
  le_of_not_lt fun hlt => lt_irrefl _ (lt_of_le_of_lt h (mul_lt_mul_left hlt hr))

/-- **`|p(z)| → ∞`**：`p = q ++ [k]`、`k ≠ 0`、`q ≠ []`（次數 `≥ 1`）⇒ `|z|` 夠大時 `|p(z)| ≥ M`。 -/
theorem abs_eval_ge {q : Poly Complex} {k : Complex} (hk : k ≠ 0) (hq : q ≠ []) (M : Real) :
    ∃ R, 0 ≤ R ∧ ∀ z, R ≤ abs z → M ≤ abs (eval (q ++ [k]) z) := by
  have hK : 0 < abs k := ⟨abs_nonneg k, fun e => hk (abs_eq_zero e.symm)⟩
  have hS := bnd_nonneg q (zero_le_one (F := Real))
  have hkK := Field.mul_inv_cancel _ (Ne.symm hK.right)
  have hM := LinearOrderedField.abs_nonneg M
  obtain ⟨R, hR⟩ : ∃ R, R = (bnd q 1 + LinearOrderedField.abs M + 1) * Field.inv (abs k) + 1 := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by
    have := mul_nonneg (show 0 ≤ bnd q 1 + LinearOrderedField.abs M + 1 by grind) (le_of_lt (inv_pos hK))
    rw [hR]; grind
  refine ⟨R, by grind, fun z hz => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, q.length = n + 1 := ⟨q.length - 1, by
    cases q with | nil => exact absurd rfl hq | cons _ _ => simp⟩
  have hr1 : 1 ≤ abs z := le_trans _ _ _ hR1 hz
  have hr0 : 0 ≤ abs z := by grind
  -- `|k| rⁿ ≤ |p(z)| + |q(z)|`
  have hB : abs k * npow (abs z) q.length ≤ abs (eval (q ++ [k]) z) + abs (eval q z) := by
    have := abs_add (eval (q ++ [k]) z) (-eval q z)
    rw [show eval (q ++ [k]) z + -eval q z = k * npow z q.length by rw [eval_append_single]; grind,
      abs_mul, abs_npow, abs_neg'] at this
    exact this
  have hC := abs_eval_le q (le_refl (abs z))
  have hD := bnd_mul_le q hr1
  have hE : bnd q 1 + LinearOrderedField.abs M + 1 ≤ abs k * abs z := by
    have := mul_le_mul_left (show R ≤ abs z from hz) (abs k) (le_of_lt hK)
    have e : abs k * ((bnd q 1 + LinearOrderedField.abs M + 1) * Field.inv (abs k) + 1)
        = bnd q 1 + LinearOrderedField.abs M + 1 + abs k := by grind
    rw [hR, e] at this; grind
  have hpow := one_le_npow hr1 q.length
  have G1 := mul_le_mul_left hB (abs z) hr0
  have G2 := mul_le_mul_left hC (abs z) hr0
  have G3 := mul_le_mul_left hE (npow (abs z) q.length) (by grind)
  have hF := le_npow_succ hr1 n
  rw [← hn] at hF
  have G4 := mul_le_mul_right hF (show 0 ≤ LinearOrderedField.abs M + 1 by grind)
  have := le_of_mul_le_mul_left' (show 0 < abs z by grind)
    (show abs z * (LinearOrderedField.abs M + 1) ≤ abs z * abs (eval (q ++ [k]) z) by grind)
  have := le_abs_self M
  grind

end Complex

end Minilib
