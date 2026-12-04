/-
# Minilib.Trig

三角函數 `sin`、`cos`。**本層零公理**（級數和用 `Classical.choose` 取出）。

- **有界係數的指數型級數** `Σ aₙ xⁿ/n!`（`|aₙ| ≤ 1`）：絕對收斂（`summable_coef`），
  且可逐項微分（`deriv_psum`）——證法同 `Exp`：部分和的二階 Taylor 估計，再取極限。
- 係數以遞迴 `cs (n + 1) = (cs n).2, −(cs n).1` 定義，使「平移一格」的關係**定義上成立**：
  `sin x = Σ (cs n).1 xⁿ/n!`、`cos x = Σ (cs n).2 xⁿ/n!`。
- **`sin' = cos`**、**`cos' = −sin`**、`sin 0 = 0`、`cos 0 = 1`。
- **`sin² + cos² = 1`**（導數為零）；**加法公式**（能量法：`F² + G²` 導數為零且初值為零）。
-/

import Minilib.Exp

set_option autoImplicit false

namespace Minilib

namespace Trig

open LinearOrderedField Ring CommRing Field Real RealAnalysis Series Exp

/-! ## 級數和 -/

open scoped Classical in
/-- 級數和（收斂時取極限，否則為 `0`）。 -/
noncomputable def psum (u : Nat → Real) : Real :=
  if h : ∃ S, HasSum u S then Classical.choose h else 0

theorem hasSum_psum {u : Nat → Real} (h : ∃ S, HasSum u S) : HasSum u (psum u) := by
  unfold psum
  simp only [h, ↓reduceDIte]
  exact Classical.choose_spec h

/-- `|aₙ| ≤ 1` ⇒ `Σ aₙ xⁿ/n!` 收斂（被 `Σ |x|ⁿ/n! = exp |x|` 控制，絕對收斂）。 -/
theorem summable_coef {a : Nat → Real} (ha : ∀ n, abs (a n) ≤ 1) (x : Real) :
    ∃ S, HasSum (fun n => a n * expTerm x n) S := by
  have hle : ∀ n, abs (a n * expTerm x n) ≤ expTerm (abs x) n := fun n => by
    rw [abs_mul, abs_expTerm]
    have := mul_le_mul_right (ha n) (expTerm_nonneg (abs_nonneg x) n)
    rwa [one_mul] at this
  obtain ⟨T, hT, _⟩ := hasSum_of_le (fun n => abs_nonneg _) hle (hasSum_exp (abs x))
  exact hasSum_of_abs hT

/-- 係數版的部分和界：`|aₙ| ≤ 1`、`|c| ≤ B` ⇒ `|Σ_{k<n} aₖ cᵏ/k!| ≤ exp B`。 -/
theorem abs_partialSum_coef_le {a : Nat → Real} (ha : ∀ n, abs (a n) ≤ 1) {c B : Real}
    (hB : abs c ≤ B) (n : Nat) : abs (partialSum (fun k => a k * expTerm c k) n) ≤ exp B := by
  have hB' : abs (abs c) ≤ B := by rw [abs_of_nonneg (abs_nonneg c)]; exact hB
  refine le_trans _ _ _ (abs_partialSum_le _ n) (le_trans _ _ _ (partialSum_le (fun k => ?_) n)
    (le_trans _ _ _ (le_abs_self _) (abs_partialSum_expTerm_le hB' n)))
  rw [abs_mul, abs_expTerm]
  have := mul_le_mul_right (ha k) (expTerm_nonneg (abs_nonneg c) k)
  rwa [one_mul] at this

/-- 部分和的導數：`(Σ_{k<n+1} aₖ xᵏ/k!)' = Σ_{k<n} aₖ₊₁ xᵏ/k!`。 -/
theorem deriv_partialSum_coef (a : Nat → Real) (n : Nat) (c : Real) :
    HasDerivAt (fun t => partialSum (fun k => a k * expTerm t k) (n + 1)) c
      (partialSum (fun k => a (k + 1) * expTerm c k) n) := by
  induction n with
  | zero =>
    refine deriv_eq_of (deriv_add (deriv_const 0 c) (deriv_const (a 0 * 1) c)) ?_
    show (0 : Real) + 0 = 0; rw [add_zero]
  | succ n ih => exact deriv_add ih (deriv_const_mul (a (n + 1)) (deriv_expTerm n c))

/-! ## 逐項微分 -/

/-- 係數版 Taylor 估計（`|h| ≤ 1`）。 -/
theorem taylor_partialSum_coef {a : Nat → Real} (ha : ∀ n, abs (a n) ≤ 1)
    (x h : Real) (hh : abs h ≤ 1) (N : Nat) :
    abs (2 * (partialSum (fun k => a k * expTerm (x + h) k) (N + 2)
      - partialSum (fun k => a k * expTerm x k) (N + 2)
      - partialSum (fun k => a (k + 1) * expTerm x k) (N + 1) * h))
      ≤ exp (abs x + 1) * (h * h) := by
  have hg : ∀ t, HasDerivAt (fun t => x + t * h) t h := fun t => by
    refine deriv_eq_of (deriv_add (deriv_const x t) (deriv_mul (deriv_id t) (deriv_const h t))) ?_
    show (0 : Real) + (1 * h + t * 0) = h
    rw [mul_zero, add_zero, one_mul, zero_add]
  have hQ : ∀ t, 0 ≤ t → t ≤ 1 →
      HasDerivAt (fun t => partialSum (fun k => a k * expTerm (x + t * h) k) (N + 2)) t
      ((fun t => partialSum (fun k => a (k + 1) * expTerm (x + t * h) k) (N + 1) * h) t) :=
    fun t _ _ => deriv_comp (g := fun y => partialSum (fun k => a k * expTerm y k) (N + 2))
      (hg t) (deriv_partialSum_coef a (N + 1) _)
  have hQ2 : ∀ t, 0 ≤ t → t ≤ 1 →
      HasDerivAt (fun t => partialSum (fun k => a (k + 1) * expTerm (x + t * h) k) (N + 1) * h) t
      ((fun t => partialSum (fun k => a (k + 1 + 1) * expTerm (x + t * h) k) N * h * h) t) :=
    fun t _ _ => by
      have h1 := deriv_comp (g := fun y => partialSum (fun k => a (k + 1) * expTerm y k) (N + 1))
        (hg t) (deriv_partialSum_coef (fun k => a (k + 1)) N _)
      refine deriv_eq_of (deriv_mul h1 (deriv_const h t)) ?_
      show _ * h * h + _ * 0 = _
      rw [mul_zero, add_zero]
  obtain ⟨ξ, hξ0, hξ1, hT⟩ := taylor2 zero_lt_one hQ hQ2
  simp only [one_mul, zero_mul, add_zero, sub_zero, mul_one] at hT
  rw [hT, abs_mul, abs_mul, mul_assoc,
    show abs h * abs h = h * h by rw [← abs_mul]; exact abs_of_nonneg (sq_nonneg h)]
  refine mul_le_mul_right (abs_partialSum_coef_le (fun n => ha (n + 1 + 1)) ?_ N) (sq_nonneg h)
  refine le_trans _ _ _ (abs_triangle _ _) (add_le_add (le_refl _) ?_)
  rw [abs_mul, abs_of_nonneg (le_of_lt hξ0)]
  have := mul_le_mul_right (le_of_lt hξ1) (abs_nonneg h)
  rw [one_mul] at this
  exact le_trans _ _ _ this hh

/-- **逐項微分**：`|aₙ| ≤ 1` ⇒ `(Σ aₙ xⁿ/n!)' = Σ aₙ₊₁ xⁿ/n!`。 -/
theorem deriv_psum {a : Nat → Real} (ha : ∀ n, abs (a n) ≤ 1) (x : Real) :
    HasDerivAt (fun x => psum (fun n => a n * expTerm x n)) x
      (psum (fun n => a (n + 1) * expTerm x n)) := by
  let f := fun x => psum (fun n => a n * expTerm x n)
  let L := psum (fun n => a (n + 1) * expTerm x n)
  have hf : ∀ y, HasSum (fun n => a n * expTerm y n) (f y) :=
    fun y => hasSum_psum (summable_coef ha y)
  have hL : HasSum (fun n => a (n + 1) * expTerm x n) L :=
    hasSum_psum (summable_coef (fun n => ha (n + 1)) x)
  refine deriv_of_quadratic_bound (le_of_lt (exp_pos (abs x + 1))) (fun h hh => ?_)
  have hA : SeqTendsTo (fun N => partialSum (fun k => a k * expTerm (x + h) k) (N + 2)) (f (x + h)) :=
    seq_shift (seq_shift (hf (x + h)))
  have hB : SeqTendsTo (fun N => partialSum (fun k => a k * expTerm x k) (N + 2)) (f x) :=
    seq_shift (seq_shift (hf x))
  have hC : SeqTendsTo (fun N => partialSum (fun k => a (k + 1) * expTerm x k) (N + 1)) L :=
    seq_shift hL
  have hv := seq_const_mul 2 (seq_add (seq_add hA (seq_neg hB)) (seq_neg (seq_const_mul h hC)))
  have hbnd := fun N => by
    have := taylor_partialSum_coef ha x h hh N
    rwa [CommRing.mul_comm (partialSum (fun k => a (k + 1) * expTerm x k) (N + 1)) h] at this
  have hle := lim_le_of_le (fun N => le_trans _ _ _ (le_abs_self _) (hbnd N)) hv
  have hge := lim_le_of_le (fun N => le_trans _ _ _ (neg_le_abs_self _) (hbnd N)) (seq_neg hv)
  have h2 : abs (2 * (f (x + h) + -f x + -(h * L))) ≤ exp (abs x + 1) * (h * h) := by
    refine abs_le.mpr ⟨?_, hle⟩
    have := neg_le_neg hge; rwa [neg_neg] at this
  rw [CommRing.mul_comm 2, abs_mul, abs_of_nonneg (le_of_lt Real.two_pos), Real.mul_two,
    CommRing.mul_comm h] at h2
  exact le_trans _ _ _ (le_add_of_nonneg_right (abs_nonneg _)) h2

/-- 在 `0` 的值：`Σ aₙ 0ⁿ/n! = a₀`。 -/
theorem psum_zero (a : Nat → Real) : psum (fun n => a n * expTerm 0 n) = a 0 := by
  have hps : ∀ n, partialSum (fun k => a k * expTerm 0 k) (n + 1) = a 0 := by
    intro n
    induction n with
    | zero => show (0 : Real) + a 0 * 1 = a 0; grind
    | succ n ih =>
      show partialSum (fun k => a k * expTerm 0 k) (n + 1)
        + a (n + 1) * (expTerm 0 n * 0 * inv (natCast n + 1)) = a 0
      rw [ih]; grind
  have h1 : HasSum (fun n => a n * expTerm 0 n) (a 0) := by
    intro ε hε
    refine ⟨1, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm, hps k]
    exact abs_sub_self_lt hε
  unfold psum
  have hex : ∃ S, HasSum (fun n => a n * expTerm 0 n) S := ⟨a 0, h1⟩
  simp only [hex, ↓reduceDIte]
  exact hasSum_unique (Classical.choose_spec hex) h1

/-- 級數和對負號線性：`Σ (−uₙ) = −Σ uₙ`（`Σ uₙ` 收斂時）。 -/
theorem psum_neg {u : Nat → Real} (h : ∃ S, HasSum u S) : psum (fun n => -u n) = -psum u := by
  have hneg : HasSum (fun n => -u n) (-psum u) := by
    have e : partialSum (fun n => -u n) = fun N => -partialSum u N := by
      funext N
      induction N with
      | zero => show (0 : Real) = -0; grind
      | succ N ih =>
        show partialSum (fun n => -u n) N + -u N = -(partialSum u N + u N)
        rw [ih]; grind
    show SeqTendsTo (partialSum (fun n => -u n)) _
    rw [e]; exact seq_neg (hasSum_psum h)
  exact hasSum_unique (hasSum_psum ⟨_, hneg⟩) hneg

/-! ## `sin` 與 `cos` -/

/-- 係數 `(sin, cos)`：`(0, 1), (1, 0), (0, −1), (−1, 0), …`。 -/
noncomputable def cs : Nat → Real × Real
  | 0 => (0, 1)
  | n + 1 => ((cs n).2, -(cs n).1)

theorem cs_bound (n : Nat) : abs (cs n).1 ≤ 1 ∧ abs (cs n).2 ≤ 1 := by
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · show abs (0 : Real) ≤ 1; rw [abs_of_nonneg (le_refl 0)]; exact zero_le_one
    · show abs (1 : Real) ≤ 1; rw [abs_of_nonneg zero_le_one]; exact le_refl 1
  | succ n ih => exact ⟨ih.2, by show abs (-(cs n).1) ≤ 1; rw [abs_neg]; exact ih.1⟩

/-- **正弦** `sin x = x − x³/3! + x⁵/5! − ⋯`。 -/
noncomputable def sin (x : Real) : Real := psum (fun n => (cs n).1 * expTerm x n)

/-- **餘弦** `cos x = 1 − x²/2! + x⁴/4! − ⋯`。 -/
noncomputable def cos (x : Real) : Real := psum (fun n => (cs n).2 * expTerm x n)

theorem sin_zero : sin 0 = 0 := psum_zero _

theorem cos_zero : cos 0 = 1 := psum_zero _

/-- **`sin' = cos`**。 -/
theorem deriv_sin (x : Real) : HasDerivAt sin x (cos x) :=
  deriv_psum (fun n => (cs_bound n).1) x

/-- **`cos' = −sin`**。 -/
theorem deriv_cos (x : Real) : HasDerivAt cos x (-sin x) := by
  have h := deriv_psum (a := fun n => (cs n).2) (fun n => (cs_bound n).2) x
  refine deriv_eq_of h ?_
  show psum (fun n => -(cs n).1 * expTerm x n) = -sin x
  simp only [neg_mul]
  exact psum_neg (summable_coef (fun n => (cs_bound n).1) x)

/-- **`sin² x + cos² x = 1`**：導數 `2 sin cos − 2 cos sin = 0`，且在 `0` 的值為 `1`。 -/
theorem sin_sq_add_cos_sq (x : Real) : sin x * sin x + cos x * cos x = 1 := by
  have hd : ∀ t, HasDerivAt (fun t => sin t * sin t + cos t * cos t) t 0 := fun t =>
    deriv_eq_of (deriv_add (deriv_mul (deriv_sin t) (deriv_sin t))
      (deriv_mul (deriv_cos t) (deriv_cos t)))
      (by grind)
  rw [eq_of_deriv_zero hd x, sin_zero, cos_zero, mul_zero, zero_add, mul_one]

/-- 兩數平方和為零 ⇒ 兩者皆零。 -/
theorem eq_zero_of_sq_add_sq {a b : Real} (h : a * a + b * b = 0) : a = 0 ∧ b = 0 := by
  have ha := sq_nonneg a
  have hb := sq_nonneg b
  have ha0 : a * a = 0 := le_antisymm _ _ (by
    have := add_le_add_left hb (a * a); rw [h, add_zero] at this; exact this) ha
  have hb0 : b * b = 0 := by rw [ha0, zero_add] at h; exact h
  exact ⟨(Field.mul_eq_zero _ _ ha0).elim id id, (Field.mul_eq_zero _ _ hb0).elim id id⟩

/-- **加法公式**：`sin(x + y) = sin x cos y + cos x sin y`、`cos(x + y) = cos x cos y − sin x sin y`。
    令 `F`、`G` 為兩式的差，則 `F' = G`、`G' = −F`，`F² + G²` 導數為零且在 `0` 為零。 -/
theorem sin_add_cos_add (x y : Real) :
    sin (x + y) = sin x * cos y + cos x * sin y ∧
    cos (x + y) = cos x * cos y - sin x * sin y := by
  let F := fun t => sin (t + y) - (sin t * cos y + cos t * sin y)
  let G := fun t => cos (t + y) - (cos t * cos y - sin t * sin y)
  have hin : ∀ t, HasDerivAt (fun t => t + y) t 1 := fun t =>
    deriv_eq_of (deriv_add (deriv_id t) (deriv_const y t)) (add_zero 1)
  have hF : ∀ t, HasDerivAt F t (G t) := fun t => by
    refine deriv_eq_of (deriv_sub (deriv_comp (g := sin) (hin t) (deriv_sin (t + y)))
      (deriv_add (deriv_mul (deriv_sin t) (deriv_const (cos y) t))
        (deriv_mul (deriv_cos t) (deriv_const (sin y) t)))) ?_
    show cos (t + y) * 1 - (cos t * cos y + sin t * 0 + (-sin t * sin y + cos t * 0))
      = cos (t + y) - (cos t * cos y - sin t * sin y)
    grind
  have hG : ∀ t, HasDerivAt G t (-F t) := fun t => by
    refine deriv_eq_of (deriv_sub (deriv_comp (g := cos) (hin t) (deriv_cos (t + y)))
      (deriv_sub (deriv_mul (deriv_cos t) (deriv_const (cos y) t))
        (deriv_mul (deriv_sin t) (deriv_const (sin y) t)))) ?_
    show -sin (t + y) * 1 - (-sin t * cos y + cos t * 0 - (cos t * sin y + sin t * 0))
      = -(sin (t + y) - (sin t * cos y + cos t * sin y))
    grind
  have hE : ∀ t, HasDerivAt (fun t => F t * F t + G t * G t) t 0 := fun t =>
    deriv_eq_of (deriv_add (deriv_mul (hF t) (hF t)) (deriv_mul (hG t) (hG t)))
      (by grind)
  have h0 : F 0 * F 0 + G 0 * G 0 = 0 := by
    show (sin (0 + y) - (sin 0 * cos y + cos 0 * sin y)) * _
      + (cos (0 + y) - (cos 0 * cos y - sin 0 * sin y)) * _ = 0
    rw [zero_add, sin_zero, cos_zero]; grind
  have := eq_of_deriv_zero hE x
  rw [h0] at this
  obtain ⟨hF0, hG0⟩ := eq_zero_of_sq_add_sq this
  exact ⟨sub_eq_zero hF0, sub_eq_zero hG0⟩

end Trig

end Minilib
