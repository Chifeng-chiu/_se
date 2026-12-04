/-
# Minilib.Complex

複數 `Complex := Real × Real`（以結構 `⟨re, im⟩` 表示），**本層零公理**。

- 證明 `Complex` 是**域**（`instance : Field Complex`），因此 `Algebra`
  層所有環／域定理自動適用於複數。
- 共軛 `conj`、模平方 `normSq`（避開開方，同 `Geometry` 的 `distSq`）。
- 招牌結果：`I * I = -1`、`z * conj z = normSq z`、`normSq` 乘法性、
  `conj` 是域自同構（保加、保乘、對合）。
- **實係數多項式的複數根成對**：`p(z̄) = conj(p(z))`，所以 `z` 是根 ⇒ `z̄` 也是根（`conj_root`）。
- 模長 `abs z = √(normSq z)`（v0.28，用 `Sqrt`）：乘法性 `abs_mul`、三角不等式 `abs_add`。

參考 Mathlib `Mathlib/Data/Complex/Basic.lean`，大幅簡化：
不做拓撲、不做 `ℂ` 上的序。
-/

import Minilib.Sqrt
import Minilib.Polynomial
import Minilib.Grind

set_option autoImplicit false

namespace Minilib

/-- 複數：實部與虛部。 -/
structure Complex where
  re : Real
  im : Real

namespace Complex

open Ring CommRing Field LinearOrderedField

/-- 外延性：實部虛部皆等則相等。 -/
theorem ext {z w : Complex} (h1 : z.re = w.re) (h2 : z.im = w.im) : z = w := by
  cases z; cases w
  cases h1; cases h2
  rfl

/-! ## 運算 -/

noncomputable instance : Zero Complex := ⟨⟨0, 0⟩⟩
noncomputable instance : One Complex := ⟨⟨1, 0⟩⟩
noncomputable instance : Add Complex := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
noncomputable instance : Neg Complex := ⟨fun z => ⟨-z.re, -z.im⟩⟩
noncomputable instance : Mul Complex :=
  ⟨fun z w => ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩⟩

@[simp] theorem zero_re : (0 : Complex).re = 0 := rfl
@[simp] theorem zero_im : (0 : Complex).im = 0 := rfl
@[simp] theorem one_re : (1 : Complex).re = 1 := rfl
@[simp] theorem one_im : (1 : Complex).im = 0 := rfl
@[simp] theorem add_re (z w : Complex) : (z + w).re = z.re + w.re := rfl
@[simp] theorem add_im (z w : Complex) : (z + w).im = z.im + w.im := rfl
@[simp] theorem neg_re (z : Complex) : (-z).re = -z.re := rfl
@[simp] theorem neg_im (z : Complex) : (-z).im = -z.im := rfl
@[simp] theorem mul_re (z w : Complex) : (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] theorem mul_im (z w : Complex) : (z * w).im = z.re * w.im + z.im * w.re := rfl

/-- 模平方 `|z|² = re² + im²`。 -/
noncomputable def normSq (z : Complex) : Real := z.re * z.re + z.im * z.im

/-- 倒數：`z⁻¹ = conj z / |z|²`（`z = 0` 時給出 `0`）。 -/
noncomputable def inv (z : Complex) : Complex :=
  ⟨z.re * Field.inv (normSq z), -z.im * Field.inv (normSq z)⟩

theorem normSq_nonneg (z : Complex) : 0 ≤ normSq z :=
  add_nonneg (sq_nonneg z.re) (sq_nonneg z.im)

/-- `|z|² = 0 ↔ z = 0`。 -/
theorem normSq_eq_zero {z : Complex} (h : normSq z = 0) : z = 0 := by
  have h2 := add_eq_zero_of_nonneg (sq_nonneg z.re) (sq_nonneg z.im) h
  exact ext (Field.sq_eq_zero h2.left) (Field.sq_eq_zero h2.right)

theorem normSq_ne_zero {z : Complex} (hz : z ≠ 0) : normSq z ≠ 0 :=
  fun h => hz (normSq_eq_zero h)

/-! ## 域結構 -/

/-- **複數是域**：環公理逐分量化為實數恆等式，以 `grind` 證明。 -/
noncomputable instance : Field Complex where
  add_assoc a b c := ext (by simp only [add_re]; grind) (by simp only [add_im]; grind)
  add_comm a b := ext (by simp only [add_re]; grind) (by simp only [add_im]; grind)
  add_zero a := ext (add_zero a.re) (add_zero a.im)
  add_left_neg a := ext (add_left_neg a.re) (add_left_neg a.im)
  mul_assoc a b c := ext (by simp only [mul_re, mul_im]; grind)
    (by simp only [mul_re, mul_im]; grind)
  one_mul a := ext (by simp only [mul_re, one_re, one_im]; grind)
    (by simp only [mul_im, one_re, one_im]; grind)
  mul_one a := ext (by simp only [mul_re, one_re, one_im]; grind)
    (by simp only [mul_im, one_re, one_im]; grind)
  left_distrib a b c := ext (by simp only [mul_re, add_re, add_im]; grind)
    (by simp only [mul_im, add_re, add_im]; grind)
  right_distrib a b c := ext (by simp only [mul_re, add_re, add_im]; grind)
    (by simp only [mul_im, add_re, add_im]; grind)
  zero_ne_one h := zero_ne_one (congrArg Complex.re h)
  mul_comm a b := ext (by simp only [mul_re]; grind) (by simp only [mul_im]; grind)
  inv := inv
  mul_inv_cancel z hz := by
    have hn := Field.mul_inv_cancel (normSq z) (normSq_ne_zero hz)
    apply ext
    · show z.re * (z.re * Field.inv (normSq z)) - z.im * (-z.im * Field.inv (normSq z)) = 1
      simp only [normSq] at hn ⊢; grind
    · show z.re * (-z.im * Field.inv (normSq z)) + z.im * (z.re * Field.inv (normSq z)) = 0
      grind

@[simp] theorem inv_re (z : Complex) : (Field.inv z).re = z.re * Field.inv (normSq z) := rfl
@[simp] theorem inv_im (z : Complex) : (Field.inv z).im = -z.im * Field.inv (normSq z) := rfl

/-! ## 實數嵌入與虛數單位 -/

/-- 實數嵌入 `r ↦ r + 0i`。 -/
noncomputable def ofReal (r : Real) : Complex := ⟨r, 0⟩

/-- 虛數單位 `i`。 -/
noncomputable def I : Complex := ⟨0, 1⟩

@[simp] theorem ofReal_re (r : Real) : (ofReal r).re = r := rfl
@[simp] theorem ofReal_im (r : Real) : (ofReal r).im = 0 := rfl
@[simp] theorem I_re : I.re = 0 := rfl
@[simp] theorem I_im : I.im = 1 := rfl

theorem ofReal_zero : ofReal 0 = 0 := rfl

theorem ofReal_one : ofReal 1 = 1 := rfl

theorem ofReal_inj {r s : Real} (h : ofReal r = ofReal s) : r = s :=
  congrArg Complex.re h

theorem ofReal_add (r s : Real) : ofReal (r + s) = ofReal r + ofReal s :=
  ext rfl (by simp)

theorem ofReal_neg (r : Real) : ofReal (-r) = -ofReal r :=
  ext rfl (by simp only [ofReal_im, neg_im, neg_zero])

theorem ofReal_mul (r s : Real) : ofReal (r * s) = ofReal r * ofReal s :=
  ext (by simp only [ofReal_re, mul_re, ofReal_im]; grind)
    (by simp only [ofReal_im, mul_im, ofReal_re]; grind)

/-- **`i² = −1`**。 -/
theorem I_mul_I : I * I = -1 :=
  ext (by simp only [mul_re, I_re, I_im, neg_re, one_re]; grind)
    (by simp only [mul_im, I_re, I_im, neg_im, one_im]; grind)

theorem I_ne_zero : I ≠ 0 := fun h => zero_ne_one (congrArg Complex.im h).symm

/-- 標準形：`z = re + im · i`。 -/
theorem re_add_im (z : Complex) : z = ofReal z.re + ofReal z.im * I :=
  ext (by simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im]; grind)
    (by simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im]; grind)

/-! ## 共軛 -/

/-- 共軛 `conj (a + bi) = a − bi`。 -/
noncomputable def conj (z : Complex) : Complex := ⟨z.re, -z.im⟩

@[simp] theorem conj_re (z : Complex) : (conj z).re = z.re := rfl
@[simp] theorem conj_im (z : Complex) : (conj z).im = -z.im := rfl

/-- 共軛是對合：`conj (conj z) = z`。 -/
theorem conj_conj (z : Complex) : conj (conj z) = z :=
  ext rfl (neg_neg z.im)

theorem conj_add (z w : Complex) : conj (z + w) = conj z + conj w :=
  ext rfl (by simp only [conj_im, add_im]; grind)

theorem conj_neg (z : Complex) : conj (-z) = -conj z := ext rfl rfl

/-- 共軛保乘法。 -/
theorem conj_mul (z w : Complex) : conj (z * w) = conj z * conj w :=
  ext (by simp only [conj_re, mul_re, conj_im]; grind)
    (by simp only [conj_im, mul_im, conj_re]; grind)

theorem conj_ofReal (r : Real) : conj (ofReal r) = ofReal r :=
  ext rfl (by simp only [conj_im, ofReal_im, neg_zero])

theorem conj_I : conj I = -I := ext (by simp only [conj_re, I_re, neg_re, neg_zero]) rfl

/-- 共軛不動 ⇔ 是實數。 -/
theorem conj_eq_self {z : Complex} (h : conj z = z) : z = ofReal z.re := by
  have him : -z.im = z.im := congrArg Complex.im h
  have h2 : z.im + z.im = 0 := by
    have h3 := congrArg (· + z.im) him
    simp only [add_left_neg] at h3
    exact h3.symm
  exact ext rfl (eq_zero_of_add_self h2)

/-! ## 模平方 -/

/-- **`z · conj z = |z|²`**。 -/
theorem mul_conj (z : Complex) : z * conj z = ofReal (normSq z) := by
  apply ext
  · simp only [mul_re, conj_re, conj_im, ofReal_re, normSq]; grind
  · show z.re * -z.im + z.im * z.re = 0
    rw [mul_neg, mul_comm z.im, add_left_neg]

theorem normSq_conj (z : Complex) : normSq (conj z) = normSq z := by
  simp only [normSq, conj_re, conj_im]; grind

theorem normSq_ofReal (r : Real) : normSq (ofReal r) = r * r := by
  simp only [normSq, ofReal_re, ofReal_im]; grind

theorem normSq_I : normSq I = 1 := by
  simp only [normSq, I_re, I_im]; grind

/-- **模平方乘法性**：`|zw|² = |z|²|w|²`（Brahmagupta–Fibonacci 恆等式）。 -/
theorem normSq_mul (z w : Complex) : normSq (z * w) = normSq z * normSq w := by
  simp only [normSq, mul_re, mul_im]
  grind

/-- 非零複數的模平方為正。 -/
theorem normSq_pos {z : Complex} (hz : z ≠ 0) : 0 < normSq z :=
  ⟨normSq_nonneg z, fun h => normSq_ne_zero hz h.symm⟩

/-! ## 模長 -/

/-- 模長 `|z| = √(re² + im²)`。 -/
noncomputable def abs (z : Complex) : Real := Real.sqrt (normSq z)

theorem abs_nonneg (z : Complex) : 0 ≤ abs z := Real.sqrt_nonneg _

/-- `|z|² = normSq z`。 -/
theorem mul_self_abs (z : Complex) : abs z * abs z = normSq z :=
  Real.mul_self_sqrt (normSq_nonneg z)

theorem abs_eq_zero {z : Complex} (h : abs z = 0) : z = 0 :=
  normSq_eq_zero (Real.eq_zero_of_sqrt_eq_zero (normSq_nonneg z) h)

theorem abs_zero : abs 0 = 0 := by
  show Real.sqrt (0 * 0 + 0 * 0) = 0
  rw [mul_zero, add_zero, Real.sqrt_zero]

theorem abs_I : abs I = 1 := by
  unfold abs; rw [normSq_I, Real.sqrt_one]

/-- 實數的複數模長就是實數絕對值。 -/
theorem abs_ofReal (r : Real) : abs (ofReal r) = LinearOrderedField.abs r := by
  unfold abs; rw [normSq_ofReal, Real.sqrt_mul_self_eq_abs]

theorem abs_conj (z : Complex) : abs (conj z) = abs z := by
  unfold abs; rw [normSq_conj]

/-- **模長乘法性**：`|zw| = |z||w|`。 -/
theorem abs_mul (z w : Complex) : abs (z * w) = abs z * abs w := by
  unfold abs; rw [normSq_mul, Real.sqrt_mul (normSq_nonneg z) (normSq_nonneg w)]

/-- **三角不等式**：`|z + w| ≤ |z| + |w|`（Minkowski 不等式）。 -/
theorem abs_add (z w : Complex) : abs (z + w) ≤ abs z + abs w :=
  Real.sqrt_add_le z.re z.im w.re w.im

/-! ## 複數平方根與二次方程 -/

/-- 實部不超過模長：`|re z| ≤ |z|`。 -/
theorem abs_re_le (z : Complex) : LinearOrderedField.abs z.re ≤ abs z := by
  refine LinearOrderedField.le_of_mul_self_le (abs_nonneg z) ?_
  rw [← LinearOrderedField.abs_mul, abs_of_nonneg (sq_nonneg z.re), mul_self_abs]
  exact le_add_of_nonneg_right (sq_nonneg z.im)

section CSqrt

attribute [local instance] Classical.propDecidable

/-- 虛部的符號（`im ≥ 0` 取 `1`，否則 `−1`）。 -/
noncomputable def imSign (z : Complex) : Real := if 0 ≤ z.im then 1 else -1

/-- **複數平方根**：`√z = √((|z| + a)/2) + i·sign(b)·√((|z| − a)/2)`（`z = a + bi`）。 -/
noncomputable def csqrt (z : Complex) : Complex :=
  ⟨Real.sqrt (half (abs z + z.re)), imSign z * Real.sqrt (half (abs z - z.re))⟩

theorem imSign_mul_self (z : Complex) : imSign z * imSign z = 1 := by
  unfold imSign
  split
  · exact mul_one 1
  · rw [neg_mul, mul_neg, neg_neg, mul_one]

/-- `sign(b)·|b| = b`。 -/
theorem imSign_mul_abs (z : Complex) : imSign z * LinearOrderedField.abs z.im = z.im := by
  unfold imSign
  split
  · next h => rw [one_mul, abs_of_nonneg h]
  · next h =>
    rw [abs_of_nonpos (le_of_lt (lt_of_not_ge h)), neg_mul, one_mul, neg_neg]

/-- **`√z · √z = z`**。 -/
theorem csqrt_mul_self (z : Complex) : csqrt z * csqrt z = z := by
  have hk : (1 + 1 : Real) * Field.inv (1 + 1) = 1 :=
    Field.mul_inv_cancel _ (Ne.symm one_add_one_pos.right)
  have hk0 : (0 : Real) ≤ Field.inv (1 + 1) := le_of_lt (inv_pos one_add_one_pos)
  have hre := abs_re_le z
  have hP : 0 ≤ abs z + z.re := by grind [neg_le_abs_self z.re]
  have hM : 0 ≤ abs z - z.re := by grind [le_abs_self z.re]
  have hPh : 0 ≤ half (abs z + z.re) := mul_nonneg hP hk0
  have hMh : 0 ≤ half (abs z - z.re) := mul_nonneg hM hk0
  apply ext
  · -- 實部：u² − w² = a
    show Real.sqrt (half (abs z + z.re)) * Real.sqrt (half (abs z + z.re))
        - imSign z * Real.sqrt (half (abs z - z.re))
          * (imSign z * Real.sqrt (half (abs z - z.re))) = z.re
    have e1 := imSign_mul_self z
    have e2 := Real.mul_self_sqrt hPh
    have e3 := Real.mul_self_sqrt hMh
    unfold half at e2 e3 ⊢; grind
  · -- 虛部：2·sign(b)·u·w = b
    show Real.sqrt (half (abs z + z.re)) * (imSign z * Real.sqrt (half (abs z - z.re)))
        + imSign z * Real.sqrt (half (abs z - z.re)) * Real.sqrt (half (abs z + z.re)) = z.im
    have hprod : half (abs z + z.re) * half (abs z - z.re)
        = (z.im * Field.inv (1 + 1)) * (z.im * Field.inv (1 + 1)) := by
      have hA := mul_self_abs z
      unfold half; unfold normSq at hA; grind
    have huw : Real.sqrt (half (abs z + z.re)) * Real.sqrt (half (abs z - z.re))
        = LinearOrderedField.abs z.im * Field.inv (1 + 1) := by
      rw [← Real.sqrt_mul hPh hMh, hprod, Real.sqrt_mul_self_eq_abs,
        LinearOrderedField.abs_mul, abs_of_nonneg hk0]
    grind [imSign_mul_abs z]

end CSqrt

/-- **每個複係數二次方程都有根**（`a ≠ 0`）：`x = (−b + √(b² − 4ac)) / (2a)`。 -/
theorem quadratic_has_root {a b c : Complex} (ha : a ≠ 0) :
    ∃ x, a * x * x + b * x + c = 0 := by
  have h2 : (1 + 1 : Complex) ≠ 0 := fun h =>
    (Ne.symm one_add_one_pos.right) (congrArg Complex.re h)
  exact ⟨_, (Field.quadratic_eq_zero_iff rfl h2 ha
    (csqrt_mul_self (b * b - (1 + 1) * (1 + 1) * a * c)).symm).mpr (Or.inl rfl)⟩

/-! ## 實係數多項式的共軛根 -/

theorem conj_zero : conj 0 = 0 := ext rfl (by show -(0 : Real) = 0; exact neg_zero)

/-- 實係數多項式（係數經 `ofReal` 嵌入）。 -/
noncomputable def realPoly (p : List Real) : Poly Complex := p.map ofReal

/-- **`p(z̄) = conj(p(z))`**（係數為實數）。 -/
theorem eval_conj (p : List Real) (z : Complex) :
    Poly.eval (realPoly p) (conj z) = conj (Poly.eval (realPoly p) z) := by
  induction p with
  | nil => exact conj_zero.symm
  | cons a p ih =>
    show ofReal a + conj z * Poly.eval (realPoly p) (conj z)
      = conj (ofReal a + z * Poly.eval (realPoly p) z)
    rw [ih, conj_add, conj_mul, conj_ofReal]

/-- **實係數多項式的根成對出現**：`p(z) = 0` ⇒ `p(z̄) = 0`。 -/
theorem conj_root {p : List Real} {z : Complex} (h : Poly.eval (realPoly p) z = 0) :
    Poly.eval (realPoly p) (conj z) = 0 := by
  rw [eval_conj, h, conj_zero]

/-- **單位複數的倒數是共軛**：`|z| = 1` ⇒ `z⁻¹ = z̄`。 -/
theorem inv_eq_conj {z : Complex} (h : abs z = 1) : Field.inv z = conj z := by
  have hz : z ≠ 0 := fun h0 => by
    rw [h0, abs_zero] at h
    exact zero_ne_one h
  have h1 : z * conj z = 1 := by
    rw [mul_conj, ← mul_self_abs, h, mul_one]; rfl
  exact Field.mul_left_cancel z hz _ _ (by rw [Field.mul_inv_cancel z hz, h1])

/-- **複數的平行四邊形定律**：`|z + w|² + |z − w|² = 2(|z|² + |w|²)`。 -/
theorem normSq_add_sub (z w : Complex) :
    normSq (z + w) + normSq (z - w) = 2 * (normSq z + normSq w) := by
  show (z.re + w.re) * (z.re + w.re) + (z.im + w.im) * (z.im + w.im)
      + ((z.re + -w.re) * (z.re + -w.re) + (z.im + -w.im) * (z.im + -w.im))
    = 2 * (z.re * z.re + z.im * z.im + (w.re * w.re + w.im * w.im))
  grind

end Complex

end Minilib
