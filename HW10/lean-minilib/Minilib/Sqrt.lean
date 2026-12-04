/-
# Minilib.Sqrt

非負實數的**平方根**與二維的 Cauchy–Schwarz、Minkowski（三角）不等式。**本層零公理**。

- 存在性 `exists_sqrt` 由**中間值定理**（`x ↦ x²` 在 `[0, a+1]` 上連續）直接得到，
  不必重做 `sqrt2_exists` 那樣的 sup 論證。
- `sqrt a` 以 `Classical.choose` 取定，`a < 0` 時定為 `0`。
- 唯一性靠「非負數平方相等則相等」（`eq_of_mul_self_eq`）。
- Minkowski 不等式 `sqrt_add_le` 同時給出 `Complex.abs_add` 與 `Geometry.dist_triangle`。
- **對每個質數 `p`，√p 是無理數**（`sqrt_prime_irrational`，由 `NumberTheory.no_sqrt_prime`；
  √2 是特例 `sqrt_two_irrational`）、
  **算幾不等式** `2√(ab) ≤ a + b`（`am_gm`）。
- **二次方程求根公式**（`quadratic_formula`）：判別式 `D ≥ 0` 時，
  `ax² + bx + c = 0 ⇔ x = (−b ± √D) / (2a)`（任意域版本 `Field.quadratic_eq_zero_iff` 的實數特例）。
-/

import Minilib.RealAnalysis
import Minilib.NumberTheory

set_option autoImplicit false

namespace Minilib

namespace LinearOrderedField

open Ring CommRing Field Real

variable {F : Type} [LinearOrderedField F]

/-! ## 非負數的平方比較（泛型有序域） -/

/-- `0 ≤ x ≤ y ⇒ x² ≤ y²`。 -/
theorem mul_self_le_mul_self {x y : F} (hx : 0 ≤ x) (h : x ≤ y) : x * x ≤ y * y :=
  le_trans _ _ _ (mul_le_mul_left h x hx) (mul_le_mul_right h (le_trans _ _ _ hx h))

/-- `0 ≤ y` 且 `x² ≤ y²` ⇒ `x ≤ y`。 -/
theorem le_of_mul_self_le {x y : F} (hy : 0 ≤ y) (h : x * x ≤ y * y) : x ≤ y := by
  refine le_of_not_lt fun hyx => ?_
  have := mul_le_mul_left (le_of_lt hyx) y hy
  have := mul_lt_mul_right hyx (lt_of_le_of_lt hy hyx)
  grind

/-- 非負數平方相等則相等。 -/
theorem eq_of_mul_self_eq {x y : F} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x * x = y * y) :
    x = y :=
  le_antisymm x y (le_of_mul_self_le hy (by rw [h]; exact le_refl _))
    (le_of_mul_self_le hx (by rw [h]; exact le_refl _))

/-- `(xy)² = x²y²`。 -/
theorem mul_mul_self (x y : F) : (x * y) * (x * y) = (x * x) * (y * y) := by grind

/-- **二維 Lagrange 恆等式**：`(a²+b²)(c²+d²) = (ac+bd)² + (ad−bc)²`。 -/
theorem lagrange (a b c d : F) :
    (a * a + b * b) * (c * c + d * d)
      = (a * c + b * d) * (a * c + b * d) + (a * d - b * c) * (a * d - b * c) := by
  grind

/-- `(ac+bd)² ≤ (a²+b²)(c²+d²)`（Cauchy–Schwarz 的平方形式）。 -/
theorem cauchy_schwarz_sq (a b c d : F) :
    (a * c + b * d) * (a * c + b * d) ≤ (a * a + b * b) * (c * c + d * d) := by
  rw [lagrange]
  exact le_add_of_nonneg_right (sq_nonneg _)

end LinearOrderedField

namespace Real

open LinearOrderedField Ring CommRing Field RealAnalysis Real

attribute [local instance] Classical.propDecidable

/-! ## 平方根 -/

/-- **平方根存在**：`0 ≤ a ⇒ ∃ r ≥ 0, r² = a`（IVT 用在 `x ↦ x²`、`[0, a+1]`）。 -/
theorem exists_sqrt {a : Real} (ha : 0 ≤ a) : ∃ r, 0 ≤ r ∧ r * r = a := by
  have hb : (0 : Real) ≤ a + 1 := by grind
  have hfb : a ≤ (a + 1) * (a + 1) := by
    have := mul_le_mul_left (show (1 : Real) ≤ a + 1 by grind) (a + 1) hb; grind
  obtain ⟨r, hr0, _, hr⟩ := IVT (f := fun x => x * x) hb
    (fun x _ _ => continuousAt_mul (continuousAt_id x) (continuousAt_id x))
    (show (0 : Real) * 0 ≤ a by grind) hfb
  exact ⟨r, hr0, hr⟩

/-- 平方根（`a < 0` 時為 `0`）。 -/
noncomputable def sqrt (a : Real) : Real :=
  if h : 0 ≤ a then Classical.choose (exists_sqrt h) else 0

theorem sqrt_nonneg (a : Real) : 0 ≤ sqrt a := by
  unfold sqrt
  split
  · next h => exact (Classical.choose_spec (exists_sqrt h)).left
  · exact le_refl 0

/-- `√a · √a = a`（`a ≥ 0`）。 -/
theorem mul_self_sqrt {a : Real} (ha : 0 ≤ a) : sqrt a * sqrt a = a := by
  unfold sqrt
  split
  · next h => exact (Classical.choose_spec (exists_sqrt h)).right
  · next h => exact absurd ha h

/-- **唯一性**：非負的 `r` 滿足 `r² = a` 就是 `√a`。 -/
theorem sqrt_eq_of {a r : Real} (hr : 0 ≤ r) (h : r * r = a) : sqrt a = r := by
  have ha : 0 ≤ a := by rw [← h]; exact sq_nonneg r
  exact eq_of_mul_self_eq (sqrt_nonneg a) hr (by rw [mul_self_sqrt ha, h])

/-- `√(x²) = x`（`x ≥ 0`）。 -/
theorem sqrt_mul_self {x : Real} (hx : 0 ≤ x) : sqrt (x * x) = x := sqrt_eq_of hx rfl

/-- `√(x²) = |x|`。 -/
theorem sqrt_mul_self_eq_abs (x : Real) : sqrt (x * x) = abs x := by
  refine sqrt_eq_of (abs_nonneg x) ?_
  rw [← abs_mul, abs_of_nonneg (sq_nonneg x)]

theorem sqrt_zero : sqrt 0 = 0 := sqrt_eq_of (le_refl 0) (mul_zero 0)

theorem sqrt_one : sqrt 1 = 1 := sqrt_eq_of zero_le_one (mul_one 1)

/-- `√(ab) = √a · √b`（`a, b ≥ 0`）。 -/
theorem sqrt_mul {a b : Real} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    sqrt (a * b) = sqrt a * sqrt b :=
  sqrt_eq_of (mul_nonneg (sqrt_nonneg a) (sqrt_nonneg b))
    (by rw [mul_mul_self, mul_self_sqrt ha, mul_self_sqrt hb])

/-- 平方根保序。 -/
theorem sqrt_le_sqrt {a b : Real} (ha : 0 ≤ a) (h : a ≤ b) : sqrt a ≤ sqrt b :=
  le_of_mul_self_le (sqrt_nonneg b)
    (by rw [mul_self_sqrt ha, mul_self_sqrt (le_trans _ _ _ ha h)]; exact h)

/-- `√a = 0 ⇒ a = 0`（`a ≥ 0`）。 -/
theorem eq_zero_of_sqrt_eq_zero {a : Real} (ha : 0 ≤ a) (h : sqrt a = 0) : a = 0 := by
  rw [← mul_self_sqrt ha, h, mul_zero]

/-- √2 的平方是 2（`sqrt2_exists` 的另一條路）。 -/
theorem mul_self_sqrt_two : sqrt 2 * sqrt 2 = 2 := mul_self_sqrt (le_of_lt two_pos)

/-! ## Cauchy–Schwarz 與 Minkowski（二維） -/

/-- **Cauchy–Schwarz**：`ac + bd ≤ √(a²+b²) · √(c²+d²)`。 -/
theorem cauchy_schwarz (a b c d : Real) :
    a * c + b * d ≤ sqrt (a * a + b * b) * sqrt (c * c + d * d) := by
  have hA : 0 ≤ a * a + b * b := add_nonneg (sq_nonneg a) (sq_nonneg b)
  have hC : 0 ≤ c * c + d * d := add_nonneg (sq_nonneg c) (sq_nonneg d)
  refine le_of_mul_self_le (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) ?_
  rw [mul_mul_self, mul_self_sqrt hA, mul_self_sqrt hC]
  exact cauchy_schwarz_sq a b c d

/-- **Minkowski（三角）不等式**：
    `√((a+c)² + (b+d)²) ≤ √(a²+b²) + √(c²+d²)`。 -/
theorem sqrt_add_le (a b c d : Real) :
    sqrt ((a + c) * (a + c) + (b + d) * (b + d))
      ≤ sqrt (a * a + b * b) + sqrt (c * c + d * d) := by
  have hA : 0 ≤ a * a + b * b := add_nonneg (sq_nonneg a) (sq_nonneg b)
  have hC : 0 ≤ c * c + d * d := add_nonneg (sq_nonneg c) (sq_nonneg d)
  have hS : 0 ≤ (a + c) * (a + c) + (b + d) * (b + d) :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  refine le_of_mul_self_le (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) ?_
  -- 展開兩邊，交叉項用 Cauchy–Schwarz
  have := cauchy_schwarz a b c d
  have := mul_self_sqrt hA
  have := mul_self_sqrt hC
  rw [mul_self_sqrt hS]; grind

/-! ## 二次方程 -/

/-- 配方：`4a(ax² + bx + c) = (2ax + b)² − (b² − 4ac)`。 -/
theorem complete_square (a b c x : Real) :
    4 * a * (a * x * x + b * x + c)
      = (2 * a * x + b) * (2 * a * x + b) - (b * b - 4 * a * c) := by
  rw [four_eq]; exact Field.complete_square two_eq a b c x

/-- **二次方程求根公式**：`a ≠ 0`、`D = b² − 4ac ≥ 0` 時，
    `ax² + bx + c = 0 ⇔ x = (−b + √D)/(2a) ∨ x = (−b − √D)/(2a)`。
    由任意域的 `Field.quadratic_eq_zero_iff` 取 `s = √D` 得到。 -/
theorem quadratic_formula {a b c x : Real} (ha : a ≠ 0)
    (hD : 0 ≤ b * b - 4 * a * c) :
    a * x * x + b * x + c = 0 ↔
      x = (-b + sqrt (b * b - 4 * a * c)) / (2 * a) ∨
      x = (-b - sqrt (b * b - 4 * a * c)) / (2 * a) :=
  Field.quadratic_eq_zero_iff two_eq (Ne.symm two_pos.right) ha
    (by rw [← four_eq, mul_self_sqrt hD])

/-! ## √2 是無理數、算幾不等式 -/

/-- **√p 是無理數**（`p` 質數）：對任何自然數 `x, y`（`y ≠ 0`），`x/y ≠ √p`。 -/
theorem sqrt_prime_irrational {p : Nat} (hp : NumberTheory.Prime p) (x y : Nat) (hy : y ≠ 0) :
    natCast x * Field.inv (natCast y) ≠ sqrt (natCast p) := by
  intro h
  have hypos : (0 : Real) < natCast y := natCast_pos y (Nat.pos_of_ne_zero hy)
  have hw : Field.inv (natCast y) * natCast y = 1 := Field.inv_mul_cancel _ (Ne.symm hypos.right)
  have hsq : natCast x * Field.inv (natCast y) * (natCast x * Field.inv (natCast y)) = natCast p := by
    rw [h]; exact mul_self_sqrt (natCast_nonneg p)
  -- 兩邊乘 `y²`：`x² = p·y²`
  have hreal : natCast x * natCast x = natCast p * natCast y * natCast y := by grind
  have hnat : x * x = p * y * y := by
    apply natCast_inj
    rw [natCast_mul, natCast_mul, natCast_mul]
    exact hreal
  exact NumberTheory.no_sqrt_prime hp x y hy hnat

/-- **√2 是無理數**：對任何自然數 `p, q`（`q ≠ 0`），`p/q ≠ √2`。 -/
theorem sqrt_two_irrational (p q : Nat) (hq : q ≠ 0) :
    natCast p * Field.inv (natCast q) ≠ sqrt 2 :=
  sqrt_prime_irrational NumberTheory.prime_two p q hq

/-- `0 ≤ a − b` ⇒ `b ≤ a`。 -/
theorem le_of_sub_nonneg {a b : Real} (h : 0 ≤ a - b) : b ≤ a := by grind

/-- **算幾不等式**：`a, b ≥ 0` ⇒ `2√(ab) ≤ a + b`（由 `(√a − √b)² ≥ 0`）。 -/
theorem am_gm {a b : Real} (ha : 0 ≤ a) (hb : 0 ≤ b) : 2 * sqrt (a * b) ≤ a + b := by
  have := sq_nonneg (sqrt a - sqrt b)
  have := mul_self_sqrt ha
  have := mul_self_sqrt hb
  rw [sqrt_mul ha hb]; grind

end Real

end Minilib
