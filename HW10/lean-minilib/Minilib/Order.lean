/-
# Minilib.Order

**泛型**線性有序域 `LinearOrderedField F` 與其序引理。**本層零公理**：
類別欄位就是序公理，這裡的定理對任何有序域（ℚ、ℝ…）都成立。

內容：序公理（類別）、加乘保序、正負號、倒數保序、`abs`／`min`／`max`／`half`、
三角不等式。極限與導數（`Limits`）、實數（`Real`）都建立在這一層之上。
-/

import Minilib.Algebra

set_option autoImplicit false

namespace Minilib

/-- 線性有序域：域加上線性序與兩條相容性公理。 -/
class LinearOrderedField (F : Type) extends Field F, LE F where
  le_refl : ∀ a : F, a ≤ a
  le_trans : ∀ a b c : F, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ a b : F, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : F, a ≤ b ∨ b ≤ a
  add_le_add_left : ∀ {a b : F}, a ≤ b → ∀ c : F, c + a ≤ c + b
  mul_le_mul_left : ∀ {a b : F}, a ≤ b → ∀ c : F, 0 ≤ c → c * a ≤ c * b
  zero_le_one : (0 : F) ≤ 1

namespace LinearOrderedField

open Ring CommRing Field

variable {F : Type} [LinearOrderedField F]

/-- 嚴格序。 -/
instance : LT F := ⟨fun a b => a ≤ b ∧ a ≠ b⟩

theorem le_of_lt {a b : F} (h : a < b) : a ≤ b := h.left

theorem lt_irrefl (a : F) : ¬ a < a := fun h => h.right rfl

/-- `0 < 1`。 -/
theorem zero_lt_one : (0 : F) < 1 :=
  ⟨zero_le_one, zero_ne_one⟩

/-- 左加法保序的右版本。 -/
theorem add_le_add_right {a b : F} (h : a ≤ b) (c : F) : a + c ≤ b + c := by
  have h1 := add_le_add_left h c
  rw [add_comm a c, add_comm b c]
  exact h1

/-- 非正數的相反數非負。 -/
theorem neg_nonneg {a : F} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := add_le_add_left h (-a)
  rw [add_left_neg, add_zero] at h1
  exact h1

/-- 右乘法保序（由左乘法保序與交換律）。 -/
theorem mul_le_mul_right {a b c : F} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_le_mul_left h c hc

/-- 非負數相乘非負。 -/
theorem mul_nonneg {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  have h := mul_le_mul_right ha hb
  rwa [zero_mul] at h

/-- 非負數的冪非負。 -/
theorem npow_nonneg {s : F} (h0 : 0 ≤ s) (n : Nat) : 0 ≤ npow s n := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih => exact mul_nonneg ih h0

/-- 正數相乘為正。 -/
theorem mul_pos {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  refine ⟨mul_nonneg ha.left hb.left, ?_⟩
  intro heq
  cases mul_eq_zero a b heq.symm with
  | inl h0 => exact ha.right (by rw [h0])
  | inr h0 => exact hb.right (by rw [h0])

/-- 非負數相加非負。 -/
theorem add_nonneg {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h1 : a + 0 ≤ a + b := add_le_add_left hb a
  rw [add_zero] at h1
  exact le_trans _ _ _ ha h1

/-- 右加非負數不改變大小。 -/
theorem le_add_of_nonneg_right {a b : F} (h : 0 ≤ b) : a ≤ a + b := by
  have h1 := add_le_add_left h a
  rwa [add_zero] at h1

/-- 左加非負數不改變大小。 -/
theorem le_add_of_nonneg_left {a b : F} (h : 0 ≤ a) : b ≤ a + b := by
  have h1 := add_le_add_right h b
  rwa [zero_add] at h1

/-- 雙邊保序加法。 -/
theorem add_le_add {a b c d : F} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have h : a + c ≤ b + c := add_le_add_right h1 c
  exact le_trans _ _ _ h (add_le_add_left h2 b)

/-- 非負數和為零則兩數皆為零。 -/
theorem add_eq_zero_of_nonneg {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a + b = 0) : a = 0 ∧ b = 0 := by
  have h1 : a ≤ a + b := le_add_of_nonneg_right hb
  rw [h] at h1
  refine ⟨le_antisymm _ _ h1 ha, ?_⟩
  have h2 : b ≤ a + b := le_add_of_nonneg_left ha
  rw [h] at h2
  exact le_antisymm _ _ h2 hb

/-- 減去非負數不超過原數。 -/
theorem sub_le_self {a b : F} (h : 0 ≤ b) : a - b ≤ a := by
  have h1 : a - b ≤ (a - b) + b := le_add_of_nonneg_right h
  have h2 : (a - b) + b = a := Ring.sub_add_cancel a b
  rw [h2] at h1
  exact h1

/-- 被減數不小於減數，則差非負。 -/
theorem sub_nonneg {a b : F} (h : b ≤ a) : 0 ≤ a - b := by
  have h1 := add_le_add_right h (-b)
  rw [Ring.add_right_neg] at h1
  exact h1

/-- 嚴格小於與 ≤ 的傳遞。 -/
theorem lt_of_lt_of_le {a b c : F} (hab : a < b) (hbc : b ≤ c) : a < c := by
  refine ⟨le_trans _ _ _ hab.left hbc, ?_⟩
  intro heq
  rw [← heq] at hbc
  exact hab.right (le_antisymm _ _ hab.left hbc)

theorem lt_of_le_of_lt {a b c : F} (hab : a ≤ b) (hbc : b < c) : a < c := by
  refine ⟨le_trans _ _ _ hab hbc.left, ?_⟩
  intro heq
  rw [heq] at hab
  exact hbc.right (le_antisymm _ _ hbc.left hab)

theorem add_lt_add_right {a b : F} (h : a < b) (c : F) : a + c < b + c :=
  ⟨add_le_add_right h.left c, fun h' => h.right (add_right_cancel _ _ _ h')⟩

/-- 右乘消去（非零乘數）。 -/
theorem mul_right_cancel {a b c : F} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have h1 : a * c * inv c = b * c * inv c := by rw [h]
  rw [mul_assoc, mul_assoc, mul_inv_cancel c hc, mul_one, mul_one] at h1
  exact h1


/-- 右乘保持嚴格序（正乘數）。 -/
theorem mul_lt_mul_right {a b c : F} (h : a < b) (hc : 0 < c) : a * c < b * c :=
  ⟨mul_le_mul_right h.left (le_of_lt hc),
    fun h' => h.right (mul_right_cancel (Ne.symm hc.right) h')⟩

/-- 被減數較大則差為正。 -/
theorem sub_pos {a b : F} (h : b < a) : 0 < a - b := by
  refine ⟨sub_nonneg h.left, ?_⟩
  intro heq
  exact h.right (sub_eq_zero heq.symm).symm

theorem lt_add_one (a : F) : a < a + 1 := by
  refine ⟨le_add_of_nonneg_right zero_le_one, ?_⟩
  intro heq
  have h : (0 : F) + a = 1 + a := by
    rw [add_comm (1 : F) a, zero_add]
    exact heq
  exact zero_ne_one (add_right_cancel _ _ _ h)

/-- 正數的倒數為正。 -/
theorem inv_pos {a : F} (h : 0 < a) : 0 < inv a := by
  have hne : inv a ≠ 0 := inv_ne_zero a h.right.symm
  refine ⟨?_, Ne.symm hne⟩
  cases le_total 0 (inv a) with
  | inl hle => exact hle
  | inr hle =>
    exfalso
    have h1 : inv a * a ≤ 0 * a := mul_le_mul_right hle h.left
    rw [zero_mul, inv_mul_cancel a h.right.symm] at h1
    exact absurd (le_antisymm _ _ h1 zero_le_one).symm zero_ne_one

/-- 倒數反序。 -/
theorem inv_le_inv {a b : F} (ha : 0 < a) (h : a ≤ b) : inv b ≤ inv a := by
  have hb : 0 < b := lt_of_lt_of_le ha h
  have h1 : a * inv b ≤ b * inv b := mul_le_mul_right h (le_of_lt (inv_pos hb))
  rw [mul_inv_cancel b (Ne.symm hb.right)] at h1
  have h2 : a * inv b * inv a ≤ 1 * inv a :=
    mul_le_mul_right h1 (le_of_lt (inv_pos ha))
  rw [Ring.one_mul, Ring.mul_assoc, CommRing.mul_comm (inv b) (inv a),
    ← Ring.mul_assoc, mul_inv_cancel a (Ne.symm ha.right), Ring.one_mul] at h2
  exact h2


/-- 兩倍為零則為零（有序域版）。 -/
theorem eq_zero_of_add_self {a : F} (h : a + a = 0) : a = 0 := by
  have ha : a = -a :=
    calc a = a + 0 := (add_zero a).symm
      _ = a + (a + -a) := by rw [add_right_neg]
      _ = (a + a) + -a := (add_assoc a a (-a)).symm
      _ = 0 + -a := by rw [h]
      _ = -a := zero_add _
  have h0 : 0 ≤ a := by
    cases le_total 0 a with
    | inl hle => exact hle
    | inr hge => rw [ha]; exact neg_nonneg hge
  have h2 : a ≤ 0 := by
    have h3 : 0 + a ≤ a + a := add_le_add_right h0 a
    rwa [zero_add, h] at h3
  exact le_antisymm _ _ h2 h0

/-- The sum of two halves equals one（有序域專屬：特徵不為 2）。 -/
theorem inv_half_add_half :
    inv ((1 + 1 : F)) + inv ((1 + 1 : F)) = (1 : F) := by
  have hpos : (0 : F) < (1 + 1 : F) :=
    lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_left zero_le_one)
  have hne : (1 + 1 : F) ≠ 0 := Ne.symm hpos.right
  have hc : inv ((1 + 1 : F)) * (1 + 1 : F)
      = inv (1 + 1 : F) + inv (1 + 1 : F) := by
    rw [left_distrib, mul_one]
  rw [← hc, mul_comm, mul_inv_cancel (1 + 1 : F) hne]

/-- 平方非負。 -/
theorem sq_nonneg (a : F) : 0 ≤ a * a := by
  cases le_total 0 a with
  | inl h =>
    have h1 := mul_le_mul_left h a h
    rw [mul_zero] at h1
    exact h1
  | inr h =>
    have hn : 0 ≤ -a := neg_nonneg h
    have heq : a * a = -a * -a := by rw [neg_mul, mul_neg, neg_neg]
    have h2 := mul_le_mul_left hn (-a) hn
    rw [mul_zero, ← heq] at h2
    exact h2


end LinearOrderedField

/-! ## 上確界的刻劃 -/

namespace LinearOrderedField

open LinearOrderedField Ring

variable {F : Type} [LinearOrderedField F]

/-- 減去正數嚴格變小。 -/
theorem sub_lt_self {a ε : F} (hε : 0 < ε) : a - ε < a := by
  have h1 : a - ε ≤ (a - ε) + ε := le_add_of_nonneg_right hε.left
  rw [Ring.sub_add_cancel] at h1
  refine ⟨h1, ?_⟩
  intro heq
  have h3 : a = a + ε :=
    calc a = (a - ε) + ε := (Ring.sub_add_cancel a ε).symm
      _ = a + ε := by rw [heq]
  have h2 : a + 0 = a + ε := by
    rw [add_zero]
    exact h3
  rw [add_comm a 0, add_comm a ε] at h2
  exact hε.right (add_right_cancel _ _ _ h2)

end LinearOrderedField

/-! ## 序輔助引理（√2 前置） -/

namespace LinearOrderedField

open Ring CommRing Field

variable {F : Type} [LinearOrderedField F]

/-- 嚴格加法保序（左版本）。 -/
theorem add_lt_add_left {a b : F} (h : a < b) (c : F) : c + a < c + b :=
  ⟨add_le_add_left h.left c, fun heq => h.right (Ring.add_left_cancel c a b heq)⟩

/-- 嚴格與非嚴格不等式相加。 -/
theorem add_lt_add_of_lt_of_le {a b c d : F} (h1 : a < b) (h2 : c ≤ d) :
    a + c < b + d :=
  lt_of_lt_of_le (add_lt_add_right h1 c) (add_le_add_left h2 b)

/-- 平方不超過自身（對 `0 ≤ a ≤ 1`）。 -/
theorem sq_le_self {a : F} (h0 : 0 ≤ a) (h1 : a ≤ 1) : sq a ≤ a := by
  have h := mul_le_mul_right h1 h0
  rwa [Ring.one_mul] at h

/-- 由 `¬ a < b` 得 `b ≤ a`。 -/
theorem le_of_not_lt {a b : F} (h : ¬ a < b) : b ≤ a := by
  cases le_total b a with
  | inl hle => exact hle
  | inr hab =>
    cases em (a = b) with
    | inl heq => rw [heq]; exact le_refl b
    | inr hne => exact absurd ⟨hab, hne⟩ h

/-- 由 `a − b < a − c` 得 `c < b`。 -/
theorem lt_of_sub_lt_sub {a b c : F} (h : a - b < a - c) : c < b := by
  have h1 : a + c < a + b := by
    have hl : (a - b) + (b + c) = a + c := by
      rw [← Ring.add_assoc, Ring.sub_add_cancel]
    have hr : (a - c) + (b + c) = a + b := by
      rw [Ring.add_comm b c, ← Ring.add_assoc, Ring.sub_add_cancel]
    have hh := add_lt_add_right h (b + c)
    rwa [hl, hr] at hh
  have h2 := add_lt_add_left h1 (-a)
  have hl : (-a) + (a + c) = c := by
    rw [← Ring.add_assoc, Ring.add_left_neg, Ring.zero_add]
  have hr : (-a) + (a + b) = b := by
    rw [← Ring.add_assoc, Ring.add_left_neg, Ring.zero_add]
  rwa [hl, hr] at h2

/-- 單位元的倒數。 -/
theorem inv_one : inv (1 : F) = 1 := by
  have h := Field.inv_mul_cancel (1 : F) (Ne.symm Ring.zero_ne_one)
  rwa [Ring.mul_one] at h

/-- 除以非零元素再乘回。 -/
theorem div_mul_cancel (a b : F) (hb : b ≠ 0) : a / b * b = a := by
  rw [Field.div_eq_mul_inv, Ring.mul_assoc, Field.inv_mul_cancel b hb, Ring.mul_one]

/-- 兩正數相除為正。 -/
theorem div_pos {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  mul_pos ha (inv_pos hb)

end LinearOrderedField

/-! ## ε-δ 基礎設施（第 0 步）

只用有序域公理：`abs`、`min`、`half` 與序搬移引理。
`abs_le` 是樞紐（把 `<` 化約成序），三角不等式由它導出。 -/

namespace LinearOrderedField

open Ring CommRing Field

variable {F : Type} [LinearOrderedField F]

attribute [local instance] Classical.propDecidable

/-! ### 嚴格序搬移 -/

/-- 嚴格序的傳遞。 -/
theorem lt_trans {a b c : F} (hab : a < b) (hbc : b < c) : a < c :=
  ⟨le_trans _ _ _ hab.left hbc.left, fun heq =>
    have hba : b ≤ a := by rw [heq]; exact hbc.left
    lt_irrefl a (lt_of_lt_of_le hab hba)⟩

/-- 由右加法的不等式還原。 -/
theorem le_of_add_le_add_right {a b c : F} (h : a + c ≤ b + c) : a ≤ b := by
  refine by_contra fun hnab => ?_
  cases le_total a b with
  | inl hle => exact hnab hle
  | inr hba =>
    have hne : b ≠ a := fun hba' => hnab (by rw [hba']; exact le_refl a)
    have hlt : b < a := ⟨hba, hne⟩
    have h1 : b + c < a + c := add_lt_add_right hlt c
    exact lt_irrefl (b + c) (lt_of_lt_of_le h1 h)

/-! ### 絕對值 -/

/-- 絕對值（以 `ite` 定義，非可計算）。 -/
noncomputable def abs (x : F) : F := if 0 ≤ x then x else -x

/-- 相反數反序。 -/
theorem neg_le_neg {a b : F} (h : a ≤ b) : -b ≤ -a := by
  have h1 : -b + a ≤ -b + b := add_le_add_left h (-b)
  rw [Ring.add_left_neg] at h1
  have h2 : (-b + a) + (-a) ≤ 0 + (-a) := add_le_add_right h1 (-a)
  rw [Ring.add_assoc, Ring.add_right_neg, Ring.add_zero, Ring.zero_add] at h2
  exact h2

/-- 非負數的相反數非正。 -/
theorem neg_nonpos {a : F} (h : 0 ≤ a) : -a ≤ 0 := by
  have hh := neg_le_neg h
  rwa [Ring.neg_zero] at hh

/-- 非負時的絕對值。 -/
theorem abs_of_nonneg {x : F} (h : 0 ≤ x) : abs x = x := by
  show (if 0 ≤ x then x else -x) = x
  rw [ite_eq_left h]

/-- 非正時的絕對值。 -/
theorem abs_of_nonpos {x : F} (h : x ≤ 0) : abs x = -x := by
  show (if 0 ≤ x then x else -x) = -x
  cases em (0 ≤ x) with
  | inl hpos =>
    have hx0 : x = 0 := le_antisymm _ _ h hpos
    rw [ite_eq_left hpos, hx0, Ring.neg_zero]
  | inr hneg => rw [ite_eq_right hneg]

/-- `|−x| = |x|`。 -/
theorem abs_neg (x : F) : abs (-x) = abs x := by
  cases le_total 0 x with
  | inl hx =>
    rw [abs_of_nonneg hx, abs_of_nonpos (neg_nonpos hx), Ring.neg_neg]
  | inr hx =>
    rw [abs_of_nonpos hx, abs_of_nonneg (neg_nonneg hx)]

/-- 若 `x ≤ y`，則 `|x − y| = y − x`。 -/
theorem abs_sub_of_le {x y : F} (h : x ≤ y) : abs (x - y) = y - x := by
  have h1 : x - y = -(y - x) := by
    rw [Ring.neg_sub, Ring.sub_eq_add_neg, Ring.add_comm]
  rw [h1, abs_neg, abs_of_nonneg (sub_nonneg h)]

/-- 絕對值非負。 -/
theorem abs_nonneg (x : F) : 0 ≤ abs x := by
  cases le_total 0 x with
  | inl hpos => rw [abs_of_nonneg hpos]; exact hpos
  | inr hx0 => rw [abs_of_nonpos hx0]; exact neg_nonneg hx0

/-- `x ≤ |x|`。 -/
theorem le_abs_self (x : F) : x ≤ abs x := by
  cases le_total 0 x with
  | inl hpos => rw [abs_of_nonneg hpos]; exact le_refl x
  | inr hx0 =>
    rw [abs_of_nonpos hx0]
    exact le_trans _ _ _ hx0 (neg_nonneg hx0)

/-- `-x ≤ |x|`。 -/
theorem neg_le_abs_self (x : F) : -x ≤ abs x := by
  cases le_total 0 x with
  | inl hpos =>
    rw [abs_of_nonneg hpos]
    exact le_trans _ _ _ (neg_nonpos hpos) hpos
  | inr hx0 => rw [abs_of_nonpos hx0]; exact le_refl (-x)

/-- **樞紐引理**：`|x| ≤ y ↔ -y ≤ x ∧ x ≤ y`。 -/
theorem abs_le {x y : F} : abs x ≤ y ↔ -y ≤ x ∧ x ≤ y := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h1 : -y ≤ -(abs x) := neg_le_neg h
      have h2 : -(abs x) ≤ x := by
        have hh := neg_le_neg (neg_le_abs_self x)
        rwa [Ring.neg_neg] at hh
      exact le_trans _ _ _ h1 h2
    · exact le_trans _ _ _ (le_abs_self x) h
  · intro h
    cases le_total 0 x with
    | inl hpos => rw [abs_of_nonneg hpos]; exact h.right
    | inr hx0 =>
      rw [abs_of_nonpos hx0]
      have hh := neg_le_neg h.left
      rwa [Ring.neg_neg] at hh

/-- 三角不等式。 -/
theorem abs_triangle (a b : F) : abs (a + b) ≤ abs a + abs b := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · rw [Ring.neg_add]
    refine add_le_add ?_ ?_
    · have hh := neg_le_neg (neg_le_abs_self a)
      rwa [Ring.neg_neg] at hh
    · have hh := neg_le_neg (neg_le_abs_self b)
      rwa [Ring.neg_neg] at hh
  · exact add_le_add (le_abs_self a) (le_abs_self b)

/-- 非正乘非負為非正。 -/
theorem mul_nonpos_left {a b : F} (ha : a ≤ 0) (hb : 0 ≤ b) : a * b ≤ 0 := by
  have h1 : 0 ≤ -a := neg_nonneg ha
  have h2 : 0 ≤ -a * b := mul_nonneg h1 hb
  rw [Ring.neg_mul] at h2
  have h3 := add_le_add_right h2 (a * b)
  rw [Ring.zero_add, Ring.add_left_neg] at h3
  exact h3

/-- 非負乘非正為非正。 -/
theorem mul_nonpos_right {a b : F} (ha : 0 ≤ a) (hb : b ≤ 0) : a * b ≤ 0 := by
  rw [CommRing.mul_comm a b]
  exact mul_nonpos_left hb ha

/-- 非正乘非正為非負。 -/
theorem mul_nonneg_of_nonpos {a b : F} (ha : a ≤ 0) (hb : b ≤ 0) : 0 ≤ a * b := by
  have h1 : 0 ≤ -a := neg_nonneg ha
  have h2 : 0 ≤ -b := neg_nonneg hb
  have h3 : 0 ≤ (-a) * (-b) := mul_nonneg h1 h2
  have heq : (-a) * (-b) = a * b := by
    rw [Ring.neg_mul, Ring.mul_neg, Ring.neg_neg]
  rwa [heq] at h3

/-- 負數的相反數為正。 -/
theorem neg_pos_of_neg {a : F} (h : a < 0) : 0 < -a := by
  refine ⟨neg_nonneg h.left, ?_⟩
  intro hzero
  have hz : a = 0 := by
    rw [← Ring.neg_neg a, hzero.symm, Ring.neg_zero]
  exact h.right hz

/-- 正數的相反數為負。 -/
theorem neg_neg_of_pos {a : F} (h : 0 < a) : -a < 0 := by
  refine ⟨neg_nonpos h.left, ?_⟩
  intro hzero
  have hz : a = 0 := by
    rw [← Ring.neg_neg a, hzero, Ring.neg_zero]
  exact h.right hz.symm

/-- 負乘負為正。 -/
theorem mul_pos_of_neg {a b : F} (ha : a < 0) (hb : b < 0) : 0 < a * b := by
  refine ⟨mul_nonneg_of_nonpos ha.left hb.left, ?_⟩
  intro hzero
  cases mul_eq_zero a b hzero.symm with
  | inl h0 => exact ha.right h0
  | inr h0 => exact hb.right h0

/-- 絕對值與乘法相容。 -/
theorem abs_mul (a b : F) : abs (a * b) = abs a * abs b := by
  cases le_total 0 a with
  | inl ha =>
    cases le_total 0 b with
    | inl hb =>
      rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (mul_nonneg ha hb)]
    | inr hb =>
      rw [abs_of_nonneg ha, abs_of_nonpos hb, abs_of_nonpos (mul_nonpos_right ha hb),
        Ring.mul_neg]
  | inr ha =>
    cases le_total 0 b with
    | inl hb =>
      rw [abs_of_nonpos ha, abs_of_nonneg hb, abs_of_nonpos (mul_nonpos_left ha hb),
        Ring.neg_mul]
    | inr hb =>
      rw [abs_of_nonpos ha, abs_of_nonpos hb,
        abs_of_nonneg (mul_nonneg_of_nonpos ha hb)]
      rw [Ring.neg_mul, Ring.mul_neg, Ring.neg_neg]

/-- 左側嚴格乘單調。 -/
theorem mul_lt_mul_left {a b c : F} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  rw [CommRing.mul_comm c a, CommRing.mul_comm c b]
  exact mul_lt_mul_right h hc

/-! ### `min` 與 ε/2 -/

/-- 兩數的較小者。 -/
noncomputable def min (a b : F) : F := if a ≤ b then a else b

/-- `min a b ≤ a`。 -/
theorem min_le_left (a b : F) : min a b ≤ a := by
  show (if a ≤ b then a else b) ≤ a
  cases em (a ≤ b) with
  | inl h => rw [ite_eq_left h]; exact le_refl a
  | inr h =>
    rw [ite_eq_right h]
    cases le_total a b with
    | inl hle => exact absurd hle h
    | inr hba => exact hba

/-- `min a b ≤ b`。 -/
theorem min_le_right (a b : F) : min a b ≤ b := by
  show (if a ≤ b then a else b) ≤ b
  cases em (a ≤ b) with
  | inl h => rw [ite_eq_left h]; exact h
  | inr h => rw [ite_eq_right h]; exact le_refl b

/-- 小於兩數則小於其較小者。 -/
theorem lt_min {a b c : F} (hb : a < b) (hc : a < c) : a < min b c := by
  show a < (if b ≤ c then b else c)
  cases em (b ≤ c) with
  | inl h => rw [ite_eq_left h]; exact hb
  | inr h => rw [ite_eq_right h]; exact hc

/-- 兩數的較大者。 -/
noncomputable def max (a b : F) : F := if a ≤ b then b else a

/-- `a ≤ max a b`。 -/
theorem le_max_left (a b : F) : a ≤ max a b := by
  show a ≤ (if a ≤ b then b else a)
  cases em (a ≤ b) with
  | inl h => rw [ite_eq_left h]; exact h
  | inr h => rw [ite_eq_right h]; exact le_refl a

/-- `b ≤ max a b`。 -/
theorem le_max_right (a b : F) : b ≤ max a b := by
  show b ≤ (if a ≤ b then b else a)
  cases em (a ≤ b) with
  | inl h => rw [ite_eq_left h]; exact le_refl b
  | inr h =>
    rw [ite_eq_right h]
    cases le_total a b with
    | inl hle => exact absurd hle h
    | inr hba => exact hba

/-- 兩數皆小於 `c` 則其較大者小於 `c`。 -/
theorem max_lt {a b c : F} (ha : a < c) (hb : b < c) : max a b < c := by
  show (if a ≤ b then b else a) < c
  cases em (a ≤ b) with
  | inl h => rw [ite_eq_left h]; exact hb
  | inr h => rw [ite_eq_right h]; exact ha

/-- `¬ a ≤ b` ⇒ `b < a`。 -/
theorem lt_of_not_ge {a b : F} (h : ¬ a ≤ b) : b < a := by
  cases le_total a b with
  | inl hab => exact absurd hab h
  | inr hba => exact ⟨hba, fun e => h (by rw [e]; exact le_refl a)⟩

/-- `a ≤ c`、`b ≤ c` ⇒ `max a b ≤ c`。 -/
theorem max_le {a b c : F} (ha : a ≤ c) (hb : b ≤ c) : max a b ≤ c := by
  show (if a ≤ b then b else a) ≤ c
  cases em (a ≤ b) with
  | inl h => rw [ite_eq_left h]; exact hb
  | inr h => rw [ite_eq_right h]; exact ha

/-- `b ≤ a` ⇒ `max a b = a`。 -/
theorem max_eq_left {a b : F} (h : b ≤ a) : max a b = a :=
  le_antisymm _ _ (max_le (le_refl a) h) (le_max_left a b)

/-- `a ≤ b` ⇒ `max a b = b`。 -/
theorem max_eq_right {a b : F} (h : a ≤ b) : max a b = b :=
  le_antisymm _ _ (max_le h (le_refl b)) (le_max_right a b)

/-- `0 < 1 + 1`。 -/
theorem one_add_one_pos : (0 : F) < 1 + 1 :=
  lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right zero_le_one)

/-- 一半（`ε * inv (1+1)`，避免字面值 `2`）。 -/
noncomputable def half (ε : F) : F := ε * inv (1 + 1)

/-- 一半為正。 -/
theorem half_pos {ε : F} (h : 0 < ε) : 0 < half ε := by
  show 0 < ε * inv (1 + 1)
  exact mul_pos h (inv_pos one_add_one_pos)

/-- 兩半相加為原數。 -/
theorem half_add (ε : F) : half ε + half ε = ε := by
  show ε * inv (1 + 1) + ε * inv (1 + 1) = ε
  rw [← Ring.left_distrib, inv_half_add_half, Ring.mul_one]

/-- `inv (1+1) < 1`。 -/
theorem inv_two_lt_one : inv (1 + 1 : F) < 1 := by
  refine ⟨?_, ?_⟩
  · have h : inv (1 + 1 : F) ≤ inv (1 : F) :=
      inv_le_inv zero_lt_one (le_add_of_nonneg_right zero_le_one)
    rwa [inv_one] at h
  · intro heq
    have hm : inv (1 + 1 : F) * (1 + 1) = 1 :=
      inv_mul_cancel (1 + 1) (Ne.symm one_add_one_pos.right)
    rw [heq, Ring.one_mul] at hm
    have hc : (1 : F) + 1 = 1 + 0 := by rw [hm, Ring.add_zero]
    exact Ring.zero_ne_one (Ring.add_left_cancel 1 1 0 hc).symm

/-- 一半嚴格小於原數。 -/
theorem half_lt_self {ε : F} (h : 0 < ε) : half ε < ε := by
  have hmul : inv (1 + 1) * ε < 1 * ε := mul_lt_mul_right inv_two_lt_one h
  rw [Ring.one_mul] at hmul
  show ε * inv (1 + 1) < ε
  rw [mul_comm ε (inv (1 + 1))]
  exact hmul
/-! ### 區間鄰近（`RealAnalysis` 的延拓論證用） -/

/-- 加正數嚴格變大。 -/
theorem lt_add_of_pos {a e : F} (h : 0 < e) : a < a + e := by
  have hh := add_lt_add_left h a
  rwa [add_zero] at hh

/-- `|a − a| < δ`（`δ > 0`）。 -/
theorem abs_sub_self_lt {a δ : F} (h : 0 < δ) : abs (a - a) < δ := by
  rw [sub_self, abs_of_nonneg (le_refl 0)]
  exact h

/-- 落在 `(s − h, s + h]` 且 `h < δ`，則 `|y − s| < δ`。 -/
theorem abs_sub_lt_of_mem {y s h δ : F} (hlo : s - h < y) (hhi : y ≤ s + h)
    (hδ : h < δ) : abs (y - s) < δ := by
  cases le_total s y with
  | inl hsy =>
    rw [abs_of_nonneg (sub_nonneg hsy)]
    have hh := add_le_add_right hhi (-s)
    rw [add_comm s h, add_assoc, add_right_neg, add_zero, ← sub_eq_add_neg] at hh
    exact lt_of_le_of_lt hh hδ
  | inr hys =>
    rw [abs_sub_of_le hys]
    have hh := add_lt_add_right (add_lt_add_right hlo h) (-y)
    rw [Ring.sub_add_cancel, add_comm y h, add_assoc, add_right_neg, add_zero,
      ← sub_eq_add_neg] at hh
    exact lt_trans hh hδ

/-- 落在開區間 `(s − δ, s + δ)` ⇒ `|y − s| < δ`。 -/
theorem abs_sub_lt_of_lt {y s δ : F} (hlo : s - δ < y) (hhi : y < s + δ) : abs (y - s) < δ := by
  cases le_total s y with
  | inl hsy =>
    rw [abs_of_nonneg (sub_nonneg hsy)]
    have hh := add_lt_add_right hhi (-s)
    rwa [add_comm s δ, add_assoc, add_right_neg, add_zero, ← sub_eq_add_neg] at hh
  | inr hys =>
    rw [abs_sub_of_le hys]
    have hh := add_lt_add_right (add_lt_add_right hlo δ) (-y)
    rw [Ring.sub_add_cancel, add_comm y δ, add_assoc, add_right_neg, add_zero,
      ← sub_eq_add_neg] at hh
    exact hh

/-- `|y − L| < ε` ⇒ `L − ε < y`。 -/
theorem lt_of_abs_sub_lt_lo {y L ε : F} (h : abs (y - L) < ε) : L - ε < y := by
  have h1 : L - y < ε := lt_of_le_of_lt (by rw [sub_swap]; exact neg_le_abs_self _) h
  have h2 := add_lt_add_right h1 (y - ε)
  have e1 : L - y + (y - ε) = L - ε := by ring_ac_cancel y
  have e2 : ε + (y - ε) = y := by ring_ac_cancel ε
  rwa [e1, e2] at h2

/-- `|y − L| < ε` ⇒ `y < L + ε`。 -/
theorem lt_of_abs_sub_lt_hi {y L ε : F} (h : abs (y - L) < ε) : y < L + ε := by
  have h1 : y - L < ε := lt_of_le_of_lt (le_abs_self _) h
  have h2 := add_lt_add_right h1 L
  rwa [Ring.sub_add_cancel, add_comm ε L] at h2

/-- `x ≠ 0` ⇒ `0 < |x|`。 -/
theorem abs_pos_of_ne {x : F} (h : x ≠ 0) : 0 < abs x := by
  refine ⟨abs_nonneg x, fun h0 => h ?_⟩
  cases le_total 0 x with
  | inl hn => rw [abs_of_nonneg hn] at h0; exact h0.symm
  | inr hn => rw [abs_of_nonpos hn] at h0; rw [← neg_neg x, ← h0, neg_zero]

/-- `|x⁻¹| = |x|⁻¹`（`x ≠ 0`）。 -/
theorem abs_inv {x : F} (h : x ≠ 0) : abs (inv x) = inv (abs x) := by
  have hA := abs_pos_of_ne h
  apply Field.mul_left_cancel (abs x) (Ne.symm hA.right)
  rw [← abs_mul, Field.mul_inv_cancel x h, Field.mul_inv_cancel _ (Ne.symm hA.right),
    abs_of_nonneg zero_le_one]

/-- `x⁻¹ − y⁻¹ = −(x − y)·(x⁻¹ y⁻¹)`（`x, y ≠ 0`）。 -/
theorem inv_sub_inv {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    inv x - inv y = -(x - y) * (inv x * inv y) := by
  have e : -(x - y) * (inv x * inv y) = (y * inv y) * inv x - (x * inv x) * inv y := by ring_ac
  rw [e, Field.mul_inv_cancel x hx, Field.mul_inv_cancel y hy, one_mul, one_mul]

/-- `a + b < a + c` ⇒ `b < c`。 -/
theorem lt_of_add_lt_add_left {a b c : F} (h : a + b < a + c) : b < c := by
  have h1 := add_lt_add_left h (-a)
  rwa [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1

/-- 嚴格反序：`u < v` ⇒ `−v < −u`。 -/
theorem neg_lt_neg {u v : F} (h : u < v) : -v < -u :=
  ⟨neg_le_neg (le_of_lt h), fun e => h.right (by rw [← neg_neg u, ← neg_neg v, e])⟩

/-- `a ≤ t ≤ x` ⇒ `|t − a| ≤ |x − a|`。 -/
theorem abs_sub_le_right {a t x : F} (h1 : a ≤ t) (h2 : t ≤ x) : abs (t - a) ≤ abs (x - a) := by
  rw [abs_of_nonneg (sub_nonneg h1), abs_of_nonneg (sub_nonneg (le_trans _ _ _ h1 h2))]
  exact add_le_add_right h2 (-a)

/-- `x ≤ t ≤ a` ⇒ `|t − a| ≤ |x − a|`。 -/
theorem abs_sub_le_left {a t x : F} (h1 : x ≤ t) (h2 : t ≤ a) : abs (t - a) ≤ abs (x - a) := by
  rw [abs_sub_of_le h2, abs_sub_of_le (le_trans _ _ _ h1 h2)]
  exact add_le_add_left (neg_le_neg h1) a

/-- `a ≤ t < x` ⇒ `|t − a| < |x − a|`。 -/
theorem abs_sub_lt_right {a t x : F} (h1 : a ≤ t) (h2 : t < x) : abs (t - a) < abs (x - a) := by
  rw [abs_of_nonneg (sub_nonneg h1), abs_of_nonneg (sub_nonneg (le_trans _ _ _ h1 (le_of_lt h2)))]
  exact add_lt_add_right h2 (-a)

/-- `x < t ≤ a` ⇒ `|t − a| < |x − a|`。 -/
theorem abs_sub_lt_left {a t x : F} (h1 : x < t) (h2 : t ≤ a) : abs (t - a) < abs (x - a) := by
  rw [abs_sub_of_le h2, abs_sub_of_le (le_trans _ _ _ (le_of_lt h1) h2)]
  exact add_lt_add_left (neg_lt_neg h1) a

/-- **反向三角不等式**：`||a| − |b|| ≤ |a − b|`。 -/
theorem abs_abs_sub_le (a b : F) : abs (abs a - abs b) ≤ abs (a - b) := by
  have h1 : abs a - abs b ≤ abs (a - b) := by
    have ht : abs a ≤ abs (a - b) + abs b := by
      have e : a = (a - b) + b := (Ring.sub_add_cancel a b).symm
      calc abs a = abs ((a - b) + b) := by rw [← e]
        _ ≤ abs (a - b) + abs b := abs_triangle _ _
    have := add_le_add_right ht (-abs b)
    rwa [add_assoc, add_right_neg, add_zero, ← sub_eq_add_neg] at this
  have h2 : abs b - abs a ≤ abs (a - b) := by
    have ht : abs b ≤ abs (a - b) + abs a := by
      have e : b = -(a - b) + a := by ring_ac_cancel_left a
      calc abs b = abs (-(a - b) + a) := by rw [← e]
        _ ≤ abs (-(a - b)) + abs a := abs_triangle _ _
        _ = abs (a - b) + abs a := by rw [abs_neg]
    have := add_le_add_right ht (-abs a)
    rwa [add_assoc, add_right_neg, add_zero, ← sub_eq_add_neg] at this
  refine abs_le.mpr ⟨?_, h1⟩
  have := neg_le_neg h2
  rwa [← sub_swap] at this

/-- 正數相加為正。 -/
theorem add_pos {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a + b :=
  lt_of_lt_of_le ha (le_add_of_nonneg_right (le_of_lt hb))

/-- `0 < b − a` ⇒ `a < b`（`sub_pos` 的反方向）。 -/
theorem lt_of_sub_pos {a b : F} (h : 0 < b - a) : a < b := by
  have := add_lt_add_right h a
  rwa [zero_add, Ring.sub_add_cancel] at this

/-- `0 ≤ b − a` ⇒ `a ≤ b`。 -/
theorem le_of_sub_nonneg' {a b : F} (h : 0 ≤ b - a) : a ≤ b := by
  have := add_le_add_right h a
  rwa [zero_add, Ring.sub_add_cancel] at this

/-- `a = b` ⇒ `a ≤ b`。 -/
theorem le_of_eq {a b : F} (h : a = b) : a ≤ b := h ▸ le_refl a

/-- `0 < −(x − y)` ⇒ `x < y`。 -/
theorem lt_of_neg_sub_pos {x y : F} (h : 0 < -(x - y)) : x < y := by
  rw [← sub_swap] at h; exact lt_of_sub_pos h

end LinearOrderedField

end Minilib
