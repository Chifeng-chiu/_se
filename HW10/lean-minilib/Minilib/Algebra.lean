/-
# Minilib.Algebra

群、環、域的最小層級。

## 公理清單

各類別的欄位即為該結構的公理（見 `doc/axioms.md`）。
注意：右反元素、消去律、`a⁻¹⁻¹ = a`、`zero_add`、`neg_neg`、
`mul_zero`、`zero_mul` 等皆為**定理**，不是公理。
-/

import Minilib.Logic

set_option autoImplicit false

namespace Minilib

/-! ## 字面值 -/

/-- 有零元的型別可寫 `0`。 -/
scoped instance {R : Type} [Zero R] : OfNat R 0 := ⟨Zero.zero⟩

/-- 有單位元的型別可寫 `1`。 -/
scoped instance {R : Type} [One R] : OfNat R 1 := ⟨One.one⟩

/-! ## 自然數冪 -/

/-- 自然數冪：給定乘法與單位元即可定義（適用所有乘法結構）。 -/
def npow {R : Type} [Mul R] [One R] (a : R) : Nat → R
  | 0 => One.one
  | n + 1 => npow a n * a

theorem npow_zero {R : Type} [Mul R] [One R] (a : R) : npow a 0 = One.one := rfl

theorem npow_succ {R : Type} [Mul R] [One R] (a : R) (n : Nat) :
    npow a (n + 1) = npow a n * a := rfl

/-! ## 么半群 -/

class Monoid (G : Type) extends Mul G where
  one : G
  mul_assoc : ∀ a b c : G, a * b * c = a * (b * c)
  one_mul : ∀ a : G, one * a = a
  mul_one : ∀ a : G, a * one = a

attribute [simp] Monoid.one_mul Monoid.mul_one

namespace Monoid

variable {G : Type} [Monoid G]

/-- 么半群給出 `One` 實例（供 `npow` 使用）。 -/
instance : One G := ⟨one⟩

/-- 冪與加法相容：`a^(m+n) = a^m · a^n`。 -/
theorem pow_add (a : G) (m n : Nat) : npow a (m + n) = npow a m * npow a n := by
  induction n with
  | zero =>
    rw [npow_zero]
    show npow a m = npow a m * one
    rw [mul_one]
  | succ n ih =>
    have he : m + (n + 1) = m + n + 1 := by omega
    rw [he, npow_succ, ih, npow_succ, mul_assoc]

/-- `a^1 = a`。 -/
theorem npow_one (a : G) : npow a 1 = a := by
  show one * a = a
  exact one_mul a

theorem one_unique (e : G) (h1 : ∀ a, e * a = a) : e = one :=
  calc e = e * one := (mul_one e).symm
    _ = one := h1 one

end Monoid

/-! ## 群 -/

class Group (G : Type) extends Monoid G where
  inv : G → G
  mul_left_inv : ∀ a : G, inv a * a = one

namespace Group

open Monoid

variable {G : Type} [Group G]

/-- 左消去律。 -/
theorem mul_left_cancel (a x y : G) (h : a * x = a * y) : x = y :=
  calc x = one * x := (one_mul x).symm
    _ = (inv a * a) * x := by rw [mul_left_inv]
    _ = inv a * (a * x) := mul_assoc _ _ _
    _ = inv a * (a * y) := by rw [h]
    _ = (inv a * a) * y := (mul_assoc _ _ _).symm
    _ = one * y := by rw [mul_left_inv]
    _ = y := one_mul y

/-- 右反元素存在（由左反元素導出）。 -/
theorem mul_right_inv (a : G) : a * inv a = one :=
  mul_left_cancel (inv a) (a * inv a) one
    (by rw [← mul_assoc, mul_left_inv, one_mul, mul_one])

/-- 右消去律。 -/
theorem mul_right_cancel (x a y : G) (h : x * a = y * a) : x = y := by
  have h1 : x * a * inv a = y * a * inv a := by rw [h]
  rw [mul_assoc, mul_assoc, mul_right_inv, mul_one, mul_one] at h1
  exact h1

/-- 反元素唯一性：`b * a = 1` 且 `a * c = 1` 則 `b = c`。 -/
theorem inv_unique {a b c : G} (h1 : b * a = one) (h2 : a * c = one) : b = c :=
  calc b = b * one := (mul_one b).symm
    _ = b * (a * c) := by rw [h2]
    _ = b * a * c := (mul_assoc b a c).symm
    _ = one * c := by rw [h1]
    _ = c := one_mul c

/-- 反元素的反元素。 -/
theorem inv_inv (a : G) : inv (inv a) = a :=
  inv_unique (mul_left_inv (inv a)) (mul_left_inv a)

/-- 單位元的反元素。 -/
theorem one_inv : inv (one : G) = (one : G) := by
  have h := mul_right_inv (one : G)
  rw [one_mul] at h
  exact h

end Group

/-! ## 環 -/

class Ring (R : Type) extends Zero R, One R, Add R, Mul R, Neg R where
  add_assoc : ∀ a b c : R, a + b + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  add_zero : ∀ a : R, a + 0 = a
  add_left_neg : ∀ a : R, -a + a = 0
  mul_assoc : ∀ a b c : R, a * b * c = a * (b * c)
  one_mul : ∀ a : R, 1 * a = a
  mul_one : ∀ a : R, a * 1 = a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c
  right_distrib : ∀ a b c : R, (a + b) * c = a * c + b * c
  zero_ne_one : (0 : R) ≠ 1

attribute [simp] Ring.add_zero Ring.one_mul Ring.mul_one

namespace Ring

variable {R : Type} [Ring R]

/-- 減法。 -/
instance : HSub R R R := ⟨fun a b => a + -b⟩

theorem sub_eq_add_neg (a b : R) : a - b = a + -b := rfl

@[simp] theorem zero_add (a : R) : 0 + a = a := by rw [add_comm, add_zero]

theorem add_right_neg (a : R) : a + -a = 0 := by rw [add_comm, add_left_neg]

theorem add_left_cancel (a x y : R) (h : a + x = a + y) : x = y := by
  have h1 : -a + (a + x) = -a + (a + y) := by rw [h]
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel (x a y : R) (h : x + a = y + a) : x = y := by
  rw [add_comm x a, add_comm y a] at h
  exact add_left_cancel a x y h

theorem neg_unique {a b : R} (h : b + a = 0) : b = -a :=
  calc b = b + 0 := (add_zero b).symm
    _ = b + (a + -a) := by rw [add_right_neg]
    _ = (b + a) + -a := (add_assoc b a (-a)).symm
    _ = 0 + -a := by rw [h]
    _ = -a := zero_add _

theorem neg_neg (a : R) : - -a = a := (neg_unique (add_right_neg a)).symm

theorem neg_zero : -(0 : R) = 0 := by
  refine add_left_cancel (a := 0) (x := -(0 : R)) (y := 0) ?_
  rw [add_right_neg, zero_add]

@[simp] theorem mul_zero (a : R) : a * 0 = 0 := by
  have h : a * 0 + 0 = a * 0 + a * 0 := by
    rw [add_zero, ← left_distrib, add_zero]
  exact (add_left_cancel _ _ _ h).symm

@[simp] theorem zero_mul (a : R) : 0 * a = 0 := by
  have h : 0 * a + 0 = 0 * a + 0 * a := by
    rw [add_zero, ← right_distrib, add_zero]
  exact (add_left_cancel _ _ _ h).symm

theorem neg_mul (a b : R) : -a * b = -(a * b) := by
  refine neg_unique ?_
  rw [← right_distrib, add_left_neg, zero_mul]

theorem mul_neg (a b : R) : a * -b = -(a * b) := by
  refine neg_unique ?_
  rw [← left_distrib, add_left_neg, mul_zero]

theorem neg_add (a b : R) : -(a + b) = -a + -b := by
  refine (neg_unique (a := a + b) (b := -a + -b) ?_).symm
  calc -a + -b + (a + b) = -a + (-b + (a + b)) := add_assoc _ _ _
    _ = -a + ((-b + a) + b) := by rw [← add_assoc (-b) a b]
    _ = -a + ((a + -b) + b) := by rw [add_comm (-b) a]
    _ = -a + (a + (-b + b)) := by rw [add_assoc a (-b) b]
    _ = -a + (a + 0) := by rw [add_left_neg]
    _ = -a + a := by rw [add_zero]
    _ = 0 := add_left_neg a

theorem sub_zero (a : R) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

/-- `(a + b) - b = a`。 -/
theorem add_sub_cancel (a b : R) : a + b - b = a := by
  rw [sub_eq_add_neg, add_assoc, add_right_neg, add_zero]

theorem sub_add_cancel (a b : R) : (a - b) + b = a := by
  rw [sub_eq_add_neg, add_assoc, add_left_neg, add_zero]

theorem neg_sub (a b : R) : -(a - b) = -a + b := by
  rw [sub_eq_add_neg, neg_add, neg_neg]

theorem sub_add_sub_cancel (a b c : R) : (a - b) + (b - c) = a - c := by
  rw [sub_eq_add_neg a b, sub_eq_add_neg b c, add_assoc a (-b) (b + -c),
    ← add_assoc (-b) b (-c), add_left_neg, zero_add]
  rfl

theorem sub_sub_sub_cancel_right (a b c : R) : a - c - (b - c) = a - b := by
  rw [sub_eq_add_neg, neg_sub, add_comm (-b) c, ← sub_eq_add_neg c b,
    sub_add_sub_cancel a c b]


theorem sub_swap (a b : R) : a - b = -(b - a) := by
  have h1 : -(b + -a) = -b + a := by rw [neg_add, neg_neg]
  calc a - b = a + -b := rfl
    _ = -b + a := add_comm a (-b)
    _ = -(b + -a) := h1.symm

theorem sub_eq_zero {a b : R} (h : a - b = 0) : a = b :=
  calc a = 0 + a := (zero_add a).symm
    _ = (b + -b) + a := by rw [add_right_neg]
    _ = b + (-b + a) := add_assoc b (-b) a
    _ = b + (a + -b) := by rw [add_comm (-b) a]
    _ = b + (a - b) := rfl
    _ = b + 0 := by rw [h]
    _ = b := add_zero b

theorem eq_sub_of_add_eq {a b c : R} (h : a + b = c) : b = c - a :=
  calc b = 0 + b := (zero_add b).symm
    _ = (-a + a) + b := by rw [add_left_neg a]
    _ = -a + (a + b) := add_assoc _ _ _
    _ = -a + c := by rw [h]
    _ = c + -a := by rw [add_comm]
    _ = c - a := rfl

/-- 平方。 -/
def sq (a : R) : R := a * a

theorem sq_neg (a : R) : sq (-a) = sq a := by
  simp only [sq, mul_neg, neg_mul, neg_neg]

/-- 平方展開（一般環形式，不使用字面值 2）。 -/
theorem sq_add (a b : R) : sq (a + b) = sq a + b * a + (a * b + sq b) :=
  calc sq (a + b) = (a + b) * (a + b) := rfl
    _ = (a + b) * a + (a + b) * b := left_distrib _ _ _
    _ = (a * a + b * a) + (a * b + b * b) := by rw [right_distrib, right_distrib]
    _ = sq a + b * a + (a * b + sq b) := rfl

/-- 平方差展開。 -/
theorem sq_sub (a b : R) : sq (a - b) = sq a + -(b * a) + (-(a * b) + sq b) := by
  have h : a - b = a + -b := rfl
  rw [h, sq_add, sq_neg, neg_mul, mul_neg]

theorem mul_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg b c, left_distrib, mul_neg, sub_eq_add_neg (a * b) (a * c)]

/-- `(a - b) * c = a * c - b * c`。 -/
theorem sub_mul (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg a b, right_distrib, neg_mul, ← sub_eq_add_neg (a * c) (b * c)]



@[simp] theorem sub_self (a : R) : a - a = 0 := add_right_neg a

end Ring

/-! ## 交換環 -/

class CommRing (R : Type) extends Ring R where
  mul_comm : ∀ a b : R, a * b = b * a

namespace CommRing

open Ring

variable {R : Type} [CommRing R]

/-- 乘法左交換（由交換律與結合律導出）。 -/
theorem mul_left_comm (a b c : R) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

/-- 減去和的分配：`a - (b + c) = (a - b) - c`。 -/
theorem sub_add_distrib (a b c : R) : a - (b + c) = (a - b) - c := by
  rw [sub_eq_add_neg, neg_add, ← add_assoc a (-b) (-c), sub_eq_add_neg (a - b) c]
  rfl

/-- 減去自身加上某數的差。 -/
theorem sub_self_add (a b : R) : a - (a + b) = -b := by
  rw [sub_eq_add_neg, neg_add, ← add_assoc a (-a) (-b), add_right_neg, zero_add]

/-- 和減去某數。 -/
theorem sub_add_right (a b c : R) : (a + b) - c = a + (b - c) := by
  rw [sub_eq_add_neg (a + b) c, sub_eq_add_neg b c, ← add_assoc]

/-- 「兩半合一」時，減去一半等於另一半。 -/
theorem sub_mul_self {c : R} (h : c + c = 1) (x : R) : x - x * c = x * c := by
  refine (eq_sub_of_add_eq (a := x * c) (b := x * c) (c := x) ?_).symm
  rw [← left_distrib, h, mul_one]

theorem sq_mul (a x : R) : sq (a * x) = a * a * sq x := by
  show a * x * (a * x) = a * a * (x * x)
  rw [mul_assoc a x (a * x), ← mul_assoc x a x, mul_comm x a, mul_assoc a x x,
    ← mul_assoc a a (x * x)]

/-- `(a + b) + (a + -b) = a + a`（配對消去）。 -/
theorem add_add_neg_add (a b : R) : (a + b) + (a + -b) = a + a := by
  rw [add_assoc a b (a + -b), ← add_assoc b a (-b), add_comm b a,
    add_assoc a b (-b), add_right_neg b, add_zero]

/-- `(p + d) + (q + d) = (p + q) + (d + d)`。 -/
theorem add_add_right (p q d : R) : (p + d) + (q + d) = (p + q) + (d + d) := by
  rw [add_assoc p d (q + d), ← add_assoc d q d, add_comm d q,
    add_assoc q d d, ← add_assoc p q (d + d)]

/-- `(a + x) + (a + y) = (a + a) + (x + y)`。 -/
theorem add_add_left (a x y : R) : (a + x) + (a + y) = (a + a) + (x + y) := by
  rw [add_assoc a x (a + y), ← add_assoc x a y, add_comm x a,
    add_assoc a x y, add_assoc a a (x + y)]

/-- `(x + x) + ((-x) + (-x)) = 0`。 -/
theorem pair_neg_pair (x : R) : (x + x) + ((-x) + (-x)) = 0 := by
  rw [add_assoc x x ((-x) + (-x)), ← add_assoc x (-x) (-x), add_right_neg x,
    zero_add, add_right_neg x]

/-- 四項交換：`(a + b) + (c + d) = (a + c) + (b + d)`。 -/
theorem add_add_swap (a b c d : R) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [add_assoc a b (c + d), ← add_assoc b c d, add_comm b c,
    add_assoc c b d, ← add_assoc a c (b + d)]

/-- `(a + b) - (c + d) = (a - c) + (b - d)`。 -/
theorem add_sub_add (a b c d : R) : (a + b) - (c + d) = (a - c) + (b - d) := by
  rw [sub_eq_add_neg, neg_add, sub_eq_add_neg a c, sub_eq_add_neg b d, add_add_swap]

/-- `a² = a^2`。 -/
theorem npow_two (a : R) : npow a 2 = sq a := by
  show (1 * a) * a = a * a
  rw [one_mul]

/-- 減去自身的差再減去。 -/
theorem sub_sub_self (a b : R) : a - (a - b) = b := by
  show a + (-(a + -b)) = b
  rw [neg_add, ← add_assoc, add_right_neg, neg_neg, zero_add]

/-- 平方差：`(a - b) * (a + b) = a² - b²`。 -/
theorem mul_sub_mul_add (a b : R) : (a - b) * (a + b) = a * a - b * b := by
  show (a + -b) * (a + b) = a * a - b * b
  rw [left_distrib, right_distrib, right_distrib, neg_mul, neg_mul,
    ← sub_eq_add_neg (a * a) (b * a), CommRing.mul_comm a b,
    ← sub_eq_add_neg (b * a) (b * b), sub_add_sub_cancel (a * a) (b * a) (b * b)]

/-- 加法左交換（`ring_ac` 用）。 -/
theorem add_left_comm (a b c : R) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc, add_comm a b, add_assoc]

end CommRing

/-- `ring_ac`：交換環上的**迷你正規化** tactic（本庫沒有 `ring`）。
展開分配律、把負號推到單項式外、再以結合／交換律做有序改寫，
兩邊化為同一個單項式和即得證。**不做消去**（`x + -x` 不會自動變 `0`）；
需要消去時用 `ring_ac_cancel t`。 -/
macro "ring_ac" : tactic => `(tactic| (
  simp only [Ring.sub_eq_add_neg, Ring.left_distrib, Ring.right_distrib,
    Ring.neg_add, Ring.neg_mul, Ring.mul_neg, Ring.neg_neg, Ring.neg_zero,
    Ring.mul_zero, Ring.zero_mul, Ring.mul_one, Ring.one_mul, Ring.add_zero, Ring.zero_add,
    Ring.mul_assoc,
    Ring.add_assoc, Ring.add_comm, CommRing.add_left_comm,
    CommRing.mul_comm, CommRing.mul_left_comm]))

namespace Ring

/-- `ring_ac_cancel` 用：右邊補上 `t + -t`。 -/
theorem eq_of_eq_add_cancel {R : Type} [Ring R] {a b : R} (t : R)
    (h : a = b + (t + -t)) : a = b := by
  rw [h, add_right_neg, add_zero]

/-- `ring_ac_cancel_left` 用：左邊補上 `t + -t`。 -/
theorem eq_of_add_cancel_eq {R : Type} [Ring R] {a b : R} (t : R)
    (h : a + (t + -t) = b) : a = b := by
  rw [← h, add_right_neg, add_zero]

end Ring

/-- `ring_ac_cancel t`：**左邊**展開後會出現 `t` 與 `-t` 而右邊沒有時使用。
在右邊補上 `t + -t` 再 `ring_ac`。`t` 可以是多項之和，一次消掉多對。 -/
macro "ring_ac_cancel " t:term : tactic =>
  `(tactic| (apply Ring.eq_of_eq_add_cancel $t; ring_ac))

/-- `ring_ac_cancel_left t`：**右邊**展開後才出現 `t` 與 `-t` 時使用。 -/
macro "ring_ac_cancel_left " t:term : tactic =>
  `(tactic| (apply Ring.eq_of_add_cancel_eq $t; ring_ac))

/-! ## 域 -/

class Field (F : Type) extends CommRing F where
  inv : F → F
  mul_inv_cancel : ∀ a : F, a ≠ 0 → a * inv a = 1

namespace Field

open Ring CommRing

variable {F : Type} [Field F]

theorem inv_mul_cancel (a : F) (ha : a ≠ 0) : inv a * a = 1 := by
  rw [mul_comm, mul_inv_cancel a ha]

theorem inv_ne_zero (a : F) (ha : a ≠ 0) : inv a ≠ 0 := by
  intro h
  have h1 : a * inv a = a * 0 := by rw [h]
  rw [mul_inv_cancel a ha, mul_zero] at h1
  exact Ring.zero_ne_one (R := F) h1.symm

theorem mul_left_cancel (a : F) (ha : a ≠ 0) (x y : F) (h : a * x = a * y) : x = y :=
  calc x = 1 * x := (one_mul x).symm
    _ = (inv a * a) * x := by rw [inv_mul_cancel a ha]
    _ = inv a * (a * x) := mul_assoc _ _ _
    _ = inv a * (a * y) := by rw [h]
    _ = (inv a * a) * y := (mul_assoc _ _ _).symm
    _ = 1 * y := by rw [inv_mul_cancel a ha]
    _ = y := one_mul y

theorem mul_eq_zero (a b : F) (h : a * b = 0) : a = 0 ∨ b = 0 := by
  cases em (a = 0) with
  | inl h0 => exact Or.inl h0
  | inr h0 =>
    refine Or.inr ?_
    calc b = 1 * b := (one_mul b).symm
      _ = (inv a * a) * b := by rw [inv_mul_cancel a h0]
      _ = inv a * (a * b) := mul_assoc _ _ _
      _ = inv a * 0 := by rw [h]
      _ = 0 := mul_zero _

theorem sq_eq_zero {a : F} (h : sq a = 0) : a = 0 := by
  cases mul_eq_zero a a h with
  | inl h0 => exact h0
  | inr h0 => exact h0

theorem inv_inv (a : F) (ha : a ≠ 0) : inv (inv a) = a := by
  have h1 : inv a * inv (inv a) = 1 := mul_inv_cancel (inv a) (inv_ne_zero a ha)
  have h2 : inv a * a = 1 := inv_mul_cancel a ha
  exact (mul_left_cancel (inv a) (inv_ne_zero a ha) _ _ (by rw [h1, h2])).symm

/-- 除法。 -/
instance : Div F := ⟨fun a b => a * inv b⟩

theorem div_eq_mul_inv (a b : F) : a / b = a * inv b := rfl

theorem div_self (a : F) (ha : a ≠ 0) : a / a = 1 := mul_inv_cancel a ha

theorem div_add_distrib (a b c : F) : (a + b) / c = a / c + b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, right_distrib]

/-- 差商相消：`(a / b) * (b / c) = a / c`（`b ≠ 0`）。 -/
theorem div_mul_div_cancel (a b c : F) (hb : b ≠ 0) :
    (a / b) * (b / c) = a / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    mul_assoc a (inv b) (b * inv c), ← mul_assoc (inv b) b (inv c),
    inv_mul_cancel b hb, one_mul]

/-- `a * b / c = a / c * b`。 -/
theorem mul_div_mul (a b c : F) : a * b / c = a / c * b := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, mul_comm b (inv c),
    ← mul_assoc]

/-- `a * b / c = a * (b / c)`。 -/
theorem mul_div_assoc (a b c : F) : a * b / c = a * (b / c) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

/-- 交叉相乘：`a·d = c·b`（`b, d ≠ 0`）⇒ `a/b = c/d`。 -/
theorem div_eq_div_of_mul_eq {a b c d : F} (hb : b ≠ 0) (hd : d ≠ 0) (h : a * d = c * b) :
    a / b = c / d := by
  have e1 : a / b = a * d * (inv b * inv d) := by
    rw [div_eq_mul_inv]
    have : a * d * (inv b * inv d) = a * inv b * (d * inv d) := by ring_ac
    rw [this, mul_inv_cancel d hd, mul_one]
  have e2 : c / d = c * b * (inv b * inv d) := by
    rw [div_eq_mul_inv]
    have : c * b * (inv b * inv d) = c * inv d * (b * inv b) := by ring_ac
    rw [this, mul_inv_cancel b hb, mul_one]
  rw [e1, e2, h]

/-- `a·b = 1` ⇒ `a⁻¹ = b`。 -/
theorem inv_eq_of_mul_eq_one {a b : F} (h : a * b = 1) : inv a = b := by
  have ha : a ≠ 0 := fun h0 => zero_ne_one (by rw [← h, h0, zero_mul])
  calc inv a = inv a * (a * b) := by rw [h, mul_one]
    _ = b := by rw [← mul_assoc, inv_mul_cancel a ha, one_mul]

/-- `x/y = (y/x)⁻¹`（`x, y ≠ 0`）。 -/
theorem div_eq_inv_div {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : x / y = inv (y / x) := by
  refine (inv_eq_of_mul_eq_one ?_).symm
  rw [div_eq_mul_inv, div_eq_mul_inv]
  have e : y * inv x * (x * inv y) = (y * inv y) * (x * inv x) := by ring_ac
  rw [e, mul_inv_cancel y hy, mul_inv_cancel x hx, one_mul]

/-! ## 二次方程（任意域） -/

/-- `y² = s²` ⇒ `y = s ∨ y = −s`（域沒有零因子）。 -/
theorem eq_or_eq_neg_of_mul_self_eq {y s : F} (h : y * y = s * s) : y = s ∨ y = -s := by
  have h0 : (y - s) * (y + s) = 0 := by rw [CommRing.mul_sub_mul_add, h, sub_self]
  cases mul_eq_zero _ _ h0 with
  | inl h1 => exact Or.inl (sub_eq_zero h1)
  | inr h1 =>
    refine Or.inr ?_
    have h2 : y = s + y + -s := by ring_ac_cancel_left s
    rw [h2, add_comm s y, h1, zero_add]

/-- 配方（`t` 代表 `2`）：`t²a(ax² + bx + c) = (tax + b)² − (b² − t²ac)`。 -/
theorem complete_square {t : F} (ht : t = 1 + 1) (a b c x : F) :
    t * t * a * (a * x * x + b * x + c)
      = (t * a * x + b) * (t * a * x + b) - (b * b - t * t * a * c) := by
  rw [ht]; ring_ac_cancel_left (b * b)

/-- **二次方程求根公式（任意域）**：`t = 1 + 1 ≠ 0`、`a ≠ 0`，且 `s² = b² − t²ac`（判別式）時，
    `ax² + bx + c = 0 ⇔ x = (−b + s)/(ta) ∨ x = (−b − s)/(ta)`。
    `t` 是「2」：實數上取字面值 `2`，其他域取 `1 + 1`。 -/
theorem quadratic_eq_zero_iff {t a b c s x : F} (ht : t = 1 + 1) (h2 : t ≠ 0) (ha : a ≠ 0)
    (hs : b * b - t * t * a * c = s * s) :
    a * x * x + b * x + c = 0 ↔ x = (-b + s) / (t * a) ∨ x = (-b - s) / (t * a) := by
  have h2a : t * a ≠ 0 := fun h => by
    cases mul_eq_zero _ _ h with
    | inl h' => exact h2 h'
    | inr h' => exact ha h'
  have h4a : t * t * a ≠ 0 := fun h => by
    rw [mul_assoc] at h
    cases mul_eq_zero _ _ h with
    | inl h' => exact h2 h'
    | inr h' => exact h2a h'
  have hdiv : ∀ y, y / (t * a) * (t * a) = y := fun y => by
    rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel _ h2a, mul_one]
  -- `x = (y − b)/(ta)` ⇔ `tax + b = y`
  have hsolve : ∀ y, x = (y - b) / (t * a) ↔ t * a * x + b = y := by
    intro y
    constructor
    · intro hx
      rw [hx, mul_comm, hdiv, sub_add_cancel]
    · intro hy
      apply mul_left_cancel (t * a) h2a
      rw [mul_comm (t * a) ((y - b) / (t * a)), hdiv, ← hy, add_sub_cancel]
  have e1 : -b + s = s - b := by ring_ac
  have e2 : -b - s = -s - b := by ring_ac
  rw [e1, e2, hsolve, hsolve]
  constructor
  · intro hq
    apply eq_or_eq_neg_of_mul_self_eq
    have h := complete_square ht a b c x
    rw [hq, mul_zero] at h
    rw [← hs]
    exact sub_eq_zero h.symm
  · intro hy
    have hsq : (t * a * x + b) * (t * a * x + b) = b * b - t * t * a * c := by
      cases hy with
      | inl h => rw [h, hs]
      | inr h => rw [h, neg_mul, mul_neg, neg_neg, hs]
    have h := complete_square ht a b c x
    rw [hsq, sub_self] at h
    cases mul_eq_zero _ _ h with
    | inl h' => exact absurd h' h4a
    | inr h' => exact h'

/-- **Vieta 公式**（任意域，`t = 1 + 1` 代表 2）：兩根 `r = (−b + d)/(ta)`、`s = (−b − d)/(ta)`
    （`d² = b² − t²ac`）滿足 `a(r + s) = −b`、`a·rs = c`。 -/
theorem vieta {t a b c d : F} (ht : t = 1 + 1) (h2 : t ≠ 0) (ha : a ≠ 0)
    (hd : b * b - t * t * a * c = d * d) :
    a * ((-b + d) / (t * a) + (-b - d) / (t * a)) = -b ∧
      a * ((-b + d) / (t * a) * ((-b - d) / (t * a))) = c := by
  have hta : t * a ≠ 0 := fun h => by
    cases mul_eq_zero _ _ h with
    | inl h' => exact h2 h'
    | inr h' => exact ha h'
  have hk : t * a * inv (t * a) = 1 := mul_inv_cancel _ hta
  rw [div_eq_mul_inv, div_eq_mul_inv]
  generalize inv (t * a) = k at hk
  constructor
  · have e : a * ((-b + d) * k + (-b - d) * k) = -b * (t * a * k) := by
      rw [ht]; ring_ac_cancel (a * d * k)
    rw [e, hk, mul_one]
  · have hbd : b * b - d * d = t * t * a * c := by rw [← hd]; ring_ac_cancel (b * b)
    have e : a * ((-b + d) * k * ((-b - d) * k)) = a * k * k * (b * b - d * d) := by
      ring_ac_cancel (a * b * d * k * k)
    have e2 : a * k * k * (t * t * a * c) = c * ((t * a * k) * (t * a * k)) := by ring_ac
    rw [e, hbd, e2, hk, mul_one, mul_one]

/-- **二次式的因式分解**：`ax² + bx + c = a(x − r)(x − s)`（`r, s` 如 `vieta`）。 -/
theorem quadratic_factor {t a b c d : F} (ht : t = 1 + 1) (h2 : t ≠ 0) (ha : a ≠ 0)
    (hd : b * b - t * t * a * c = d * d) (x : F) :
    a * x * x + b * x + c
      = a * ((x - (-b + d) / (t * a)) * (x - (-b - d) / (t * a))) := by
  obtain ⟨hsum, hprod⟩ := vieta ht h2 ha hd
  generalize (-b + d) / (t * a) = r at hsum hprod ⊢
  generalize (-b - d) / (t * a) = s at hsum hprod ⊢
  have e : a * ((x - r) * (x - s)) = a * x * x + -(a * (r + s)) * x + a * (r * s) := by ring_ac
  rw [e, hsum, hprod, neg_neg]

end Field

end Minilib
