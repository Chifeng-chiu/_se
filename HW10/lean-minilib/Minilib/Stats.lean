/-
# Minilib.Stats

有限資料的統計：總和 `listSum`、平均數 `mean`、變異數 `variance`。**本層零公理**，
只依賴實數（不需要機率空間）。

定理：總和與平均數的線性、單調、非負；變異數非負、**`Var = E[X²] − E[X]²`**。
-/

import Minilib.Real

set_option autoImplicit false

namespace Minilib

/-! ## 有限統計 -/

namespace Stats

/-- 非空列表長度為正。 -/
theorem list_length_pos {α : Type} {xs : List α} (h : xs ≠ []) : 0 < xs.length := by
  cases xs with
  | nil => exact absurd rfl h
  | cons x xs => exact Nat.succ_pos _

open LinearOrderedField Ring Field Real

/-- 列表的總和。 -/
noncomputable def listSum : List Real → Real
  | [] => 0
  | x :: xs => x + listSum xs

/-- 總和對串接可拆。 -/
theorem listSum_append (xs ys : List Real) :
    listSum (xs ++ ys) = listSum xs + listSum ys := by
  induction xs with
  | nil =>
    show listSum ys = (0 : Real) + listSum ys
    rw [Ring.zero_add]
  | cons x xs ih =>
    rw [List.cons_append, listSum, listSum, ih, add_assoc]

/-- 全非負的列表，總和非負。 -/
theorem listSum_nonneg {xs : List Real} (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ listSum xs := by
  induction xs with
  | nil => exact le_refl 0
  | cons x xs ih =>
    exact add_nonneg (h x (List.Mem.head xs)) (ih fun y hy => h y (List.Mem.tail _ hy))

/-- 恆等映射不變總和。 -/
theorem listSum_map_id (xs : List Real) : listSum (xs.map fun x => x) = listSum xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    show x + listSum (xs.map fun x => x) = x + listSum xs
    rw [ih]

/-- 逐點相等的函數，總和相等。 -/
theorem listSum_congr {xs : List Real} {f g : Real → Real}
    (h : ∀ x ∈ xs, f x = g x) : listSum (xs.map f) = listSum (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    show f x + listSum (xs.map f) = g x + listSum (xs.map g)
    rw [h x (List.Mem.head xs), ih fun y hy => h y (List.Mem.tail _ hy)]

/-- 總和對逐點加法分配。 -/
theorem listSum_add_map (xs : List Real) (f g : Real → Real) :
    listSum (xs.map fun x => f x + g x)
      = listSum (xs.map f) + listSum (xs.map g) := by
  induction xs with
  | nil => show (0 : Real) = (0 : Real) + 0; rw [Ring.add_zero]
  | cons x xs ih =>
    show f x + g x + listSum (xs.map fun x => f x + g x)
        = (f x + listSum (xs.map f)) + (g x + listSum (xs.map g))
    rw [ih, CommRing.add_add_swap]

/-- 逐點右乘常數的總和。 -/
theorem listSum_map_mul_right (xs : List Real) (c : Real) :
    listSum (xs.map fun x => x * c) = listSum xs * c := by
  induction xs with
  | nil => show (0 : Real) = (0 : Real) * c; exact (Ring.zero_mul c).symm
  | cons x xs ih =>
    show x * c + listSum (xs.map fun x => x * c) = (x + listSum xs) * c
    rw [ih, Ring.right_distrib]

/-- 逐點左乘取負的總和。 -/
theorem listSum_map_mul_neg_left (xs : List Real) (c : Real) (f : Real → Real) :
    listSum (xs.map fun x => -(c * f x)) = -(c * listSum (xs.map f)) := by
  induction xs with
  | nil => show (0 : Real) = -(c * (0 : Real)); rw [Ring.mul_zero, Ring.neg_zero]
  | cons x xs ih =>
    show -(c * f x) + listSum (xs.map fun x => -(c * f x))
        = -(c * (f x + listSum (xs.map f)))
    rw [ih, ← Ring.neg_add, ← Ring.left_distrib]

/-- 逐點右乘取負的總和。 -/
theorem listSum_map_mul_neg_right (xs : List Real) (c : Real) (f : Real → Real) :
    listSum (xs.map fun x => -(f x * c)) = -(listSum (xs.map f) * c) := by
  induction xs with
  | nil => show (0 : Real) = -((0 : Real) * c); rw [Ring.zero_mul, Ring.neg_zero]
  | cons x xs ih =>
    show -(f x * c) + listSum (xs.map fun x => -(f x * c))
        = -((f x + listSum (xs.map f)) * c)
    rw [ih, ← Ring.neg_add, ← Ring.right_distrib]

theorem listSum_mono {xs : List Real} {f g : Real → Real}
    (h : ∀ x ∈ xs, f x ≤ g x) : listSum (xs.map f) ≤ listSum (xs.map g) := by
  induction xs with
  | nil => exact le_refl 0
  | cons x xs ih =>
    show f x + listSum (xs.map f) ≤ g x + listSum (xs.map g)
    exact add_le_add (h x (List.Mem.head xs))
      (ih fun y hy => h y (List.Mem.tail _ hy))

/-- 全非負且總和為零，則每項為零。 -/
theorem listSum_eq_zero {xs : List Real} (h : ∀ x ∈ xs, 0 ≤ x)
    (hz : listSum xs = 0) : ∀ x ∈ xs, x = 0 := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons x xs ih =>
    intro y hy
    have hn : 0 ≤ listSum xs := listSum_nonneg fun z hz' => h z (List.Mem.tail _ hz')
    have heq : x + listSum xs = (0 : Real) := hz
    have hsplit := add_eq_zero_of_nonneg (h x (List.Mem.head xs)) hn heq
    cases hy with
    | head => exact hsplit.left
    | tail _ hm =>
      exact ih (fun z hz2 => h z (List.Mem.tail _ hz2)) hsplit.right y hm


/-- 平均數（總和除以長度；空列表定為 0）。 -/
noncomputable def mean (xs : List Real) : Real :=
  listSum xs / natCast xs.length

/-- 非負資料的平均數非負。 -/
theorem mean_nonneg {xs : List Real} (hne : xs ≠ []) (h : ∀ x ∈ xs, 0 ≤ x) :
    0 ≤ mean xs := by
  show 0 ≤ listSum xs * inv (natCast xs.length)
  exact mul_nonneg (listSum_nonneg h)
    (le_of_lt (inv_pos (natCast_pos _ (list_length_pos hne))))

/-- 逐點不超過則平均數不超過（非空）。 -/
theorem mean_mono {xs : List Real} (hne : xs ≠ []) {f g : Real → Real}
    (h : ∀ x ∈ xs, f x ≤ g x) : mean (xs.map f) ≤ mean (xs.map g) := by
  show listSum (xs.map f) * inv (natCast (xs.map f).length)
      ≤ listSum (xs.map g) * inv (natCast (xs.map g).length)
  rw [List.length_map, List.length_map]
  exact mul_le_mul_right (listSum_mono h)
    (le_of_lt (inv_pos (natCast_pos _ (list_length_pos hne))))

/-- 變異數：偏差平方的平均。 -/
noncomputable def variance (xs : List Real) : Real :=
  mean (xs.map fun x => Ring.sq (x - mean xs))

/-- 常數列表的總和＝長度 × 常數。 -/
theorem listSum_map_const (xs : List Real) (c : Real) :
    listSum (xs.map fun _ => c) = natCast xs.length * c := by
  induction xs with
  | nil => show (0 : Real) = (0 : Real) * c; exact (Ring.zero_mul c).symm
  | cons x xs ih =>
    show c + listSum (xs.map fun _ => c) = natCast (xs.length + 1) * c
    rw [ih, show natCast (xs.length + 1) = natCast xs.length + 1 from rfl,
      Ring.right_distrib, Ring.one_mul, Ring.add_comm]

/-- 非空常數列表的平均數就是該常數。 -/
theorem mean_map_const {xs : List Real} (hne : xs ≠ []) (c : Real) :
    mean (xs.map fun _ => c) = c := by
  have hne0 : natCast xs.length ≠ 0 :=
    Ne.symm (natCast_pos _ (list_length_pos hne)).right
  show listSum (xs.map fun _ => c) * inv (natCast (xs.map fun _ => c).length) = c
  rw [listSum_map_const, List.length_map, Ring.mul_assoc,
    ← CommRing.mul_left_comm c (natCast xs.length) (inv (natCast xs.length)),
    mul_inv_cancel (natCast xs.length) hne0, Ring.mul_one]

/-- 變異數非負。 -/
theorem variance_nonneg (xs : List Real) : 0 ≤ variance xs := by
  show 0 ≤ mean (xs.map fun x => Ring.sq (x - mean xs))
  cases xs with
  | nil =>
    have hmap : ([] : List Real).map
        (fun x => Ring.sq (x - mean ([] : List Real))) = [] := rfl
    have h0 : mean ([] : List Real) = 0 := by
      show listSum ([] : List Real) * inv (natCast ([] : List Real).length) = 0
      rw [show listSum ([] : List Real) = (0 : Real) from rfl, Ring.zero_mul]
    rw [hmap, h0]
    exact le_refl 0
  | cons x xs =>
    refine mean_nonneg (by rw [List.map_cons]; exact List.cons_ne_nil _ _) ?_
    intro y hy
    have ⟨z, _hz, hyz⟩ := List.mem_map.mp hy
    rw [← hyz]
    exact sq_nonneg _

/-- 逐點相等的函數，平均數相等。 -/
theorem mean_congr {xs : List Real} (_hne : xs ≠ []) {f g : Real → Real}
    (h : ∀ x ∈ xs, f x = g x) : mean (xs.map f) = mean (xs.map g) := by
  show listSum (xs.map f) * inv (natCast (xs.map f).length)
      = listSum (xs.map g) * inv (natCast (xs.map g).length)
  rw [listSum_congr h, List.length_map, List.length_map]

/-- 平均數對逐點加法分配（非空）。 -/
theorem mean_add_map {xs : List Real} (_hne : xs ≠ []) (f g : Real → Real) :
    mean (xs.map fun x => f x + g x) = mean (xs.map f) + mean (xs.map g) := by
  show listSum (xs.map fun x => f x + g x)
      * inv (natCast (xs.map fun x => f x + g x).length)
      = listSum (xs.map f) * inv (natCast (xs.map f).length)
        + listSum (xs.map g) * inv (natCast (xs.map g).length)
  rw [listSum_add_map, List.length_map, List.length_map, List.length_map,
    Ring.right_distrib]

/-- 逐點取負的平均數為平均數取負。 -/
theorem mean_neg_map {xs : List Real} (_hne : xs ≠ []) (f : Real → Real) :
    mean (xs.map fun x => -(f x)) = -(mean (xs.map f)) := by
  show listSum (xs.map fun x => -(f x)) * inv (natCast (xs.map fun x => -(f x)).length)
      = -(listSum (xs.map f) * inv (natCast (xs.map f).length))
  have h1 : listSum (xs.map fun x => -(f x))
      = listSum (xs.map fun x => -(1 * f x)) :=
    listSum_congr fun x _ => by rw [Ring.one_mul]
  rw [h1, listSum_map_mul_neg_left xs 1 f, List.length_map, List.length_map,
    Ring.one_mul, ← Ring.neg_mul]

/-- 變異數的計算公式：`variance xs = mean (map sq xs) − mean xs²`
    （即 E[X²] − E[X]²）。 -/
theorem variance_eq (xs : List Real) (hne : xs ≠ []) :
    variance xs
      = mean (xs.map fun x => Ring.sq x) - Ring.sq (mean xs) := by
  show mean (xs.map fun x => Ring.sq (x - mean xs))
      = mean (xs.map fun x => Ring.sq x) - Ring.sq (mean xs)
  have e1 : mean (xs.map fun x => Ring.sq (x - mean xs))
      = mean (xs.map fun x =>
          Ring.sq x + (-(mean xs * x)) + (-(x * mean xs) + Ring.sq (mean xs))) :=
    mean_congr hne fun x _ => Ring.sq_sub x (mean xs)
  have e2 : mean (xs.map fun x =>
          Ring.sq x + (-(mean xs * x)) + (-(x * mean xs) + Ring.sq (mean xs)))
      = (mean (xs.map Ring.sq) + mean (xs.map fun x => -(mean xs * x)))
        + (mean (xs.map fun x => -(x * mean xs))
          + mean (xs.map fun _ => Ring.sq (mean xs))) := by
    rw [mean_add_map hne (fun x => Ring.sq x + (-(mean xs * x)))
          (fun x => -(x * mean xs) + Ring.sq (mean xs)),
      mean_add_map hne (fun x => Ring.sq x) (fun x => -(mean xs * x)),
      mean_add_map hne (fun x => -(x * mean xs)) (fun x => Ring.sq (mean xs))]
  have e3 : mean (xs.map fun x => -(mean xs * x)) = -(mean xs * mean xs) := by
    show listSum (xs.map fun x => -(mean xs * x))
        * inv (natCast (xs.map fun x => -(mean xs * x)).length)
        = -(mean xs * (listSum xs * inv (natCast xs.length)))
    rw [listSum_map_mul_neg_left xs (mean xs) (fun x => x), List.length_map,
      Ring.neg_mul, listSum_map_id, mul_assoc]
  have e4 : mean (xs.map fun x => -(x * mean xs)) = -(mean xs * mean xs) := by
    show listSum (xs.map fun x => -(x * mean xs))
        * inv (natCast (xs.map fun x => -(x * mean xs)).length)
        = -(mean xs * mean xs)
    rw [listSum_map_mul_neg_right xs (mean xs) (fun x => x), List.length_map,
      Ring.neg_mul, listSum_map_id, CommRing.mul_comm (listSum xs) (mean xs),
      mul_assoc]
    rfl
  have e5 : mean (xs.map fun _ => Ring.sq (mean xs)) = Ring.sq (mean xs) :=
    mean_map_const hne _
  rw [e1, e2, e3, e4, e5]
  simp only [Ring.sq]
  rw [Ring.add_left_neg (mean xs * mean xs), Ring.add_zero]

  rfl

end Stats

end Minilib
