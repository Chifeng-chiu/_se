/-
# Minilib.Geometry

座標化平面幾何：點定義為 `Point := Real × Real`，全部依賴微積分層的
實數公理，本層零公理。

距離先以「距離平方」`distSq` 表示（多數定理不需開方）；
v0.28 起另有真正的距離 `dist = √distSq` 與三角不等式（用 `Sqrt`）。
v0.81 起有**外心存在**（`circumcenter_exists`，用 `Matrix.cramer2` 解中垂線方程組）。
-/

import Minilib.Sqrt
import Minilib.Matrix

set_option autoImplicit false

namespace Minilib

/-- 平面上的點。 -/
def Point := Real × Real

namespace Point

open Ring CommRing LinearOrderedField Field Real

/-- 兩點距離的平方。 -/
noncomputable def distSq (p q : Point) : Real :=
  sq (p.1 - q.1) + sq (p.2 - q.2)

/-- 向量（以點表示）：`p - q`。 -/
noncomputable def subP (p q : Point) : Point := (p.1 - q.1, p.2 - q.2)

/-- 內積。 -/
noncomputable def dot (u v : Point) : Real := u.1 * v.1 + u.2 * v.2

/-- 外積（二維純量行列式）。 -/
noncomputable def cross (u v : Point) : Real := u.1 * v.2 - u.2 * v.1

/-- 三點共線：`(q - p) × (r - p) = 0`。 -/
def collinear (p q r : Point) : Prop := cross (subP q p) (subP r p) = 0

/-- 原點向量。 -/
noncomputable def zero : Point := (0, 0)

/-- 距離平方的自反性：`distSq p p = 0`。 -/
theorem distSq_self (p : Point) : distSq p p = 0 := by
  simp only [distSq, sq, sub_self, mul_zero, add_zero]

/-- 距離平方的對稱性。 -/
theorem distSq_comm (p q : Point) : distSq p q = distSq q p := by
  have h1 : sq (q.1 - p.1) = sq (p.1 - q.1) := by rw [sub_swap, sq_neg]
  have h2 : sq (q.2 - p.2) = sq (p.2 - q.2) := by rw [sub_swap, sq_neg]
  simp only [distSq]
  rw [h1, h2]

/-- 零向量與任何向量的外積為零。 -/
theorem cross_zero_left (v : Point) : cross zero v = 0 := by
  simp only [cross, zero]
  rw [zero_mul, zero_mul, sub_self]

/-- 零向量在右側的外積亦為零。 -/
theorem cross_zero_right (u : Point) : cross u zero = 0 := by
  simp only [cross, zero]
  rw [mul_zero, mul_zero, sub_self]

/-- 向量與自己的外積為零。 -/
theorem cross_self (u : Point) : cross u u = 0 := by
  simp only [cross]
  rw [mul_comm u.1 u.2, sub_self]

/-- 距離平方為零當且僅當兩點相同。 -/
theorem distSq_eq_zero_iff (p q : Point) : distSq p q = 0 ↔ p = q := by
  constructor
  · intro h
    have h1 : sq (p.1 - q.1) = 0 :=
      (add_eq_zero_of_nonneg (sq_nonneg _) (sq_nonneg _) h).left
    have h2 : sq (p.2 - q.2) = 0 :=
      (add_eq_zero_of_nonneg (sq_nonneg _) (sq_nonneg _) h).right
    have f1 : p.1 = q.1 := sub_eq_zero (sq_eq_zero h1)
    have f2 : p.2 = q.2 := sub_eq_zero (sq_eq_zero h2)
    show (p.1, p.2) = (q.1, q.2)
    rw [f1, f2]
  · intro h
    rw [h]
    exact distSq_self q

/-- 共線的退化情形：`(p, q, p)`。 -/
theorem collinear_left (p q : Point) : collinear p q p := by
  have h : subP p p = zero := by
    simp only [subP, sub_self]
    rfl
  simp only [collinear, h]
  exact cross_zero_right (subP q p)

/-- 退化共線：`(p, p, q)`。 -/
theorem collinear_self (p q : Point) : collinear p p q := by
  have h : subP p p = zero := by
    simp only [subP, sub_self]
    rfl
  simp only [collinear, h]
  exact cross_zero_left (subP q p)

theorem collinear_right (p q : Point) : collinear p q q := by
  simp only [collinear, subP]
  exact cross_self (subP q p)

/-- 內積交換。 -/
theorem dot_comm (u v : Point) : dot u v = dot v u := by
  simp only [dot]
  rw [mul_comm u.1 v.1, mul_comm u.2 v.2]

/-- 零向量的內積為零（左側）。 -/
theorem dot_zero_left (v : Point) : dot zero v = 0 := by
  simp only [dot, zero]
  rw [zero_mul, zero_mul, add_zero]

/-- 零向量的內積為零（右側）。 -/
theorem dot_zero_right (u : Point) : dot u zero = 0 := by
  rw [dot_comm, dot_zero_left]

/-- 與相反向量（右側）的內積為原內積的相反數。 -/
theorem dot_neg_right (u v : Point) :
    dot u (⟨-v.1, -v.2⟩ : Point) = -(dot u v) := by
  simp only [dot]
  rw [mul_neg, mul_neg, ← neg_add]

/-- 距離平方即差向量與自己的內積（定義展開即是，畢氏定理前置）。 -/
theorem distSq_eq_dot_self (p q : Point) :
    distSq p q = dot (subP p q) (subP p q) := rfl

/-- 距離平方非負。 -/
theorem distSq_nonneg (p q : Point) : 0 ≤ distSq p q := by
  show 0 ≤ sq (p.1 - q.1) + sq (p.2 - q.2)
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- 向量與自己的差為零向量。 -/
theorem subP_self (p : Point) : subP p p = zero := by
  simp only [subP, sub_self]
  rfl

/-- 減去零向量不變。 -/
theorem subP_zero_left (p : Point) : subP p zero = p := by
  simp only [subP, zero, sub_zero]
  rfl

/-- 與相反向量（左側）的外積為原外積的相反數。 -/
theorem cross_neg_left (u v : Point) :
    cross (⟨-u.1, -u.2⟩ : Point) v = -(cross u v) := by
  simp only [cross]
  rw [neg_mul, neg_mul, sub_eq_add_neg, neg_neg, neg_sub]

/-- 與相反向量（右側）的外積為原外積的相反數。 -/
theorem cross_neg_right (u v : Point) :
    cross u (⟨-v.1, -v.2⟩ : Point) = -(cross u v) := by
  simp only [cross]
  rw [mul_neg, mul_neg, sub_eq_add_neg, neg_neg, neg_sub]

/-- 相反向量。 -/
noncomputable def pneg (u : Point) : Point := ⟨-u.1, -u.2⟩

/-- 向量加法（逐分量）。 -/
noncomputable instance : Add Point := ⟨fun a b => (a.1 + b.1, a.2 + b.2)⟩

/-- 內積對左加法分配。 -/
theorem dot_add_left (u v w : Point) :
    dot (u + v) w = dot u w + dot v w := by
  show (u.1 + v.1) * w.1 + (u.2 + v.2) * w.2 = (u.1 * w.1 + u.2 * w.2) + (v.1 * w.1 + v.2 * w.2)
  grind

/-- 內積對右加法分配。 -/
theorem dot_add_right (u v w : Point) :
    dot u (v + w) = dot u v + dot u w := by
  rw [dot_comm, dot_add_left, dot_comm v u, dot_comm w u]

theorem dot_pneg_left (u v : Point) : dot (pneg u) v = -(dot u v) := by
  simp only [dot, pneg]
  rw [neg_mul, neg_mul, ← neg_add]

theorem dot_pneg_right (u v : Point) : dot u (pneg v) = -(dot u v) := by
  rw [dot_comm, dot_pneg_left, dot_comm]

theorem dot_pneg_both (u v : Point) : dot (pneg u) (pneg v) = dot u v := by
  rw [dot_pneg_left, dot_pneg_right, neg_neg]

/-- 垂直分解的核心引理：`u ⊥ w` 時
    `dot (u + pneg w) (u + pneg w) = dot u u + dot w w`。 -/
theorem dot_add_pneg_self (u w : Point) (h : dot u w = 0) :
    dot (u + pneg w) (u + pneg w) = dot u u + dot w w := by
  rw [dot_add_left u (pneg w) (u + pneg w),
    dot_add_right u u (pneg w), dot_add_right (pneg w) u (pneg w),
    dot_pneg_right u w, dot_pneg_left w u, dot_pneg_both w w,
    dot_comm w u, h, neg_zero, add_zero, zero_add]

/-- 畢氏定理：兩向量垂直則距離平方相加。 -/
theorem pythagoras (p q r : Point) (h : dot (subP p q) (subP r q) = 0) :
    distSq p r = distSq p q + distSq q r := by
  have hcomp : subP p r = subP p q + pneg (subP r q) := by
    show (p.1 - r.1, p.2 - r.2)
        = ((p.1 - q.1) - (r.1 - q.1), (p.2 - q.2) - (r.2 - q.2))
    rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
  rw [distSq_eq_dot_self p r, hcomp,
    dot_add_pneg_self (subP p q) (subP r q) h,
    distSq_eq_dot_self p q, distSq_comm q r, distSq_eq_dot_self r q]

/-- 展開式：`|u+w|² = |u|² + 2(u·w) + |w|²`（不使用字面值 2）。 -/
theorem dot_add_self (u w : Point) :
    dot (u + w) (u + w)
      = dot u u + (dot u w + dot u w) + dot w w := by
  rw [dot_add_left u w (u + w), dot_add_right u u w, dot_add_right w u w,
    dot_comm w u]
  rw [add_assoc (dot u u) (dot u w) (dot u w + dot w w),
    ← add_assoc (dot u w) (dot u w) (dot w w),
    ← add_assoc (dot u u) (dot u w + dot u w) (dot w w)]

/-- 展開式：`|u−w|² = |u|² − 2(u·w) + |w|²`（不使用字面值 2）。 -/
theorem dot_sub_self (u w : Point) :
    dot (u + pneg w) (u + pneg w)
      = dot u u + (-(dot u w) + -(dot u w)) + dot w w := by
  rw [dot_add_left u (pneg w) (u + pneg w), dot_add_right u u (pneg w),
    dot_add_right (pneg w) u (pneg w), dot_pneg_right u w, dot_pneg_left w u,
    dot_pneg_both w w, dot_comm w u]
  rw [add_assoc (dot u u) (-(dot u w)) (-(dot u w) + dot w w),
    ← add_assoc (-(dot u w)) (-(dot u w)) (dot w w),
    ← add_assoc (dot u u) (-(dot u w) + -(dot u w)) (dot w w)]

/-- 平行四邊形定律：`|u+w|² + |u−w|² = 2|u|² + 2|w|²`。 -/
theorem parallelogram (u w : Point) :
    dot (u + w) (u + w) + dot (u + pneg w) (u + pneg w)
      = (dot u u + dot u u) + (dot w w + dot w w) := by
  rw [dot_add_self u w, dot_sub_self u w,
    CommRing.add_add_right (dot u u + (dot u w + dot u w))
      (dot u u + (-(dot u w) + -(dot u w))) (dot w w),
    CommRing.add_add_left (dot u u) (dot u w + dot u w)
      (-(dot u w) + -(dot u w)),
    CommRing.pair_neg_pair (dot u w), Ring.add_zero]

/-- 一維的餘弦定理恆等式：`(x − z)² = (x − y)² + (z − y)² − 2(x − y)(z − y)`。 -/
theorem sq_sub_sub (x y z : Real) :
    sq (x - z) = sq (x - y) + sq (z - y) - 2 * ((x - y) * (z - y)) := by
  simp only [sq]
  rw [two_eq]
  grind

/-- **餘弦定理（向量形式）**：`|p − r|² = |p − q|² + |r − q|² − 2 (p − q)·(r − q)`。
    `(p − q)·(r − q) = 0` 時就是畢氏定理。 -/
theorem law_of_cosines (p q r : Point) :
    distSq p r = distSq p q + distSq r q - 2 * dot (subP p q) (subP r q) := by
  show sq (p.1 - r.1) + sq (p.2 - r.2)
    = sq (p.1 - q.1) + sq (p.2 - q.2) + (sq (r.1 - q.1) + sq (r.2 - q.2))
      - 2 * ((p.1 - q.1) * (r.1 - q.1) + (p.2 - q.2) * (r.2 - q.2))
  rw [sq_sub_sub p.1 q.1 r.1, sq_sub_sub p.2 q.2 r.2]
  grind

/-- **逆畢氏定理**：距離平方相加則兩向量垂直。 -/
theorem pythagoras_converse (p q r : Point)
    (h : distSq p r = distSq p q + distSq q r) :
    dot (subP p q) (subP r q) = 0 := by
  simp only [distSq, dot, subP, sq] at h ⊢
  grind

/-- 純量乘法（逐分量）。 -/
noncomputable def scale (c : Real) (u : Point) : Point := (c * u.1, c * u.2)

/-- 內積對左純量。 -/
theorem dot_scale_left (c : Real) (u v : Point) :
    dot (scale c u) v = c * dot u v := by
  cases u with
  | mk u1 u2 =>
    cases v with
    | mk v1 v2 =>
      show c * u1 * v1 + c * u2 * v2 = c * (u1 * v1 + u2 * v2)
      rw [mul_assoc, mul_assoc, ← left_distrib]

/-- 內積對右純量。 -/
theorem dot_scale_right (c : Real) (u v : Point) :
    dot u (scale c v) = c * dot u v := by
  rw [dot_comm, dot_scale_left, dot_comm]

/-- 外積交換＝反對稱。 -/
theorem cross_comm (u v : Point) : cross u v = -(cross v u) := by
  simp only [cross]
  rw [mul_comm u.1 v.2, mul_comm u.2 v.1, sub_eq_add_neg, add_comm, neg_sub]

/-- 外積對左純量。 -/
theorem cross_scale_left (c : Real) (u v : Point) :
    cross (scale c u) v = c * cross u v := by
  cases u with
  | mk u1 u2 =>
    cases v with
    | mk v1 v2 =>
      show c * u1 * v2 - c * u2 * v1 = c * (u1 * v2 - u2 * v1)
      rw [mul_sub, mul_assoc, mul_assoc]

/-- 外積對右純量。 -/
theorem cross_scale_right (c : Real) (u v : Point) :
    cross u (scale c v) = c * cross u v := by
  rw [cross_comm, cross_scale_left, cross_comm, mul_neg, neg_neg]

/-- 差向量的純量。 -/
theorem subP_scale (c : Real) (p q : Point) :
    subP (scale c p) (scale c q) = scale c (subP p q) := by
  cases p with
  | mk p1 p2 =>
    cases q with
    | mk q1 q2 =>
      show (c * p1 - c * q1, c * p2 - c * q2) = (c * (p1 - q1), c * (p2 - q2))
      rw [mul_sub, mul_sub]

/-- 距離平方的純量公式：`distSq (c·p) (c·q) = c²·distSq p q`。 -/
theorem distSq_scale (c : Real) (p q : Point) :
    distSq (scale c p) (scale c q) = c * c * distSq p q := by
  cases p with
  | mk p1 p2 =>
    cases q with
    | mk q1 q2 =>
      show Ring.sq (c * p1 - c * q1) + Ring.sq (c * p2 - c * q2)
          = c * c * (Ring.sq (p1 - q1) + Ring.sq (p2 - q2))
      rw [← mul_sub c p1 q1, ← mul_sub c p2 q2, sq_mul, sq_mul, ← left_distrib]

/-- 縮放不破壞共線性。 -/
theorem collinear_scale (c : Real) (p q r : Point) (h : collinear p q r) :
    collinear (scale c p) (scale c q) (scale c r) := by
  show cross (subP (scale c q) (scale c p)) (subP (scale c r) (scale c p)) = 0
  rw [subP_scale, subP_scale, cross_scale_left, cross_scale_right, h,
    Ring.mul_zero, Ring.mul_zero]

/-! ## 中點 -/

/-- 中點。 -/
noncomputable def midpoint (p q : Point) : Point := scale (inv 2) (p + q)

/-- 中點與起點的差向量是半個差向量。 -/
theorem subP_midpoint_left (p q : Point) :
    subP p (midpoint p q) = scale (inv 2) (subP p q) := by
  show (p.1 - inv 2 * (p.1 + q.1), p.2 - inv 2 * (p.2 + q.2))
      = (inv 2 * (p.1 - q.1), inv 2 * (p.2 - q.2))
  have hc : inv (2 : Real) + inv (2 : Real) = 1 := inv_natCast_pair
  congr 1 <;> grind

/-! ## 距離（開方） -/

/-- 一維中線恆等式：`m = k(a + b)`、`k + k = 1` ⇒ `(x − a)² + (x − b)² = 2(x − m)² + 2(a − m)²`。 -/
theorem apollonius_coord (x a b k : Real) (hk : k + k = 1) :
    sq (x - a) + sq (x - b) = 2 * sq (x - k * (a + b)) + 2 * sq (a - k * (a + b)) := by
  simp only [sq]; grind

/-- **中線長公式（Apollonius）**：`M` 是 `AB` 的中點 ⇒ `|PA|² + |PB|² = 2|PM|² + 2|AM|²`。 -/
theorem apollonius (P A B : Point) :
    distSq P A + distSq P B = 2 * distSq P (midpoint A B) + 2 * distSq A (midpoint A B) := by
  show sq (P.1 - A.1) + sq (P.2 - A.2) + (sq (P.1 - B.1) + sq (P.2 - B.2))
    = 2 * (sq (P.1 - inv 2 * (A.1 + B.1)) + sq (P.2 - inv 2 * (A.2 + B.2)))
      + 2 * (sq (A.1 - inv 2 * (A.1 + B.1)) + sq (A.2 - inv 2 * (A.2 + B.2)))
  have h1 := apollonius_coord P.1 A.1 B.1 (inv 2) inv_natCast_pair
  have h2 := apollonius_coord P.2 A.2 B.2 (inv 2) inv_natCast_pair
  have e : sq (P.1 - A.1) + sq (P.2 - A.2) + (sq (P.1 - B.1) + sq (P.2 - B.2))
      = (sq (P.1 - A.1) + sq (P.1 - B.1)) + (sq (P.2 - A.2) + sq (P.2 - B.2)) := by grind
  rw [e, h1, h2]
  grind

/-- 兩點距離 `√distSq`。 -/
noncomputable def dist (p q : Point) : Real := Real.sqrt (distSq p q)

theorem dist_nonneg (p q : Point) : 0 ≤ dist p q := Real.sqrt_nonneg _

/-- `dist² = distSq`。 -/
theorem mul_self_dist (p q : Point) : dist p q * dist p q = distSq p q :=
  Real.mul_self_sqrt (distSq_nonneg p q)

theorem dist_self (p : Point) : dist p p = 0 := by
  unfold dist; rw [distSq_self, Real.sqrt_zero]

theorem dist_comm (p q : Point) : dist p q = dist q p := by
  unfold dist; rw [distSq_comm]

theorem dist_eq_zero_iff (p q : Point) : dist p q = 0 ↔ p = q := by
  constructor
  · intro h
    exact (distSq_eq_zero_iff p q).mp
      (Real.eq_zero_of_sqrt_eq_zero (distSq_nonneg p q) h)
  · intro h; rw [h]; exact dist_self q

/-- **三角不等式**：`dist p r ≤ dist p q + dist q r`。 -/
theorem dist_triangle (p q r : Point) : dist p r ≤ dist p q + dist q r := by
  have h1 : p.1 - r.1 = (p.1 - q.1) + (q.1 - r.1) := (sub_add_sub_cancel _ _ _).symm
  have h2 : p.2 - r.2 = (p.2 - q.2) + (q.2 - r.2) := (sub_add_sub_cancel _ _ _).symm
  unfold dist distSq
  rw [h1, h2]
  exact Real.sqrt_add_le _ _ _ _

/-- **Thales 定理**：`M` 是 `AB` 的中點、`|CM| = |AM|`（`C` 在以 `AB` 為直徑的圓上）⇒
    `(A − C)·(B − C) = 0`（直徑所對的圓周角是直角）。
    由中線長公式得 `|CA|² + |CB|² = |AB|²`，再用逆畢氏定理。 -/
theorem thales (A B C : Point) (h : distSq C (midpoint A B) = distSq A (midpoint A B)) :
    dot (subP A C) (subP B C) = 0 := by
  have h1 := apollonius C A B
  have h2 := apollonius A A B
  rw [distSq_self, zero_add] at h2
  rw [h] at h1
  rw [← h2, distSq_comm C A] at h1
  exact pythagoras_converse A C B h1.symm

/-! ## 外心 -/

/-- 一維展開：`(a + p − b)² + (b − a)·2p = p² + (b − a)²`。 -/
theorem sq_shift (a p b : Real) :
    sq (a + p - b) + (b - a) * (p + p) = sq (a + p - a) + sq (b - a) := by
  have h : a + p - a = p := by rw [add_comm a p, add_sub_cancel]
  rw [h]; unfold sq
  grind

/-- 若 `2 (B − A)·P = |B − A|²`，則 `O = A + P` 到 `A`、`B` 等距。 -/
theorem equidist_of_dot (A B : Point) (p1 p2 : Real)
    (h : (B.1 - A.1) * (p1 + p1) + (B.2 - A.2) * (p2 + p2) = sq (B.1 - A.1) + sq (B.2 - A.2)) :
    distSq ((A.1 + p1, A.2 + p2) : Point) A = distSq ((A.1 + p1, A.2 + p2) : Point) B := by
  simp only [distSq, sq] at h ⊢
  grind

/-- **三角形外心存在**：三點不共線 ⇒ 有一點到三頂點等距。 -/
theorem circumcenter_exists (A B C : Point) (h : ¬ collinear A B C) :
    ∃ O : Point, distSq O A = distSq O B ∧ distSq O A = distSq O C := by
  -- 以 `u = B − A`、`v = C − A` 解 `u·Q = |u|²`、`v·Q = |v|²`（Cramer），取 `O = A + Q/2`
  have hD : (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1) ≠ 0 := h
  obtain ⟨h1, h2⟩ := Matrix.cramer2 (B.1 - A.1) (B.2 - A.2) (C.1 - A.1) (C.2 - A.2)
    (sq (B.1 - A.1) + sq (B.2 - A.2)) (sq (C.1 - A.1) + sq (C.2 - A.2)) hD
  generalize (sq (B.1 - A.1) + sq (B.2 - A.2)) * (C.2 - A.2)
    - (B.2 - A.2) * (sq (C.1 - A.1) + sq (C.2 - A.2)) = X at h1 h2
  generalize inv ((B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)) = k at h1 h2
  generalize (B.1 - A.1) * (sq (C.1 - A.1) + sq (C.2 - A.2))
    - (sq (B.1 - A.1) + sq (B.2 - A.2)) * (C.1 - A.1) = Y at h1 h2
  have hc : inv (2 : Real) + inv (2 : Real) = 1 := inv_natCast_pair
  refine ⟨(A.1 + inv 2 * (X * k), A.2 + inv 2 * (Y * k)), ?_, ?_⟩
  · exact equidist_of_dot A B _ _ (by grind)
  · exact equidist_of_dot A C _ _ (by grind)

end Point

end Minilib
