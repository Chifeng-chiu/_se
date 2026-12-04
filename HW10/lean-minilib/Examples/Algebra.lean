/-
# Examples.Algebra

代數（群、環、域、二項式、矩陣、群同態）的範例（同時是迴歸測試：編譯通過即所有範例成立）。
-/

import Minilib

set_option autoImplicit false

/-! ## 3. 代數（`Minilib.Algebra`）

core 已內建 `Mul Nat`/`Mul Int` 實例，為避免衝突，示範時用自訂的小型型別。
-/

namespace Examples.Algebra

open Minilib

/-! ### 3.1 二元素群：`{e, a}`，其中 `a * a = e` -/

/-- 兩個元素的型別。 -/
inductive Two where
  | e | a

instance : Mul Two := ⟨fun x y =>
  match x, y with
  | .e, y => y
  | .a, .e => .a
  | .a, .a => .e⟩

/-- 以乘法表接上么半群類別（證明全是窮舉＋計算）。 -/
instance : Monoid Two where
  one := .e
  mul_assoc := by intro x y z; cases x <;> cases y <;> cases z <;> rfl
  one_mul := by intro x; cases x <;> rfl
  mul_one := by intro x; cases x <;> rfl

/-- 加上反元素即成群（每個元素自己就是自己的反元素）。 -/
instance : Group Two where
  inv x := x
  mul_left_inv := by intro x; cases x <;> rfl

open Two in
/-- 庫存定理直接可用：`a * a⁻¹ = e`。 -/
example : a * Group.inv a = e := Group.mul_right_inv a

open Two in
/-- 庫存定理直接可用：左消去律。 -/
example (x y : Two) (h : e * x = e * y) : x = y := Group.mul_left_cancel e x y h

/-! ### 3.1.5 群同態 -/

/-- **Lagrange 定理**：有限群的子群大小整除群的大小；質數階群只有平凡子群。 -/
example {G : Type} [Group G] (elems : List G) (he : FiniteGroup.IsEnum elems) (H : Set G)
    (hH : GroupHom.IsSubgroup H) : FiniteGroup.card elems H ∣ elems.length :=
  FiniteGroup.lagrange he hH
example {G : Type} [Group G] (elems : List G) (he : FiniteGroup.IsEnum elems) (H : Set G)
    (hH : GroupHom.IsSubgroup H) (hp : NumberTheory.Prime elems.length) :
    FiniteGroup.card elems H = 1 ∨ FiniteGroup.card elems H = elems.length :=
  FiniteGroup.subgroup_of_prime he hH hp

/-- **同態是單射 ⇔ 核只有單位元**；核是子群。 -/
example {G H : Type} [Group G] [Group H] (f : G → H) (hf : GroupHom.IsHom f) :
    Function.Injective f ↔ ∀ a, f a = Monoid.one → a = Monoid.one := GroupHom.injective_iff_ker hf
example {G H : Type} [Group G] [Group H] (f : G → H) (hf : GroupHom.IsHom f) :
    GroupHom.IsSubgroup (GroupHom.ker f) := GroupHom.ker_isSubgroup hf

/-! ### 3.2 包裝的整數：環實例的撰寫示範 -/

/-- 包裝一層整數（避免與 core 的 `Int` 實例衝突）。 -/
structure MulInt where
  val : Int

namespace MulInt

instance : Zero MulInt := ⟨⟨0⟩⟩

instance : One MulInt := ⟨⟨1⟩⟩

instance : Add MulInt := ⟨fun a b => ⟨a.val + b.val⟩⟩

instance : Mul MulInt := ⟨fun a b => ⟨a.val * b.val⟩⟩

instance : Neg MulInt := ⟨fun a => ⟨-a.val⟩⟩

/-- 把環公理逐條化約到 `Int` 的既有事實。 -/
instance : Ring MulInt where
  add_assoc a b c := congrArg MulInt.mk (Int.add_assoc a.val b.val c.val)
  add_comm a b := congrArg MulInt.mk (Int.add_comm a.val b.val)
  add_zero a := congrArg MulInt.mk (Int.add_zero a.val)
  add_left_neg a := congrArg MulInt.mk (Int.add_left_neg a.val)
  mul_assoc a b c := congrArg MulInt.mk (Int.mul_assoc a.val b.val c.val)
  one_mul a := congrArg MulInt.mk (Int.one_mul a.val)
  mul_one a := congrArg MulInt.mk (Int.mul_one a.val)
  left_distrib a b c := congrArg MulInt.mk (Int.mul_add a.val b.val c.val)
  right_distrib a b c := congrArg MulInt.mk (Int.add_mul a.val b.val c.val)
  zero_ne_one := fun h => absurd (MulInt.mk.inj h) (by decide)

open Ring in
/-- 環定理直接可用：加法消去律。 -/
example (a x y : MulInt) (h : a + x = a + y) : x = y := add_left_cancel a x y h

open Ring in
/-- 環定理直接可用：`0 * a = 0`。 -/
example (a : MulInt) : 0 * a = 0 := zero_mul a

open Ring in
/-- 環定理直接可用：`a - a = 0`，並且可用字面值 `0`。 -/
example (a : MulInt) : a - a = 0 := sub_self a

open Ring in
/-- 封閉計算也可行。 -/
example : (MulInt.mk 2 - MulInt.mk 5) + MulInt.mk 5 = MulInt.mk 2 := rfl

end MulInt

/-- `ring_ac`：交換環恆等式的迷你正規化。 -/
example {R : Type} [CommRing R] (a b c : R) : (a + b) * c = c * b + a * c := by ring_ac

/-- `ring_ac_cancel`：左邊展開出 `a*b` 與 `-(a*b)`，指名消去。 -/
example {R : Type} [CommRing R] (a b : R) : (a + b) * (a - b) = a * a - b * b := by
  ring_ac_cancel (a * b)

/-- **二項式定理**（任意交換環）。 -/
example {R : Type} [CommRing R] (a b : R) (n : Nat) :
    npow (a + b) n = Binomial.sumRange (Binomial.term a b n) (n + 1) := Binomial.binomial a b n

/-- **等比數列求和**：`(1 − r)·Σ_{k<n} rᵏ = 1 − rⁿ`。 -/
example {R : Type} [CommRing R] (r : R) (n : Nat) :
    (1 - r) * Binomial.sumRange (fun k => npow r k) n = 1 - npow r n := Binomial.geom_sum r n

/-- **Vieta 公式**與二次式的因式分解（任意域）。 -/
example {F : Type} [Field F] (t a b c d x : F) (ht : t = 1 + 1) (h2 : t ≠ 0) (ha : a ≠ 0)
    (hd : b * b - t * t * a * c = d * d) :
    a * x * x + b * x + c = a * ((x - (-b + d) / (t * a)) * (x - (-b - d) / (t * a))) :=
  Field.quadratic_factor ht h2 ha hd x

/-- `C(n, k) = C(n, n − k)`；`Σ C(n, k) = 2ⁿ`。 -/
example (n k : Nat) (h : k ≤ n) : Binomial.choose n k = Binomial.choose n (n - k) :=
  Binomial.choose_symm h
example {R : Type} [CommRing R] (n : Nat) :
    Binomial.sumRange (fun k => Binomial.nsmul (Binomial.choose n k) (1 : R)) (n + 1)
      = npow (1 + 1 : R) n := Binomial.sum_choose n

/-- 吸收恆等式：`(k + 1)·C(n + 1, k + 1) = (n + 1)·C(n, k)`。 -/
example (n k : Nat) : (k + 1) * Binomial.choose (n + 1) (k + 1) = (n + 1) * Binomial.choose n k :=
  Binomial.succ_mul_choose n k

/-- Pascal 三角形：`C(4, 2) = 6`。 -/
example : Binomial.choose 4 2 = 6 := rfl

/-- **矩陣乘法結合律**與 `(AB)ᵀ = BᵀAᵀ`（任意 `n`、任意交換環）。 -/
example {R : Type} [CommRing R] (n : Nat) (A B C : Matrix.Mat n R) :
    A * B * C = A * (B * C) := Matrix.mul_assoc A B C
example {R : Type} [CommRing R] (n : Nat) (A B : Matrix.Mat n R) :
    Matrix.transpose (A * B) = Matrix.transpose B * Matrix.transpose A := Matrix.transpose_mul A B

/-- **2×2 Cayley–Hamilton**：`A² + det(A)·I = tr(A)·A`。 -/
example {R : Type} [CommRing R] (A : Matrix.Mat 2 R) :
    A * A + Matrix.smul (Matrix.det2 A) Matrix.one = Matrix.smul (Matrix.trace A) A :=
  Matrix.cayley_hamilton2 A

/-- **`tr(AB) = tr(BA)`**。 -/
example {R : Type} [CommRing R] (n : Nat) (A B : Matrix.Mat n R) :
    Matrix.trace (A * B) = Matrix.trace (B * A) := Matrix.trace_mul_comm A B

/-- 2×2：**`det(AB) = det A · det B`**、伴隨矩陣公式。 -/
example {R : Type} [CommRing R] (A B : Matrix.Mat 2 R) :
    Matrix.det2 (A * B) = Matrix.det2 A * Matrix.det2 B := Matrix.det2_mul A B
example {R : Type} [CommRing R] (A : Matrix.Mat 2 R) :
    A * Matrix.adj2 A = Matrix.smul (Matrix.det2 A) Matrix.one := Matrix.mul_adj2 A

/-- **一般 `n×n` 行列式**（Laplace 展開）：每列線性、`det I = 1`、與 2×2、3×3 公式一致。 -/
example {R : Type} [CommRing R] (n : Nat) : Matrix.det n (Matrix.one : Matrix.Mat n R) = 1 :=
  Matrix.det_one n
example {R : Type} [CommRing R] (A : Matrix.Mat 3 R) : Matrix.det 3 A = Matrix.det3 A :=
  Matrix.det_three A
example {R : Type} [CommRing R] (n : Nat) (A : Matrix.Mat n R) (r : Fin n) (c : R) (u v : Fin n → R) :
    Matrix.det n (Matrix.updateRow A r (fun k => c * u k + v k))
      = c * Matrix.det n (Matrix.updateRow A r u) + Matrix.det n (Matrix.updateRow A r v) :=
  Matrix.det_update_row n A r c u v

/-- 上三角矩陣的行列式是對角線乘積。 -/
example {R : Type} [CommRing R] (n : Nat) (A : Matrix.Mat n R)
    (h : ∀ i j : Fin n, j.val < i.val → A i j = 0) :
    Matrix.det n A = Matrix.prodFin n (fun i => A i i) := Matrix.det_upper_triangular n A h

/-- **交錯性**（v1.8）：兩列相同 ⇒ `det = 0`；交換兩列變號；列運算不改變行列式。
    對任意交換環成立（包括特徵 2，例如 `ℤ/2ℤ`）。 -/
example {R : Type} [CommRing R] (n : Nat) (A : Matrix.Mat n R) (p q : Fin n) (h : p ≠ q)
    (heq : A p = A q) : Matrix.det n A = 0 := Matrix.det_eq_zero_of_rows_eq n A p q h heq
example {R : Type} [CommRing R] (n : Nat) (A : Matrix.Mat n R) (p q : Fin n) (h : p ≠ q) :
    Matrix.det n (Matrix.swapRows A p q) = -Matrix.det n A := Matrix.det_swapRows n A h
example {R : Type} [CommRing R] (n : Nat) (A : Matrix.Mat n R) (p q : Fin n) (h : p ≠ q) (c : R) :
    Matrix.det n (Matrix.updateRow A p (fun k => c * A q k + A p k)) = Matrix.det n A :=
  Matrix.det_add_mul_row n A h c

/-- **一般 `n×n` 行列式乘法性**（v1.9）。 -/
example {R : Type} [CommRing R] (n : Nat) (A B : Matrix.Mat n R) :
    Matrix.det n (A * B) = Matrix.det n A * Matrix.det n B := Matrix.det_mul n A B

/-- **伴隨矩陣**（v1.12）：`A · adj A = det A · I`；域上 `A` 有反矩陣 ⇔ `det A ≠ 0`。 -/
example {R : Type} [CommRing R] (n : Nat) (A : Matrix.Mat (n + 1) R) :
    A * Matrix.adj A = Matrix.smul (Matrix.det (n + 1) A) Matrix.one := Matrix.mul_adj A
example {F : Type} [Field F] (n : Nat) (A : Matrix.Mat (n + 1) F) :
    (∃ B, A * B = Matrix.one) ↔ Matrix.det (n + 1) A ≠ 0 := Matrix.exists_right_inv_iff A

/-- **轉置不變**（v1.13）與域上「右反矩陣也是左反矩陣」。 -/
example {R : Type} [CommRing R] (n : Nat) (A : Matrix.Mat n R) :
    Matrix.det n (Matrix.transpose A) = Matrix.det n A := Matrix.det_transpose n A
example {F : Type} [Field F] (n : Nat) (A B : Matrix.Mat (n + 1) F) (h : A * B = Matrix.one) :
    B * A = Matrix.one := Matrix.mul_eq_one_comm h

/-- **形式冪級數環**（v1.14）：任意交換環上的 `ℕ → R` 是交換環；乘 `t` 是平移。 -/
example {R : Type} [CommRing R] : CommRing (PS R) := inferInstance
example {R : Type} [CommRing R] (f : PS R) (k : Nat) :
    ((PS.T : PS R) * f) (k + 1) = f k := by rw [PS.T_mul_apply]; rfl

/-- **Cayley–Hamilton 定理**（v1.15，一般 `n`）：`χ_A(A) = Σ c_k Aᵏ = 0`。 -/
example {R : Type} [CommRing R] (n : Nat) (A : Matrix.Mat (n + 1) R) :
    Matrix.aeval (Matrix.charPoly A) A (n + 2) = 0 := Matrix.cayley_hamilton A

/-- **3×3 行列式乘法性**。 -/
example {R : Type} [CommRing R] (A B : Matrix.Mat 3 R) :
    Matrix.det3 (A * B) = Matrix.det3 A * Matrix.det3 B := Matrix.det3_mul A B

/-- **Cramer 法則**（2×2）：`D = ad − bc ≠ 0` 時，`x = (ed − bf)/D` 是第一式的解。 -/
example {F : Type} [Field F] (a b c d e f : F) (h : a * d - b * c ≠ 0) :
    a * ((e * d - b * f) * Field.inv (a * d - b * c))
      + b * ((a * f - e * c) * Field.inv (a * d - b * c)) = e :=
  (Matrix.cramer2 a b c d e f h).1

/-- **有限群中 `a^|G| = 1`**（v1.26）。 -/
example {G : Type} [Group G] (elems : List G) (he : FiniteGroup.IsEnum elems) (a : G) :
    npow a elems.length = Monoid.one := FiniteGroup.pow_card_eq_one he a

/-- **特徵多項式是首一的**，且 `χ_A(λ) = det(λI − A)`（v1.28）。 -/
example {R : Type} [CommRing R] (n : Nat) (A : Matrix.Mat n R) : Matrix.charPoly A n = 1 :=
  Matrix.charPoly_monic n A

/-- **曲棍球棒恆等式**（v1.71）。 -/
example (k n : Nat) : Minilib.Binomial.sumN (fun i => Minilib.Binomial.choose i k) (n + 1)
    = Minilib.Binomial.choose (n + 1) (k + 1) := Minilib.Binomial.hockey_stick k n

/-- **Vandermonde 恆等式**（v1.72）。 -/
example (m n r : Nat) : Minilib.Binomial.sumN
    (fun k => Minilib.Binomial.choose m k * Minilib.Binomial.choose n (r - k)) (r + 1)
    = Minilib.Binomial.choose (m + n) r := Minilib.Binomial.vandermonde n m r

/-- **`Σ C(n, k)² = C(2n, n)`**（v1.77）。 -/
example (n : Nat) : Minilib.Binomial.sumN (fun k => Minilib.Binomial.choose n k * Minilib.Binomial.choose n k) (n + 1)
    = Minilib.Binomial.choose (n + n) n := Minilib.Binomial.sum_choose_sq n

/-- **`4ⁿ ≤ (2n + 1)·C(2n, n)`**（v1.83）。 -/
example (n : Nat) : 4 ^ n ≤ (n + n + 1) * Minilib.Binomial.choose (n + n) n :=
  Minilib.Binomial.four_pow_le_central n

/-- **`(n + 1) ∣ C(2n, n)`**（v1.84）。 -/
example (n : Nat) : n + 1 ∣ Minilib.Binomial.choose (n + n) n := Minilib.Binomial.succ_dvd_central n

/-- **`C(n,k)·k!·(n−k)! = n!`**（v1.110）。 -/
example (n k : Nat) (hk : k ≤ n) :
    Minilib.Binomial.choose n k * Minilib.NumberTheory.fact k * Minilib.NumberTheory.fact (n - k)
      = Minilib.NumberTheory.fact n := Minilib.Log.choose_mul_fact n k hk

end Examples.Algebra
