/-
# Minilib.Matrix

任意交換環 `R` 上的 **n×n 矩陣** `Mat n R := Fin n → Fin n → R`。**本層零公理**。

- 對 `Fin n` 的有限和 `sumFin`（由 core 的 `Fin.castSucc`／`Fin.last` 遞迴）：
  線性、可交換求和順序（`sumFin_comm`）、指示和（`sumFin_ite`）。
- 矩陣加法、乘法、單位矩陣、純量倍、轉置；
  **乘法結合律**、分配律、`IA = AI = A`、`(AB)ᵀ = BᵀAᵀ`。
- 小維度行列式（v0.53）：2×2 的**乘法性** `det2_mul`、**伴隨矩陣公式** `mul_adj2`、
  **反矩陣** `mul_inv2`（域上、`det ≠ 0`）、`det Aᵀ = det A`、**Cayley–Hamilton** `cayley_hamilton2`；3×3 的 Sarrus 公式 `det3` 與 `det3_transpose`。
- **2×2 Cramer 法則**（v0.81）`cramer2`：`D = ad − bc ≠ 0` ⇒ `x = (ed − bf)/D`、`y = (af − ec)/D` 是解；
  `cramer2_unique`：任何解都滿足 `xD = ed − bf`、`yD = af − ec`。
- **3×3 行列式乘法性**（v0.85）`det3_mul`；列的**多線性**（`detRows_lc_left` 等）與
  **交錯性**（兩列相同為 0、交換兩列變號）——一般行列式理論（`Det`）的試點。
  v1.2 起這些恆等式都以 `simp only [...]; grind` 直接展開證明（v0.85 時 `ring_ac` 會逾時，
  才改走多線性的結構化證明）。

依賴 `Grind`（v1.2 起，因而也依賴 `Order`；`grind` 只用到其中的環橋接）。
-/

import Minilib.Grind

set_option autoImplicit false

namespace Minilib

namespace Matrix

open Ring CommRing

variable {R : Type} [CommRing R]

/-! ## 對 `Fin n` 的有限和 -/

/-- `Σ_{i : Fin n} f i`。 -/
def sumFin : (n : Nat) → (Fin n → R) → R
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f (Fin.last n)

theorem sumFin_add (n : Nat) (f g : Fin n → R) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => show (0 : R) = 0 + 0; rw [add_zero]
  | succ n ih =>
    show sumFin n (fun i => f i.castSucc + g i.castSucc) + (f (Fin.last n) + g (Fin.last n))
      = sumFin n (fun i => f i.castSucc) + f (Fin.last n)
        + (sumFin n (fun i => g i.castSucc) + g (Fin.last n))
    rw [ih]; grind

theorem mul_sumFin (n : Nat) (c : R) (f : Fin n → R) :
    c * sumFin n f = sumFin n (fun i => c * f i) := by
  induction n with
  | zero => show c * 0 = 0; exact mul_zero c
  | succ n ih =>
    show c * (sumFin n (fun i => f i.castSucc) + f (Fin.last n))
      = sumFin n (fun i => c * f i.castSucc) + c * f (Fin.last n)
    rw [left_distrib, ih]

theorem sumFin_mul (n : Nat) (c : R) (f : Fin n → R) :
    sumFin n f * c = sumFin n (fun i => f i * c) := by
  rw [mul_comm, mul_sumFin]
  congr 1; funext i; exact mul_comm c (f i)

theorem sumFin_congr (n : Nat) {f g : Fin n → R} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  have : f = g := funext h
  rw [this]

theorem sumFin_zero (n : Nat) : sumFin n (fun _ => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show sumFin n (fun _ => (0 : R)) + 0 = 0
    rw [ih, add_zero]

/-- **交換求和順序**：`Σᵢ Σⱼ f i j = Σⱼ Σᵢ f i j`。 -/
theorem sumFin_comm (m n : Nat) (f : Fin m → Fin n → R) :
    sumFin m (fun i => sumFin n (fun j => f i j)) = sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero =>
    show (0 : R) = sumFin n (fun _ => (0 : R))
    rw [sumFin_zero]
  | succ m ih =>
    show sumFin m (fun i => sumFin n (fun j => f i.castSucc j)) + sumFin n (fun j => f (Fin.last m) j)
      = sumFin n (fun j => sumFin m (fun i => f i.castSucc j) + f (Fin.last m) j)
    rw [ih (fun i j => f i.castSucc j), sumFin_add]

/-- **指示和**：`Σ_k (if i = k then x k else 0) = x i`。 -/
theorem sumFin_ite (n : Nat) (i : Fin n) (x : Fin n → R) :
    sumFin n (fun k => if i = k then x k else 0) = x i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    show sumFin n (fun k => if i = k.castSucc then x k.castSucc else 0)
      + (if i = Fin.last n then x (Fin.last n) else 0) = x i
    have hl : ∀ k : Fin n, Fin.last n ≠ k.castSucc := fun k h =>
      absurd (h ▸ Fin.castSucc_lt_last k) (Fin.lt_irrefl _)
    induction i using Fin.lastCases with
    | last => simp only [hl, ite_false, ite_true, sumFin_zero]; grind
    | cast i => simp only [Fin.castSucc_inj, (hl i).symm, ite_false, ih]; grind

/-! ## 矩陣與其運算 -/

/-- `n×n` 矩陣：`A i j` 是第 `i` 列第 `j` 行。 -/
def Mat (n : Nat) (R : Type) := Fin n → Fin n → R

variable {n : Nat}

omit [CommRing R] in
/-- 外延性：所有元素相等則矩陣相等。 -/
theorem ext {A B : Mat n R} (h : ∀ i j, A i j = B i j) : A = B :=
  funext fun i => funext fun j => h i j

/-- 加法。 -/
def add (A B : Mat n R) : Mat n R := fun i j => A i j + B i j

/-- 乘法：`(AB)ᵢⱼ = Σₖ Aᵢₖ Bₖⱼ`。 -/
def mul (A B : Mat n R) : Mat n R := fun i j => sumFin n (fun k => A i k * B k j)

/-- 單位矩陣。 -/
def one : Mat n R := fun i j => if i = j then 1 else 0

/-- 純量倍。 -/
def smul (c : R) (A : Mat n R) : Mat n R := fun i j => c * A i j

/-- 轉置。 -/
def transpose (A : Mat n R) : Mat n R := fun i j => A j i

instance : Add (Mat n R) := ⟨add⟩
instance : Mul (Mat n R) := ⟨mul⟩

theorem add_apply (A B : Mat n R) (i j : Fin n) : (A + B) i j = A i j + B i j := rfl

theorem mul_apply (A B : Mat n R) (i j : Fin n) :
    (A * B) i j = sumFin n (fun k => A i k * B k j) := rfl

/-! ## 矩陣代數的定律 -/

/-- **乘法結合律** `(AB)C = A(BC)`（關鍵是交換求和順序）。 -/
theorem mul_assoc (A B C : Mat n R) : A * B * C = A * (B * C) := by
  apply ext; intro i j
  rw [mul_apply, mul_apply]
  calc sumFin n (fun l => (A * B) i l * C l j)
      = sumFin n (fun l => sumFin n (fun k => A i k * B k l * C l j)) := by
        apply sumFin_congr; intro l; rw [mul_apply, sumFin_mul]
    _ = sumFin n (fun k => sumFin n (fun l => A i k * B k l * C l j)) := sumFin_comm _ _ _
    _ = sumFin n (fun k => A i k * (B * C) k j) := by
        apply sumFin_congr; intro k; rw [mul_apply, mul_sumFin]
        apply sumFin_congr; intro l; exact Ring.mul_assoc _ _ _

/-- 左分配律 `A(B + C) = AB + AC`。 -/
theorem mul_add (A B C : Mat n R) : A * (B + C) = A * B + A * C := by
  apply ext; intro i j
  rw [mul_apply, add_apply, mul_apply, mul_apply, ← sumFin_add]
  apply sumFin_congr; intro k; rw [add_apply, left_distrib]

/-- 右分配律 `(A + B)C = AC + BC`。 -/
theorem add_mul (A B C : Mat n R) : (A + B) * C = A * C + B * C := by
  apply ext; intro i j
  rw [mul_apply, add_apply, mul_apply, mul_apply, ← sumFin_add]
  apply sumFin_congr; intro k; rw [add_apply, right_distrib]

/-- 加法交換律。 -/
theorem add_comm (A B : Mat n R) : A + B = B + A :=
  ext fun i j => Ring.add_comm (A i j) (B i j)

/-- **`IA = A`**。 -/
theorem one_mul (A : Mat n R) : one * A = A := by
  apply ext; intro i j
  rw [mul_apply]
  have h : (fun k => one i k * A k j) = (fun k => if i = k then A k j else 0) := by
    funext k; show (if i = k then 1 else 0) * A k j = _; split <;> grind
  rw [h, sumFin_ite]

/-- **`AI = A`**。 -/
theorem mul_one (A : Mat n R) : A * one = A := by
  apply ext; intro i j
  rw [mul_apply]
  have h : (fun k => A i k * one k j) = (fun k => if j = k then A i k else 0) := by
    funext k; show A i k * (if k = j then 1 else 0) = _; split <;> split <;> grind
  rw [h, sumFin_ite]

omit [CommRing R] in
/-- 轉置兩次回到原矩陣。 -/
theorem transpose_transpose (A : Mat n R) : transpose (transpose A) = A := rfl

/-- **`(AB)ᵀ = BᵀAᵀ`**。 -/
theorem transpose_mul (A B : Mat n R) : transpose (A * B) = transpose B * transpose A := by
  apply ext; intro i j
  show sumFin n (fun k => A j k * B k i) = sumFin n (fun k => B k i * A j k)
  apply sumFin_congr; intro k; exact mul_comm _ _

/-- 純量倍與乘法交換：`(cA)B = c(AB)`。 -/
theorem smul_mul (c : R) (A B : Mat n R) : smul c A * B = smul c (A * B) := by
  apply ext; intro i j
  show sumFin n (fun k => c * A i k * B k j) = c * sumFin n (fun k => A i k * B k j)
  rw [mul_sumFin]
  apply sumFin_congr; intro k; exact Ring.mul_assoc _ _ _

/-- 純量倍與乘法交換：`A(cB) = c(AB)`。 -/
theorem mul_smul (c : R) (A B : Mat n R) : A * smul c B = smul c (A * B) := by
  apply ext; intro i j
  show sumFin n (fun k => A i k * (c * B k j)) = c * sumFin n (fun k => A i k * B k j)
  rw [mul_sumFin]
  apply sumFin_congr; intro k; grind

/-- `c(dA) = (cd)A`。 -/
theorem smul_smul (c d : R) (A : Mat n R) : smul c (smul d A) = smul (c * d) A :=
  ext fun i j => (Ring.mul_assoc c d (A i j)).symm

/-- `1·A = A`。 -/
theorem one_smul (A : Mat n R) : smul 1 A = A := ext fun i j => Ring.one_mul (A i j)

/-! ## 跡 -/

/-- 跡：對角線元素和。 -/
def trace (A : Mat n R) : R := sumFin n (fun i => A i i)

theorem trace_add (A B : Mat n R) : trace (A + B) = trace A + trace B := sumFin_add n _ _

theorem trace_smul (c : R) (A : Mat n R) : trace (smul c A) = c * trace A :=
  (mul_sumFin n c _).symm

theorem trace_transpose (A : Mat n R) : trace (transpose A) = trace A := rfl

/-- **`tr(AB) = tr(BA)`**（交換求和順序）。 -/
theorem trace_mul_comm (A B : Mat n R) : trace (A * B) = trace (B * A) := by
  show sumFin n (fun i => sumFin n (fun k => A i k * B k i))
    = sumFin n (fun k => sumFin n (fun i => B k i * A i k))
  rw [sumFin_comm]
  apply sumFin_congr; intro k
  apply sumFin_congr; intro i
  exact mul_comm _ _

/-! ## 小維度行列式 -/

theorem sumFin_two (f : Fin 2 → R) : sumFin 2 f = f 0 + f 1 := by
  show (0 : R) + f _ + f _ = _
  rw [zero_add]; rfl

theorem sumFin_three (f : Fin 3 → R) : sumFin 3 f = f 0 + f 1 + f 2 := by
  show (0 : R) + f _ + f _ + f _ = _
  rw [zero_add]; rfl

theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  match i with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

/-- 2×2 行列式 `ad − bc`。 -/
def det2 (A : Mat 2 R) : R := A 0 0 * A 1 1 - A 0 1 * A 1 0

/-- **2×2 行列式乘法性**：`det(AB) = det A · det B`。 -/
theorem det2_mul (A B : Mat 2 R) : det2 (A * B) = det2 A * det2 B := by
  simp only [det2, mul_apply, sumFin_two]; grind

/-- `det I = 1`。 -/
theorem det2_one : det2 (one : Mat 2 R) = 1 := by
  simp [det2, one]; grind

/-- 2×2 伴隨矩陣 `[[d, −b], [−c, a]]`。 -/
def adj2 (A : Mat 2 R) : Mat 2 R := fun i j =>
  if i = 0 then (if j = 0 then A 1 1 else -A 0 1) else (if j = 0 then -A 1 0 else A 0 0)

/-- **伴隨矩陣公式**：`A · adj(A) = det(A) · I`。 -/
theorem mul_adj2 (A : Mat 2 R) : A * adj2 A = smul (det2 A) one := by
  apply ext; intro i j
  rw [mul_apply, sumFin_two]
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp [adj2, det2, smul, one] <;> grind

/-- **2×2 Cayley–Hamilton 定理**：`A² + det(A)·I = tr(A)·A`（即 `A² − tr(A)A + det(A)I = 0`）。 -/
theorem cayley_hamilton2 (A : Mat 2 R) : A * A + smul (det2 A) one = smul (trace A) A := by
  apply ext; intro i j
  rw [add_apply, mul_apply, sumFin_two]
  show _ + det2 A * (if i = j then 1 else 0) = sumFin 2 (fun k => A k k) * A i j
  rw [sumFin_two]
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp [det2] <;> grind

/-- 3×3 行列式（Sarrus 公式）。 -/
def det3 (A : Mat 3 R) : R :=
  A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1)
    - A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0)
    + A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0)

/-- **`det Aᵀ = det A`**（3×3）。 -/
theorem det3_transpose (A : Mat 3 R) : det3 (transpose A) = det3 A := by
  simp only [det3, transpose]; grind

/-- `det Aᵀ = det A`（2×2）。 -/
theorem det2_transpose (A : Mat 2 R) : det2 (transpose A) = det2 A := by
  simp only [det2, transpose]; grind

/-! ## 3×3 行列式的乘法性：多線性＋交錯性 -/

/-- 以三個列向量 `u, v, w` 表示的 3×3 行列式（`det3 A = detRows (A 0) (A 1) (A 2)`）。 -/
def detRows (u v w : Fin 3 → R) : R :=
  u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) + u 2 * (v 0 * w 1 - v 1 * w 0)

theorem det3_eq_detRows (A : Mat 3 R) : det3 A = detRows (A 0) (A 1) (A 2) := rfl

/-- 三個列向量的線性組合 `a·x + b·y + c·z`。 -/
def lc3 (a b c : R) (x y z : Fin 3 → R) : Fin 3 → R := fun j => a * x j + b * y j + c * z j

/-- **多線性**（第一列）：把三個 2×2 子式當成常數，只剩一次式。 -/
theorem detRows_lc_left (a b c : R) (x y z v w : Fin 3 → R) :
    detRows (lc3 a b c x y z) v w = a * detRows x v w + b * detRows y v w + c * detRows z v w := by
  simp only [detRows, lc3]; grind

/-- **交錯性**：兩列相同 ⇒ 行列式為 0。 -/
theorem detRows_self_left (u w : Fin 3 → R) : detRows u u w = 0 := by
  unfold detRows; grind

theorem detRows_self_right (u v : Fin 3 → R) : detRows u v v = 0 := by
  unfold detRows; grind

theorem detRows_self_outer (u v : Fin 3 → R) : detRows u v u = 0 := by
  unfold detRows; grind

/-- 交換兩列變號。 -/
theorem detRows_swap_left (u v w : Fin 3 → R) : detRows v u w = -detRows u v w := by
  unfold detRows; grind

theorem detRows_swap_right (u v w : Fin 3 → R) : detRows u w v = -detRows u v w := by
  unfold detRows; grind

/-- **多線性**（第二列）：交換到第一列再換回來。 -/
theorem detRows_lc_mid (a b c : R) (u x y z w : Fin 3 → R) :
    detRows u (lc3 a b c x y z) w = a * detRows u x w + b * detRows u y w + c * detRows u z w := by
  simp only [detRows, lc3]; grind

/-- **多線性**（第三列）。 -/
theorem detRows_lc_right (a b c : R) (u v x y z : Fin 3 → R) :
    detRows u v (lc3 a b c x y z) = a * detRows u v x + b * detRows u v y + c * detRows u v z := by
  simp only [detRows, lc3]; grind

/-- `AB` 的第 `i` 列是 `B` 各列以 `A` 的第 `i` 列為係數的線性組合。 -/
theorem mul_row (A B : Mat 3 R) (i : Fin 3) : (A * B) i = lc3 (A i 0) (A i 1) (A i 2) (B 0) (B 1) (B 2) := by
  funext j
  rw [mul_apply, sumFin_three]; rfl

/-- **3×3 行列式乘法性**：`det(AB) = det A · det B`。
    v1.2 起直接展開（約 288 項）交給 `grind`；結構化的證法（多線性展開成 27 項、
    兩列相同的 21 項為 0）見上方的 `detRows` 引理，一般 `n` 的版本見 `Det`。 -/
theorem det3_mul (A B : Mat 3 R) : det3 (A * B) = det3 A * det3 B := by
  simp only [det3, mul_apply, sumFin_three]; grind

/-- **2×2 反矩陣**（域上）：`det A ≠ 0` ⇒ `A · (det A)⁻¹·adj(A) = I`。 -/
theorem mul_inv2 {F : Type} [Field F] (A : Mat 2 F) (h : det2 A ≠ 0) :
    A * smul (Field.inv (det2 A)) (adj2 A) = one := by
  rw [mul_smul, mul_adj2, smul_smul, mul_comm, Field.mul_inv_cancel _ h, one_smul]

/-- 2×2 Cramer：`ax + by = e`、`cx + dy = f`、`D = ad − bc ≠ 0` ⇒ `x = (ed − bf)/D`、`y = (af − ec)/D` 是解。 -/
theorem cramer2 {F : Type} [Field F] (a b c d e f : F) (h : a * d - b * c ≠ 0) :
    a * ((e * d - b * f) * Field.inv (a * d - b * c)) + b * ((a * f - e * c) * Field.inv (a * d - b * c)) = e ∧
    c * ((e * d - b * f) * Field.inv (a * d - b * c)) + d * ((a * f - e * c) * Field.inv (a * d - b * c)) = f := by
  have key : ∀ (p q X Y t : F), p * (X * t) + q * (Y * t) = (p * X + q * Y) * t := by
    intro p q X Y t; grind
  have h1 : a * (e * d - b * f) + b * (a * f - e * c) = e * (a * d - b * c) := by grind
  have h2 : c * (e * d - b * f) + d * (a * f - e * c) = f * (a * d - b * c) := by grind
  refine ⟨?_, ?_⟩
  · rw [key, h1, Ring.mul_assoc, Field.mul_inv_cancel _ h, Ring.mul_one]
  · rw [key, h2, Ring.mul_assoc, Field.mul_inv_cancel _ h, Ring.mul_one]

/-- 解唯一：`ax + by = e`、`cx + dy = f` ⇒ `x·D = ed − bf`、`y·D = af − ec`。 -/
theorem cramer2_unique {F : Type} [Field F] (a b c d e f x y : F)
    (h1 : a * x + b * y = e) (h2 : c * x + d * y = f) :
    x * (a * d - b * c) = e * d - b * f ∧ y * (a * d - b * c) = a * f - e * c := by
  subst h1 h2
  constructor <;> grind

end Matrix

end Minilib
