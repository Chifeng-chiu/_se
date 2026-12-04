/-
# Minilib.CayleyHamilton

**Cayley–Hamilton 定理**（一般 `n`，任意交換環）。**本層零公理**，只依賴 `Transpose` 與 `PowerSeries`。

- `(n + 1)×(n + 1)` 矩陣構成（非交換）環 `matRing`；環上的有限和 `rsum` 與**伸縮和** `telescope`。
- **特徵矩陣** `charMat A = tI − A`、**特徵多項式** `charPoly A = det(tI − A)`，係數環是形式冪級數環 `PS R`
  （`Poly` 沒有正規化、不是環，所以取 `PS R`）。
- **逐係數比較**（`adjCoeff_rec`）：把 `adj(tI − A) = Σ B_k tᵏ` 代入 `(tI − A)·adj(tI − A) = χ·I`（`Adjugate.mul_adj`），
  得 `B_{k−1} = A·B_k + c_k I`。
- **次數上界**：元素次數 `≤ 1` 的行列式次數 `≤ m`（`degLe_det`），所以 `χ` 次數 `≤ n + 1`、`k > n` 時 `B_k = 0`。
- **`cayley_hamilton`**：伸縮和 `Σ_{k ≤ N} c_k Aᵏ + A^{N+1} B_N = 0` 取 `N = n + 1` 即 `χ_A(A) = 0`。

刻意不做：`χ` 的首項係數為 1、`c₀ = (−1)ⁿ det A`、特徵值與特徵向量。
-/

import Minilib.Transpose
import Minilib.PowerSeries
set_option autoImplicit false
namespace Minilib
namespace Matrix
open Ring CommRing
variable {R : Type} [CommRing R]

/-! ## 矩陣環（非交換）與冪 -/

/-- 零矩陣。 -/
instance {n : Nat} : Zero (Mat n R) := ⟨fun _ _ => 0⟩
instance {n : Nat} : Neg (Mat n R) := ⟨fun A i j => -A i j⟩
instance {n : Nat} : One (Mat n R) := ⟨one⟩

/-- `(n + 1)×(n + 1)` 矩陣構成（非交換）環。 -/
instance matRing {n : Nat} : Ring (Mat (n + 1) R) where
  add_assoc _ _ _ := ext fun _ _ => Ring.add_assoc _ _ _
  add_comm := Matrix.add_comm
  add_zero _ := ext fun _ _ => Ring.add_zero _
  add_left_neg _ := ext fun _ _ => Ring.add_left_neg _
  mul_assoc := Matrix.mul_assoc
  one_mul := Matrix.one_mul
  mul_one := Matrix.mul_one
  left_distrib := Matrix.mul_add
  right_distrib := Matrix.add_mul
  zero_ne_one h := by
    have := congrFun (congrFun h 0) 0
    exact Ring.zero_ne_one (this.trans (show (one : Mat (n + 1) R) 0 0 = 1 from ite_eq_left rfl))

/-- 環上的有限和（`Binomial.sumRange` 需要交換環）。 -/
def rsum {M : Type} [Ring M] (f : Nat → M) : Nat → M
  | 0 => 0
  | N + 1 => rsum f N + f N

/-- **伸縮和**：`Bp k = A·B k + c k`、`Bp 0 = 0`、`Bp (k + 1) = B k` ⇒
    `Σ_{k ≤ N} Aᵏ c k + A^{N+1} B N = 0`。 -/
theorem telescope {M : Type} [Ring M] (A : M) (B Bp c : Nat → M) (h0 : Bp 0 = 0)
    (hs : ∀ k, Bp (k + 1) = B k) (h : ∀ k, Bp k = A * B k + c k) :
    ∀ N, rsum (fun k => npow A k * c k) (N + 1) + npow A (N + 1) * B N = 0
  | 0 => by
    show 0 + One.one * c 0 + One.one * A * B 0 = 0
    rw [show (One.one : M) = 1 from rfl, Ring.one_mul, Ring.one_mul, Ring.zero_add, Ring.add_comm, ← h, h0]
  | N + 1 => by
    have ih := telescope A B Bp c h0 hs h N
    show rsum _ (N + 1) + npow A (N + 1) * c (N + 1) + npow A (N + 1) * A * B (N + 1) = 0
    rw [Ring.mul_assoc, Ring.add_assoc, ← Ring.left_distrib, Ring.add_comm (c (N + 1)), ← h, hs]
    exact ih

/-! ## 特徵多項式 -/

/-- 特徵矩陣 `tI − A`（係數在冪級數環 `PS R`）。 -/
def charMat {n : Nat} (A : Mat n R) : Mat n (PS R) :=
  fun i j => (if i = j then PS.T else 0) + -PS.C (A i j)

/-- **特徵多項式** `χ_A(t) = det(tI − A)`；`charPoly A k` 是 `tᵏ` 的係數。 -/
def charPoly {n : Nat} (A : Mat n R) : PS R := det n (charMat A)

/-- 係數取在 `sumFin` 裡面。 -/
theorem PS_sumFin_apply : ∀ (n : Nat) (F : Fin n → PS R) (k : Nat),
    (sumFin n F) k = sumFin n (fun l => F l k)
  | 0, _, _ => rfl
  | n + 1, F, k => by
    show (sumFin n (fun l => F l.castSucc) + F (Fin.last n)) k = sumFin n (fun l => F l.castSucc k) + F (Fin.last n) k
    rw [PS.add_apply, PS_sumFin_apply n]

/-- `((tI − A)ᵢₗ · P)ₖ = [i = l] P_{k−1} − Aᵢₗ Pₖ`。 -/
theorem charMat_mul_apply {n : Nat} (A : Mat n R) (i l : Fin n) (P : PS R) (k : Nat) :
    (charMat A i l * P) k = (if i = l then (if k = 0 then 0 else P (k - 1)) else 0) + -(A i l * P k) := by
  show ((((if i = l then PS.T else 0) + -PS.C (A i l) : PS R)) * P) k = _
  rw [Ring.right_distrib, PS.add_apply, Ring.neg_mul, PS.neg_apply, PS.C_mul_apply]
  by_cases h : i = l
  · rw [ite_eq_left h, ite_eq_left h, PS.T_mul_apply]
  · rw [ite_eq_right h, ite_eq_right h, Ring.zero_mul]; rfl

/-- 伴隨矩陣 `adj(tI − A)` 的第 `k` 個係數矩陣 `B_k`。 -/
def adjCoeff {n : Nat} (A : Mat (n + 1) R) (k : Nat) : Mat (n + 1) R :=
  fun i j => adj (charMat A) i j k

/-- **逐係數比較** `(tI − A)·adj(tI − A) = χ·I`：`B_{k−1} = A·B_k + c_k I`（`B_{−1} = 0`）。 -/
theorem adjCoeff_rec {n : Nat} (A : Mat (n + 1) R) (k : Nat) :
    (if k = 0 then 0 else adjCoeff A (k - 1)) = A * adjCoeff A k + smul (charPoly A k) one := by
  apply ext; intro i j
  have h := congrFun (congrFun (congrFun (mul_adj (charMat A)) i) j) k
  rw [mul_apply, PS_sumFin_apply] at h
  simp only [charMat_mul_apply] at h
  rw [sumFin_add, sumFin_ite] at h
  have hr : (smul (det (n + 1) (charMat A)) one : Mat (n + 1) (PS R)) i j k
      = charPoly A k * (one : Mat (n + 1) R) i j := by
    show (charPoly A * (if i = j then 1 else 0)) k = _ * (if i = j then 1 else 0)
    by_cases hij : i = j
    · rw [ite_eq_left hij, ite_eq_left hij, Ring.mul_one]; grind
    · rw [ite_eq_right hij, ite_eq_right hij, Ring.mul_zero]; show (0 : R) = _; grind
  rw [hr] at h
  have hA : sumFin (n + 1) (fun l => -(A i l * adj (charMat A) l j k)) = -(A * adjCoeff A k) i j := by
    rw [mul_apply, neg_sumFin]; rfl
  rw [hA] at h
  show _ = (A * adjCoeff A k) i j + charPoly A k * (one : Mat (n + 1) R) i j
  by_cases hk : k = 0
  · rw [ite_eq_left hk] at h ⊢; show (0 : R) = _; grind
  · rw [ite_eq_right hk] at h ⊢; show adj (charMat A) i j (k - 1) = _; grind

/-! ## 次數上界 -/

theorem degLe_sumFin {d : Nat} : ∀ (n : Nat) (F : Fin n → PS R), (∀ l, PS.DegLe (F l) d) →
    PS.DegLe (sumFin n F) d
  | 0, _, _ => PS.DegLe.zero d
  | n + 1, _, h => (degLe_sumFin n _ (fun l => h l.castSucc)).add (h _)

theorem degLe_sign : ∀ j : Nat, PS.DegLe (npow (-1 : PS R) j) 0
  | 0 => PS.DegLe.C 1
  | j + 1 => by
    have := (degLe_sign j).mul (show PS.DegLe (-1 : PS R) 0 from (PS.DegLe.C 1).neg)
    exact this

/-- 各元素次數 `≤ 1` ⇒ `m×m` 行列式次數 `≤ m`。 -/
theorem degLe_det : ∀ (m : Nat) (M : Mat m (PS R)), (∀ i j, PS.DegLe (M i j) 1) →
    PS.DegLe (det m M) m
  | 0, _, _ => PS.DegLe.C 1
  | m + 1, M, h => degLe_sumFin _ _ fun j =>
      ((degLe_sign j.val).mul ((h 0 j).mul (degLe_det m (minor M j) fun a b => h _ _))).mono (by omega)

theorem degLe_charMat {n : Nat} (A : Mat n R) (i j : Fin n) : PS.DegLe (charMat A i j) 1 := by
  refine PS.DegLe.add ?_ ((PS.DegLe.C _).neg.mono (by omega))
  by_cases h : i = j
  · rw [ite_eq_left h]; exact PS.DegLe.T
  · rw [ite_eq_right h]; exact PS.DegLe.zero 1

/-- 特徵多項式的次數 `≤ n`。 -/
theorem degLe_charPoly {n : Nat} (A : Mat n R) : PS.DegLe (charPoly A) n :=
  degLe_det n _ (degLe_charMat A)

/-- `adj(tI − A)` 的次數 `≤ n`（`(n + 1)×(n + 1)`），所以 `k > n` 時 `B_k = 0`。 -/
theorem adjCoeff_eq_zero {n : Nat} (A : Mat (n + 1) R) {k : Nat} (hk : n < k) : adjCoeff A k = 0 := by
  apply ext; intro i j
  have := ((degLe_sign j.val).mul (degLe_sign i.val)).mul
    (degLe_det n (minorRC (charMat A) j i) fun a b => degLe_charMat A _ _)
  exact this k (by omega)

/-! ## Cayley–Hamilton -/

/-- 以 `c` 為係數的多項式在矩陣 `A` 的值 `Σ_{k<N} c_k Aᵏ`。 -/
def aeval {n : Nat} (c : Nat → R) (A : Mat (n + 1) R) (N : Nat) : Mat (n + 1) R :=
  rsum (fun k => smul (c k) (npow A k)) N

/-- **Cayley–Hamilton 定理**：`χ_A(A) = 0`（一般 `n`，任意交換環）。
    `χ_A` 的次數 `≤ n + 1`，所以 `aeval (charPoly A) A (n + 2)` 就是整個 `χ_A(A)`。 -/
theorem cayley_hamilton {n : Nat} (A : Mat (n + 1) R) : aeval (charPoly A) A (n + 2) = 0 := by
  have ht := telescope A (adjCoeff A) (fun k => if k = 0 then 0 else adjCoeff A (k - 1))
    (fun k => smul (charPoly A k) one) (ite_eq_left rfl)
    (fun k => by show (if k + 1 = 0 then _ else _) = _; rw [ite_eq_right (by omega)]; rfl)
    (adjCoeff_rec A) (n + 1)
  rw [adjCoeff_eq_zero A (by omega : n < n + 1), Ring.mul_zero, Ring.add_zero] at ht
  rw [show (fun k => npow A k * smul (charPoly A k) one) = fun k => smul (charPoly A k) (npow A k) from
    funext fun k => by rw [mul_smul]; congr 1; exact Matrix.mul_one _] at ht
  exact ht

end Matrix

end Minilib
