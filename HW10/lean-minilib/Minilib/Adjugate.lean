/-
# Minilib.Adjugate

一般行列式的**任意列 Laplace 展開**與**伴隨矩陣**（任意交換環）。**本層零公理**，只依賴 `DetMul`。

- `rowsUp i A`：把第 `i` 列移到最上面（其餘列保持順序）；多線性交錯的 `D` 滿足
  `D(rowsUp i A) = (−1)ⁱ D(A)`（`Multilinear.rowsUp_eq`，`i` 次交換）。
- **沿第 `i` 列展開**（`det_laplace_row`）：`det A = Σⱼ (−1)^{i+j} Aᵢⱼ det(Mᵢⱼ)`，
  `Mᵢⱼ = minorRC A i j` 刪去第 `i` 列、第 `j` 行。
- **伴隨矩陣** `adj A`（`adj A i j = (−1)^{i+j} det(Mⱼᵢ)`）與 **`A · adj A = det A · I`**（`mul_adj`）：
  `(A · adj A)ᵢₖ` 是「第 `k` 列換成第 `i` 列」的矩陣沿第 `k` 列的展開，`i ≠ k` 時兩列相同而為 0。
- 域上：**`det A ≠ 0` ⇔ `A` 有右反矩陣**（`exists_right_inv_iff`），反矩陣是 `(det A)⁻¹ adj A`。

沿行展開與 `adj A · A = det A · I` 在 `Transpose`（v1.13）。
-/

import Minilib.DetMul

set_option autoImplicit false

namespace Minilib

namespace Matrix

open Ring CommRing

variable {R : Type} [CommRing R]

/-! ## 把一列移到最上面 -/

/-- 第 `i` 列移到最上面，其餘列依原順序排在後面。 -/
def rowsUp {n : Nat} (i : Fin (n + 1)) (A : Mat (n + 1) R) : Mat (n + 1) R :=
  fun r => A (Fin.cases i (skip i) r)

theorem moveRow_eq_rowsUp {n : Nat} (j : Fin (n + 2)) : moveRow (R := R) j = rowsUp j one := rfl

/-- **`D(rowsUp i A) = (−1)ⁱ D(A)`**：`rowsUp (k + 1) A` 交換第 0、`k + 1` 列就是 `rowsUp k A`。 -/
theorem Multilinear.rowsUp_eq {n : Nat} {D : Mat (n + 1) R → R} (hD : Multilinear D)
    (hA : Alternating D) (A : Mat (n + 1) R) :
    ∀ (k : Nat) (hk : k < n + 1), D (rowsUp ⟨k, hk⟩ A) = npow (-1 : R) k * D A
  | 0, _ => by
    show D _ = One.one * _
    rw [show (One.one : R) = 1 from rfl, Ring.one_mul]; congr 1; funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => show A (skip 0 i) = A i.succ; congr 1
  | k + 1, hk => by
    have hsw : swapRows (rowsUp ⟨k + 1, hk⟩ A) 0 ⟨k + 1, hk⟩ = rowsUp ⟨k, by omega⟩ A := by
      funext i; unfold swapRows rowsUp
      by_cases h0 : i = 0
      · subst h0; simp; congr 1; apply Fin.ext; show (skip _ _).val = _; rw [skip_val]; simp
      · by_cases h1 : i = ⟨k + 1, hk⟩
        · subst h1; rw [ite_eq_right h0, ite_eq_left rfl]
          show A ⟨k + 1, hk⟩ = A (skip _ _); congr 1; apply Fin.ext; rw [skip_val]; simp
        · rw [ite_eq_right h0, ite_eq_right h1]
          obtain ⟨i', rfl⟩ : ∃ i', i = Fin.succ i' := ⟨i.pred h0, (Fin.succ_pred i h0).symm⟩
          show A (skip _ i') = A (skip _ i'); congr 1; apply Fin.ext; rw [skip_val, skip_val]
          have : i'.val ≠ k := fun e => h1 (Fin.ext (by simp [e]))
          simp only; split <;> split <;> omega
    have := hD.swap hA (rowsUp ⟨k + 1, hk⟩ A) (p := 0) (q := ⟨k + 1, hk⟩)
      (fun h => by have := congrArg Fin.val h; simp at this)
    rw [hsw, Multilinear.rowsUp_eq hD hA A k (by omega)] at this
    rw [npow_neg_one_succ]; grind

theorem npow_neg_one_mul_self (i : Nat) : npow (-1 : R) i * npow (-1 : R) i = 1 := by
  induction i with
  | zero => show (1 : R) * 1 = 1; grind
  | succ i ih => rw [npow_neg_one_succ]; grind

/-! ## 沿任意一列展開 -/

/-- 刪去第 `i` 列與第 `j` 行的子式。 -/
def minorRC {n : Nat} (A : Mat (n + 1) R) (i j : Fin (n + 1)) : Mat n R :=
  fun r c => A (skip i r) (skip j c)

theorem det_multilinear (n : Nat) : Multilinear (det (R := R) n) := det_update_row n

theorem det_alternating (n : Nat) : Alternating (det (R := R) n) := det_eq_zero_of_rows_eq n

/-- 第 `i` 列是 `eⱼ` 時：`det = (−1)^{i+j} det(Mᵢⱼ)`。 -/
theorem det_updateRow_one {n : Nat} (A : Mat (n + 1) R) (i j : Fin (n + 1)) :
    det (n + 1) (updateRow A i ((one : Mat (n + 1) R) j))
      = npow (-1 : R) i.val * npow (-1 : R) j.val * det n (minorRC A i j) := by
  have h := (det_multilinear (n + 1)).rowsUp_eq (det_alternating (n + 1))
    (updateRow A i ((one : Mat (n + 1) R) j)) i.val i.isLt
  -- 移上去之後第 0 列是 `eⱼ`，沿第 0 列展開只剩第 `j` 項
  have h0 : det (n + 1) (rowsUp i (updateRow A i ((one : Mat (n + 1) R) j)))
      = npow (-1 : R) j.val * det n (minorRC A i j) := by
    show sumFin (n + 1) (fun k => npow (-1 : R) k.val * (updateRow A i (one j) i k
      * det n (minor (rowsUp i (updateRow A i (one j))) k))) = _
    rw [updateRow_same]
    have hm : minor (rowsUp i (updateRow A i ((one : Mat (n + 1) R) j))) j = minorRC A i j := by
      funext r c; show updateRow A i _ (skip i r) _ = _; rw [updateRow_ne A (skip_ne i r)]; rfl
    rw [← hm, ← sumFin_ite (n + 1) j (fun k => npow (-1 : R) k.val
      * det n (minor (rowsUp i (updateRow A i ((one : Mat (n + 1) R) j))) k))]
    apply sumFin_congr; intro k
    show _ * ((if j = k then 1 else 0) * _) = _
    by_cases hk : j = k
    · subst hk; simp
    · rw [ite_eq_right hk, ite_eq_right hk]; grind
  rw [show (⟨i.val, i.isLt⟩ : Fin (n + 1)) = i from rfl, h0] at h
  have := npow_neg_one_mul_self (R := R) i.val
  grind

/-- **沿第 `i` 列的 Laplace 展開**：`det A = Σⱼ (−1)^{i+j} Aᵢⱼ det(Mᵢⱼ)`。 -/
theorem det_laplace_row {n : Nat} (A : Mat (n + 1) R) (i : Fin (n + 1)) :
    det (n + 1) A = sumFin (n + 1)
      (fun j => npow (-1 : R) i.val * npow (-1 : R) j.val * (A i j * det n (minorRC A i j))) := by
  have e : det (n + 1) A = det (n + 1)
      (updateRow A i (fun k => sumFin (n + 1) (fun j => A i j * (one : Mat (n + 1) R) j k))) := by
    rw [← row_eq_sum, updateRow_self]
  rw [e, (det_multilinear (n + 1)).sum A i (n + 1) (fun j => A i j) (fun j => (one : Mat (n + 1) R) j)]
  apply sumFin_congr; intro j
  rw [det_updateRow_one]; grind

/-! ## 伴隨矩陣 -/

/-- **伴隨矩陣**：`adj A i j = (−1)^{i+j} det(Mⱼᵢ)`（餘因子矩陣的轉置）。 -/
def adj {n : Nat} (A : Mat (n + 1) R) : Mat (n + 1) R :=
  fun i j => npow (-1 : R) j.val * npow (-1 : R) i.val * det n (minorRC A j i)

/-- **`A · adj A = det A · I`**。 -/
theorem mul_adj {n : Nat} (A : Mat (n + 1) R) : A * adj A = smul (det (n + 1) A) one := by
  apply ext; intro i k
  -- 第 `k` 列換成第 `i` 列，沿第 `k` 列展開
  have hL := det_laplace_row (updateRow A k (A i)) k
  have hm : ∀ j, minorRC (updateRow A k (A i)) k j = minorRC A k j := fun j => by
    funext r c; show updateRow A k _ (skip k r) _ = _; rw [updateRow_ne A (skip_ne k r)]; rfl
  simp only [hm, updateRow_same] at hL
  rw [mul_apply]
  show _ = det (n + 1) A * (if i = k then 1 else 0)
  have hsum : sumFin (n + 1) (fun j => A i j * adj A j k) = det (n + 1) (updateRow A k (A i)) := by
    rw [hL]; apply sumFin_congr; intro j; show A i j * (_ * _ * _) = _; grind
  rw [hsum]
  by_cases hik : i = k
  · subst hik; rw [updateRow_self, ite_eq_left rfl]; grind
  · rw [ite_eq_right hik, det_alternating (n + 1) _ i k hik
      (by rw [updateRow_ne A hik, updateRow_same])]; grind

/-! ## 域上的反矩陣 -/

/-- **`det A ≠ 0` ⇒ 右反矩陣**：`A · ((det A)⁻¹ adj A) = I`。 -/
theorem mul_inv {F : Type} [Field F] {n : Nat} (A : Mat (n + 1) F) (h : det (n + 1) A ≠ 0) :
    A * smul (Field.inv (det (n + 1) A)) (adj A) = one := by
  rw [mul_smul, mul_adj, smul_smul, mul_comm, Field.mul_inv_cancel _ h, one_smul]

/-- 有右反矩陣 ⇒ `det A · det B = 1`，所以 `det A ≠ 0`（任意交換環上 `det A` 是單位）。 -/
theorem det_mul_eq_one {n : Nat} {A B : Mat n R} (h : A * B = one) : det n A * det n B = 1 := by
  rw [← det_mul, h, det_one]

/-- **可逆 ⇔ 行列式非零**（域上，右反矩陣的形式）。 -/
theorem exists_right_inv_iff {F : Type} [Field F] {n : Nat} (A : Mat (n + 1) F) :
    (∃ B, A * B = one) ↔ det (n + 1) A ≠ 0 := by
  constructor
  · rintro ⟨B, hB⟩ h0
    have := det_mul_eq_one hB
    rw [h0, Ring.zero_mul] at this
    exact zero_ne_one this
  · intro h; exact ⟨_, mul_inv A h⟩

end Matrix

end Minilib
