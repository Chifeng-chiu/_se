/-
# Minilib.Transpose

行列式的**轉置不變**與**沿行展開**（任意交換環）。**本層零公理**，只依賴 `Adjugate`。

- **行的多線性**（`det_updateCol`）：沿第 0 列展開，對 `n` 歸納（子式的對應行仍是同一個線性函數）。
- **相鄰兩行相同 ⇒ 0**（`det_eq_zero_of_adj_cols`）與**交換相鄰兩行變號**（`det_swapCols_adj`）：
  對 `n` 歸納，其餘項由歸納假設，第 `p`、`p + 1` 兩項相消或互換——不用「`2S = 0 ⇒ S = 0`」。
  再逐步把相同的兩行換到相鄰得到**任意兩行相同 ⇒ 0**（`det_eq_zero_of_cols_eq`）。
- **`det Aᵀ = det A`**（`det_transpose`）：`A ↦ det Aᵀ` 對 `A` 的列多線性且交錯，用 `DetMul` 的唯一性。
- 推論：交換任意兩行變號（`det_swapCols`）、**沿任意一行展開**（`det_laplace_col`）、
  **`adj A · A = det A · I`**（`adj_mul`）、域上**右反矩陣也是左反矩陣**（`mul_eq_one_comm`）。
-/

import Minilib.Adjugate
set_option autoImplicit false
namespace Minilib
namespace Matrix
open Ring CommRing
variable {R : Type} [CommRing R]

/-! ## 行的運算 -/

/-- 把第 `c` 行換成 `u`。 -/
def updateCol {n : Nat} (A : Mat n R) (c : Fin n) (u : Fin n → R) : Mat n R :=
  fun i k => if k = c then u i else A i k

/-- 交換第 `p`、`q` 行。 -/
def swapCols {n : Nat} (A : Mat n R) (p q : Fin n) : Mat n R :=
  fun i k => if k = p then A i q else if k = q then A i p else A i k

omit [CommRing R] in
theorem minor_updateCol_same {n : Nat} (A : Mat (n + 1) R) (c : Fin (n + 1)) (w : Fin (n + 1) → R) :
    minor (updateCol A c w) c = minor A c := by
  funext i m; unfold minor updateCol; simp [skip_ne]

omit [CommRing R] in
theorem minor_updateCol {n : Nat} (A : Mat (n + 2) R) {c k : Fin (n + 2)} (h : k ≠ c)
    (w : Fin (n + 2) → R) :
    minor (updateCol A c w) k = updateCol (minor A k) (unskip k c) (fun i => w i.succ) := by
  funext i m; unfold minor updateCol
  by_cases hm : m = unskip k c
  · subst hm; rw [skip_unskip (Ne.symm h)]; simp
  · have : skip k m ≠ c := fun e => hm (by rw [← e, unskip_skip])
    simp [this, hm]

/-- **行列式對每一行線性**（沿第 0 列展開，對 `n` 歸納）。 -/
theorem det_updateCol : ∀ (n : Nat) (A : Mat n R) (c : Fin n) (x : R) (u v : Fin n → R),
    det n (updateCol A c (fun i => x * u i + v i))
      = x * det n (updateCol A c u) + det n (updateCol A c v)
  | 0, _, c, _, _, _ => c.elim0
  | 1, A, c, x, u, v => by
    have hc : c = 0 := Fin.ext (by have := c.isLt; omega)
    subst hc
    show (0 : R) + npow (-1 : R) 0 * (updateCol A 0 _ 0 0 * 1)
      = x * ((0 : R) + npow (-1 : R) 0 * (updateCol A 0 _ 0 0 * 1)) + ((0 : R) + npow (-1 : R) 0 * (updateCol A 0 _ 0 0 * 1))
    unfold updateCol; simp; grind
  | m + 2, A, c, x, u, v => by
    show sumFin (m + 2) _ = x * sumFin (m + 2) _ + sumFin (m + 2) _
    rw [mul_sumFin, ← sumFin_add]
    apply sumFin_congr; intro k
    by_cases hk : k = c
    · subst hk
      simp only [minor_updateCol_same]
      show npow (-1 : R) k.val * ((if k = k then _ else _) * _)
        = x * (npow (-1 : R) k.val * ((if k = k then _ else _) * _))
          + npow (-1 : R) k.val * ((if k = k then _ else _) * _)
      simp only [ite_true]; grind
    · rw [minor_updateCol A hk, minor_updateCol A hk, minor_updateCol A hk]
      rw [show (fun i : Fin (m + 1) => x * u i.succ + v i.succ) = fun i => x * (fun i => u i.succ) i + (fun i => v i.succ) i
        from rfl, det_updateCol (m + 1)]
      show npow (-1 : R) k.val * ((if k = c then _ else A 0 k) * _)
        = x * (npow (-1 : R) k.val * ((if k = c then _ else A 0 k) * _))
          + npow (-1 : R) k.val * ((if k = c then _ else A 0 k) * _)
      rw [ite_eq_right hk, ite_eq_right hk, ite_eq_right hk]; grind

/-- 拆出兩項：`Σ t = t p + t q + Σ（其餘）`。 -/
theorem sumFin_split2 (n : Nat) (t : Fin (n + 2) → R) {p q : Fin (n + 2)} (h : p ≠ q) :
    sumFin (n + 2) t = t p + (t q + sumFin n (fun s => t (skip p (skip (unskip p q) s)))) := by
  rw [sumFin_skip (n + 1) p t, sumFin_skip n (unskip p q) (fun r => t (skip p r)),
    skip_unskip (Ne.symm h)]

theorem skip_skip_ne {n : Nat} (p q : Fin (n + 2)) (s : Fin n) : skip p (skip (unskip p q) s) ≠ q :=
  fun e => skip_ne (unskip p q) s (by have := congrArg (unskip p) e; rwa [unskip_skip] at this)

/-- 刪去 `k ∉ {p, p + 1}` 之後，相鄰的兩行仍相鄰。 -/
theorem unskip_adj {n : Nat} {p q k : Fin (n + 2)} (hpq : q.val = p.val + 1) (hkp : k ≠ p)
    (hkq : k ≠ q) : (unskip k q).val = (unskip k p).val + 1 := by
  have h1 : k.val ≠ p.val := fun e => hkp (Fin.ext e)
  have h2 : k.val ≠ q.val := fun e => hkq (Fin.ext e)
  rw [unskip_val, unskip_val]; split <;> split <;> omega

/-- **相鄰兩行相同 ⇒ 行列式為零**（對 `n` 歸納；第 `p`、`p + 1` 兩項相消）。 -/
theorem det_eq_zero_of_adj_cols : ∀ (n : Nat) (A : Mat n R) (p q : Fin n), q.val = p.val + 1 →
    (∀ i, A i p = A i q) → det n A = 0
  | 0, _, p, _, _, _ => p.elim0
  | 1, _, p, q, hpq, _ => absurd hpq (by have := q.isLt; omega)
  | m + 2, A, p, q, hpq, h => by
    have hne : p ≠ q := fun e => by rw [e] at hpq; omega
    have hrest : ∀ k, k ≠ p → k ≠ q → det (m + 1) (minor A k) = 0 := fun k hkp hkq =>
      det_eq_zero_of_adj_cols (m + 1) _ (unskip k p) (unskip k q) (unskip_adj hpq hkp hkq)
        (fun i => by
          show A i.succ (skip k (unskip k p)) = A i.succ (skip k (unskip k q))
          rw [skip_unskip (Ne.symm hkp), skip_unskip (Ne.symm hkq)]; exact h _)
    have hm : minor A p = minor A q := by
      funext i c; show A i.succ (skip p c) = A i.succ (skip q c)
      by_cases hc : c.val = p.val
      · have e1 : skip p c = q := Fin.ext (by rw [skip_val]; split <;> omega)
        have e2 : skip q c = p := Fin.ext (by rw [skip_val]; split <;> omega)
        rw [e1, e2, h]
      · congr 1; apply Fin.ext; rw [skip_val, skip_val]; split <;> split <;> omega
    have hs : npow (-1 : R) q.val = -npow (-1 : R) p.val := by rw [hpq, npow_neg_one_succ]
    show sumFin (m + 2) _ = 0
    rw [sumFin_split2 m _ hne]
    have hz : sumFin m (fun s => npow (-1 : R) (skip p (skip (unskip p q) s)).val
        * (A 0 (skip p (skip (unskip p q) s)) * det (m + 1) (minor A (skip p (skip (unskip p q) s))))) = 0 := by
      rw [← sumFin_zero m]; apply sumFin_congr; intro s
      rw [hrest _ (skip_ne _ _) (skip_skip_ne p q s)]; grind
    rw [hz, hm, hs, h 0]; grind

/-- **交換相鄰兩行，行列式變號**。 -/
theorem det_swapCols_adj : ∀ (n : Nat) (A : Mat n R) (p q : Fin n), q.val = p.val + 1 →
    det n (swapCols A p q) = -det n A
  | 0, _, p, _, _ => p.elim0
  | 1, _, p, q, hpq => absurd hpq (by have := q.isLt; omega)
  | m + 2, A, p, q, hpq => by
    have hne : p ≠ q := fun e => by rw [e] at hpq; omega
    have hpv : p.val ≠ q.val := by omega
    -- 其餘的子式：相鄰兩行交換
    have hmk : ∀ k, k ≠ p → k ≠ q →
        minor (swapCols A p q) k = swapCols (minor A k) (unskip k p) (unskip k q) := fun k hkp hkq => by
      have hu : unskip k q ≠ unskip k p := fun e => by
        have := unskip_adj hpq hkp hkq; rw [e] at this; omega
      funext i c; unfold minor swapCols
      by_cases h1 : c = unskip k p
      · subst h1; rw [skip_unskip (Ne.symm hkp)]; simp [skip_unskip (Ne.symm hkq)]
      · by_cases h2 : c = unskip k q
        · subst h2; rw [skip_unskip (Ne.symm hkq)]; simp [hne.symm, hu, skip_unskip (Ne.symm hkp)]
        · have e1 : skip k c ≠ p := fun e => h1 (by rw [← e, unskip_skip])
          have e2 : skip k c ≠ q := fun e => h2 (by rw [← e, unskip_skip])
          simp [e1, e2, h1, h2]
    have hrest : ∀ k, k ≠ p → k ≠ q →
        det (m + 1) (minor (swapCols A p q) k) = -det (m + 1) (minor A k) := fun k hkp hkq => by
      rw [hmk k hkp hkq]; exact det_swapCols_adj (m + 1) _ _ _ (unskip_adj hpq hkp hkq)
    -- 第 `p`、`q` 兩項互換
    have hmp : minor (swapCols A p q) p = minor A q := by
      funext i c; unfold minor swapCols
      have v1 := skip_val p c; have v2 := skip_val q c
      by_cases hc : c.val = p.val
      · have e1 : skip p c = q := Fin.ext (by rw [v1]; split <;> omega)
        have e2 : skip q c = p := Fin.ext (by rw [v2]; split <;> omega)
        rw [e1, e2, ite_eq_right hne.symm, ite_eq_left rfl]
      · have e2 : skip p c ≠ q := fun e => by
          have := congrArg Fin.val e; rw [v1] at this; split at this <;> omega
        have e3 : skip p c = skip q c := Fin.ext (by rw [v1, v2]; split <;> split <;> omega)
        rw [ite_eq_right (skip_ne p c), ite_eq_right e2, e3]
    have hmq : minor (swapCols A p q) q = minor A p := by
      funext i c; unfold minor swapCols
      have v1 := skip_val p c; have v2 := skip_val q c
      by_cases hc : c.val = p.val
      · have e1 : skip p c = q := Fin.ext (by rw [v1]; split <;> omega)
        have e2 : skip q c = p := Fin.ext (by rw [v2]; split <;> omega)
        rw [e1, e2, ite_eq_left rfl]
      · have e1 : skip q c ≠ p := fun e => by
          have := congrArg Fin.val e; rw [v2] at this; split at this <;> omega
        have e3 : skip q c = skip p c := Fin.ext (by rw [v1, v2]; split <;> split <;> omega)
        rw [ite_eq_right e1, ite_eq_right (skip_ne q c), e3]
    have hBp : swapCols A p q 0 p = A 0 q := by unfold swapCols; simp
    have hBq : swapCols A p q 0 q = A 0 p := by unfold swapCols; simp [hne.symm]
    have hs : npow (-1 : R) q.val = -npow (-1 : R) p.val := by rw [hpq, npow_neg_one_succ]
    show sumFin (m + 2) (fun j => npow (-1 : R) j.val * (swapCols A p q 0 j * det (m + 1) (minor (swapCols A p q) j)))
      = -sumFin (m + 2) (fun j => npow (-1 : R) j.val * (A 0 j * det (m + 1) (minor A j)))
    rw [sumFin_split2 m _ hne, sumFin_split2 m _ hne]
    have hz : sumFin m (fun s => npow (-1 : R) (skip p (skip (unskip p q) s)).val
        * (swapCols A p q 0 (skip p (skip (unskip p q) s))
          * det (m + 1) (minor (swapCols A p q) (skip p (skip (unskip p q) s)))))
        = -sumFin m (fun s => npow (-1 : R) (skip p (skip (unskip p q) s)).val
          * (A 0 (skip p (skip (unskip p q) s)) * det (m + 1) (minor A (skip p (skip (unskip p q) s))))) := by
      rw [neg_sumFin]; apply sumFin_congr; intro s
      have hk1 := skip_ne p (skip (unskip p q) s)
      have hk2 := skip_skip_ne p q s
      rw [hrest _ hk1 hk2]
      have : swapCols A p q 0 (skip p (skip (unskip p q) s)) = A 0 (skip p (skip (unskip p q) s)) := by
        unfold swapCols; simp [hk1, hk2]
      rw [this]; grind
    rw [hz, hmp, hmq, hBp, hBq, hs]; grind

/-- 兩行相同（`q = p + d + 1`）⇒ 0：把第 `q` 行與左邊相鄰的行交換，`d` 減一。 -/
theorem det_eq_zero_of_cols_lt (n : Nat) : ∀ (d : Nat) (A : Mat n R) (p q : Fin n),
    q.val = p.val + d + 1 → (∀ i, A i p = A i q) → det n A = 0
  | 0, A, p, q, hpq, h => det_eq_zero_of_adj_cols n A p q hpq h
  | d + 1, A, p, q, hpq, h => by
    let q' : Fin n := ⟨q.val - 1, by omega⟩
    have hq'q : q.val = q'.val + 1 := by show q.val = q.val - 1 + 1; omega
    have hpq' : p ≠ q' := fun e => by have := congrArg Fin.val e; simp [q'] at this; omega
    have hpq2 : p ≠ q := fun e => by rw [e] at hpq; omega
    have h0 := det_eq_zero_of_cols_lt n d (swapCols A q' q) p q' (by show q.val - 1 = _; omega)
      (fun i => by unfold swapCols; simp [hpq', hpq2, h])
    rw [det_swapCols_adj n A q' q hq'q] at h0; grind

/-- **兩行相同 ⇒ 行列式為零**。 -/
theorem det_eq_zero_of_cols_eq (n : Nat) (A : Mat n R) {p q : Fin n} (hpq : p ≠ q)
    (h : ∀ i, A i p = A i q) : det n A = 0 := by
  have hv : p.val ≠ q.val := fun e => hpq (Fin.ext e)
  rcases Nat.lt_or_gt_of_ne hv with hlt | hlt
  · exact det_eq_zero_of_cols_lt n (q.val - p.val - 1) A p q (by omega) h
  · exact det_eq_zero_of_cols_lt n (p.val - q.val - 1) A q p (by omega) (fun i => (h i).symm)

/-! ## 轉置不變 -/

omit [CommRing R] in
theorem transpose_updateRow {n : Nat} (A : Mat n R) (r : Fin n) (w : Fin n → R) :
    transpose (updateRow A r w) = updateCol (transpose A) r w := by
  funext i k; unfold transpose updateRow updateCol; split <;> rfl

theorem transpose_one {n : Nat} : transpose (one : Mat n R) = one := by
  funext i j; show (if j = i then (1 : R) else 0) = if i = j then 1 else 0
  by_cases h : i = j
  · subst h; rfl
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

/-- **`det Aᵀ = det A`**：`A ↦ det Aᵀ` 對 `A` 的列（`Aᵀ` 的行）多線性且交錯，由唯一性等於 `det A · det Iᵀ`。 -/
theorem det_transpose (n : Nat) (A : Mat n R) : det n (transpose A) = det n A := by
  have hlin : Multilinear (fun A : Mat n R => det n (transpose A)) := fun A r c u v => by
    show det n (transpose _) = c * det n (transpose _) + det n (transpose _)
    rw [transpose_updateRow, transpose_updateRow, transpose_updateRow]
    exact det_updateCol n _ r c u v
  have halt : Alternating (fun A : Mat n R => det n (transpose A)) := fun A p q hpq h =>
    det_eq_zero_of_cols_eq n _ hpq (fun i => congrFun h i)
  rw [eq_det_mul_one n _ hlin halt A]
  show _ * det n (transpose one) = _
  rw [transpose_one, det_one]; grind

/-- **交換兩行，行列式變號**（任意兩行）。 -/
theorem det_swapCols (n : Nat) (A : Mat n R) {p q : Fin n} (h : p ≠ q) :
    det n (swapCols A p q) = -det n A := by
  rw [← det_transpose n (swapCols A p q), ← det_transpose n A]
  rw [show transpose (swapCols A p q) = swapRows (transpose A) p q by
    funext i k; unfold transpose swapCols swapRows
    by_cases hp : i = p
    · subst hp; simp
    · by_cases hq : i = q <;> simp_all]
  exact det_swapRows n _ h

/-! ## 沿行展開與 `adj A · A` -/

/-- **沿第 `j` 行的 Laplace 展開**：`det A = Σᵢ (−1)^{i+j} Aᵢⱼ det(Mᵢⱼ)`。 -/
theorem det_laplace_col {n : Nat} (A : Mat (n + 1) R) (j : Fin (n + 1)) :
    det (n + 1) A = sumFin (n + 1)
      (fun i => npow (-1 : R) i.val * npow (-1 : R) j.val * (A i j * det n (minorRC A i j))) := by
  rw [← det_transpose, det_laplace_row (transpose A) j]
  apply sumFin_congr; intro i
  rw [show minorRC (transpose A) j i = transpose (minorRC A i j) from rfl, det_transpose]
  show _ * (A i j * _) = _; grind

theorem adj_transpose {n : Nat} (A : Mat (n + 1) R) : adj (transpose A) = transpose (adj A) := by
  funext i j
  show npow (-1 : R) j.val * npow (-1 : R) i.val * det n (minorRC (transpose A) j i)
    = npow (-1 : R) i.val * npow (-1 : R) j.val * det n (minorRC A i j)
  rw [show minorRC (transpose A) j i = transpose (minorRC A i j) from rfl, det_transpose]; grind

/-- **`adj A · A = det A · I`**（取轉置化成 `Aᵀ · adj Aᵀ`）。 -/
theorem adj_mul {n : Nat} (A : Mat (n + 1) R) : adj A * A = smul (det (n + 1) A) one := by
  have h := mul_adj (transpose A)
  rw [adj_transpose, ← transpose_mul, det_transpose] at h
  have := congrArg transpose h
  rw [transpose_transpose] at this
  rw [this]; funext i j
  show det (n + 1) A * (one : Mat (n + 1) R) j i = det (n + 1) A * (one : Mat (n + 1) R) i j
  rw [show (one : Mat (n + 1) R) j i = one i j from congrFun (congrFun (transpose_one (n := n + 1) (R := R)) i) j]

/-- 域上：**右反矩陣也是左反矩陣**（`AB = I ⇒ BA = I`）。 -/
theorem mul_eq_one_comm {F : Type} [Field F] {n : Nat} {A B : Mat (n + 1) F} (h : A * B = one) :
    B * A = one := by
  have hd : det (n + 1) A ≠ 0 := (exists_right_inv_iff A).mp ⟨B, h⟩
  -- `det A · B = adj A`
  have hB : smul (det (n + 1) A) B = adj A := by
    have := congrArg (adj A * ·) h
    simp only [← mul_assoc, adj_mul, smul_mul, Matrix.one_mul, Matrix.mul_one] at this
    exact this
  have h2 : smul (det (n + 1) A) (B * A) = smul (det (n + 1) A) one := by
    rw [← smul_mul, hB, adj_mul]
  have := congrArg (smul (Field.inv (det (n + 1) A))) h2
  rwa [smul_smul, smul_smul, CommRing.mul_comm (Field.inv _), Field.mul_inv_cancel _ hd,
    one_smul, one_smul] at this

end Matrix

end Minilib
