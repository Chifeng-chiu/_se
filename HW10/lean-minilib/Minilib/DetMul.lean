/-
# Minilib.DetMul

一般行列式的**乘法性** `det(AB) = det A · det B`（任意交換環）。**本層零公理**，只依賴 `Det`。

- **多線性、交錯的函數**（`Multilinear`、`Alternating`）：對列線性、兩列相同就是 0。
  推論：交換兩列變號（`Multilinear.swap`）、列運算不變（`Multilinear.add_mul_row`）、
  把第 0 列的倍數加到其餘各列不變（`Multilinear.clear_rows`）。
- **唯一性**（`eq_det_mul_one`）：多線性交錯的 `D` 滿足 `D A = det A · D(I)`。對 `n` 歸納：
  第 0 列依標準基底展開；第 0 列為 `eⱼ` 時清掉第 `j` 行，剩下的是子式 `M₀ⱼ` 的多線性交錯函數
  （`multilinear_lift`、`alternating_lift`），在 `I` 處的值是置換矩陣
  `moveRow j` 的值 `(−1)ʲ D(I)`（`Multilinear.moveRow_eq`，用 `j` 次交換）。
- **乘法性**（`det_mul`）：`A ↦ det(AB)` 多線性且交錯，所以 `det(AB) = det A · det(IB)`。

刻意不做：用排列（`Fin n ≃ Fin n`）與符號函數的 Leibniz 公式（轉置不變見 `Transpose`）。
-/

import Minilib.Det
set_option autoImplicit false
namespace Minilib
namespace Matrix
open Ring CommRing
variable {R : Type} [CommRing R]

/-! ## 多線性、交錯的函數 -/

/-- `D` 對每一列都線性。 -/
def Multilinear {n : Nat} (D : Mat n R → R) : Prop :=
  ∀ (A : Mat n R) (r : Fin n) (c : R) (u v : Fin n → R),
    D (updateRow A r (fun k => c * u k + v k)) = c * D (updateRow A r u) + D (updateRow A r v)

/-- `D` 交錯：兩列相同就是 0。 -/
def Alternating {n : Nat} (D : Mat n R → R) : Prop :=
  ∀ (A : Mat n R) (p q : Fin n), p ≠ q → A p = A q → D A = 0

omit [CommRing R] in
theorem updateRow_self {n : Nat} (A : Mat n R) (r : Fin n) : updateRow A r (A r) = A := by
  funext i; unfold updateRow; by_cases h : i = r <;> simp [h]

omit [CommRing R] in
theorem updateRow_same {n : Nat} (A : Mat n R) (r : Fin n) (u : Fin n → R) : updateRow A r u r = u := by
  unfold updateRow; simp

omit [CommRing R] in
theorem updateRow_ne {n : Nat} (A : Mat n R) {r i : Fin n} (h : i ≠ r) (u : Fin n → R) :
    updateRow A r u i = A i := by
  unfold updateRow; simp [h]

theorem Multilinear.add {n : Nat} {D : Mat n R → R} (hD : Multilinear D) (A : Mat n R) (r : Fin n)
    (u v : Fin n → R) :
    D (updateRow A r (fun k => u k + v k)) = D (updateRow A r u) + D (updateRow A r v) := by
  have h := hD A r 1 u v; simp only [Ring.one_mul] at h; exact h

theorem Multilinear.zero {n : Nat} {D : Mat n R → R} (hD : Multilinear D) (A : Mat n R) (r : Fin n) :
    D (updateRow A r (fun _ => 0)) = 0 := by
  have h := hD.add A r (fun _ => 0) (fun _ => 0)
  simp only [Ring.add_zero] at h; grind

theorem Multilinear.smul {n : Nat} {D : Mat n R → R} (hD : Multilinear D) (A : Mat n R) (r : Fin n)
    (c : R) (u : Fin n → R) : D (updateRow A r (fun k => c * u k)) = c * D (updateRow A r u) := by
  have h := hD A r c u (fun _ => 0)
  simp only [Ring.add_zero] at h; rw [h, hD.zero]; grind

/-- 某列是 `Σⱼ cⱼ uⱼ` ⇒ `D` 是 `Σⱼ cⱼ D(…uⱼ…)`。 -/
theorem Multilinear.sum {n : Nat} {D : Mat n R → R} (hD : Multilinear D) (A : Mat n R) (r : Fin n) :
    ∀ (m : Nat) (c : Fin m → R) (u : Fin m → Fin n → R),
    D (updateRow A r (fun k => sumFin m (fun j => c j * u j k)))
      = sumFin m (fun j => c j * D (updateRow A r (u j)))
  | 0, _, _ => hD.zero A r
  | m + 1, c, u => by
    show D (updateRow A r (fun k => sumFin m (fun j => c j.castSucc * u j.castSucc k)
        + c (Fin.last m) * u (Fin.last m) k))
      = sumFin m (fun j => c j.castSucc * D (updateRow A r (u j.castSucc)))
        + c (Fin.last m) * D (updateRow A r (u (Fin.last m)))
    rw [hD.add A r (fun k => sumFin m (fun j => c j.castSucc * u j.castSucc k))
      (fun k => c (Fin.last m) * u (Fin.last m) k), hD.smul,
      Multilinear.sum hD A r m (fun j => c j.castSucc) (fun j => u j.castSucc)]

/-- 列運算：把第 `q` 列的 `c` 倍加到第 `p` 列，`D` 不變。 -/
theorem Multilinear.add_mul_row {n : Nat} {D : Mat n R → R} (hD : Multilinear D)
    (hA : Alternating D) (A : Mat n R) {p q : Fin n} (h : p ≠ q) (c : R) :
    D (updateRow A p (fun k => c * A q k + A p k)) = D A := by
  rw [hD, hA _ p q h (by rw [updateRow_same, updateRow_ne A (Ne.symm h)]), updateRow_self]; grind

/-- 交錯 ⇒ 交換兩列變號。 -/
theorem Multilinear.swap {n : Nat} {D : Mat n R → R} (hD : Multilinear D) (hA : Alternating D)
    (B : Mat n R) {p q : Fin n} (h : p ≠ q) : D (swapRows B p q) = -D B := by
  let E : (Fin n → R) → (Fin n → R) → R := fun w x => D (updateRow (updateRow B p w) q x)
  have hE : ∀ w, E w w = 0 := fun w => hA _ p q h (by
    rw [updateRow_same, updateRow_ne _ h, updateRow_same])
  have hl1 : ∀ w x y, E w (fun k => x k + y k) = E w x + E w y := fun w x y => hD.add _ q x y
  have hl2 : ∀ w x y, E (fun k => w k + x k) y = E w y + E x y := fun w x y => by
    show D _ = D _ + D _
    rw [updateRow_comm B h, updateRow_comm B h, updateRow_comm B h, hD.add]
  have hB : E (B p) (B q) = D B := by
    show D _ = _; rw [updateRow_self, updateRow_self]
  have hS : E (B q) (B p) = D (swapRows B p q) := by
    show D _ = _; congr 1; funext i; unfold updateRow swapRows
    by_cases hq : i = q
    · subst hq; simp [Ne.symm h]
    · by_cases hp : i = p <;> simp_all
  have := hE (fun k => B p k + B q k)
  rw [hl1, hl2, hl2, hE, hE, hB, hS] at this
  grind

/-! ## 展開第 0 列、清掉一行 -/

/-- 列向量依標準基底展開：`v = Σⱼ vⱼ eⱼ`。 -/
theorem row_eq_sum {n : Nat} (v : Fin n → R) :
    v = fun k => sumFin n (fun j => v j * (one : Mat n R) j k) := by
  funext k
  rw [← sumFin_ite n k v]
  apply sumFin_congr; intro j
  show _ = v j * (if j = k then 1 else 0)
  by_cases h : k = j
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]; grind

/-- 把第 0 列的倍數加到其餘各列（係數 `a i`，`a 0 = 0`），`D` 不變。 -/
theorem Multilinear.clear_rows {m : Nat} {D : Mat (m + 1) R → R} (hD : Multilinear D)
    (hA : Alternating D) (M : Mat (m + 1) R) (a : Fin (m + 1) → R) (ha : a 0 = 0) :
    D (fun i l => M i l + a i * M 0 l) = D M := by
  -- 前 `k` 列已加上：對 `k` 歸納
  let N : Nat → Mat (m + 1) R := fun k i l => if i.val < k then M i l + a i * M 0 l else M i l
  have hN0 : ∀ k l, N k 0 l = M 0 l := fun k l => by
    show (if (0 : Fin (m + 1)).val < k then _ else _) = _
    split
    · rw [ha]; grind
    · rfl
  have key : ∀ k, k ≤ m + 1 → D (N k) = D M := by
    intro k; induction k with
    | zero => intro _; congr 1
    | succ k ih =>
      intro hk
      rw [← ih (by omega)]
      by_cases hk0 : k = 0
      · subst hk0; congr 1; funext i l; show (if i.val < 1 then _ else _) = (if i.val < 0 then _ else _)
        by_cases hi : i.val < 1
        · have : i = 0 := Fin.ext (by show i.val = 0; omega)
          subst this; simp [ha]
        · simp [hi]
      · have hne : (⟨k, by omega⟩ : Fin (m + 1)) ≠ 0 := fun h => hk0 (congrArg Fin.val h)
        rw [← hD.add_mul_row hA (N k) hne (a ⟨k, by omega⟩)]
        congr 1; funext i l; unfold updateRow
        by_cases hi : i = ⟨k, by omega⟩
        · subst hi; rw [ite_eq_left rfl, hN0]
          show (if k < k + 1 then _ else _) = _ + (if k < k then _ else _)
          simp; grind
        · rw [ite_eq_right hi]
          have hv : i.val ≠ k := fun h => hi (Fin.ext h)
          show (if i.val < k + 1 then _ else _) = (if i.val < k then _ else _)
          by_cases h : i.val < k
          · simp [h, show i.val < k + 1 by omega]
          · simp [h, show ¬ i.val < k + 1 by omega]
  calc D (fun i l => M i l + a i * M 0 l) = D (N (m + 1)) := by
        congr 1; funext i l; show _ = if i.val < m + 1 then _ else _; simp [i.isLt]
    _ = D M := key _ (Nat.le_refl _)

/-! ## 子式的嵌回與置換矩陣 -/

theorem skip_unskip {n : Nat} {j l : Fin (n + 2)} (h : l ≠ j) : skip j (unskip j l) = l := by
  have hv : l.val ≠ j.val := fun e => h (Fin.ext e)
  apply Fin.ext; rw [skip_val, unskip_val]
  repeat' split
  all_goals omega

/-- 把長度 `n + 1` 的列向量嵌回長度 `n + 2`：第 `j` 個分量填 0。 -/
def liftRow {n : Nat} (j : Fin (n + 2)) (v : Fin (n + 1) → R) : Fin (n + 2) → R :=
  fun l => if l = j then 0 else v (unskip j l)

/-- 第 0 列是 `e`、其餘各列是 `N i` 的矩陣。 -/
def consRow {n : Nat} (e : Fin (n + 1) → R) (N : Fin n → Fin (n + 1) → R) : Mat (n + 1) R :=
  fun i => Fin.cases e N i

omit [CommRing R] in
theorem consRow_updateRow {n : Nat} (e : Fin (n + 1) → R) (N : Fin n → Fin (n + 1) → R)
    (r : Fin n) (w : Fin (n + 1) → R) :
    consRow e (fun i => if i = r then w else N i) = updateRow (consRow e N) r.succ w := by
  funext i; unfold consRow updateRow
  cases i using Fin.cases with
  | zero => simp [(Fin.succ_ne_zero r).symm]
  | succ i => simp [Fin.succ_inj]

/-- `G N = D(eⱼ; 嵌回的 N)` 仍是多線性、交錯的。 -/
theorem multilinear_lift {n : Nat} {D : Mat (n + 2) R → R} (hD : Multilinear D) (j : Fin (n + 2)) :
    Multilinear (fun N : Mat (n + 1) R => D (consRow ((one : Mat (n + 2) R) j) (fun i => liftRow j (N i)))) := by
  intro A r c u v
  show D (consRow _ (fun i => liftRow j (if i = r then _ else A i))) = c * D (consRow _ (fun i => liftRow j (if i = r then _ else A i)))
    + D (consRow _ (fun i => liftRow j (if i = r then _ else A i)))
  have e : ∀ w : Fin (n + 1) → R, (fun i => liftRow j (if i = r then w else A i))
      = fun i => if i = r then liftRow j w else liftRow j (A i) := fun w => by
    funext i; by_cases h : i = r <;> simp [h]
  rw [e, e, e, consRow_updateRow, consRow_updateRow, consRow_updateRow]
  have hl : liftRow j (fun k => c * u k + v k) = fun l => c * liftRow j u l + liftRow j v l := by
    funext l; unfold liftRow; split <;> grind
  rw [hl]; exact hD _ _ c _ _

theorem alternating_lift {n : Nat} {D : Mat (n + 2) R → R} (hA : Alternating D) (j : Fin (n + 2)) :
    Alternating (fun N : Mat (n + 1) R => D (consRow ((one : Mat (n + 2) R) j) (fun i => liftRow j (N i)))) :=
  fun N p q h e => hA _ p.succ q.succ (fun h' => h (Fin.succ_inj.mp h')) (by
    show consRow _ _ p.succ = consRow _ _ q.succ; simp [consRow, e])

/-- 置換矩陣：第 0 列是 `eⱼ`，第 `i + 1` 列是 `e_{skip j i}`（把第 `j` 列移到最上面）。 -/
def moveRow {n : Nat} (j : Fin (n + 2)) : Mat (n + 2) R :=
  fun i => (one : Mat (n + 2) R) (Fin.cases j (skip j) i)

/-- **`D(moveRow j) = (−1)ʲ D(I)`**：`moveRow (k + 1)` 交換第 0、`k + 1` 列就是 `moveRow k`。 -/
theorem Multilinear.moveRow_eq {n : Nat} {D : Mat (n + 2) R → R} (hD : Multilinear D) (hA : Alternating D) :
    ∀ (k : Nat) (hk : k < n + 2), D (Matrix.moveRow ⟨k, hk⟩) = npow (-1 : R) k * D one
  | 0, _ => by
    show D _ = One.one * _
    rw [show (One.one : R) = 1 from rfl, Ring.one_mul]; congr 1; funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => show one (skip 0 i) = one i.succ; congr 1
  | k + 1, hk => by
    have hsw : swapRows (Matrix.moveRow (R := R) ⟨k + 1, hk⟩) 0 ⟨k + 1, hk⟩ = Matrix.moveRow ⟨k, by omega⟩ := by
      funext i; unfold swapRows Matrix.moveRow
      by_cases h0 : i = 0
      · subst h0; simp; congr 1; apply Fin.ext; show (skip _ _).val = _; rw [skip_val]; simp
      · by_cases h1 : i = ⟨k + 1, hk⟩
        · subst h1; rw [ite_eq_right h0, ite_eq_left rfl]
          show one ⟨k + 1, hk⟩ = one (skip _ _); congr 1; apply Fin.ext; rw [skip_val]; simp
        · rw [ite_eq_right h0, ite_eq_right h1]
          obtain ⟨i', rfl⟩ : ∃ i', i = Fin.succ i' := ⟨i.pred h0, (Fin.succ_pred i h0).symm⟩
          show one (skip _ i') = one (skip _ i'); congr 1; apply Fin.ext; rw [skip_val, skip_val]
          have : i'.val ≠ k := fun e => h1 (Fin.ext (by simp [e]))
          simp only; split <;> split <;> omega
    have := hD.swap hA (Matrix.moveRow (R := R) ⟨k + 1, hk⟩) (p := 0) (q := ⟨k + 1, hk⟩)
      (fun h => by have := congrArg Fin.val h; simp at this)
    rw [hsw, Multilinear.moveRow_eq hD hA k (by omega)] at this
    rw [npow_neg_one_succ]; grind

/-! ## 唯一性與乘法性 -/

/-- **多線性交錯函數由 `D(I)` 決定**：`D A = det A · D(I)`。對 `n` 歸納：把第 0 列依標準基底展開，
    第 0 列為 `eⱼ` 時用列運算清掉第 `j` 行，剩下的是子式 `M₀ⱼ` 的多線性交錯函數（歸納假設），
    其值在 `I` 處是 `D(moveRow j) = (−1)ʲ D(I)`。 -/
theorem eq_det_mul_one : ∀ (n : Nat) (D : Mat n R → R), Multilinear D → Alternating D →
    ∀ A : Mat n R, D A = det n A * D one
  | 0, D, _, _, A => by
    have : A = one := funext fun i => i.elim0
    subst this; show D one = 1 * D one; grind
  | 1, D, hD, _, A => by
    have hA1 : A = updateRow one 0 (fun k => A 0 0 * (one : Mat 1 R) 0 k) := by
      funext i k
      have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
      have hk : k = 0 := Fin.ext (by have := k.isLt; omega)
      subst hi hk; unfold updateRow one; simp
    rw [hA1, hD.smul, updateRow_self]
    show _ = ((0 : R) + npow (-1 : R) 0 * (updateRow one 0 _ 0 0 * 1)) * _
    unfold updateRow one; simp [npow_neg_one_zero]
  | m + 2, D, hD, hA, A => by
    -- 第 0 列依標準基底展開
    have h1 : D A = sumFin (m + 2) (fun j => A 0 j * D (updateRow A 0 ((one : Mat (m + 2) R) j))) := by
      rw [← hD.sum A 0 (m + 2) (fun j => A 0 j) (fun j => (one : Mat (m + 2) R) j), ← row_eq_sum,
        updateRow_self]
    -- 第 0 列是 `eⱼ`：清掉第 `j` 行，剩下子式
    have h2 : ∀ j, D (updateRow A 0 ((one : Mat (m + 2) R) j))
        = npow (-1 : R) j.val * det (m + 1) (minor A j) * D one := fun j => by
      have hT : D (updateRow A 0 ((one : Mat (m + 2) R) j))
          = D (consRow ((one : Mat (m + 2) R) j) (fun i => liftRow j (minor A j i))) := by
        rw [← hD.clear_rows hA (updateRow A 0 ((one : Mat (m + 2) R) j))
          (fun i => if i = 0 then 0 else -A i j) (by simp)]
        congr 1; funext i l
        cases i using Fin.cases with
        | zero => unfold updateRow consRow; simp
        | succ i =>
          rw [updateRow_ne A (Fin.succ_ne_zero i), updateRow_same]
          show A i.succ l + (if i.succ = 0 then 0 else -A i.succ j) * (if j = l then 1 else 0)
            = liftRow j (minor A j i) l
          unfold liftRow minor
          by_cases hl : l = j
          · subst hl; simp [Fin.succ_ne_zero]; grind
          · simp [hl, Ne.symm hl, Fin.succ_ne_zero, skip_unskip hl]
      have hG := eq_det_mul_one (m + 1) _ (multilinear_lift hD j) (alternating_lift hA j) (minor A j)
      have hP : consRow ((one : Mat (m + 2) R) j) (fun i => liftRow j ((one : Mat (m + 1) R) i))
          = Matrix.moveRow j := by
        funext i l
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          show liftRow j ((one : Mat (m + 1) R) i) l = (if skip j i = l then 1 else 0)
          unfold liftRow one
          by_cases hl : l = j
          · subst hl; simp [skip_ne]
          · rw [ite_eq_right hl]
            by_cases h : skip j i = l
            · subst h; simp [unskip_skip]
            · rw [ite_eq_right h, ite_eq_right]; intro e; exact h (by rw [e, skip_unskip hl])
      rw [hT, hG, hP, hD.moveRow_eq hA j.val j.isLt]; grind
    rw [h1]; show _ = sumFin (m + 2) _ * D one
    rw [sumFin_mul]; apply sumFin_congr; intro j; rw [h2]; grind

/-- 列向量乘矩陣：`(vB)ₖ = Σₗ vₗ Bₗₖ`。 -/
theorem mul_row_eq {n : Nat} (A B : Mat n R) (i : Fin n) :
    (A * B) i = fun k => sumFin n (fun l => A i l * B l k) := rfl

/-- **行列式乘法性** `det(AB) = det A · det B`（一般 `n`，任意交換環）。
    `A ↦ det(AB)` 對 `A` 的列多線性且交錯，所以等於 `det A · det(IB)`。 -/
theorem det_mul (n : Nat) (A B : Mat n R) : det n (A * B) = det n A * det n B := by
  have hupd : ∀ (A : Mat n R) (r : Fin n) (w : Fin n → R),
      updateRow A r w * B = updateRow (A * B) r (fun k => sumFin n (fun l => w l * B l k)) :=
    fun A r w => by
      funext i k
      show sumFin n (fun l => updateRow A r w i l * B l k) = updateRow (A * B) r _ i k
      unfold updateRow
      by_cases h : i = r
      · subst h; simp only [↓reduceIte]
      · simp only [h, ↓reduceIte]; rfl
  have hlin : Multilinear (fun A : Mat n R => det n (A * B)) := fun A r c u v => by
    show det n (_ * B) = c * det n (_ * B) + det n (_ * B)
    rw [hupd, hupd, hupd, ← det_update_row]
    congr 2; funext k
    rw [show (fun l => (c * u l + v l) * B l k) = fun l => c * (u l * B l k) + v l * B l k from
      funext fun l => by grind, sumFin_add, ← mul_sumFin]
  have halt : Alternating (fun A : Mat n R => det n (A * B)) := fun A p q h e =>
    det_eq_zero_of_rows_eq n _ p q h (by rw [mul_row_eq, mul_row_eq, e])
  rw [eq_det_mul_one n _ hlin halt A]
  show _ * det n (one * B) = _
  rw [one_mul]

end Matrix

end Minilib
