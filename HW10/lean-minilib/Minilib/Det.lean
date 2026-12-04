/-
# Minilib.Det

一般 `n×n` 行列式（任意交換環）。**本層零公理**。

- 定義（`det`）：沿第一列的 **Laplace 展開** `det A = Σⱼ (−1)ʲ A₀ⱼ det(M₀ⱼ)`，
  子式 `M₀ⱼ` 刪去第 0 列與第 `j` 行（`skip` 跳過第 `j` 行）。
- **每一列都線性**（`det_update_row`）：把第 `r` 列換成 `c·u + v`，行列式是 `c·det(…u…) + det(…v…)`；
  推論：有一列為零 ⇒ 行列式為零。
- **下三角矩陣的行列式是對角線乘積**（`det_lower_triangular`），因此 `det I = 1`。
- 第一行為零 ⇒ 0（`det_first_col_zero`）、**上三角矩陣**同樣是對角線乘積（`det_upper_triangular`）、
  某列乘 `c` ⇒ 行列式乘 `c`（`det_scale_row`）。
- **交錯性**（v1.8）：**兩列相同 ⇒ 0**（`det_eq_zero_of_rows_eq`）、**交換兩列變號**（`det_swapRows`）、
  把某列的倍數加到另一列不變（`det_add_mul_row`）。關鍵是前兩列相同的情形（`det_eq_zero_of_row01`）：
  沿第 0、1 列展開兩次成雙重和 `Σⱼ Σₗ F j l`，`F` 反對稱且對角線為零，用配對消去
  （`sumFin_sumFin_antisymm`）而不是「`2S = 0 ⇒ S = 0`」，所以在特徵 2 的環上也成立。
- `det(AB) = det A · det B`（一般 `n`）在 `DetMul`（v1.9）。轉置不變在 `Transpose`（v1.13）。
- 與小維度公式一致：`det 2 A = det2 A`、`det 3 A = det3 A`。
-/

import Minilib.Matrix

set_option autoImplicit false

namespace Minilib

namespace Matrix

open Ring CommRing

variable {R : Type} [CommRing R]

/-! ## 由第一項拆開的和與積 -/

/-- 由第一項拆開：`Σ_{j : Fin (n+1)} f j = f 0 + Σ_{j : Fin n} f (j + 1)`。 -/
theorem sumFin_succ (n : Nat) (f : Fin (n + 1) → R) :
    sumFin (n + 1) f = f 0 + sumFin n (fun j => f j.succ) := by
  induction n with
  | zero => show (0 : R) + f _ = f 0 + 0; rw [zero_add, add_zero]; rfl
  | succ n ih =>
    show sumFin (n + 1) (fun i => f i.castSucc) + f (Fin.last (n + 1))
      = f 0 + (sumFin n (fun j => f j.succ.castSucc) + f (Fin.last n).succ)
    rw [ih (fun i => f i.castSucc)]
    rw [add_assoc]; rfl

/-- `Π_{i : Fin n} f i`（由第一項遞迴）。 -/
def prodFin : (n : Nat) → (Fin n → R) → R
  | 0, _ => 1
  | n + 1, f => f 0 * prodFin n (fun i => f i.succ)

/-! ## 定義 -/

/-- 跳過第 `j` 行的編號：`k < j` 時是 `k`，否則是 `k + 1`（Mathlib 的 `Fin.succAbove`）。 -/
def skip {n : Nat} (j : Fin (n + 1)) (k : Fin n) : Fin (n + 1) :=
  if k.val < j.val then k.castSucc else k.succ

/-- 刪去第 0 列與第 `j` 行的子式。 -/
def minor {n : Nat} (A : Mat (n + 1) R) (j : Fin (n + 1)) : Mat n R :=
  fun i k => A i.succ (skip j k)

/-- **行列式**：沿第一列 Laplace 展開。 -/
def det : (n : Nat) → Mat n R → R
  | 0, _ => 1
  | n + 1, A => sumFin (n + 1) (fun j => npow (-1 : R) j.val * (A 0 j * det n (minor A j)))

/-- 把第 `r` 列換成 `u`。 -/
def updateRow {n : Nat} (A : Mat n R) (r : Fin n) (u : Fin n → R) : Mat n R :=
  fun i => if i = r then u else A i

/-! ## 每一列都線性 -/

/-- **行列式對每一列線性**：`det(…, c·u + v, …) = c·det(…, u, …) + det(…, v, …)`。 -/
theorem det_update_row : ∀ (n : Nat) (A : Mat n R) (r : Fin n) (c : R) (u v : Fin n → R),
    det n (updateRow A r (fun k => c * u k + v k))
      = c * det n (updateRow A r u) + det n (updateRow A r v)
  | 0, _, r, _, _, _ => r.elim0
  | n + 1, A, r, c, u, v => by
    show sumFin (n + 1) _ = c * sumFin (n + 1) _ + sumFin (n + 1) _
    rw [mul_sumFin, ← sumFin_add]
    apply sumFin_congr
    intro j
    cases r using Fin.cases with
    | zero =>
      -- 改第 0 列：子式不變
      have hm : ∀ w : Fin (n + 1) → R, minor (updateRow A 0 w) j = minor A j := fun w => by
        funext i k
        show (if i.succ = 0 then w else A i.succ) (skip j k) = A i.succ (skip j k)
        rw [ite_eq_right (Fin.succ_ne_zero i)]
      show npow (-1 : R) j.val * ((if (0 : Fin (n + 1)) = 0 then _ else A 0) j * det n (minor _ j))
        = c * (npow (-1 : R) j.val * ((if (0 : Fin (n + 1)) = 0 then u else A 0) j * det n (minor _ j)))
          + npow (-1 : R) j.val * ((if (0 : Fin (n + 1)) = 0 then v else A 0) j * det n (minor _ j))
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, hm, hm, hm]
      grind
    | succ r =>
      -- 改第 `r + 1` 列：第 0 列不變，子式改第 `r` 列
      have h0 : ∀ w : Fin (n + 1) → R, updateRow A r.succ w 0 = A 0 := fun w => by
        show (if (0 : Fin (n + 1)) = r.succ then w else A 0) = A 0
        rw [ite_eq_right (Fin.succ_ne_zero r).symm]
      have hm : ∀ w : Fin (n + 1) → R,
          minor (updateRow A r.succ w) j = updateRow (minor A j) r (fun k => w (skip j k)) := by
        intro w; funext i k
        show (if i.succ = r.succ then w else A i.succ) (skip j k)
          = (if i = r then fun k => w (skip j k) else fun k => A i.succ (skip j k)) k
        by_cases h : i = r
        · rw [ite_eq_left (by rw [h]), ite_eq_left h]
        · rw [ite_eq_right (fun h' => h (Fin.succ_inj.mp h')), ite_eq_right h]
      show npow (-1 : R) j.val * (updateRow A r.succ _ 0 j * det n (minor (updateRow A r.succ _) j))
        = c * (npow (-1 : R) j.val * (updateRow A r.succ u 0 j * det n (minor (updateRow A r.succ u) j)))
          + npow (-1 : R) j.val * (updateRow A r.succ v 0 j * det n (minor (updateRow A r.succ v) j))
      rw [h0, h0, h0, hm, hm, hm,
        det_update_row n (minor A j) r c (fun k => u (skip j k)) (fun k => v (skip j k))]
      grind

/-- **有一列為零 ⇒ 行列式為零**。 -/
theorem det_zero_row (n : Nat) (A : Mat n R) (r : Fin n) : det n (updateRow A r (fun _ => 0)) = 0 := by
  have h := det_update_row n A r 1 (fun _ => 0) (fun _ => 0)
  have e : (fun k : Fin n => (1 : R) * (fun _ => (0 : R)) k + (fun _ => (0 : R)) k) = fun _ => 0 := by
    funext k; show (1 : R) * 0 + 0 = 0; rw [mul_zero, add_zero]
  rw [e] at h
  grind

/-! ## 三角矩陣 -/

/-- **下三角矩陣的行列式是對角線的乘積**。 -/
theorem det_lower_triangular : ∀ (n : Nat) (A : Mat n R),
    (∀ i j : Fin n, i.val < j.val → A i j = 0) → det n A = prodFin n (fun i => A i i)
  | 0, _, _ => rfl
  | n + 1, A, h => by
    show sumFin (n + 1) _ = A 0 0 * prodFin n (fun i => A i.succ i.succ)
    rw [sumFin_succ]
    have hz : sumFin n (fun j => npow (-1 : R) j.succ.val * (A 0 j.succ * det n (minor A j.succ))) = 0 := by
      rw [← sumFin_zero n]
      apply sumFin_congr
      intro j
      rw [h 0 j.succ (Nat.succ_pos _), zero_mul, mul_zero]
    rw [hz, add_zero]
    show (1 : R) * (A 0 0 * det n (minor A 0)) = _
    rw [Ring.one_mul]
    -- 子式 `M₀₀` 是右下角，仍是下三角
    have hm : minor A 0 = fun i k => A i.succ k.succ := by
      funext i k
      show A i.succ (skip 0 k) = A i.succ k.succ
      unfold skip
      rw [ite_eq_right (show ¬ (k.val < (0 : Fin (n + 1)).val) from Nat.not_lt_zero _)]
    rw [hm, det_lower_triangular n _ (fun i j hij => h i.succ j.succ (Nat.succ_lt_succ hij))]

theorem prodFin_one (n : Nat) : prodFin n (fun _ => (1 : R)) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => show (1 : R) * prodFin n (fun _ => 1) = 1; rw [ih, Ring.one_mul]

/-- **`det I = 1`**。 -/
theorem det_one (n : Nat) : det n (one : Mat n R) = 1 := by
  rw [det_lower_triangular n one (fun i j hij => ite_eq_right (fun h => by
    rw [h] at hij; exact Nat.lt_irrefl _ hij))]
  rw [← prodFin_one n]
  congr 1; funext i; exact ite_eq_left rfl

/-! ## 與小維度公式一致 -/

theorem npow_neg_one_zero : npow (-1 : R) 0 = 1 := rfl

theorem npow_neg_one_one : npow (-1 : R) 1 = -1 := by
  show (1 : R) * (-1) = -1; grind

theorem npow_neg_one_two : npow (-1 : R) 2 = 1 := by
  show (1 : R) * (-1) * (-1) = 1; grind

theorem det_two (A : Mat 2 R) : det 2 A = det2 A := by
  show sumFin 2 _ = A 0 0 * A 1 1 - A 0 1 * A 1 0
  rw [sumFin_two]
  show npow (-1 : R) 0 * (A 0 0 * (0 + npow (-1 : R) 0 * (A 1 (skip 0 0) * 1)))
    + npow (-1 : R) 1 * (A 0 1 * (0 + npow (-1 : R) 0 * (A 1 (skip 1 0) * 1))) = _
  have h1 : skip (0 : Fin 2) 0 = 1 := rfl
  have h2 : skip (1 : Fin 2) 0 = 0 := rfl
  rw [h1, h2, npow_neg_one_zero, npow_neg_one_one]
  grind

/-! ## 第一行為零、上三角、列的縮放 -/

/-- **第一行（第 0 行）全為零 ⇒ 行列式為零**。 -/
theorem det_first_col_zero : ∀ (n : Nat) (A : Mat (n + 1) R), (∀ i, A i 0 = 0) → det (n + 1) A = 0
  | 0, A, h => by
    show (0 : R) + npow (-1 : R) 0 * (A 0 0 * 1) = 0
    rw [h 0, zero_mul, mul_zero, add_zero]
  | n + 1, A, h => by
    show sumFin (n + 2) _ = 0
    rw [sumFin_succ, h 0, zero_mul, mul_zero, zero_add, ← sumFin_zero (n + 1)]
    apply sumFin_congr
    intro j
    -- 子式 `M₀,ⱼ₊₁` 的第一行仍是 `A` 的第一行（去掉第 0 列），全為零
    rw [det_first_col_zero n (minor A j.succ) (fun i => by
      show A i.succ (skip j.succ 0) = 0
      unfold skip
      rw [ite_eq_left (show (0 : Fin (n + 1)).val < j.succ.val from Nat.succ_pos _)]
      exact h _), mul_zero, mul_zero]

/-- **上三角矩陣的行列式是對角線的乘積**。 -/
theorem det_upper_triangular : ∀ (n : Nat) (A : Mat n R),
    (∀ i j : Fin n, j.val < i.val → A i j = 0) → det n A = prodFin n (fun i => A i i)
  | 0, _, _ => rfl
  | n + 1, A, h => by
    show sumFin (n + 1) _ = A 0 0 * prodFin n (fun i => A i.succ i.succ)
    rw [sumFin_succ]
    have hm : minor A 0 = fun i k => A i.succ k.succ := by
      funext i k
      show A i.succ (skip 0 k) = A i.succ k.succ
      unfold skip
      rw [ite_eq_right (show ¬ (k.val < (0 : Fin (n + 1)).val) from Nat.not_lt_zero _)]
    have hz : sumFin n (fun j => npow (-1 : R) j.succ.val * (A 0 j.succ * det n (minor A j.succ))) = 0 := by
      cases n with
      | zero => rfl
      | succ m =>
        rw [← sumFin_zero (m + 1)]
        apply sumFin_congr
        intro j
        rw [det_first_col_zero m (minor A j.succ) (fun i => by
          show A i.succ (skip j.succ 0) = 0
          unfold skip
          rw [ite_eq_left (show (0 : Fin (m + 1)).val < j.succ.val from Nat.succ_pos _)]
          exact h i.succ _ (Nat.succ_pos _)), mul_zero, mul_zero]
    rw [hz, add_zero]
    show (1 : R) * (A 0 0 * det n (minor A 0)) = _
    rw [Ring.one_mul, hm, det_upper_triangular n _ (fun i j hij => h i.succ j.succ (Nat.succ_lt_succ hij))]

/-- **某一列乘上 `c`，行列式也乘上 `c`**。 -/
theorem det_scale_row (n : Nat) (A : Mat n R) (r : Fin n) (c : R) (u : Fin n → R) :
    det n (updateRow A r (fun k => c * u k)) = c * det n (updateRow A r u) := by
  have h := det_update_row n A r c u (fun _ => 0)
  rw [det_zero_row, add_zero] at h
  rw [← h]
  congr 2; funext k; exact (add_zero _).symm

theorem det_three (A : Mat 3 R) : det 3 A = det3 A := by
  show ((0 + npow (-1 : R) 0 * (A 0 0 * ((0 + npow (-1 : R) 0 * (A 1 1 * (0 + npow (-1 : R) 0 * (A 2 2 * 1))))
        + npow (-1 : R) 1 * (A 1 2 * (0 + npow (-1 : R) 0 * (A 2 1 * 1))))))
      + npow (-1 : R) 1 * (A 0 1 * ((0 + npow (-1 : R) 0 * (A 1 0 * (0 + npow (-1 : R) 0 * (A 2 2 * 1))))
        + npow (-1 : R) 1 * (A 1 2 * (0 + npow (-1 : R) 0 * (A 2 0 * 1))))))
      + npow (-1 : R) 2 * (A 0 2 * ((0 + npow (-1 : R) 0 * (A 1 0 * (0 + npow (-1 : R) 0 * (A 2 1 * 1))))
        + npow (-1 : R) 1 * (A 1 1 * (0 + npow (-1 : R) 0 * (A 2 0 * 1)))))
    = det3 A
  rw [npow_neg_one_zero, npow_neg_one_one, npow_neg_one_two]
  unfold det3
  grind

/-! ## 交錯性的準備：符號、跳號、和的配對 -/

theorem npow_neg_one_succ (m : Nat) : npow (-1 : R) (m + 1) = -npow (-1 : R) m := by
  show npow (-1 : R) m * (-1) = _; grind

theorem npow_neg_one_add (a b : Nat) : npow (-1 : R) (a + b) = npow (-1 : R) a * npow (-1 : R) b := by
  induction b with
  | zero => show npow (-1 : R) a = npow (-1 : R) a * 1; grind
  | succ b ih => rw [← Nat.add_assoc, npow_neg_one_succ, npow_neg_one_succ, ih]; grind

theorem skip_val {n : Nat} (j : Fin (n + 1)) (k : Fin n) :
    (skip j k).val = if k.val < j.val then k.val else k.val + 1 := by
  unfold skip; split <;> rfl

theorem skip_ne {n : Nat} (j : Fin (n + 1)) (k : Fin n) : skip j k ≠ j := fun h => by
  have := congrArg Fin.val h; rw [skip_val] at this; split at this <;> omega

/-- `skip` 的反函數（`l ≠ j` 時）：`l < j` 時是 `l`，否則是 `l − 1`。 -/
def unskip {n : Nat} (j l : Fin (n + 2)) : Fin (n + 1) :=
  ⟨if l.val < j.val then l.val else l.val - 1, by have := j.isLt; have := l.isLt; split <;> omega⟩

theorem unskip_val {n : Nat} (j l : Fin (n + 2)) :
    (unskip j l).val = if l.val < j.val then l.val else l.val - 1 := rfl

theorem unskip_skip {n : Nat} (j : Fin (n + 2)) (k : Fin (n + 1)) : unskip j (skip j k) = k := by
  apply Fin.ext; show (if (skip j k).val < j.val then _ else _) = _
  rw [skip_val]; repeat' split
  all_goals omega

/-- 刪去兩行的順序無關：`skip j ∘ skip (unskip j l) = skip l ∘ skip (unskip l j)`（`j ≠ l`）。 -/
theorem skip_skip_unskip {n : Nat} {j l : Fin (n + 2)} (h : j ≠ l) (m : Fin n) :
    skip j (skip (unskip j l) m) = skip l (skip (unskip l j) m) := by
  have hv : j.val ≠ l.val := fun e => h (Fin.ext e)
  apply Fin.ext
  rw [skip_val, skip_val, skip_val, skip_val, unskip_val, unskip_val]
  repeat' split
  all_goals omega

/-- `Σ_l G l = G j + Σ_k G (skip j k)`。 -/
theorem sumFin_skip : ∀ (n : Nat) (j : Fin (n + 1)) (G : Fin (n + 1) → R),
    sumFin (n + 1) G = G j + sumFin n (fun k => G (skip j k))
  | 0, j, G => by
    have : j = Fin.last 0 := Fin.ext (by have := j.isLt; show j.val = 0; omega)
    subst this; show (0 : R) + G _ = G _ + 0; grind
  | n + 1, j, G => by
    induction j using Fin.lastCases with
    | last =>
      have e : (fun k : Fin (n + 1) => G (skip (Fin.last (n + 1)) k)) = fun k => G k.castSucc := by
        funext k; congr 1; apply Fin.ext; rw [skip_val]; simp [k.isLt]
      show sumFin (n + 1) (fun i => G i.castSucc) + G (Fin.last (n + 1)) = _
      rw [e]; grind
    | cast j =>
      have ih := sumFin_skip n j (fun i => G i.castSucc)
      have e1 : skip j.castSucc (Fin.last n) = Fin.last (n + 1) := by
        apply Fin.ext; rw [skip_val]; simp; omega
      have e2 : ∀ k : Fin n, skip j.castSucc k.castSucc = (skip j k).castSucc := fun k => by
        apply Fin.ext; rw [skip_val]; simp only [Fin.val_castSucc]; rw [skip_val]
      show sumFin (n + 1) (fun i => G i.castSucc) + G (Fin.last (n + 1))
        = G j.castSucc + (sumFin n (fun k => G (skip j.castSucc k.castSucc)) + G (skip j.castSucc (Fin.last n)))
      simp only [e1, e2, ih]; grind

/-- **配對消去**：`F` 反對稱且對角線為零 ⇒ `Σⱼ Σₗ F j l = 0`（不需要 `2 ≠ 0`）。 -/
theorem sumFin_sumFin_antisymm : ∀ (m : Nat) (F : Fin m → Fin m → R),
    (∀ j l, F j l = -F l j) → (∀ j, F j j = 0) →
    sumFin m (fun j => sumFin m (fun l => F j l)) = 0
  | 0, _, _, _ => rfl
  | m + 1, F, ha, hd => by
    have ih := sumFin_sumFin_antisymm m (fun j l => F j.castSucc l.castSucc)
      (fun _ _ => ha _ _) (fun _ => hd _)
    show sumFin m (fun j => sumFin m (fun l => F j.castSucc l.castSucc) + F j.castSucc (Fin.last m))
      + (sumFin m (fun l => F (Fin.last m) l.castSucc) + F (Fin.last m) (Fin.last m)) = 0
    have e : sumFin m (fun l => F (Fin.last m) l.castSucc)
        = (-1) * sumFin m (fun j => F j.castSucc (Fin.last m)) := by
      rw [mul_sumFin]; exact sumFin_congr _ (fun j => by rw [ha]; grind)
    rw [sumFin_add, ih, e, hd]; grind

/-! ## 前兩列相同 ⇒ 行列式為零 -/

omit [CommRing R] in
/-- 連刪兩行（兩種順序）得到同一個子式。 -/
theorem minor_minor_unskip {n : Nat} (A : Mat (n + 2) R) {j l : Fin (n + 2)} (h : j ≠ l) :
    minor (minor A j) (unskip j l) = minor (minor A l) (unskip l j) := by
  funext i m; show A i.succ.succ _ = A i.succ.succ _; rw [skip_skip_unskip h]

/-- 兩次展開的符號反對稱：`(−1)^{j + j'} = −(−1)^{l + l'}`（`j' = unskip j l`、`l' = unskip l j`）。 -/
theorem sign_unskip {n : Nat} {j l : Fin (n + 2)} (h : j ≠ l) :
    npow (-1 : R) j.val * npow (-1 : R) (unskip j l).val
      = -(npow (-1 : R) l.val * npow (-1 : R) (unskip l j).val) := by
  have hv : j.val ≠ l.val := fun e => h (Fin.ext e)
  rw [← npow_neg_one_add, ← npow_neg_one_add, unskip_val, unskip_val]
  rcases Nat.lt_or_gt_of_ne hv with hjl | hjl
  · rw [ite_eq_right (show ¬ l.val < j.val by omega), ite_eq_left hjl,
      show l.val + j.val = j.val + (l.val - 1) + 1 by omega, npow_neg_one_succ, neg_neg]
  · rw [ite_eq_left hjl, ite_eq_right (show ¬ j.val < l.val by omega),
      show j.val + l.val = l.val + (j.val - 1) + 1 by omega, npow_neg_one_succ]

/-- **前兩列相同 ⇒ 行列式為零**：沿第 0、1 列展開兩次成雙重和 `Σⱼ Σₗ F j l`，
    其中 `F j l = ±A₀ⱼ A₀ₗ·det(刪去第 0、1 列與第 j、l 行)`；`F` 反對稱，配對消去。 -/
theorem det_eq_zero_of_row01 (n : Nat) (A : Mat (n + 2) R) (h : A 0 = A (Fin.succ 0)) :
    det (n + 2) A = 0 := by
  let F : Fin (n + 2) → Fin (n + 2) → R := fun j l =>
    if j = l then 0 else npow (-1 : R) j.val * npow (-1 : R) (unskip j l).val * (A 0 j * A 0 l)
      * det n (minor (minor A j) (unskip j l))
  have hF : ∀ j l, j ≠ l → F j l = npow (-1 : R) j.val * npow (-1 : R) (unskip j l).val
      * (A 0 j * A 0 l) * det n (minor (minor A j) (unskip j l)) := fun j l h => ite_eq_right h
  have hexp : det (n + 2) A = sumFin (n + 2) (fun j => sumFin (n + 2) (fun l => F j l)) := by
    show sumFin (n + 2) _ = _
    apply sumFin_congr; intro j
    rw [sumFin_skip (n + 1) j, show F j j = 0 from ite_eq_left rfl, zero_add]
    show npow (-1 : R) j.val * (A 0 j * sumFin (n + 1) (fun k => npow (-1 : R) k.val
      * (A (Fin.succ 0) (skip j k) * det n (minor (minor A j) k)))) = _
    rw [← h, mul_sumFin, mul_sumFin]
    apply sumFin_congr; intro k
    rw [hF j _ (Ne.symm (skip_ne j k)), unskip_skip]; grind
  rw [hexp]
  refine sumFin_sumFin_antisymm _ F (fun j l => ?_) (fun j => ite_eq_left rfl)
  by_cases hjl : j = l
  · subst hjl; rw [show F j j = 0 from ite_eq_left rfl]; grind
  · rw [hF j l hjl, hF l j (Ne.symm hjl), minor_minor_unskip A hjl, sign_unskip hjl]; grind

/-! ## 交換兩列 -/

/-- 交換第 `p`、`q` 列。 -/
def swapRows {n : Nat} (A : Mat n R) (p q : Fin n) : Mat n R :=
  fun i => if i = p then A q else if i = q then A p else A i

omit [CommRing R] in
theorem updateRow_comm {n : Nat} (A : Mat n R) {p q : Fin n} (h : p ≠ q) (u v : Fin n → R) :
    updateRow (updateRow A p u) q v = updateRow (updateRow A q v) p u := by
  funext i; unfold updateRow; by_cases hp : i = p <;> by_cases hq : i = q <;> simp_all

/-- 某列換成兩向量之和，行列式相加（`det_update_row` 取 `c = 1`）。 -/
theorem det_update_row_add (n : Nat) (A : Mat n R) (r : Fin n) (u v : Fin n → R) :
    det n (updateRow A r (fun k => u k + v k)) = det n (updateRow A r u) + det n (updateRow A r v) := by
  have h := det_update_row n A r 1 u v
  simp only [Ring.one_mul] at h; exact h

/-- **交錯 ⇒ 交換兩列變號**（只用多線性）：`0 = D(u+v, u+v) = D(u,v) + D(v,u)`。 -/
theorem det_swapRows_of_alt (m : Nat)
    (halt : ∀ (B : Mat m R) (p q : Fin m), p ≠ q → B p = B q → det m B = 0)
    (B : Mat m R) {p q : Fin m} (h : p ≠ q) : det m (swapRows B p q) = -det m B := by
  -- `D w x`：第 `p` 列換成 `w`、第 `q` 列換成 `x`
  let D : (Fin m → R) → (Fin m → R) → R := fun w x => det m (updateRow (updateRow B p w) q x)
  have hD : ∀ w, D w w = 0 := fun w => halt _ p q h (by
    funext k; unfold updateRow; simp [h])
  have hlin1 : ∀ w x y, D w (fun k => x k + y k) = D w x + D w y := fun w x y =>
    det_update_row_add m _ q x y
  have hlin2 : ∀ w x y, D (fun k => w k + x k) y = D w y + D x y := fun w x y => by
    show det m _ = det m _ + det m _
    rw [updateRow_comm B h, updateRow_comm B h, updateRow_comm B h, det_update_row_add]
  have hB : D (B p) (B q) = det m B := by
    show det m _ = _; congr 1; funext i; unfold updateRow
    by_cases hq : i = q
    · subst hq; simp
    · by_cases hp : i = p <;> simp_all
  have hS : D (B q) (B p) = det m (swapRows B p q) := by
    show det m _ = _; congr 1; funext i; unfold updateRow swapRows
    by_cases hq : i = q
    · subst hq; simp [Ne.symm h]
    · by_cases hp : i = p <;> simp_all
  have := hD (fun k => B p k + B q k)
  rw [hlin1, hlin2, hlin2, hD, hD, hB, hS] at this
  grind

omit [CommRing R] in
/-- 第 `i + 1`、`j + 1` 列相同 ⇒ 每個子式的第 `i`、`j` 列相同。 -/
theorem minor_rows_eq {n : Nat} (A : Mat (n + 1) R) {i j : Fin n} (h : A i.succ = A j.succ)
    (k : Fin (n + 1)) : minor A k i = minor A k j := by
  funext m; show A i.succ _ = A j.succ _; rw [h]

omit [CommRing R] in
/-- 交換第 `p + 1`、`q + 1` 列，子式也交換第 `p`、`q` 列。 -/
theorem minor_swapRows {n : Nat} (A : Mat (n + 1) R) (p q : Fin n) (k : Fin (n + 1)) :
    minor (swapRows A p.succ q.succ) k = swapRows (minor A k) p q := by
  funext i m; unfold minor swapRows
  by_cases hp : i = p
  · subst hp; simp
  · by_cases hq : i = q
    · subst hq; simp [hp]
    · simp [hp, hq, Fin.succ_inj]

theorem neg_sumFin (n : Nat) (f : Fin n → R) : -sumFin n f = sumFin n (fun i => -f i) := by
  rw [show -sumFin n f = (-1) * sumFin n f by grind, mul_sumFin]
  exact sumFin_congr _ (fun i => by grind)

/-- 交換第 `p + 1`、`q + 1` 列（第 0 列不動）：若較小的行列式交錯，則變號。 -/
theorem det_swapRows_succ (n : Nat)
    (halt : ∀ (B : Mat (n + 1) R) (p q : Fin (n + 1)), p ≠ q → B p = B q → det (n + 1) B = 0)
    (A : Mat (n + 2) R) {p q : Fin (n + 1)} (h : p ≠ q) :
    det (n + 2) (swapRows A p.succ q.succ) = -det (n + 2) A := by
  show sumFin (n + 2) _ = -sumFin (n + 2) _
  rw [neg_sumFin]
  apply sumFin_congr; intro j
  have h0 : swapRows A p.succ q.succ 0 = A 0 := by
    unfold swapRows; simp [(Fin.succ_ne_zero p).symm, (Fin.succ_ne_zero q).symm]
  show npow (-1 : R) j.val * (swapRows A p.succ q.succ 0 j * det (n + 1) (minor (swapRows A p.succ q.succ) j)) = _
  rw [h0, minor_swapRows, det_swapRows_of_alt (n + 1) halt _ h]; grind

/-! ## 交錯性 -/

/-- **兩列相同 ⇒ 行列式為零**（一般 `n`，任意交換環）。
    對 `n` 歸納：兩列都不是第 0 列時，每個子式都有兩列相同；
    其中一列是第 0 列時，先把另一列換到第 1 列（變號），再用 `det_eq_zero_of_row01`。 -/
theorem det_eq_zero_of_rows_eq : ∀ (n : Nat) (A : Mat n R) (p q : Fin n), p ≠ q → A p = A q →
    det n A = 0
  | 0, _, p, _, _, _ => p.elim0
  | 1, _, p, q, hpq, _ => absurd (Fin.ext (by have := p.isLt; have := q.isLt; omega)) hpq
  | n + 2, A, p, q, hpq, h => by
    have ih := det_eq_zero_of_rows_eq (n + 1)
    -- 其中一列是第 0 列、另一列是 `r + 1` 的情形
    have key : ∀ r : Fin (n + 1), A 0 = A r.succ → det (n + 2) A = 0 := fun r hr => by
      by_cases hr0 : r = 0
      · subst hr0; exact det_eq_zero_of_row01 n A hr
      · have hs := det_swapRows_succ n ih A (p := 0) (q := r) (Ne.symm hr0)
        rw [det_eq_zero_of_row01 n _ (by unfold swapRows; simp [(Fin.succ_ne_zero r).symm, hr])] at hs
        grind
    cases p using Fin.cases with
    | zero => cases q using Fin.cases with
      | zero => exact absurd rfl hpq
      | succ r => exact key r h
    | succ p' => cases q using Fin.cases with
      | zero => exact key p' h.symm
      | succ q' =>
        -- 兩列都不是第 0 列：每個子式都有兩列相同
        have hne : p' ≠ q' := fun e => hpq (by rw [e])
        show sumFin (n + 2) _ = 0
        rw [← sumFin_zero (n + 2)]
        apply sumFin_congr; intro j
        rw [ih _ p' q' hne (minor_rows_eq A h j)]; grind

/-- **交換兩列，行列式變號**。 -/
theorem det_swapRows (n : Nat) (A : Mat n R) {p q : Fin n} (h : p ≠ q) :
    det n (swapRows A p q) = -det n A :=
  det_swapRows_of_alt n (det_eq_zero_of_rows_eq n) A h

/-- **把某列的 `c` 倍加到另一列，行列式不變**（列運算）。 -/
theorem det_add_mul_row (n : Nat) (A : Mat n R) {p q : Fin n} (h : p ≠ q) (c : R) :
    det n (updateRow A p (fun k => c * A q k + A p k)) = det n A := by
  rw [det_update_row]
  have h0 : det n (updateRow A p (A q)) = 0 :=
    det_eq_zero_of_rows_eq n _ p q h (by unfold updateRow; simp [Ne.symm h])
  have h1 : updateRow A p (A p) = A := by funext i; unfold updateRow; by_cases hi : i = p <;> simp [hi]
  rw [h0, h1]; grind

end Matrix

end Minilib
