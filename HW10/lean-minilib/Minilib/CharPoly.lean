/-
# Minilib.CharPoly

特徵多項式的**求值**與**首一性**。**本層零公理**，依賴 `CayleyHamilton`。

- **截斷求值** `ev N f x = Σ_{k<N} f_k xᵏ`：對次數夠低的冪級數是環同態（`ev_mul`、`ev_add`），
  因此與行列式交換（`ev_det`）：`χ_A(λ) = det(λI − A)`（`ev_charPoly`）。
- **首一**（`charPoly_monic`）：`χ_A` 的 `tⁿ` 係數為 1。沿第 0 列展開，`j = 0` 的項是 `(t − a₀₀)·χ_{A'}`；
  其餘子式有一列沒有 `t`，次數 `≤ n − 2`（`degLe_det_row`）。
-/

import Minilib.CayleyHamilton

set_option autoImplicit false

namespace Minilib

namespace PS

open Ring CommRing Binomial

variable {R : Type} [CommRing R]

theorem npow_add_R (x : R) (m : Nat) : ∀ n : Nat, npow x (m + n) = npow x m * npow x n
  | 0 => by show npow x m = npow x m * One.one; rw [show (One.one : R) = 1 from rfl]; grind
  | n + 1 => by show npow x (m + n) * x = npow x m * (npow x n * x); rw [npow_add_R x m n]; grind

theorem sumRange_neg_R (u : Nat → R) (N : Nat) : sumRange (fun i => -u i) N = -sumRange u N := by
  induction N with
  | zero => show (0 : R) = -0; grind
  | succ N ih => rw [sumRange_succ, sumRange_succ, ih]; grind

/-- 截斷求值 `ev N f x = Σ_{k<N} f_k xᵏ`。 -/
def ev (N : Nat) (f : PS R) (x : R) : R := sumRange (fun k => f k * npow x k) N

theorem ev_add (N : Nat) (f g : PS R) (x : R) : ev N (f + g) x = ev N f x + ev N g x := by
  unfold ev; rw [← sumRange_add]; exact sumRange_congr fun k _ => by rw [add_apply]; grind

theorem ev_neg (N : Nat) (f : PS R) (x : R) : ev N (-f) x = -ev N f x := by
  unfold ev; rw [← sumRange_neg_R]; exact sumRange_congr fun k _ => by rw [neg_apply]; grind

theorem ev_C (N : Nat) (hN : 0 < N) (a : R) (x : R) : ev N (C a) x = a := by
  unfold ev
  rw [show (fun k => C a k * npow x k) = fun k => if k = 0 then a else 0 from funext fun k => by
    rw [C_apply]; split
    · next h => subst h; show a * One.one = a; rw [show (One.one : R) = 1 from rfl]; grind
    · grind]
  rw [sumRange_ite_eq, ite_eq_left hN]

theorem ev_T (N : Nat) (hN : 1 < N) (x : R) : ev N (T : PS R) x = x := by
  unfold ev
  rw [show (fun k => (T : PS R) k * npow x k) = fun k => if k = 1 then x else 0 from funext fun k => by
    show (if k = 1 then (1 : R) else 0) * _ = _; split
    · next h => subst h; show 1 * (One.one * x) = x; rw [show (One.one : R) = 1 from rfl]; grind
    · grind]
  rw [sumRange_ite_eq, ite_eq_left hN]

/-- **求值是乘法的**（次數和 `< N`）。 -/
theorem ev_mul {N a b : Nat} {f g : PS R} (hf : DegLe f a) (hg : DegLe g b) (hN : a + b < N) (x : R) :
    ev N (f * g) x = ev N f x * ev N g x := by
  unfold ev
  -- 左邊：`Σ_k Σ_i Σ_j [k = i + j] fᵢ gⱼ x^{i+j}`
  have hL : sumRange (fun k => (f * g) k * npow x k) N = sumRange (fun k => sumRange (fun i => sumRange
      (fun j => if k = i + j then f i * g j * npow x (i + j) else 0) N) N) N :=
    sumRange_congr fun k hk => by
      rw [mul_apply, conv_eq f g (show k ≤ N - 1 by omega), show N - 1 + 1 = N by omega, sumRange_mul]
      exact sumRange_congr fun i _ => by
        rw [sumRange_mul]; exact sumRange_congr fun j _ => by
          by_cases h : i + j = k
          · rw [ite_eq_left h, ite_eq_left h.symm, h]
          · rw [ite_eq_right h, ite_eq_right (fun e => h e.symm)]; grind
  rw [hL, sumRange_comm, sumRange_mul]
  refine sumRange_congr fun i _ => ?_
  rw [sumRange_comm, mul_sumRange]
  refine sumRange_congr fun j _ => ?_
  rw [sumRange_ite_eq (fun _ => f i * g j * npow x (i + j)) (i + j) N]
  by_cases h : i + j < N
  · rw [ite_eq_left h, npow_add_R]; grind
  · rw [ite_eq_right h]
    rcases Nat.lt_or_ge a i with hi | hi
    · rw [hf i hi]; grind
    · rw [hg j (by omega)]; grind

theorem ev_zero (N : Nat) (x : R) : ev N (0 : PS R) x = 0 :=
  (sumRange_congr fun k _ => by show (0 : R) * _ = 0; grind).trans (sumRange_zero' N)

end PS

namespace Matrix

open Ring CommRing PS

variable {R : Type} [CommRing R]

theorem ev_sumFin (N : Nat) (x : R) : ∀ (n : Nat) (F : Fin n → PS R),
    ev N (sumFin n F) x = sumFin n (fun l => ev N (F l) x)
  | 0, _ => ev_zero N x
  | n + 1, F => by
    show ev N (sumFin n (fun l => F l.castSucc) + F (Fin.last n)) x = _
    rw [ev_add, ev_sumFin N x n]; rfl

theorem ev_sign {N : Nat} (hN : 0 < N) (x : R) : ∀ j : Nat, ev N (npow (-1 : PS R) j) x = npow (-1 : R) j
  | 0 => ev_C N hN 1 x
  | j + 1 => by
    show ev N (npow (-1 : PS R) j * (-1)) x = npow (-1 : R) j * (-1)
    rw [ev_mul (degLe_sign j) (show DegLe (-1 : PS R) 0 from (DegLe.C 1).neg) (by omega),
      ev_sign hN x j, show (-1 : PS R) = -C 1 from rfl, ev_neg, ev_C N hN]

/-- **求值與行列式交換**（元素次數 `≤ 1`、`m < N`）。 -/
theorem ev_det {N : Nat} (x : R) : ∀ (m : Nat) (M : Mat m (PS R)), (∀ i j, DegLe (M i j) 1) → m < N →
    ev N (det m M) x = det m (fun i j => ev N (M i j) x)
  | 0, _, _, hN => ev_C N hN 1 x
  | m + 1, M, hM, hN => by
    show ev N (sumFin (m + 1) _) x = sumFin (m + 1) _
    rw [ev_sumFin]
    refine sumFin_congr _ fun j => ?_
    have hD := degLe_det m (minor M j) (fun a b => hM _ _)
    rw [ev_mul (degLe_sign j.val) ((hM 0 j).mul hD) (by omega), ev_mul (hM 0 j) hD (by omega),
      ev_sign (by omega), ev_det x m (minor M j) (fun a b => hM _ _) (by omega)]
    rfl

theorem ev_charMat {N : Nat} (hN : 1 < N) {n : Nat} (A : Mat n R) (x : R) (i j : Fin n) :
    ev N (charMat A i j) x = (if i = j then x else 0) - A i j := by
  show ev N ((if i = j then T else 0) + -C (A i j)) x = _
  rw [ev_add, ev_neg, ev_C N (by omega)]
  split
  · rw [ev_T N hN]; rfl
  · rw [ev_zero]; grind

/-- **`χ_A(λ) = det(λI − A)`**。 -/
theorem ev_charPoly {n : Nat} (A : Mat n R) (x : R) :
    ev (n + 2) (charPoly A) x = det n (fun i j => (if i = j then x else 0) - A i j) := by
  rw [charPoly, ev_det x n _ (degLe_charMat A) (by omega)]
  congr 1; funext i j; exact ev_charMat (by omega) A x i j

/-! ## 首一 -/

/-- 元素次數 `≤ 1`、某一列次數 `≤ 0` ⇒ 行列式次數 `≤ m − 1`。 -/
theorem degLe_det_row : ∀ (m : Nat) (M : Mat m (PS R)), (∀ i j, DegLe (M i j) 1) →
    ∀ r : Fin m, (∀ j, DegLe (M r j) 0) → DegLe (det m M) (m - 1)
  | 0, _, _, r, _ => r.elim0
  | m + 1, M, hM, r, hr => by
    refine degLe_sumFin _ _ fun j => ?_
    cases r using Fin.cases with
    | zero =>
      exact ((degLe_sign j.val).mul ((hr j).mul (degLe_det m (minor M j) fun a b => hM _ _))).mono (by omega)
    | succ r' =>
      have := degLe_det_row m (minor M j) (fun a b => hM _ _) r' (fun k => hr _)
      exact ((degLe_sign j.val).mul ((hM 0 j).mul this)).mono (by have := r'.isLt; omega)

/-- **特徵多項式是首一的**：`tⁿ` 的係數為 1。 -/
theorem charPoly_monic : ∀ (n : Nat) (A : Mat n R), charPoly A n = 1
  | 0, _ => rfl
  | m + 1, A => by
    show det (m + 1) (charMat A) (m + 1) = 1
    unfold det
    rw [PS_sumFin_apply, sumFin_succ]
    -- 其餘項的次數 `≤ m`
    have hrest : sumFin m (fun j => (npow (-1 : PS R) j.succ.val * (charMat A 0 j.succ
        * det m (minor (charMat A) j.succ))) (m + 1)) = 0 := by
      rw [← sumFin_zero m]
      refine sumFin_congr _ fun j => ?_
      have hrow : ∀ k, DegLe (minor (charMat A) j.succ j k) 0 := fun k => by
        show DegLe ((if j.succ = skip j.succ k then T else 0) + -C (A j.succ (skip j.succ k))) 0
        rw [ite_eq_right (Ne.symm (skip_ne j.succ k))]
        exact (DegLe.zero 0).add (DegLe.C _).neg
      have := degLe_det_row m (minor (charMat A) j.succ) (fun a b => degLe_charMat A _ _) j hrow
      exact ((degLe_sign _).mul ((degLe_charMat A 0 j.succ).mul this)) (m + 1) (by have := j.isLt; omega)
    rw [hrest, Ring.add_zero]
    -- `j = 0`：`(t − a₀₀)·χ_{A'}`
    have hm : minor (charMat A) 0 = charMat (minor A 0) := by
      funext i k
      show (if i.succ = skip 0 k then T else 0) + -C (A i.succ (skip 0 k))
        = (if i = k then T else 0) + -C (A i.succ (skip 0 k))
      rw [show skip (0 : Fin (m + 1)) k = k.succ from Fin.ext (by rw [skip_val]; simp)]
      simp only [Fin.succ_inj]
    rw [hm]
    show ((npow (-1 : PS R) 0 * ((T + -C (A 0 0)) * charPoly (minor A 0)) : PS R)) (m + 1) = 1
    rw [show npow (-1 : PS R) 0 = 1 from rfl, Ring.one_mul, Ring.right_distrib, PS.add_apply, Ring.neg_mul,
      PS.neg_apply, PS.T_mul_apply, PS.C_mul_apply, ite_eq_right (by omega), Nat.add_sub_cancel,
      charPoly_monic m (minor A 0), degLe_charPoly (minor A 0) (m + 1) (by omega)]
    grind

end Matrix

end Minilib
