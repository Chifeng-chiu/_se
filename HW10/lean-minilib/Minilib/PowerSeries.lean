/-
# Minilib.PowerSeries

交換環 `R` 上的**形式冪級數環** `PS R := ℕ → R`（係數序列）。**本層零公理**，只依賴 `Binomial`。

- 乘法是**卷積** `(fg)ₖ = Σ_{i+j=k} fᵢ gⱼ`，寫成帶指示函數的方形雙重和 `conv`，
  所以交換律、結合律都只是「交換求和順序」加「指示函數合併」（`sumRange_comm`、`sumRange_collapse`）。
- **`PS R` 是交換環**（`PS.commRing`）：相等就是係數逐項相等（`funext`），不需要正規化——
  這是 `Polynomial`（係數串列）做不到的，因此一般 `n×n` 的矩陣可以取 `PS R` 為係數環來算行列式。
- 單項式 `mono d a`、常數 `C a`、變數 `T`；**乘單項式是平移**（`mono_mul_apply`、`C_mul_apply`、`T_mul_apply`）；
  `C` 是環同態（`C_add`、`C_neg`、`C_mul`、`C_one`）。
- **次數上界** `DegLe f d`（`d` 次以上係數為 0）對加、取負、乘封閉，`deg(fg) ≤ deg f + deg g`（`DegLe.mul`）。
  多項式就是有次數上界的冪級數；特徵多項式與 Cayley–Hamilton 見 v1.15。
-/

import Minilib.Binomial
set_option autoImplicit false
namespace Minilib
namespace Binomial
open Ring CommRing
variable {R : Type} [CommRing R]

/-! ## 有限和的補充 -/

theorem sumRange_zero' (n : Nat) : sumRange (fun _ => (0 : R)) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => show sumRange _ n + 0 = 0; rw [ih]; grind

theorem sumRange_mul (c : R) (f : Nat → R) (n : Nat) :
    sumRange f n * c = sumRange (fun k => f k * c) n := by
  rw [mul_comm, mul_sumRange]; exact sumRange_congr fun k _ => mul_comm _ _

/-- 交換求和順序。 -/
theorem sumRange_comm (F : Nat → Nat → R) (m n : Nat) :
    sumRange (fun i => sumRange (fun j => F i j) n) m = sumRange (fun j => sumRange (fun i => F i j) m) n := by
  induction m with
  | zero => exact (sumRange_zero' n).symm
  | succ m ih =>
    show sumRange _ m + sumRange (fun j => F m j) n = _
    rw [ih, ← sumRange_add]; rfl

/-- 指示和：`Σ_{j<n} [j = a] g j = [a < n] g a`。 -/
theorem sumRange_ite_eq (g : Nat → R) (a n : Nat) :
    sumRange (fun j => if j = a then g j else 0) n = if a < n then g a else 0 := by
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    rw [sumRange_succ, ih]
    by_cases h1 : a < n
    · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_left (by omega)]; grind
    · by_cases h2 : n = a
      · subst h2; simp
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by omega)]; grind

/-- 第 `n` 項以後都是 0 ⇒ 延長求和範圍不變。 -/
theorem sumRange_extend (G : Nat → R) (n : Nat) (h : ∀ i, n ≤ i → G i = 0) :
    ∀ d, sumRange G (n + d) = sumRange G n
  | 0 => rfl
  | d + 1 => by
    show sumRange G (n + d) + G (n + d) = _
    rw [sumRange_extend G n h d, h _ (by omega)]; grind

end Binomial

/-! ## 形式冪級數 -/

/-- **形式冪級數**（係數序列）：`f = Σ fₖ tᵏ`。多項式是只有有限項非零的特例。 -/
def PS (R : Type) := Nat → R

namespace PS

open Ring CommRing Binomial

variable {R : Type} [CommRing R]

omit [CommRing R] in
theorem ext {f g : PS R} (h : ∀ k, f k = g k) : f = g := funext h

instance : Zero (PS R) := ⟨fun _ => 0⟩
instance : One (PS R) := ⟨fun k => if k = 0 then 1 else 0⟩
instance : Add (PS R) := ⟨fun f g k => f k + g k⟩
instance : Neg (PS R) := ⟨fun f k => -f k⟩

/-- 卷積：`(fg)ₖ = Σ_{i, j ≤ k, i + j = k} fᵢ gⱼ`（用指示函數寫成方形雙重和，方便交換順序）。 -/
def conv (f g : PS R) (k : Nat) : R :=
  sumRange (fun i => sumRange (fun j => if i + j = k then f i * g j else 0) (k + 1)) (k + 1)

instance : Mul (PS R) := ⟨conv⟩

theorem zero_apply (k : Nat) : (0 : PS R) k = 0 := rfl

theorem one_apply (k : Nat) : (1 : PS R) k = if k = 0 then 1 else 0 := rfl

theorem add_apply (f g : PS R) (k : Nat) : (f + g) k = f k + g k := rfl

theorem neg_apply (f : PS R) (k : Nat) : (-f) k = -f k := rfl

theorem mul_apply (f g : PS R) (k : Nat) : (f * g) k = conv f g k := rfl

/-- 求和範圍可以放大到任何 `K ≥ k`。 -/
theorem conv_eq (f g : PS R) {k K : Nat} (hK : k ≤ K) :
    conv f g k = sumRange (fun i => sumRange (fun j => if i + j = k then f i * g j else 0) (K + 1)) (K + 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, K = k + d := ⟨K - k, by omega⟩
  rw [show k + d + 1 = (k + 1) + d by omega]
  have hin : ∀ i, sumRange (fun j => if i + j = k then f i * g j else 0) ((k + 1) + d)
      = sumRange (fun j => if i + j = k then f i * g j else 0) (k + 1) := fun i =>
    sumRange_extend _ _ (fun j hj => ite_eq_right (by omega)) d
  have hz : ∀ i, k + 1 ≤ i → sumRange (fun j => if i + j = k then f i * g j else 0) (k + 1) = 0 :=
    fun i hi => (sumRange_congr fun j _ => ite_eq_right (by omega)).trans (sumRange_zero' (R := R) _)
  exact ((sumRange_congr (fun i _ => hin i)).trans (sumRange_extend _ _ hz d)).symm

/-- 兩個指示條件合併成一個：`Σₘ [m + l = k][i + j = m] X = [i + j + l = k] X`。 -/
theorem sumRange_collapse (X : R) (i j l k N : Nat) (hN : k < N) :
    sumRange (fun m => if m + l = k then (if i + j = m then X else 0) else 0) N
      = if i + j + l = k then X else 0 := by
  rw [show (fun m => if m + l = k then (if i + j = m then X else 0) else 0)
      = fun m => if m = i + j then (if i + j + l = k then X else 0) else 0 from funext fun m => by
    by_cases h1 : m = i + j
    · subst h1; simp
    · simp only [ite_eq_right h1, ite_eq_right (fun e : i + j = m => h1 e.symm)]; split <;> rfl]
  rw [sumRange_ite_eq]
  by_cases h : i + j + l = k
  · rw [ite_eq_left (by omega)]
  · rw [ite_eq_right h]; split <;> rfl

theorem sumRange_sumRange_zero (N M : Nat) :
    sumRange (fun _ => sumRange (fun _ => (0 : R)) M) N = 0 := by
  rw [show (fun _ : Nat => sumRange (fun _ => (0 : R)) M) = fun _ => 0 from funext fun _ => sumRange_zero' M]
  exact sumRange_zero' N

/-- `((fg)h)ₖ = Σ_{i+j+l=k} fᵢ gⱼ hₗ`。 -/
theorem conv_conv_left (f g h : PS R) (k : Nat) :
    conv (f * g) h k = sumRange (fun l => sumRange (fun i => sumRange (fun j =>
      if i + j + l = k then f i * g j * h l else 0) (k + 1)) (k + 1)) (k + 1) := by
  unfold conv
  conv => lhs; rw [sumRange_comm]
  apply sumRange_congr; intro l _
  have e1 : ∀ m, m < k + 1 → (if m + l = k then (f * g) m * h l else 0)
      = sumRange (fun i => sumRange (fun j =>
          if m + l = k then (if i + j = m then f i * g j * h l else 0) else 0) (k + 1)) (k + 1) :=
    fun m hm => by
      by_cases hc : m + l = k
      · rw [ite_eq_left hc, mul_apply, conv_eq f g (show m ≤ k by omega), sumRange_mul]
        apply sumRange_congr; intro i _; rw [sumRange_mul]; apply sumRange_congr; intro j _
        rw [ite_eq_left hc]; split <;> grind
      · rw [ite_eq_right hc]
        simp only [ite_eq_right hc]; exact (sumRange_sumRange_zero _ _).symm
  rw [sumRange_congr e1, sumRange_comm]
  apply sumRange_congr; intro i _
  rw [sumRange_comm]
  apply sumRange_congr; intro j _
  exact sumRange_collapse _ i j l k (k + 1) (by omega)

/-- `(f(gh))ₖ = Σ_{i+j+l=k} fᵢ gⱼ hₗ`。 -/
theorem conv_conv_right (f g h : PS R) (k : Nat) :
    conv f (g * h) k = sumRange (fun i => sumRange (fun j => sumRange (fun l =>
      if i + j + l = k then f i * g j * h l else 0) (k + 1)) (k + 1)) (k + 1) := by
  unfold conv
  apply sumRange_congr; intro i _
  have e1 : ∀ m, m < k + 1 → (if i + m = k then f i * (g * h) m else 0)
      = sumRange (fun j => sumRange (fun l =>
          if m + i = k then (if j + l = m then f i * g j * h l else 0) else 0) (k + 1)) (k + 1) :=
    fun m hm => by
      by_cases hc : i + m = k
      · rw [ite_eq_left hc, mul_apply, conv_eq g h (show m ≤ k by omega), mul_sumRange]
        apply sumRange_congr; intro j _; rw [mul_sumRange]; apply sumRange_congr; intro l _
        rw [ite_eq_left (show m + i = k by omega)]; split <;> grind
      · rw [ite_eq_right hc]
        simp only [ite_eq_right (show ¬ m + i = k by omega)]; exact (sumRange_sumRange_zero _ _).symm
  rw [sumRange_congr e1, sumRange_comm]
  apply sumRange_congr; intro j _
  rw [sumRange_comm]
  apply sumRange_congr; intro l _
  rw [sumRange_collapse _ j l i k (k + 1) (by omega)]
  by_cases h1 : j + l + i = k
  · rw [ite_eq_left h1, ite_eq_left (by omega)]
  · rw [ite_eq_right h1, ite_eq_right (by omega)]

theorem mul_assoc' (f g h : PS R) : f * g * h = f * (g * h) := by
  apply ext; intro k
  show conv (f * g) h k = conv f (g * h) k
  rw [conv_conv_left, conv_conv_right, sumRange_comm]
  apply sumRange_congr; intro i _
  rw [sumRange_comm]

theorem mul_comm' (f g : PS R) : f * g = g * f := by
  apply ext; intro k
  show conv f g k = conv g f k
  unfold conv; rw [sumRange_comm]
  apply sumRange_congr; intro i _; apply sumRange_congr; intro j _
  by_cases h : j + i = k
  · rw [ite_eq_left h, ite_eq_left (by omega), CommRing.mul_comm]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem one_mul' (f : PS R) : 1 * f = f := by
  apply ext; intro k
  show conv 1 f k = f k
  unfold conv
  rw [sumRange_congr (g := fun i => if i = 0 then f k else 0) (fun i _ => by
    by_cases hi : i = 0
    · subst hi; rw [ite_eq_left rfl]
      refine Eq.trans ?_ ((sumRange_ite_eq f k (k + 1)).trans (ite_eq_left (by omega)))
      apply sumRange_congr; intro j _
      show (if 0 + j = k then (if (0 : Nat) = 0 then (1 : R) else 0) * f j else 0) = _
      by_cases hj : j = k
      · rw [ite_eq_left (by omega), ite_eq_left hj]; grind
      · rw [ite_eq_right (by omega), ite_eq_right hj]
    · rw [ite_eq_right hi]
      exact (sumRange_congr fun j _ => by
        show (if i + j = k then (if i = 0 then (1 : R) else 0) * f j else 0) = 0
        rw [ite_eq_right hi]; split <;> grind).trans (sumRange_zero' _))]
  rw [sumRange_ite_eq, ite_eq_left (by omega)]

theorem left_distrib' (f g h : PS R) : f * (g + h) = f * g + f * h := by
  apply ext; intro k
  show conv f (g + h) k = conv f g k + conv f h k
  unfold conv; rw [← sumRange_add]
  apply sumRange_congr; intro i _; rw [← sumRange_add]
  apply sumRange_congr; intro j _
  show (if i + j = k then f i * (g j + h j) else 0) = _
  split <;> grind

/-- **形式冪級數環**（任意交換環 `R` 上）。 -/
instance commRing : CommRing (PS R) where
  add_assoc _ _ _ := ext fun _ => Ring.add_assoc _ _ _
  add_comm _ _ := ext fun _ => Ring.add_comm _ _
  add_zero _ := ext fun _ => Ring.add_zero _
  add_left_neg _ := ext fun _ => Ring.add_left_neg _
  mul_assoc := mul_assoc'
  one_mul := one_mul'
  mul_one f := by rw [mul_comm', one_mul']
  left_distrib := left_distrib'
  right_distrib f g h := by rw [mul_comm', left_distrib', mul_comm' h, mul_comm' h]
  zero_ne_one h := Ring.zero_ne_one (congrFun h 0)
  mul_comm := mul_comm'

/-! ## 單項式、常數、`t`，與次數 -/

/-- 單項式 `a·tᵈ`。 -/
def mono (d : Nat) (a : R) : PS R := fun k => if k = d then a else 0

/-- 常數 `a`。 -/
def C (a : R) : PS R := mono 0 a

/-- 變數 `t`。 -/
def T : PS R := mono 1 1

/-- **乘以單項式就是平移**：`(a tᵈ · f)ₖ = a·f_{k−d}`（`k ≥ d`），否則為 0。 -/
theorem mono_mul_apply (d : Nat) (a : R) (f : PS R) (k : Nat) :
    (mono d a * f) k = if d ≤ k then a * f (k - d) else 0 := by
  show conv (mono d a) f k = _
  unfold conv
  rw [sumRange_congr (g := fun i => if i = d then (if d ≤ k then a * f (k - d) else 0) else 0)
    (fun i _ => by
      by_cases hi : i = d
      · subst hi; rw [ite_eq_left rfl]
        by_cases hik : i ≤ k
        · rw [ite_eq_left hik]
          refine Eq.trans ?_ ((sumRange_ite_eq (fun j => a * f j) (k - i) (k + 1)).trans
            (ite_eq_left (by omega)))
          apply sumRange_congr; intro j _
          show (if i + j = k then (if i = i then a else 0) * f j else 0) = _
          by_cases hj : j = k - i
          · rw [ite_eq_left (by omega), ite_eq_left hj, ite_eq_left rfl]
          · rw [ite_eq_right (by omega), ite_eq_right hj]
        · rw [ite_eq_right hik]
          exact (sumRange_congr fun j _ => ite_eq_right (by omega)).trans (sumRange_zero' _)
      · rw [ite_eq_right hi]
        exact (sumRange_congr fun j _ => by
          show (if i + j = k then (if i = d then a else 0) * f j else 0) = 0
          rw [ite_eq_right hi]; split <;> grind).trans (sumRange_zero' _))]
  rw [sumRange_ite_eq]
  by_cases h : d ≤ k
  · rw [ite_eq_left (by omega)]
  · rw [ite_eq_right h]; split <;> rfl

theorem C_mul_apply (a : R) (f : PS R) (k : Nat) : (C a * f) k = a * f k := by
  rw [C, mono_mul_apply, ite_eq_left (Nat.zero_le k), Nat.sub_zero]

theorem T_mul_apply (f : PS R) (k : Nat) : ((T : PS R) * f) k = if k = 0 then 0 else f (k - 1) := by
  rw [T, mono_mul_apply]
  by_cases h : k = 0
  · rw [ite_eq_right (by omega), ite_eq_left h]
  · rw [ite_eq_left (by omega), ite_eq_right h]; grind

theorem C_apply (a : R) (k : Nat) : C a k = if k = 0 then a else 0 := rfl

theorem C_add (a b : R) : C (a + b) = C a + C b := ext fun k => by
  show (if k = 0 then a + b else 0) = (if k = 0 then a else 0) + (if k = 0 then b else 0)
  split <;> grind

theorem C_neg (a : R) : C (-a) = -C a := ext fun k => by
  show (if k = 0 then -a else 0) = -(if k = 0 then a else 0)
  split <;> grind

theorem C_mul (a b : R) : C (a * b) = C a * C b := ext fun k => by
  rw [C_mul_apply, C_apply, C_apply]; split <;> grind

theorem C_one : C (1 : R) = 1 := rfl

theorem C_zero : C (0 : R) = 0 := ext fun k => by show (if k = 0 then (0 : R) else 0) = 0; split <;> rfl

/-- 次數 `≤ d`：`d` 次以上的係數都是 0。 -/
def DegLe (f : PS R) (d : Nat) : Prop := ∀ k, d < k → f k = 0

theorem DegLe.mono {f : PS R} {d e : Nat} (h : DegLe f d) (hde : d ≤ e) : DegLe f e :=
  fun k hk => h k (by omega)

theorem DegLe.add {f g : PS R} {d : Nat} (hf : DegLe f d) (hg : DegLe g d) : DegLe (f + g) d :=
  fun k hk => by show f k + g k = 0; rw [hf k hk, hg k hk]; grind

theorem DegLe.neg {f : PS R} {d : Nat} (hf : DegLe f d) : DegLe (-f) d :=
  fun k hk => by show -f k = 0; rw [hf k hk]; grind

theorem DegLe.zero (d : Nat) : DegLe (0 : PS R) d := fun _ _ => rfl

theorem DegLe.C (a : R) : DegLe (C a) 0 := fun k hk => by show (if k = 0 then a else 0) = 0; rw [ite_eq_right (by omega)]

theorem DegLe.T : DegLe (T : PS R) 1 := fun k hk => by show (if k = 1 then (1 : R) else 0) = 0; rw [ite_eq_right (by omega)]

/-- **次數相加**：`deg(fg) ≤ deg f + deg g`。 -/
theorem DegLe.mul {f g : PS R} {a b : Nat} (hf : DegLe f a) (hg : DegLe g b) : DegLe (f * g) (a + b) :=
  fun k hk => by
    show conv f g k = 0
    unfold conv
    exact (sumRange_congr fun i _ => (sumRange_congr fun j _ => by
      by_cases h : i + j = k
      · rw [ite_eq_left h]
        rcases Nat.lt_or_ge a i with hi | hi
        · rw [hf i hi]; grind
        · rw [hg j (by omega)]; grind
      · rw [ite_eq_right h]).trans (sumRange_zero' _)).trans (sumRange_zero' _)

end PS

end Minilib
