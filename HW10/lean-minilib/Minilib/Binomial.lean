/-
# Minilib.Binomial

二項式係數與**二項式定理**（任意交換環）。**本層零公理**，只依賴 `Algebra`。

- `choose n k`：Pascal 遞迴定義；`k > n` 時為 `0`。
- `nsmul m x = x + ⋯ + x`（`m` 個）：把自然數係數乘到環元素上，不需要「自然數嵌入任意環」。
- `sumRange f n = f 0 + ⋯ + f (n − 1)`：有限和與其平移、線性性。
- **等比數列求和**（`geom_sum`）：`(1 − r)·Σ_{k<n} rᵏ = 1 − rⁿ`。
- **對稱性** `C(n, k) = C(n, n − k)`（`choose_symm`）、**二項式係數和** `Σ C(n, k) = 2ⁿ`（`sum_choose`）。
- **二項式定理**（`binomial`）：`(a + b)ⁿ = Σ_{k=0}^{n} C(n, k)·aᵏ·bⁿ⁻ᵏ`。
- **吸收恆等式** `(k + 1)·C(n + 1, k + 1) = (n + 1)·C(n, k)`（`succ_mul_choose`）與
  `Σ k·C(n+1, k)·aᵏ·bⁿ⁺¹⁻ᵏ = (n+1)·a·(a + b)ⁿ`（`sum_nsmul_term`，二項分布期望值的核心）；
  二階版 `Σ k(k − 1)·C(n+2, k)·aᵏ·bⁿ⁺²⁻ᵏ = (n+2)(n+1)·a²·(a + b)ⁿ`（`sum_nsmul2_term`，變異數的核心）。
-/

import Minilib.Grind

set_option autoImplicit false

namespace Minilib

namespace Binomial

open Ring CommRing

/-! ## 二項式係數 -/

/-- 二項式係數（Pascal 三角形）。 -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by cases n <;> rfl

theorem choose_succ_succ (n k : Nat) : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) :=
  rfl

/-- `k > n` ⇒ `C(n, k) = 0`。 -/
theorem choose_eq_zero_of_lt : ∀ {n k : Nat}, n < k → choose n k = 0
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
    rw [choose_succ_succ, choose_eq_zero_of_lt (by omega : n < k),
      choose_eq_zero_of_lt (by omega : n < k + 1)]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [choose_succ_succ, ih, choose_eq_zero_of_lt (Nat.lt_succ_self n)]

/-- **對稱性** `C(n, k) = C(n, n − k)`（`k ≤ n`）。 -/
theorem choose_symm : ∀ {n k : Nat}, k ≤ n → choose n k = choose n (n - k)
  | n, 0, _ => by rw [Nat.sub_zero, choose_zero_right, choose_self]
  | 0, _ + 1, h => absurd h (by omega)
  | n + 1, j + 1, h => by
    rw [choose_succ_succ, show n + 1 - (j + 1) = n - j by omega]
    cases Nat.lt_or_ge j n with
    | inl hlt =>
      rw [show n - j = (n - (j + 1)) + 1 by omega, choose_succ_succ,
        choose_symm (show j ≤ n by omega), choose_symm (show j + 1 ≤ n by omega),
        show n - j = n - (j + 1) + 1 by omega, Nat.add_comm]
    | inr hge =>
      have hj : j = n := by omega
      rw [hj, Nat.sub_self, choose_self, choose_zero_right,
        choose_eq_zero_of_lt (Nat.lt_succ_self n)]

variable {R : Type} [CommRing R]

/-! ## 自然數倍 `nsmul` -/

/-- `nsmul m x = x + ⋯ + x`（`m` 個）。 -/
def nsmul (m : Nat) (x : R) : R :=
  match m with
  | 0 => 0
  | m + 1 => nsmul m x + x

theorem nsmul_zero (x : R) : nsmul 0 x = 0 := rfl

theorem nsmul_one (x : R) : nsmul 1 x = x := by
  show (0 : R) + x = x; exact zero_add x

theorem nsmul_add (m n : Nat) (x : R) : nsmul (m + n) x = nsmul m x + nsmul n x := by
  induction n with
  | zero => show nsmul m x = nsmul m x + 0; rw [add_zero]
  | succ n ih =>
    show nsmul (m + n) x + x = nsmul m x + (nsmul n x + x)
    rw [ih, add_assoc]

theorem mul_nsmul (c : R) (m : Nat) (x : R) : c * nsmul m x = nsmul m (c * x) := by
  induction m with
  | zero => show c * 0 = 0; exact mul_zero c
  | succ m ih =>
    show c * (nsmul m x + x) = nsmul m (c * x) + c * x
    rw [left_distrib, ih]

/-! ## 有限和 -/

/-- `sumRange f n = f 0 + f 1 + ⋯ + f (n − 1)`。 -/
def sumRange (f : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => sumRange f n + f n

theorem sumRange_succ (f : Nat → R) (n : Nat) : sumRange f (n + 1) = sumRange f n + f n := rfl

/-- 首項拆出：`Σ_{k<n+1} f k = f 0 + Σ_{k<n} f (k+1)`。 -/
theorem sumRange_shift (f : Nat → R) (n : Nat) :
    sumRange f (n + 1) = f 0 + sumRange (fun k => f (k + 1)) n := by
  induction n with
  | zero => show (0 : R) + f 0 = f 0 + 0; rw [zero_add, add_zero]
  | succ n ih =>
    show sumRange f (n + 1) + f (n + 1) = f 0 + (sumRange (fun k => f (k + 1)) n + f (n + 1))
    rw [ih, add_assoc]

theorem sumRange_add (f g : Nat → R) (n : Nat) :
    sumRange (fun k => f k + g k) n = sumRange f n + sumRange g n := by
  induction n with
  | zero => show (0 : R) = 0 + 0; rw [add_zero]
  | succ n ih =>
    show sumRange (fun k => f k + g k) n + (f n + g n) = sumRange f n + f n + (sumRange g n + g n)
    rw [ih]; grind

theorem mul_sumRange (c : R) (f : Nat → R) (n : Nat) :
    c * sumRange f n = sumRange (fun k => c * f k) n := by
  induction n with
  | zero => show c * 0 = 0; exact mul_zero c
  | succ n ih =>
    show c * (sumRange f n + f n) = sumRange (fun k => c * f k) n + c * f n
    rw [left_distrib, ih]

theorem sumRange_congr {f g : Nat → R} {n : Nat} (h : ∀ k, k < n → f k = g k) :
    sumRange f n = sumRange g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show sumRange f n + f n = sumRange g n + g n
    rw [ih (fun k hk => h k (by omega)), h n (Nat.lt_succ_self n)]

/-- **等比數列求和**（無除法形式，任意交換環）：`(1 − r)·Σ_{k<n} rᵏ = 1 − rⁿ`。 -/
theorem geom_sum (r : R) (n : Nat) :
    (1 - r) * sumRange (fun k => npow r k) n = 1 - npow r n := by
  induction n with
  | zero => show (1 - r) * 0 = 1 - One.one; rw [mul_zero, show (One.one : R) = 1 from rfl, sub_self]
  | succ n ih =>
    rw [sumRange_succ, left_distrib, ih, npow_succ]
    grind

/-! ## 二項式定理 -/

/-- `x · xⁿ = xⁿ⁺¹`。 -/
theorem mul_npow (x : R) (n : Nat) : x * npow x n = npow x (n + 1) := by
  rw [npow_succ, mul_comm]

/-- 第 `k` 項 `C(n, k)·aᵏ·bⁿ⁻ᵏ`。 -/
def term (a b : R) (n k : Nat) : R := nsmul (choose n k) (npow a k * npow b (n - k))

/-- **二項式定理**：`(a + b)ⁿ = Σ_{k=0}^{n} C(n, k)·aᵏ·bⁿ⁻ᵏ`。 -/
theorem binomial (a b : R) (n : Nat) : npow (a + b) n = sumRange (term a b n) (n + 1) := by
  induction n with
  | zero =>
    show (One.one : R) = 0 + nsmul 1 (One.one * One.one)
    rw [nsmul_one, zero_add]; exact (Ring.mul_one _).symm
  | succ n ih =>
    -- 左邊：`(a + b)ⁿ⁺¹ = a·(a+b)ⁿ + b·(a+b)ⁿ`
    have hL : npow (a + b) (n + 1) = a * npow (a + b) n + b * npow (a + b) n := by
      rw [npow_succ, mul_comm, right_distrib]
    -- `a·T(n,k)` 與 `b·T(n,k+1)` 都寫成 `C·aᵏ⁺¹bⁿ⁻ᵏ` 的形狀
    let X : Nat → R := fun k => nsmul (choose n k) (npow a (k + 1) * npow b (n - k))
    let Y : Nat → R := fun k => nsmul (choose n (k + 1)) (npow a (k + 1) * npow b (n - k))
    have hX : ∀ k, a * term a b n k = X k := fun k => by
      show a * nsmul _ _ = nsmul _ _
      rw [mul_nsmul, ← mul_assoc, mul_npow]
    have hY : ∀ k, k < n + 1 → b * term a b n (k + 1) = Y k := fun k hk => by
      show b * nsmul _ _ = nsmul _ _
      cases Nat.lt_or_ge k n with
      | inl hlt =>
        rw [mul_nsmul]
        have e : n - k = n - (k + 1) + 1 := by omega
        rw [e, ← mul_npow b (n - (k + 1)), ← mul_assoc, mul_comm b (npow a (k + 1)), mul_assoc]
      | inr hge =>
        have hk' : k = n := by omega
        rw [hk', choose_eq_zero_of_lt (Nat.lt_succ_self n), nsmul_zero, nsmul_zero, mul_zero]
    have hb0 : b * term a b n 0 = npow b (n + 1) := by
      show b * nsmul (choose n 0) (npow a 0 * npow b (n - 0)) = _
      rw [choose_zero_right, nsmul_one, Nat.sub_zero, show (npow a 0 : R) = 1 from rfl,
        one_mul, mul_npow]
    have ht0 : term a b (n + 1) 0 = npow b (n + 1) := by
      show nsmul (choose (n + 1) 0) (npow a 0 * npow b (n + 1 - 0)) = _
      rw [choose_zero_right, nsmul_one, Nat.sub_zero, show (npow a 0 : R) = 1 from rfl, one_mul]
    -- Pascal：`T(n+1, k+1) = X k + Y k`
    have htk : ∀ k, term a b (n + 1) (k + 1) = X k + Y k := fun k => by
      show nsmul (choose (n + 1) (k + 1)) (npow a (k + 1) * npow b (n + 1 - (k + 1))) = _
      rw [choose_succ_succ, nsmul_add, Nat.succ_sub_succ]
    -- `Y` 的最後一項是 0
    have hYn : sumRange Y (n + 1) = sumRange Y n := by
      rw [sumRange_succ]
      show _ + nsmul (choose n (n + 1)) _ = _
      rw [choose_eq_zero_of_lt (Nat.lt_succ_self n), nsmul_zero, add_zero]
    -- 左邊
    have hA : a * sumRange (term a b n) (n + 1) = sumRange X (n + 1) := by
      rw [mul_sumRange]; exact sumRange_congr (fun k _ => hX k)
    have hB : b * sumRange (term a b n) (n + 1) = npow b (n + 1) + sumRange Y n := by
      rw [sumRange_shift, left_distrib, mul_sumRange, hb0]
      congr 1
      exact sumRange_congr (fun k hk => hY k (by omega))
    -- 右邊
    have hR : sumRange (term a b (n + 1)) (n + 1 + 1)
        = npow b (n + 1) + (sumRange X (n + 1) + sumRange Y (n + 1)) := by
      rw [sumRange_shift, ht0, ← sumRange_add]
      congr 1
      exact sumRange_congr (fun k _ => htk k)
    rw [hL, ih, hA, hB, hR, hYn]
    grind

/-- `1ⁿ = 1`。 -/
theorem one_npow (n : Nat) : npow (1 : R) n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [npow_succ, ih, Ring.mul_one]

/-- **二項式係數和**：`Σ_{k=0}^{n} C(n, k) = 2ⁿ`（在任意交換環中，`2 = 1 + 1`）。 -/
theorem sum_choose (n : Nat) :
    sumRange (fun k => nsmul (choose n k) (1 : R)) (n + 1) = npow (1 + 1 : R) n := by
  rw [binomial]
  apply sumRange_congr
  intro k _
  show nsmul (choose n k) (1 : R) = nsmul (choose n k) (npow 1 k * npow 1 (n - k))
  rw [one_npow, one_npow, Ring.mul_one]

/-! ## 吸收恆等式與平均 -/

/-- **吸收恆等式**：`(k + 1)·C(n + 1, k + 1) = (n + 1)·C(n, k)`。 -/
theorem succ_mul_choose : ∀ (n k : Nat), (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k
  | 0, 0 => rfl
  | 0, k + 1 => by
    rw [choose_eq_zero_of_lt (show 1 < k + 2 by omega), choose_eq_zero_of_lt (Nat.succ_pos k), Nat.mul_zero, Nat.mul_zero]
  | n + 1, 0 => by
    rw [choose_succ_succ, choose_zero_right]
    have h := succ_mul_choose n 0
    rw [choose_zero_right] at h
    omega
  | n + 1, k + 1 => by
    rw [choose_succ_succ (n + 1) (k + 1), Nat.mul_add,
      show (k + 1 + 1) * choose (n + 1) (k + 1)
        = (k + 1) * choose (n + 1) (k + 1) + choose (n + 1) (k + 1) by rw [Nat.succ_mul],
      succ_mul_choose n k, succ_mul_choose n (k + 1), choose_succ_succ n k]
    rw [Nat.succ_mul (n + 1), Nat.mul_add]
    omega

/-- `m·x = (m·1)·x`。 -/
theorem nsmul_eq_mul (m : Nat) (x : R) : nsmul m x = nsmul m 1 * x := by
  induction m with
  | zero => show (0 : R) = 0 * x; exact (zero_mul x).symm
  | succ m ih =>
    show nsmul m x + x = (nsmul m 1 + 1) * x
    rw [ih, right_distrib, one_mul]

/-- `(ab)·x = a·(b·x)`。 -/
theorem nsmul_mul (a b : Nat) (x : R) : nsmul (a * b) x = nsmul a (nsmul b x) := by
  induction a with
  | zero => rw [Nat.zero_mul]; rfl
  | succ a ih =>
    rw [Nat.succ_mul, nsmul_add, ih]; rfl

/-- **二項式的「平均」恆等式**：`Σ k·C(n+1, k)·aᵏ·bⁿ⁺¹⁻ᵏ = (n+1)·a·(a + b)ⁿ`。 -/
theorem sum_nsmul_term (a b : R) (n : Nat) :
    sumRange (fun k => nsmul k (term a b (n + 1) k)) (n + 2)
      = nsmul (n + 1) (a * npow (a + b) n) := by
  rw [sumRange_shift, nsmul_zero, zero_add, binomial, nsmul_eq_mul, mul_sumRange,
    mul_sumRange]
  apply sumRange_congr
  intro j _
  show nsmul (j + 1) (nsmul (choose (n + 1) (j + 1)) (npow a (j + 1) * npow b (n + 1 - (j + 1))))
    = nsmul (n + 1) 1 * (a * nsmul (choose n j) (npow a j * npow b (n - j)))
  rw [← nsmul_mul, succ_mul_choose, nsmul_mul, nsmul_eq_mul (n + 1),
    show n + 1 - (j + 1) = n - j by omega, ← mul_npow, mul_assoc, ← mul_nsmul, ← mul_nsmul]

/-- 二階吸收恆等式：`(k + 2)(k + 1)·C(n + 2, k + 2) = (n + 2)(n + 1)·C(n, k)`。 -/
theorem succ_succ_mul_choose (n k : Nat) :
    (k + 2) * (k + 1) * choose (n + 2) (k + 2) = (n + 2) * (n + 1) * choose n k := by
  have h1 := succ_mul_choose (n + 1) (k + 1)
  have h2 := succ_mul_choose n k
  rw [Nat.mul_comm (k + 2) (k + 1), Nat.mul_assoc, h1, Nat.mul_left_comm, h2, ← Nat.mul_assoc]

/-- **二項式的二階階乘動差**：`Σ k(k − 1)·C(n+2, k)·aᵏ·bⁿ⁺²⁻ᵏ = (n+2)(n+1)·a²·(a + b)ⁿ`。 -/
theorem sum_nsmul2_term (a b : R) (n : Nat) :
    sumRange (fun k => nsmul (k * (k - 1)) (term a b (n + 2) k)) (n + 3)
      = nsmul ((n + 2) * (n + 1)) (a * a * npow (a + b) n) := by
  rw [sumRange_shift, sumRange_shift]
  show nsmul 0 _ + (nsmul 0 _ + _) = _
  rw [nsmul_zero, nsmul_zero, zero_add, zero_add, binomial, nsmul_eq_mul, mul_sumRange,
    mul_sumRange]
  apply sumRange_congr
  intro j _
  show nsmul ((j + 1 + 1) * (j + 1 + 1 - 1))
      (nsmul (choose (n + 2) (j + 1 + 1)) (npow a (j + 1 + 1) * npow b (n + 2 - (j + 1 + 1))))
    = nsmul ((n + 2) * (n + 1)) 1 * (a * a * nsmul (choose n j) (npow a j * npow b (n - j)))
  rw [← nsmul_mul, show j + 1 + 1 - 1 = j + 1 by omega, show j + 1 + 1 = j + 2 by omega,
    succ_succ_mul_choose, nsmul_mul, nsmul_eq_mul ((n + 2) * (n + 1)),
    show n + 2 - (j + 2) = n - j by omega, ← mul_npow, ← mul_npow, mul_assoc, mul_assoc,
    ← mul_nsmul, ← mul_nsmul, mul_assoc]

end Binomial

end Minilib
