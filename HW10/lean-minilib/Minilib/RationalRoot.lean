/-
# Minilib.RationalRoot

**有理根定理**（消去分母的形式）：若 `p/q`（`gcd(p, q) = 1`）是整係數多項式 `Σ_{i≤n} aᵢxⁱ` 的根，
即 `Σ_{i≤n} aᵢ pⁱ qⁿ⁻ⁱ = 0`，則 **`p ∣ a₀`** 且 **`q ∣ aₙ`**。**本層零公理**，依賴 `NumberTheory`。

- `p` 整除 `i ≥ 1` 的每一項，故整除 `a₀qⁿ`；`gcd(p, qⁿ) = 1` ⇒ `p ∣ a₀`。
- `q` 整除 `i < n` 的每一項，故整除 `aₙpⁿ`；同理 `q ∣ aₙ`。
-/

import Minilib.NumberTheory

set_option autoImplicit false

namespace Minilib

namespace NumberTheory

/-- 整數的和 `f 0 + ⋯ + f (n − 1)`。 -/
def sumZ (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumZ f n + f n

theorem sumZ_shift (f : Nat → Int) : ∀ m, sumZ f (m + 1) = f 0 + sumZ (fun j => f (j + 1)) m
  | 0 => by show 0 + f 0 = f 0 + 0; omega
  | m + 1 => by
    show sumZ f (m + 1) + f (m + 1) = f 0 + (sumZ (fun j => f (j + 1)) m + f (m + 1))
    rw [sumZ_shift f m]; omega

theorem dvd_sumZ {d : Int} {f : Nat → Int} {m : Nat} (h : ∀ j, j < m → d ∣ f j) : d ∣ sumZ f m := by
  induction m with
  | zero => exact Int.dvd_zero d
  | succ m ih => exact Int.dvd_add (ih fun j hj => h j (by omega)) (h m (by omega))

/-- `gcd(p, b) = 1`、`p ∣ a·b` ⇒ `p ∣ a`。 -/
theorem int_dvd_of_dvd_mul {p a b : Int} (h : Int.gcd p b = 1) (hd : p ∣ a * b) : p ∣ a := by
  have h1 : p.natAbs ∣ a.natAbs * b.natAbs := by rw [← Int.natAbs_mul]; exact Int.natAbs_dvd_natAbs.mpr hd
  exact Int.natAbs_dvd_natAbs.mp (Nat.Coprime.dvd_of_dvd_mul_right h h1)

/-- **有理根定理**：`Σ_{i≤n} aᵢ pⁱ qⁿ⁻ⁱ = 0`、`gcd(p, q) = 1` ⇒ `p ∣ a₀` 且 `q ∣ aₙ`。 -/
theorem rational_root (a : Nat → Int) (n : Nat) {p q : Int} (hpq : Int.gcd p q = 1)
    (h : sumZ (fun i => a i * p ^ i * q ^ (n - i)) (n + 1) = 0) : p ∣ a 0 ∧ q ∣ a n := by
  constructor
  · rw [sumZ_shift] at h
    have hd : p ∣ sumZ (fun j => a (j + 1) * p ^ (j + 1) * q ^ (n - (j + 1))) n :=
      dvd_sumZ fun j _ => ⟨a (j + 1) * p ^ j * q ^ (n - (j + 1)), by rw [Int.pow_succ]; grind⟩
    have h0 : p ∣ a 0 * p ^ 0 * q ^ (n - 0) := by
      have : a 0 * p ^ 0 * q ^ (n - 0) = -sumZ (fun j => a (j + 1) * p ^ (j + 1) * q ^ (n - (j + 1))) n := by omega
      rw [this]; exact Int.dvd_neg.mpr hd
    rw [Int.pow_zero, Int.mul_one, Nat.sub_zero] at h0
    exact int_dvd_of_dvd_mul (Int.gcd_pow_right_of_gcd_eq_one hpq) h0
  · have hq : Int.gcd q p = 1 := by rw [Int.gcd_comm]; exact hpq
    have hd : q ∣ sumZ (fun i => a i * p ^ i * q ^ (n - i)) n :=
      dvd_sumZ fun j hj => ⟨a j * p ^ j * q ^ (n - j - 1), by
        rw [show n - j = (n - j - 1) + 1 by omega, Int.pow_succ]; grind⟩
    have hn : q ∣ a n * p ^ n * q ^ (n - n) := by
      have : a n * p ^ n * q ^ (n - n) = -sumZ (fun i => a i * p ^ i * q ^ (n - i)) n := by
        have : sumZ (fun i => a i * p ^ i * q ^ (n - i)) (n + 1)
            = sumZ (fun i => a i * p ^ i * q ^ (n - i)) n + a n * p ^ n * q ^ (n - n) := rfl
        omega
      rw [this]; exact Int.dvd_neg.mpr hd
    rw [Nat.sub_self, Int.pow_zero, Int.mul_one] at hn
    exact int_dvd_of_dvd_mul (Int.gcd_pow_right_of_gcd_eq_one hq) hn

end NumberTheory

end Minilib
