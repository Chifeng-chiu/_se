/-
# Minilib.Vandermonde

**Vandermonde 恆等式** `Σ_{k ≤ r} C(m, k)·C(n, r − k) = C(m + n, r)`。**本層零公理**，依賴 `ChooseIdent`。

- 對 `m` 歸納（`r` 任意）：`C(m + 1, k) = C(m, k − 1) + C(m, k)`，把和拆成兩個，各自等於
  `C(m + n, r)` 與 `C(m + n, r + 1)`，相加即 Pascal 法則。
-/

import Minilib.ChooseIdent

set_option autoImplicit false

namespace Minilib

namespace Binomial

theorem sumN_add (f g : Nat → Nat) : ∀ m, sumN (fun j => f j + g j) m = sumN f m + sumN g m
  | 0 => rfl
  | m + 1 => by
    show sumN (fun j => f j + g j) m + (f m + g m) = sumN f m + f m + (sumN g m + g m)
    rw [sumN_add f g m]; omega

theorem sumN_congr {f g : Nat → Nat} {m : Nat} (h : ∀ j, j < m → f j = g j) : sumN f m = sumN g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show sumN f m + f m = sumN g m + g m
    rw [ih (fun j hj => h j (by omega)), h m (by omega)]

theorem sumN_zero : ∀ m, sumN (fun _ => 0) m = 0
  | 0 => rfl
  | m + 1 => by show sumN (fun _ => 0) m + 0 = 0; rw [sumN_zero m]

/-- **Vandermonde 恆等式**。 -/
theorem vandermonde (n : Nat) : ∀ m r,
    sumN (fun k => choose m k * choose n (r - k)) (r + 1) = choose (m + n) r
  | 0, r => by
    rw [sumN_shift]
    have : sumN (fun j => choose 0 (j + 1) * choose n (r - (j + 1))) r = 0 := by
      rw [sumN_congr (g := fun _ => 0) (fun j _ => by show 0 * _ = 0; rw [Nat.zero_mul])]
      exact sumN_zero r
    rw [this, choose_zero_right, Nat.one_mul, Nat.sub_zero, Nat.zero_add, Nat.add_zero]
  | m + 1, 0 => by
    show 0 + choose (m + 1) 0 * choose n (0 - 0) = choose (m + 1 + n) 0
    rw [choose_zero_right, choose_zero_right, choose_zero_right]
  | m + 1, r + 1 => by
    rw [sumN_shift, show m + 1 + n = m + n + 1 by omega, choose_succ_succ,
      ← vandermonde n m r, ← vandermonde n m (r + 1), sumN_shift (fun k => choose m k * choose n (r + 1 - k))]
    have e : (fun j => choose (m + 1) (j + 1) * choose n (r + 1 - (j + 1)))
        = fun j => choose m j * choose n (r - j) + choose m (j + 1) * choose n (r + 1 - (j + 1)) := by
      funext j; rw [choose_succ_succ, Nat.add_mul, show r + 1 - (j + 1) = r - j by omega]
    rw [e, sumN_add, choose_zero_right, choose_zero_right]
    omega

end Binomial

end Minilib
