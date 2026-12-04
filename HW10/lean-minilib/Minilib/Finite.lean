/-
# Minilib.Finite

有限集合上的計數原理。**本層零公理**（碰撞形式用到 `Logic` 的排中律）。

- **鴿籠原理**（`pigeonhole_nat`）：把 `[0, n)` 單射地送進 `[0, m)`，則 `n ≤ m`。
- `Fin` 版（`Fin.le_of_injective`）：`Fin n → Fin m` 單射 ⇒ `n ≤ m`；
  沒有 `Fin (n + 1) → Fin n` 的單射。
- 碰撞形式（`pigeonhole`）：`m < n` 時任何 `Fin n → Fin m` 都有兩個不同的點撞在一起。

證明：對 `m` 歸納。把最後一隻鴿子 `n − 1` 佔用的籠子 `c` 拿掉，
其餘籠子重新編號成 `[0, m)`（`c` 以上的往下挪一格），剩下的鴿子仍是單射。
-/

import Minilib.Function

set_option autoImplicit false

namespace Minilib

/-- **鴿籠原理**（`Nat` 版）：`f` 把 `[0, n)` 單射地送進 `[0, m)`，則 `n ≤ m`。 -/
theorem pigeonhole_nat : ∀ (m n : Nat) (f : Nat → Nat), (∀ i, i < n → f i < m) →
    (∀ i j, i < n → j < n → f i = f j → i = j) → n ≤ m
  | 0, 0, _, _, _ => Nat.le_refl 0
  | 0, _ + 1, f, hf, _ => absurd (hf 0 (Nat.succ_pos _)) (Nat.not_lt_zero _)
  | _ + 1, 0, _, _, _ => Nat.zero_le _
  | m + 1, k + 1, f, hf, hinj => by
    -- 拿掉最後一隻鴿子的籠子 `c`，其上的籠子往下挪一格
    let c := f k
    let g := fun i => if f i < c then f i else f i - 1
    have hne : ∀ i, i < k → f i ≠ c := fun i hi h =>
      absurd (hinj i k (by omega) (by omega) h) (by omega)
    have hc : c < m + 1 := hf k (by omega)
    have hg : ∀ i, i < k → g i < m := by
      intro i hi
      have h1 := hf i (by omega)
      have h2 := hne i hi
      show (if f i < c then f i else f i - 1) < m
      split <;> omega
    have hginj : ∀ i j, i < k → j < k → g i = g j → i = j := by
      intro i j hi hj h
      have hi' := hne i hi
      have hj' := hne j hj
      apply hinj i j (by omega) (by omega)
      change (if f i < c then f i else f i - 1) = (if f j < c then f j else f j - 1) at h
      split at h <;> split at h <;> omega
    have := pigeonhole_nat m k g hg hginj
    omega

/-- **鴿籠原理**（`Fin` 版）：`Fin n → Fin m` 單射 ⇒ `n ≤ m`。 -/
theorem Fin.le_of_injective {n m : Nat} (f : Fin n → Fin m) (hf : Function.Injective f) :
    n ≤ m := by
  let g := fun i => if h : i < n then (f ⟨i, h⟩).val else 0
  apply pigeonhole_nat m n g
  · intro i hi
    show (if h : i < n then (f ⟨i, h⟩).val else 0) < m
    simp only [hi, ↓reduceDIte]
    exact (f ⟨i, hi⟩).isLt
  · intro i j hi hj h
    change (if h : i < n then (f ⟨i, h⟩).val else 0)
      = (if h : j < n then (f ⟨j, h⟩).val else 0) at h
    simp only [hi, hj, ↓reduceDIte] at h
    exact Fin.val_eq_of_eq (hf (Fin.ext h))

/-- 沒有 `Fin (n + 1) → Fin n` 的單射：`n + 1` 隻鴿子放不進 `n` 個籠子而不撞。 -/
theorem Fin.not_injective_succ (n : Nat) (f : Fin (n + 1) → Fin n) : ¬ Function.Injective f :=
  fun hf => absurd (Fin.le_of_injective f hf) (Nat.not_succ_le_self n)

/-- **鴿籠原理**（碰撞形式）：`m < n` 時，`Fin n → Fin m` 必有兩個不同的點撞在一起。 -/
theorem pigeonhole {n m : Nat} (f : Fin n → Fin m) (h : m < n) :
    ∃ i j, i ≠ j ∧ f i = f j :=
  by_contra fun hn =>
    absurd (Fin.le_of_injective f fun i j hij =>
      by_contra fun hne => hn ⟨i, j, hne, hij⟩) (Nat.not_le_of_gt h)

end Minilib
