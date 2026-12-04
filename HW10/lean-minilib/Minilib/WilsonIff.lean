/-
# Minilib.WilsonIff

**Wilson 定理的逆**，因而 **`n` 是質數 ⇔ `n ∣ (n − 1)! + 1`**（`n ≥ 2`）。**本層零公理**，依賴 `NumberTheory`。

- `prime_of_wilson`：`n` 的真因數 `d`（`1 ≤ d < n`）整除 `(n − 1)!`，又整除 `(n − 1)! + 1`，所以 `d = 1`。
- **`wilson_iff`**：與 `wilson` 合起來。
-/

import Minilib.NumberTheory

set_option autoImplicit false

namespace Minilib

namespace NumberTheory

/-- **Wilson 定理的逆**。 -/
theorem prime_of_wilson {n : Nat} (hn : 2 ≤ n) (h : (fact (n - 1) + 1) % n = 0) : Prime n := by
  refine ⟨hn, fun d hd => ?_⟩
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (fun e => by subst e; simp at hd; omega)
  have hdn := Nat.le_of_dvd (by omega) hd
  by_cases e : d = n
  · exact Or.inr e
  · left
    have h1 : d ∣ fact (n - 1) := dvd_fact hd1 (by omega)
    have h2 : d ∣ fact (n - 1) + 1 := Nat.dvd_trans hd (Nat.dvd_of_mod_eq_zero h)
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right h1).mp h2)

/-- **`n` 是質數 ⇔ `n ∣ (n − 1)! + 1`**（`n ≥ 2`）。 -/
theorem wilson_iff {n : Nat} (hn : 2 ≤ n) : Prime n ↔ (fact (n - 1) + 1) % n = 0 :=
  ⟨wilson, prime_of_wilson hn⟩

end NumberTheory

end Minilib
