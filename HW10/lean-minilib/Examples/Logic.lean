/-
# Examples.Logic

邏輯的範例（同時是迴歸測試：編譯通過即所有範例成立）。
-/

import Minilib

set_option autoImplicit false

/-! ## 1. 邏輯（`Minilib.Logic`） -/

namespace Examples.Logic

open Minilib

/-- 排中律用於具體命題。 -/
example (P : Prop) : P ∨ ¬ P := em P

/-- 雙重否定消去。 -/
example : ¬ ¬ (2 + 2 = 4) → (2 + 2 = 4) := dne

/-- 德摩根律（合取版）。 -/
example : ¬ (1 = 2 ∧ 1 = 3) → ¬ (1 = 2) ∨ ¬ (1 = 3) := demorgan_and.mp

/-- 逆否命題。 -/
example (h : (1 : Nat) = 2 → (3 : Nat) = 4) : ¬ (3 = 4) → ¬ (1 = 2) :=
  contraposition h

/-- `¬∀ ↔ ∃¬`。 -/
example : ¬ (∀ n : Nat, n + 1 = n) ↔ ∃ n : Nat, ¬ (n + 1 = n) := not_forall

/-- Peano 歸納。 -/
example : ∀ n : Nat, n = n := peano_induction rfl (fun _ _ => rfl)

/-- **Russell 悖論**：沒有「所有不屬於自己的東西」所成的東西。 -/
example {α : Type} (r : α → α → Prop) : ¬ ∃ s, ∀ x, r x s ↔ ¬ r x x := russell r

end Examples.Logic
