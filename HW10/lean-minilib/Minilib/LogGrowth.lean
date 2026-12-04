/-
# Minilib.LogGrowth

**對數成長慢於線性**：對每個 `ε > 0`，`x` 夠大時 `log x ≤ ε·x`。**本層零公理**，依賴 `ExpGrowth`。

- 由 v1.41（`n = 1`）：`y ≥ M` ⇒ `y ≤ ε·exp y`。令 `y = log x`：`x ≥ exp M` ⇒ `log x ≥ M`（`log` 遞增），
  於是 `log x ≤ ε·exp(log x) = ε·x`。
-/

import Minilib.ExpGrowth

set_option autoImplicit false

namespace Minilib

namespace Log

open LinearOrderedField Ring CommRing Field Real RealAnalysis Series Exp

/-- **`x` 夠大時 `log x ≤ ε·x`**。 -/
theorem log_le_eps_mul {ε : Real} (hε : 0 < ε) : ∃ M, ∀ x, M ≤ x → log x ≤ ε * x := by
  obtain ⟨M, hM⟩ := npow_le_eps_exp 1 hε
  refine ⟨exp M, fun x hx => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le (exp_pos M) hx
  have hlog : M ≤ log x := by
    by_cases h : M ≤ log x
    · exact h
    · have := exp_lt_exp (show log x < M by grind); rw [exp_log hx0] at this; grind
  have := hM (log x) hlog
  rw [exp_log hx0] at this
  have e : npow (log x) 1 = log x := by show One.one * log x = log x; exact one_mul _
  rw [e] at this; exact this

end Log

end Minilib
