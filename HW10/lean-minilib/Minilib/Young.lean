/-
# Minilib.Young

**Young 不等式** `ab ≤ aᵖ/p + b^q/q`（`a, b > 0`、`p, q > 0`、`1/p + 1/q = 1`）。
**本層零公理**（用到完備性），依賴 `Rpow`、`ExpIneq`。

- `two_point_am_gm`：`s, t > 0`、`s + t = 1` ⇒ `exp(s log A + t log B) ≤ sA + tB`
  （`log A ≤ log M + A/M − 1`，`M = sA + tB`）。
- **`young`**：取 `A = aᵖ`、`B = b^q`、`s = 1/p`、`t = 1/q`，則 `s log A + t log B = log a + log b`。
-/

import Minilib.Rpow
import Minilib.ExpIneq

set_option autoImplicit false

namespace Minilib

namespace Log

open LinearOrderedField Ring CommRing Field Real RealAnalysis Series Exp

/-- 兩點加權算幾 `exp(s log A + t log B) ≤ sA + tB`。 -/
theorem two_point_am_gm {s t A B : Real} (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1)
    (hA : 0 < A) (hB : 0 < B) : exp (s * log A + t * log B) ≤ s * A + t * B := by
  obtain ⟨M, hM⟩ : ∃ M, M = s * A + t * B := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; have := mul_pos hs hA; have := mul_pos ht hB; grind
  have iM : M * inv M = 1 := mul_inv_cancel M (fun e => hM0.2 e.symm)
  have bound : ∀ X : Real, 0 < X → log X ≤ log M + X * inv M - 1 := fun X hX => by
    have hy : 0 < X * inv M := mul_pos hX (inv_pos hM0)
    have hl : log X = log M + log (X * inv M) := by
      rw [← log_mul hM0 hy]; congr 1
      rw [CommRing.mul_comm X, ← mul_assoc, iM, one_mul]
    have := log_le_sub_one hy; grind
  have h1 := mul_le_mul_right (bound A hA) (le_of_lt hs)
  have h2 := mul_le_mul_right (bound B hB) (le_of_lt ht)
  have key : s * log A + t * log B ≤ log M := by
    have e : (s * A + t * B) * inv M = 1 := by rw [← hM, iM]
    have e2 : log M * s + log M * t = log M := by rw [← left_distrib, hst, mul_one]
    have e3 : A * inv M * s + B * inv M * t = 1 := by rw [← e]; grind
    have e4 : (log M + A * inv M - 1) * s + (log M + B * inv M - 1) * t
        = (log M * s + log M * t) + (A * inv M * s + B * inv M * t) - (s + t) := by grind
    rw [e2, e3, hst] at e4
    grind
  have := exp_le_exp key; rw [exp_log hM0] at this; rw [← hM]; exact this

/-- **Young 不等式** `ab ≤ aᵖ/p + b^q/q`。 -/
theorem young {a b p q : Real} (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q)
    (hpq : inv p + inv q = 1) :
    a * b ≤ inv p * rpow a p + inv q * rpow b q := by
  have ip : inv p * p = 1 := inv_mul_cancel p (fun e => hp.2 e.symm)
  have iq : inv q * q = 1 := inv_mul_cancel q (fun e => hq.2 e.symm)
  have h := two_point_am_gm (inv_pos hp) (inv_pos hq) hpq (rpow_pos a p) (rpow_pos b q)
  rw [log_rpow, log_rpow] at h
  have e : inv p * (p * log a) + inv q * (q * log b) = log a + log b := by
    rw [← mul_assoc, ip, ← mul_assoc, iq, one_mul, one_mul]
  rw [e, exp_add, exp_log ha, exp_log hb] at h
  exact h

end Log

end Minilib
