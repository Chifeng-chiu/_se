/-
# Minilib.WeightedAMGM

**加權算幾不等式**：`aₖ > 0`、`wₖ > 0`、`Σ wₖ = 1` ⇒ `exp(Σ wₖ log aₖ) ≤ Σ wₖ aₖ`
（即 `Π aₖ^{wₖ} ≤ Σ wₖ aₖ`）。**本層零公理**（用到完備性：`exp`、`log`），依賴 `ExpIneq`、`JensenN`。

- 令 `A = Σ wₖ aₖ > 0`。`log aₖ = log A + log(aₖ/A) ≤ log A + aₖ/A − 1`（`log y ≤ y − 1`）。
- 乘上 `wₖ` 相加：`Σ wₖ log aₖ ≤ log A + (Σ wₖaₖ)/A − Σ wₖ = log A`，兩邊取 `exp`。
-/

import Minilib.ExpIneq
import Minilib.JensenN

set_option autoImplicit false

namespace Minilib

namespace Log

open LinearOrderedField Ring CommRing Field Real RealAnalysis Series Exp

/-- **加權算幾不等式** `exp(Σ wₖ log aₖ) ≤ Σ wₖ aₖ`。 -/
theorem weighted_am_gm {a w : Nat → Real} (ha : ∀ k, 0 < a k) (hw : ∀ k, 0 < w k) (n : Nat)
    (h1 : partialSum w (n + 1) = 1) :
    exp (partialSum (fun k => w k * log (a k)) (n + 1)) ≤ partialSum (fun k => w k * a k) (n + 1) := by
  obtain ⟨A, hA⟩ : ∃ A, A = partialSum (fun k => w k * a k) (n + 1) := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; exact partialSum_pos (fun k => mul_pos (hw k) (ha k)) n
  have iA : A * inv A = 1 := mul_inv_cancel A (fun e => hA0.2 e.symm)
  -- 逐項：`wₖ log aₖ ≤ wₖ (log A + aₖ/A − 1)`
  have hterm : ∀ k, w k * log (a k) ≤ w k * log A + inv A * (w k * a k) - w k := fun k => by
    have hy : 0 < a k * inv A := mul_pos (ha k) (inv_pos hA0)
    have hl : log (a k) = log A + log (a k * inv A) := by
      rw [← log_mul hA0 hy]; congr 1
      rw [CommRing.mul_comm (a k), ← mul_assoc, iA, one_mul]
    have := log_le_sub_one hy
    have := mul_le_mul_right this (le_of_lt (hw k))
    rw [hl]; grind
  have hs := Exp.partialSum_le hterm (n + 1)
  rw [partialSum_sub, partialSum_add, partialSum_const_mul, ← hA, h1] at hs
  have hs' : partialSum (fun k => w k * log (a k)) (n + 1) ≤ log A := by
    have : partialSum (fun k => w k * log A) (n + 1) = log A * partialSum w (n + 1) := by
      rw [← partialSum_const_mul]; congr 1; funext k; exact CommRing.mul_comm _ _
    rw [this, h1] at hs; grind
  have := exp_le_exp hs'; rw [exp_log hA0] at this; rw [← hA]; exact this

end Log

end Minilib
