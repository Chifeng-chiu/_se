/-
# Minilib.Log

自然對數 `log`：`exp` 在正實數上的反函數。**本層零公理**（`log` 用 `Classical.choose` 選原像）。

- 每個正數都是某個 `exp x`（`exists_exp_eq`，IVT 與 `1 + x ≤ exp x`）；`exp` 單射。
- `exp (log y) = y`（`y > 0`）、`log (exp x) = x`、`log 1 = 0`。
- **`log(xy) = log x + log y`**、`log(1/y) = −log y`、`log` 嚴格遞增。
- `log` 連續（由單調性直接給 δ）、**`log' = 1/x`**（`deriv_log`，用局部版反函數求導）。
-/

import Minilib.Exp

set_option autoImplicit false

namespace Minilib

namespace Log

open LinearOrderedField Ring CommRing Field Real RealAnalysis Series Exp

/-- `exp` 是單射。 -/
theorem exp_injective {x y : Real} (h : exp x = exp y) : x = y := by
  cases em (x = y) with
  | inl e => exact e
  | inr hne =>
    rcases le_total x y with hle | hle
    · exact absurd h (exp_lt_exp ⟨hle, hne⟩).right
    · exact absurd h.symm (exp_lt_exp ⟨hle, Ne.symm hne⟩).right

/-- `exp` 遞增（非嚴格）。 -/
theorem exp_le_exp {x y : Real} (h : x ≤ y) : exp x ≤ exp y := by
  cases em (x = y) with
  | inl e => rw [e]; exact le_refl _
  | inr hne => exact le_of_lt (exp_lt_exp ⟨h, hne⟩)

/-- `exp` 處處連續。 -/
theorem exp_continuousOn (a b : Real) : ContinuousOn exp a b :=
  fun t _ _ => continuousAt_of_deriv (deriv_exp t)

/-- **每個正數都是 `exp` 的值**：`y ≥ 1` 時在 `[0, y]` 上用 IVT（`exp y ≥ 1 + y ≥ y`）；
    `y < 1` 時對 `1/y` 求原像再取負號。 -/
theorem exists_exp_eq {y : Real} (hy : 0 < y) : ∃ x, exp x = y := by
  have big : ∀ z : Real, 1 ≤ z → ∃ x, exp x = z := fun z hz => by
    have hz0 : 0 ≤ z := le_trans _ _ _ zero_le_one hz
    obtain ⟨x, _, _, hx⟩ := IVT hz0 (exp_continuousOn 0 z) (by rw [exp_zero]; exact hz)
      (le_trans _ _ _ (le_add_of_nonneg_left zero_le_one) (one_add_le_exp hz0))
    exact ⟨x, hx⟩
  rcases le_total 1 y with h | h
  · exact big y h
  · obtain ⟨x, hx⟩ := big (inv y) (by have := inv_le_inv hy h; rwa [inv_one] at this)
    exact ⟨-x, by rw [exp_neg, hx, Field.inv_inv _ (Ne.symm hy.right)]⟩

open scoped Classical in
/-- **自然對數**：`y > 0` 時是 `exp x = y` 的唯一解；`y ≤ 0` 時定義為 `0`。 -/
noncomputable def log (y : Real) : Real :=
  if h : 0 < y then Classical.choose (exists_exp_eq h) else 0

/-- `exp (log y) = y`（`y > 0`）。 -/
theorem exp_log {y : Real} (hy : 0 < y) : exp (log y) = y := by
  unfold log
  simp only [hy, ↓reduceDIte]
  exact Classical.choose_spec (exists_exp_eq hy)

/-- `log (exp x) = x`。 -/
theorem log_exp (x : Real) : log (exp x) = x :=
  exp_injective (exp_log (exp_pos x))

theorem log_one : log 1 = 0 := by
  rw [← exp_zero, log_exp]

/-- **`log(xy) = log x + log y`**。 -/
theorem log_mul {x y : Real} (hx : 0 < x) (hy : 0 < y) : log (x * y) = log x + log y :=
  exp_injective (by rw [exp_log (mul_pos hx hy), exp_add, exp_log hx, exp_log hy])

/-- `log(1/y) = −log y`。 -/
theorem log_inv {y : Real} (hy : 0 < y) : log (inv y) = -log y :=
  exp_injective (by rw [exp_log (inv_pos hy), exp_neg, exp_log hy])

/-- **`log` 嚴格遞增**。 -/
theorem log_lt_log {x y : Real} (hx : 0 < x) (hxy : x < y) : log x < log y := by
  have hy : 0 < y := lt_trans hx hxy
  rcases le_total (log y) (log x) with h | h
  · have := exp_le_exp h
    rw [exp_log hx, exp_log hy] at this
    exact absurd (lt_of_lt_of_le hxy this) (lt_irrefl x)
  · exact ⟨h, fun e => hxy.right (by rw [← exp_log hx, e, exp_log hy])⟩

/-- `log` 在正數處連續：`exp(v − ε) < y < exp(v + ε)` ⇒ `|log y − v| < ε`。 -/
theorem log_continuousAt {a : Real} (ha : 0 < a) : ContinuousAt log a := by
  intro ε hε
  let v := log a
  have hlo : exp (v - ε) < a := by
    rw [← exp_log ha]; exact exp_lt_exp (sub_lt_self hε)
  have hhi : a < exp (v + ε) := by
    rw [← exp_log ha]; exact exp_lt_exp (lt_add_of_pos hε)
  refine ⟨min (a - exp (v - ε)) (exp (v + ε) - a), lt_min (sub_pos hlo) (sub_pos hhi), ?_⟩
  intro y _ hd
  have hd' : abs (y - a) < _ := hd
  have := min_le_left (a - exp (v - ε)) (exp (v + ε) - a)
  have := min_le_right (a - exp (v - ε)) (exp (v + ε) - a)
  have h1 : exp (v - ε) < y := by grind [abs]
  have h2 : y < exp (v + ε) := by grind [abs]
  have hy : 0 < y := lt_trans (exp_pos _) h1
  have l1 := log_lt_log (exp_pos _) h1
  have l2 := log_lt_log hy h2
  rw [log_exp] at l1 l2
  exact abs_sub_lt_of_lt l1 l2

/-- **`log' = 1/x`**（`x > 0`）：`exp` 的局部反函數求導。 -/
theorem deriv_log {y : Real} (hy : 0 < y) : HasDerivAt log y (inv y) := by
  have h := deriv_inverse_local (g := log) (deriv_exp (log y)) (exp_ne_zero (log y))
    (r := exp (log y)) (exp_pos _)
    (fun z hz => exp_log (by
      have := lt_of_abs_sub_lt_lo hz; rwa [sub_self] at this))
    (log_exp _) (by rw [exp_log hy]; exact log_continuousAt hy)
  rwa [exp_log hy] at h

end Log

end Minilib
