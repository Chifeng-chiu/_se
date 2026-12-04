/-
# Minilib.Pi

**圓周率 `π`** 與 **Euler 恆等式** `e^{iπ} + 1 = 0`。**本層零公理**，只依賴 `CExp`（因而依賴 `Trig`）。

- `cos` 有正的零點（`exists_cos_eq_zero`）：否則 `cos > 0` 處處，`sin` 遞增、`sin 1 > 0`，
  由均值定理 `cos x ≤ cos 1 − sin 1·(x − 1)` 終將為負，矛盾。
- `π/2` 取為 `cos` 的**第一個**正零點（`halfPi`，`{t | cos 在 [0, t] 上為正}` 的上確界）：
  `cos (π/2) = 0`、`[0, π/2)` 上 `cos > 0`、`sin (π/2) = 1`。
- `π = π/2 + π/2`：`cos π = −1`、`sin π = 0`、`cos 2π = 1`、`sin 2π = 0`；**週期** `2π`；
  **Euler 恆等式** `e^{iπ} = −1`（`euler_identity`）與 `e^{2πi} = 1`。
-/

import Minilib.CExp

set_option autoImplicit false

namespace Minilib

namespace Trig

open LinearOrderedField Ring CommRing Field Real RealAnalysis Series Exp

theorem continuousOn_cos (a b : Real) : ContinuousOn cos a b :=
  fun t _ _ => continuousAt_of_deriv (deriv_cos t)

theorem continuousOn_sin (a b : Real) : ContinuousOn sin a b :=
  fun t _ _ => continuousAt_of_deriv (deriv_sin t)

/-- `cos` 在 `[0, X]` 的內部為正 ⇒ `sin` 在 `[0, X]` 上嚴格遞增。 -/
theorem sin_strictMono {X : Real} (h : ∀ t, 0 < t → t < X → 0 < cos t) :
    ∀ x y, 0 ≤ x → x < y → y ≤ X → sin x < sin y :=
  strictMono_of_deriv_pos (continuousOn_sin 0 X) (fun t _ _ => deriv_sin t) h

/-- **`cos` 有正的零點**。 -/
theorem exists_cos_eq_zero : ∃ x, 0 < x ∧ cos x = 0 := by
  refine by_contra fun hno => ?_
  -- 否則 `x ≥ 0` 時 `cos x > 0`（中間值定理）
  have hpos : ∀ x, 0 ≤ x → 0 < cos x := fun x hx => lt_of_not_ge fun hle => by
    have hx0 : x ≠ 0 := fun e => by rw [e, cos_zero] at hle; grind
    obtain ⟨z, hz0, hzx, hz⟩ := IVT (f := fun t => -cos t) (c := 0) hx
      (fun t _ _ => continuousAt_neg (continuousAt_of_deriv (deriv_cos t)))
      (by show -cos 0 ≤ 0; rw [cos_zero]; grind) (by show 0 ≤ -cos x; grind)
    have hz' : cos z = 0 := by have : -cos z = 0 := hz; grind
    have hzpos : 0 < z := ⟨hz0, fun e => by rw [← e, cos_zero] at hz'; grind⟩
    exact hno ⟨z, hzpos, hz'⟩
  have hmono : ∀ X, ∀ x y, 0 ≤ x → x < y → y ≤ X → sin x < sin y := fun X =>
    sin_strictMono fun t ht _ => hpos t (le_of_lt ht)
  have hs1 : 0 < sin 1 := by
    have := hmono 1 0 1 (le_refl 0) zero_lt_one (le_refl 1); rwa [sin_zero] at this
  -- `x = 2 + cos 1 / sin 1`：`cos x < cos 1 − sin 1·(x − 1) = −sin 1 < 0`
  have hk := Field.mul_inv_cancel _ (Ne.symm hs1.right)
  obtain ⟨x, hx⟩ : ∃ x, x = 2 + cos 1 * Field.inv (sin 1) := ⟨_, rfl⟩
  have hq : 0 < cos 1 * Field.inv (sin 1) := mul_pos (hpos 1 (le_of_lt zero_lt_one)) (inv_pos hs1)
  have hx1 : 1 < x := by rw [hx]; have := Real.two_pos; grind
  obtain ⟨c, hc1, hcx, hc⟩ := mvt_sub (f := cos) (f' := fun t => -sin t) (continuousOn_cos 1 x)
    (fun t _ _ => deriv_cos t) (le_refl 1) hx1 (le_refl x)
  have hsc : sin 1 < sin c := hmono x 1 c (le_of_lt zero_lt_one) hc1 (le_of_lt hcx)
  have hm := mul_lt_mul_right hsc (sub_pos hx1)
  have he : sin 1 * (x - 1) = sin 1 + cos 1 := by rw [hx]; grind
  have := hpos x (by grind)
  grind

/-- **`cos` 的第一個正零點存在**：`θ > 0`、`cos θ = 0`、`[0, θ)` 上 `cos > 0`。
    `θ` 取 `{t ∈ [0, x₀] | cos 在 [0, t] 上為正}` 的上確界（`x₀` 是某個零點）。 -/
theorem exists_first_zero : ∃ θ, 0 < θ ∧ cos θ = 0 ∧ ∀ s, 0 ≤ s → s < θ → 0 < cos s := by
  obtain ⟨x0, hx0, hcx0⟩ := exists_cos_eq_zero
  let T : Set Real := fun t => 0 ≤ t ∧ t ≤ x0 ∧ ∀ s, 0 ≤ s → s ≤ t → 0 < cos s
  have h0T : (0 : Real) ∈ T := ⟨le_refl 0, le_of_lt hx0, fun s h1 h2 => by
    rw [le_antisymm s 0 h2 h1, cos_zero]; exact zero_lt_one⟩
  have hbd : ∃ b, ∀ t ∈ T, t ≤ b := ⟨x0, fun t ht => ht.2.1⟩
  obtain ⟨θ, hθ⟩ := completeness T ⟨0, h0T⟩ hbd
  have hθ0 : 0 ≤ θ := hθ.1 0 h0T
  have hθx0 : θ ≤ x0 := hθ.2 x0 (fun t ht => ht.2.1)
  have hbelow : ∀ s, 0 ≤ s → s < θ → 0 < cos s := fun s hs hsθ => by
    obtain ⟨t, htT, hlt⟩ := exists_lt_of_sup (sub_pos hsθ) ⟨0, h0T⟩ hbd hθ
    exact htT.2.2 s hs (by grind)
  have hcont : TendsTo cos θ (cos θ) := continuousAt_of_deriv (deriv_cos θ)
  -- `cos θ > 0` 不可能：右邊一小段仍為正，`θ` 就不是上界
  have hnotpos : ¬ 0 < cos θ := fun hp => by
    obtain ⟨δ, hδ, hb⟩ := tendsTo_eventually_pos hp hcont
    have hθlt : θ < x0 := ⟨hθx0, fun e => by rw [e, hcx0] at hp; exact lt_irrefl _ hp⟩
    have hm : 0 < min δ (x0 - θ) := lt_min hδ (sub_pos hθlt)
    have := half_pos hm
    have := half_lt_self hm
    have := min_le_left δ (x0 - θ)
    have := min_le_right δ (x0 - θ)
    obtain ⟨t, ht⟩ : ∃ t, t = θ + half (min δ (x0 - θ)) := ⟨_, rfl⟩
    have htT : t ∈ T := ⟨by grind, by grind, fun s hs hst => by
      by_cases h1 : s < θ
      · exact hbelow s hs h1
      · by_cases h2 : s = θ
        · rw [h2]; exact hp
        · exact hb s h2 (show abs (s - θ) < δ by grind [abs])⟩
    have := hθ.1 t htT
    grind
  -- `cos θ < 0` 不可能：左邊附近的點有 `cos > 0`
  have hnotneg : ¬ cos θ < 0 := fun hn => by
    obtain ⟨δ, hδ, hb⟩ := tendsTo_eventually_pos (neg_pos_of_neg hn) (lim_neg hcont)
    have hθpos : 0 < θ := ⟨hθ0, fun e => by rw [← e, cos_zero] at hn; grind⟩
    have hm : 0 < min δ θ := lt_min hδ hθpos
    have := half_pos hm
    have := half_lt_self hm
    have := min_le_left δ θ
    have := min_le_right δ θ
    obtain ⟨s, hs⟩ : ∃ s, s = θ - half (min δ θ) := ⟨_, rfl⟩
    have h1 := hbelow s (by grind) (by grind)
    have h2 : 0 < -cos s := hb s (by grind) (show abs (s - θ) < δ by grind [abs])
    grind
  have hzero : cos θ = 0 := le_antisymm _ _ (le_of_not_lt hnotpos) (le_of_not_lt hnotneg)
  exact ⟨θ, ⟨hθ0, fun e => by rw [← e, cos_zero] at hzero; grind⟩, hzero, hbelow⟩

/-- **`π/2`**：`cos` 的第一個正零點。 -/
noncomputable def halfPi : Real := Classical.choose exists_first_zero

theorem halfPi_pos : 0 < halfPi := (Classical.choose_spec exists_first_zero).1

theorem cos_halfPi : cos halfPi = 0 := (Classical.choose_spec exists_first_zero).2.1

theorem cos_pos_of_lt_halfPi {s : Real} (h0 : 0 ≤ s) (h : s < halfPi) : 0 < cos s :=
  (Classical.choose_spec exists_first_zero).2.2 s h0 h

/-- `sin (π/2) = 1`：`sin² = 1` 且 `sin` 在 `[0, π/2]` 上遞增、`sin 0 = 0`。 -/
theorem sin_halfPi : sin halfPi = 1 := by
  have hpos : 0 < sin halfPi := by
    have := sin_strictMono (X := halfPi) (fun t ht h => cos_pos_of_lt_halfPi (le_of_lt ht) h)
      0 halfPi (le_refl 0) halfPi_pos (le_refl _)
    rwa [sin_zero] at this
  have h := sin_sq_add_cos_sq halfPi
  rw [cos_halfPi] at h
  have hf : (sin halfPi - 1) * (sin halfPi + 1) = 0 := by grind
  rcases Field.mul_eq_zero _ _ hf with h1 | h1
  · grind
  · exfalso; grind

/-- **圓周率** `π = 2 · (π/2)`。 -/
noncomputable def pi : Real := halfPi + halfPi

theorem pi_pos : 0 < pi := by have := halfPi_pos; unfold pi; grind

theorem cos_pi : cos pi = -1 := by
  have := (sin_add_cos_add halfPi halfPi).2
  unfold pi; rw [this, cos_halfPi, sin_halfPi]; grind

theorem sin_pi : sin pi = 0 := by
  have := (sin_add_cos_add halfPi halfPi).1
  unfold pi; rw [this, cos_halfPi]; grind

theorem cos_two_pi : cos (pi + pi) = 1 := by
  rw [(sin_add_cos_add pi pi).2, cos_pi, sin_pi]; grind

theorem sin_two_pi : sin (pi + pi) = 0 := by
  rw [(sin_add_cos_add pi pi).1, cos_pi, sin_pi]; grind

/-- **週期 `2π`**。 -/
theorem sin_add_two_pi (x : Real) : sin (x + (pi + pi)) = sin x := by
  rw [(sin_add_cos_add x (pi + pi)).1, cos_two_pi, sin_two_pi]; grind

theorem cos_add_two_pi (x : Real) : cos (x + (pi + pi)) = cos x := by
  rw [(sin_add_cos_add x (pi + pi)).2, cos_two_pi, sin_two_pi]; grind

/-- `sin (x + π) = −sin x`、`cos (x + π) = −cos x`。 -/
theorem sin_add_pi (x : Real) : sin (x + pi) = -sin x := by
  rw [(sin_add_cos_add x pi).1, cos_pi, sin_pi]; grind

theorem cos_add_pi (x : Real) : cos (x + pi) = -cos x := by
  rw [(sin_add_cos_add x pi).2, cos_pi, sin_pi]; grind

end Trig

namespace Complex

open Trig

/-- **Euler 恆等式** `e^{iπ} = −1`（即 `e^{iπ} + 1 = 0`）。 -/
theorem euler_identity : cexp (I * ofReal pi) = -1 := by
  rw [cexp_I_mul]; exact ext (by simp [cos_pi] <;> grind) (by simp [sin_pi] <;> grind)

theorem euler_identity' : cexp (I * ofReal pi) + 1 = 0 := by
  rw [euler_identity]; exact ext (by simp <;> grind) (by simp <;> grind)

/-- `e^{2πi} = 1`，以及 `cis` 的週期 `2π`。 -/
theorem cexp_two_pi_I : cexp (I * ofReal (pi + pi)) = 1 := by
  rw [cexp_I_mul]; exact ext (by simp [cos_two_pi] <;> grind) (by simp [sin_two_pi] <;> grind)

theorem cis_add_two_pi (x : Real) : cis (x + (pi + pi)) = cis x :=
  ext (by simp [cos_add_two_pi]) (by simp [sin_add_two_pi])

end Complex

end Minilib
