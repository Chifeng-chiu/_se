/-
# Minilib.Prob

機率空間的公理化（類別 `ProbSpace`）與由公理推出的定理。

## 公理清單（類別 `ProbSpace` 欄位）
- `P`：機率測度 `Set Ω → Real`。
- `p_nonneg`：`0 ≤ P s`。
- `p_empty`：`P ∅ = 0`。
- `p_full`：`P univ = 1`。
- `p_add`：不相交可加。

定理：補集公式、單調性、容斥、Boole 不等式、條件機率、**Bayes 定理**、全機率公式（二分割）、
獨立性。具體模型（均勻分佈）與 n-ary 全機率公式在 `DiscreteProb`。
-/

import Minilib.Set
import Minilib.Real

set_option autoImplicit false

namespace Minilib


/-- 兩集合不相交。 -/
def Set.Disjoint {α : Type} (s t : Set α) : Prop := ∀ a, ¬ (a ∈ s ∧ a ∈ t)

/-- 有限可加機率空間。 -/
class ProbSpace (Ω : Type) where
  P : Set Ω → Real
  p_nonneg : ∀ s : Set Ω, 0 ≤ P s
  p_empty : P ∅ = 0
  p_full : P Set.univ = 1
  p_add : ∀ s t : Set Ω, Set.Disjoint s t → P s + P t = P (s ∪ t)

namespace ProbSpace

open Ring LinearOrderedField Field Real

variable {Ω : Type} [ProbSpace Ω]

open Set Real

/-- 全集分解：`P s + P sᶜ = 1`。 -/
theorem p_add_compl (s : Set Ω) : P s + P (compl s) = 1 := by
  have hd : Disjoint s (compl s) := by
    intro a hpair
    exact hpair.right hpair.left
  rw [p_add s (compl s) hd, union_compl, p_full]

/-- 補集公式：`P sᶜ = 1 − P s`。 -/
theorem p_compl (s : Set Ω) : P (compl s) = 1 - P s := by
  calc P (compl s) = 0 + P (compl s) := (zero_add _).symm
    _ = (-(P s) + P s) + P (compl s) := by rw [add_left_neg (P s)]
    _ = -(P s) + (P s + P (compl s)) := add_assoc _ _ _
    _ = -(P s) + 1 := by rw [p_add_compl]
    _ = 1 - P s := by rw [sub_eq_add_neg, add_comm]

/-- 機率不超過一。 -/
theorem p_le_one (s : Set Ω) : P s ≤ 1 := by
  have h1 : P s ≤ P s + P (compl s) := le_add_of_nonneg_right (p_nonneg _)
  rw [p_add_compl] at h1
  exact h1

/-- 單調性：子事件的機率不超過父事件。 -/
theorem p_mono {s t : Set Ω} (hsub : s ⊆ t) : P s ≤ P t := by
  have hsplit : t = s ∪ (t \ s) := Set.eq_union_diff hsub
  have hdisj : Set.Disjoint s (t \ s) := by
    intro a hpair
    have hp : a ∈ t ∧ ¬ a ∈ s := hpair.right
    exact hp.right hpair.left
  have h1 := p_add s (t \ s) hdisj
  rw [← hsplit] at h1
  have h2 : P s ≤ P s + P (t \ s) := le_add_of_nonneg_right (p_nonneg (t \ s))
  rwa [h1] at h2

/-- 容斥公式：`P (s ∪ t) = P s + P t − P (s ∩ t)`。 -/
theorem p_union (s t : Set Ω) : P (s ∪ t) = P s + P t - P (s ∩ t) := by
  -- `s ∪ t = s ⊔ (t \ s)`、`t = (s ∩ t) ⊔ (t \ s)`（不交併）
  have h1 := p_add s (t \ s) (fun a (h : a ∈ s ∧ a ∈ t ∧ ¬ a ∈ s) => h.2.2 h.1)
  have h2 := p_add (s ∩ t) (t \ s) (fun a (h : (a ∈ s ∧ a ∈ t) ∧ a ∈ t ∧ ¬ a ∈ s) => h.2.2 h.1.1)
  rw [show s ∪ (t \ s) = s ∪ t from Set.ext fun a =>
    show a ∈ s ∨ (a ∈ t ∧ ¬ a ∈ s) ↔ a ∈ s ∨ a ∈ t by grind] at h1
  rw [show (s ∩ t) ∪ (t \ s) = t from Set.ext fun a =>
    show (a ∈ s ∧ a ∈ t) ∨ (a ∈ t ∧ ¬ a ∈ s) ↔ a ∈ t by grind] at h2
  grind

/-- **Boole 不等式（聯集上界）**：`P(s ∪ t) ≤ P s + P t`。 -/
theorem p_union_le (s t : Set Ω) : P (s ∪ t) ≤ P s + P t := by
  rw [p_union]; exact sub_le_self (p_nonneg _)

/-- 補集的容斥形式。 -/
theorem p_compl_union (s t : Set Ω) :
    P (compl (s ∪ t)) = 1 - (P s + P t - P (s ∩ t)) := by
  rw [p_compl, p_union]

/-- 交集機率不超過左事件。 -/
theorem p_inter_le_left (s t : Set Ω) : P (s ∩ t) ≤ P s :=
  p_mono (inter_subset_left s t)

/-- 交集機率不超過右事件。 -/
theorem p_inter_le_right (s t : Set Ω) : P (s ∩ t) ≤ P t :=
  p_mono (inter_subset_right s t)

/-- 差集機率不超過被減事件。 -/
theorem p_diff_le (s t : Set Ω) : P (t \ s) ≤ P t :=
  p_mono (diff_subset t s)

/-! ## 條件機率與 Bayes 定理 -/

/-- 條件機率 `P(s | t) = P (s ∩ t) / P t`（`P t ≠ 0` 時才有意義）。 -/
noncomputable def p_cond (s t : Set Ω) (_ht : P t ≠ 0) : Real :=
  P (s ∩ t) / P t

/-- 條件機率不超過一。 -/
theorem p_cond_le_one (s t : Set Ω) (ht : P t ≠ 0) : p_cond s t ht ≤ 1 := by
  show P (s ∩ t) * inv (P t) ≤ 1
  have hpt : 0 < P t := ⟨p_nonneg t, Ne.symm ht⟩
  have h1 : P (s ∩ t) * inv (P t) ≤ P t * inv (P t) :=
    mul_le_mul_right (p_inter_le_right s t) (le_of_lt (inv_pos hpt))
  rw [mul_inv_cancel (P t) ht] at h1
  exact h1

/-- 自身條件機率為一。 -/
theorem p_cond_self (s : Set Ω) (hs : P s ≠ 0) : p_cond s s hs = 1 := by
  show P (s ∩ s) / P s = 1
  rw [inter_self]
  exact div_self (P s) hs

/-- Bayes 定理：`P(s | t) = P(t | s) · P(s) / P(t)`。 -/
theorem bayes (s t : Set Ω) (hs : P s ≠ 0) (ht : P t ≠ 0) :
    p_cond s t ht = p_cond t s hs * P s / P t := by
  show P (s ∩ t) * inv (P t) = (P (t ∩ s) * inv (P s)) * P s * inv (P t)
  rw [inter_comm s t, Ring.mul_assoc (P (t ∩ s)) (inv (P s)) (P s),
    inv_mul_cancel (P s) hs, Ring.mul_one]

/-- 全機率公式（二分割）：`t₁ ∪ t₂ = univ` 且不相交時
    `P s = P (s ∩ t₁) + P (s ∩ t₂)`。 -/
theorem p_total (s t₁ t₂ : Set Ω) (hcov : t₁ ∪ t₂ = univ) (hdisj : Disjoint t₁ t₂) :
    P s = P (s ∩ t₁) + P (s ∩ t₂) := by
  have hsplit : s = s ∩ t₁ ∪ s ∩ t₂ := by
    rw [← inter_distrib_left, hcov, inter_univ]
  have hd : Disjoint (s ∩ t₁) (s ∩ t₂) := by
    intro a hpair
    have h1 : a ∈ s ∧ a ∈ t₁ := hpair.left
    have h2 : a ∈ s ∧ a ∈ t₂ := hpair.right
    exact hdisj a ⟨h1.right, h2.right⟩
  conv =>
    lhs
    rw [hsplit]
  exact (p_add (s ∩ t₁) (s ∩ t₂) hd).symm

/-- 條件機率的可加性：`s₁ ∩ s₂ = ∅` 時
    `P(s₁∪s₂ | t) = P(s₁|t) + P(s₂|t)`。 -/
theorem p_cond_add (s₁ s₂ t : Set Ω) (h : Disjoint s₁ s₂) (ht : P t ≠ 0) :
    p_cond (s₁ ∪ s₂) t ht = p_cond s₁ t ht + p_cond s₂ t ht := by
  show P ((s₁ ∪ s₂) ∩ t) / P t = P (s₁ ∩ t) / P t + P (s₂ ∩ t) / P t
  rw [← Field.div_add_distrib (P (s₁ ∩ t)) (P (s₂ ∩ t)) (P t)]
  have hsplit : (s₁ ∪ s₂) ∩ t = (s₁ ∩ t) ∪ (s₂ ∩ t) := inter_distrib_right t s₁ s₂
  have hd : Disjoint (s₁ ∩ t) (s₂ ∩ t) := by
    intro a hpair
    have h1 : a ∈ s₁ ∧ a ∈ t := hpair.left
    have h2 : a ∈ s₂ ∧ a ∈ t := hpair.right
    exact h a ⟨h1.left, h2.left⟩
  rw [hsplit, p_add (s₁ ∩ t) (s₂ ∩ t) hd]

/-- 差集公式：`P (s \ t) = P s − P (s ∩ t)`。 -/
theorem p_diff (s t : Set Ω) : P (s \ t) = P s - P (s ∩ t) := by
  have hsplit : s = (s ∩ t) ∪ (s \ t) := by
    refine Set.ext fun a => ?_
    constructor
    · intro h
      cases em (a ∈ t) with
      | inl ht => exact Or.inl ⟨h, ht⟩
      | inr hnt => exact Or.inr ⟨h, hnt⟩
    · intro h
      cases h with
      | inl hst => exact hst.left
      | inr hd => exact hd.left
  have hdisj : Set.Disjoint (s ∩ t) (s \ t) := by
    intro a hpair
    have hp1 : a ∈ s ∧ a ∈ t := hpair.left
    have hp2 : a ∈ s ∧ ¬ a ∈ t := hpair.right
    exact hp2.right hp1.right
  have hp := p_add (s ∩ t) (s \ t) hdisj
  rw [← hsplit] at hp
  exact eq_sub_of_add_eq hp

end ProbSpace

/-! ## 獨立性 -/

namespace ProbSpace

open Set Ring CommRing Field ProbSpace Real

variable {Ω : Type} [ProbSpace Ω]

/-- 兩事件獨立：`P (s ∩ t) = P s · P t`。 -/
def Independent (s t : Set Ω) : Prop := P (s ∩ t) = P s * P t

/-- 獨立性對稱。 -/
theorem independent_symm {s t : Set Ω} (h : Independent s t) : Independent t s := by
  show P (t ∩ s) = P t * P s
  rw [inter_comm t s, h, mul_comm]

/-- 與補集事件獨立（左側）。 -/
theorem independent_compl_left {s t : Set Ω} (h : Independent s t) :
    Independent (compl s) t := by
  show P (compl s ∩ t) = P (compl s) * P t
  have h1 : compl s ∩ t = t \ s := by
    refine ext fun a => ?_
    constructor
    · intro hh; exact ⟨hh.right, hh.left⟩
    · intro hh; exact ⟨hh.right, hh.left⟩
  rw [h1, p_diff t s, inter_comm t s, h, p_compl s,
    sub_eq_add_neg (1) (P s), right_distrib, one_mul, neg_mul,
    sub_eq_add_neg (P t) (P s * P t)]

/-- 與補集事件獨立（右側）。 -/
theorem independent_compl_right {s t : Set Ω} (h : Independent s t) :
    Independent s (compl t) := by
  show P (s \ t) = P s * P (compl t)
  rw [p_diff s t, h, p_compl t, sub_eq_add_neg (1) (P t), left_distrib, mul_one,
    mul_neg, sub_eq_add_neg (P s) (P s * P t)]

/-- 獨立性與條件機率的等價。 -/
theorem independent_iff_cond (s t : Set Ω) (ht : P t ≠ 0) :
    Independent s t ↔ p_cond s t ht = P s := by
  show P (s ∩ t) = P s * P t ↔ P (s ∩ t) * inv (P t) = P s
  constructor
  · intro h
    rw [h, mul_comm (P s) (P t), mul_assoc (P t) (P s) (inv (P t)),
      mul_comm (P s) (inv (P t)), ← mul_assoc (P t) (inv (P t)) (P s),
      mul_inv_cancel (P t) ht, one_mul]
  · intro h
    have h1 : P (s ∩ t) * inv (P t) * P t = P s * P t := by rw [h]
    rw [mul_assoc, inv_mul_cancel (P t) ht, mul_one] at h1
    exact h1

end ProbSpace

end Minilib
