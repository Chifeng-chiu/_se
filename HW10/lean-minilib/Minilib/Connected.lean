/-
# Minilib.Connected

**連通性**。**本層零公理**（用到完備性），依賴 `CompactInterval`。

- `IsConnected T K`：`K` 不能被兩個開集 `U, V` 分成兩個不交、非空的部分。
- **連通集的連續像是連通的**（原像給出分割）。
- **`[a, b]` 是連通的**：若 `a ∈ U`，用 `interval_induction` 證「`[a, x] ⊆ U`」一路推到 `b`；
  推進到 `V` 的點時會在 `U ∩ V ∩ [a, b]` 裡找到一點，矛盾。
-/

import Minilib.CompactInterval

set_option autoImplicit false

namespace Minilib

namespace TopSp

open Set LinearOrderedField Ring CommRing Field Real RealAnalysis

/-- **連通**。 -/
def IsConnected {α : Type} (T : TopSpace α) (K : Set α) : Prop :=
  ∀ U V, T.IsOpen U → T.IsOpen V → (∀ x, x ∈ K → x ∈ U ∨ x ∈ V) → (∀ x, x ∈ K → x ∈ U → x ∈ V → False) →
    (∃ x, x ∈ K ∧ x ∈ U) → (∃ x, x ∈ K ∧ x ∈ V) → False

/-- **連通集的連續像是連通的**。 -/
theorem connected_image {α β : Type} {T : TopSpace α} {T' : TopSpace β} {f : α → β} (hf : Continuous T T' f)
    {K : Set α} (hK : IsConnected T K) : IsConnected T' (image f K) :=
  fun U V hU hV hcov hdis ⟨_, ⟨x, hx, rfl⟩, hxU⟩ ⟨_, ⟨y, hy, rfl⟩, hyV⟩ =>
    hK (preimage f U) (preimage f V) (hf U hU) (hf V hV) (fun z hz => hcov (f z) ⟨z, hz, rfl⟩)
      (fun z hz h1 h2 => hdis (f z) ⟨z, hz, rfl⟩ h1 h2) ⟨x, hx, hxU⟩ ⟨y, hy, hyV⟩

/-- `a ∈ U` 時的情形。 -/
theorem interval_in_U {a b : Real} (hab : a ≤ b) {U V : Set Real}
    (hU : (metricTop Real Real).IsOpen U) (hV : (metricTop Real Real).IsOpen V)
    (hcov : ∀ x, a ≤ x → x ≤ b → x ∈ U ∨ x ∈ V) (hdis : ∀ x, a ≤ x → x ≤ b → x ∈ U → x ∈ V → False)
    (haU : a ∈ U) : ∀ y, a ≤ y → y ≤ b → y ∈ U := by
  have key := interval_induction hab (fun x => ∀ y, a ≤ y → y ≤ x → y ∈ U)
    (fun y h1 h2 => by rw [le_antisymm _ _ h2 h1]; exact haU)
    (fun s h1 h2 => by
      rcases hcov s h1 h2 with hs | hs
      · obtain ⟨δ, hδ, hb⟩ := hU s hs
        refine ⟨δ, hδ, fun x hx1 hx2 hxa hPx t ht1 ht2 ht3 y hy1 hy2 => ?_⟩
        by_cases hyx : y ≤ x
        · exact hPx y hy1 hyx
        · exact hb y (by rw [dist_eq_abs]; grind [LinearOrderedField.abs])
      · obtain ⟨δ, hδ, hb⟩ := hV s hs
        refine ⟨δ, hδ, fun x hx1 hx2 hxa hPx t _ _ _ => absurd (hdis x hxa (by grind) (hPx x hxa (le_refl x))
          (hb x (by rw [dist_eq_abs]; grind [LinearOrderedField.abs]))) id⟩)
  intro y h1 h2
  exact key y h1 h2

/-- **`[a, b]` 是連通的**。 -/
theorem connected_Icc {a b : Real} (hab : a ≤ b) :
    IsConnected (metricTop Real Real) (fun x => a ≤ x ∧ x ≤ b) := by
  intro U V hU hV hcov hdis ⟨x, hx, hxU⟩ ⟨y, hy, hyV⟩
  have hcov' : ∀ z, a ≤ z → z ≤ b → z ∈ U ∨ z ∈ V := fun z h1 h2 => hcov z ⟨h1, h2⟩
  have hdis' : ∀ z, a ≤ z → z ≤ b → z ∈ U → z ∈ V → False := fun z h1 h2 => hdis z ⟨h1, h2⟩
  rcases hcov' a (le_refl a) hab with haU | haV
  · exact hdis' y hy.1 hy.2 (interval_in_U hab hU hV hcov' hdis' haU y hy.1 hy.2) hyV
  · exact hdis' x hx.1 hx.2 hxU (interval_in_U hab hV hU (fun z h1 h2 => (hcov' z h1 h2).symm)
      (fun z h1 h2 h3 h4 => hdis' z h1 h2 h4 h3) haV x hx.1 hx.2)

end TopSp

end Minilib
