/-
# Minilib.CompactInterval

**`[a, b]` 在度量拓樸中是緊緻的**（Heine–Borel 的一般開覆蓋形式）；**子空間拓樸**。
**本層零公理**（用到完備性），依賴 `GenTopology`、`RealAnalysis`。

- `compact_Icc`：`P(x)` =「`[a, x]` 被有限多個覆蓋集蓋住」，用 `interval_induction`（上確界論證）
  從 `a` 推到 `b`：在 `s` 附近取含 `s` 的開集 `U`（含一個 `δ`-球），把 `U` 加進串列即可往右延伸。
- `subspace T A`：`A` 上的子空間拓樸（開集 = 某個開集與 `A` 的交）。
-/

import Minilib.GenTopology

set_option autoImplicit false

namespace Minilib

namespace TopSp

open Set LinearOrderedField Ring CommRing Field Real RealAnalysis

/-- **`[a, b]` 是緊緻的**。 -/
theorem compact_Icc {a b : Real} (hab : a ≤ b) :
    (metricTop Real Real).IsCompact (fun x => a ≤ x ∧ x ≤ b) := by
  intro S hS hcov
  -- 每一點都在某個覆蓋集裡，且有 `δ`-球
  have hloc : ∀ s, a ≤ s → s ≤ b → ∃ U δ, S U ∧ 0 < δ ∧ ∀ y, LinearOrderedField.abs (y - s) < δ → y ∈ U :=
    fun s h1 h2 => by
      obtain ⟨U, hU, hsU⟩ := hcov ⟨h1, h2⟩
      obtain ⟨δ, hδ, hb⟩ := hS U hU s hsU
      exact ⟨U, δ, hU, hδ, fun y hy => hb y (by rw [dist_eq_abs]; exact hy)⟩
  have key := interval_induction hab
    (fun x => ∃ L : List (Set Real), (∀ s, s ∈ L → S s) ∧ ∀ y, a ≤ y → y ≤ x → y ∈ TopSpace.lUnion L)
    (by
      obtain ⟨U, δ, hU, _, hb⟩ := hloc a (le_refl a) hab
      refine ⟨[U], fun s hs => by rw [List.mem_singleton.mp hs]; exact hU, fun y h1 h2 => ?_⟩
      have : y = a := le_antisymm _ _ h2 h1
      exact Or.inl (hb y (by rw [this, sub_self, abs_of_nonneg (le_refl 0)]; grind)))
    (fun s h1 h2 => by
      obtain ⟨U, δ, hU, hδ, hb⟩ := hloc s h1 h2
      refine ⟨δ, hδ, fun x hx1 hx2 hxa ⟨L, hL, hcovL⟩ t ht1 ht2 ht3 => ⟨U :: L, ?_, fun y hy1 hy2 => ?_⟩⟩
      · intro V hV; rcases List.mem_cons.mp hV with e | hV'
        · exact e ▸ hU
        · exact hL V hV'
      · by_cases hyx : y ≤ x
        · exact Or.inr (hcovL y hy1 hyx)
        · exact Or.inl (hb y (by grind [LinearOrderedField.abs])))
  obtain ⟨L, hL, hcovL⟩ := key
  exact ⟨L, hL, fun y hy => hcovL y hy.1 hy.2⟩

/-- **子空間拓樸**：`A` 上的開集是某個開集與 `A` 的交（以 `Subtype` 表示）。 -/
def subspace {α : Type} (T : TopSpace α) (A : Set α) : TopSpace {x // x ∈ A} where
  IsOpen V := ∃ U, T.IsOpen U ∧ ∀ x : {x // x ∈ A}, x ∈ V ↔ x.1 ∈ U
  open_univ := ⟨univ, T.open_univ, fun _ => ⟨fun _ => trivial, fun _ => trivial⟩⟩
  open_inter s t := fun ⟨U, hU, hs⟩ ⟨U', hU', ht⟩ =>
    ⟨U ∩ U', T.open_inter _ _ hU hU', fun x => ⟨fun ⟨h1, h2⟩ => ⟨(hs x).mp h1, (ht x).mp h2⟩,
      fun ⟨h1, h2⟩ => ⟨(hs x).mpr h1, (ht x).mpr h2⟩⟩⟩
  open_sUnion S hS := by
    -- 對每個 `V ∈ S` 選一個 `U`
    refine ⟨sUnion fun U => T.IsOpen U ∧ ∃ V, S V ∧ ∀ x : {x // x ∈ A}, x ∈ V ↔ x.1 ∈ U,
      T.open_sUnion _ fun U hU => hU.1, fun x => ⟨fun ⟨V, hV, hx⟩ => ?_, fun ⟨U, ⟨_, V, hV, hiff⟩, hx⟩ => ?_⟩⟩
    · obtain ⟨U, hU, hiff⟩ := hS V hV
      exact ⟨U, ⟨hU, V, hV, hiff⟩, (hiff x).mp hx⟩
    · exact ⟨V, hV, (hiff x).mpr hx⟩

/-- 子集包含映射連續。 -/
theorem continuous_val {α : Type} (T : TopSpace α) (A : Set α) :
    Continuous (subspace T A) T (fun x => x.1) :=
  fun V hV => ⟨V, hV, fun _ => Iff.rfl⟩

end TopSp

end Minilib
