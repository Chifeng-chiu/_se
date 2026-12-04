/-
# Minilib.GenTopology

**一般拓樸空間**（入門）。**本層零公理**，依賴 `Topology`。

- `TopSpace α`：開集族含全集、對有限交與任意聯集封閉（空集也開）。
- `Continuous`：開集的原像是開集；連續映射的合成連續。
- `IsCompact`：每個開覆蓋都有有限（串列）子覆蓋；**緊緻集的連續像是緊緻**；
  **緊緻空間的閉子集是緊緻**。
- `IsHausdorff`；**Hausdorff 空間中的緊緻集是閉集**。
- **度量拓樸**：任何帶距離的空間（`Topology.IsOpen`）構成拓樸空間。
-/

import Minilib.Topology

set_option autoImplicit false

namespace Minilib

namespace TopSp

open Set

/-- 集合族的聯集 `⋃₀ S`。 -/
def sUnion {α : Type} (S : Set (Set α)) : Set α := fun a => ∃ s, s ∈ S ∧ a ∈ s

/-- **拓樸空間**。 -/
structure TopSpace (α : Type) where
  IsOpen : Set α → Prop
  open_univ : IsOpen univ
  open_inter : ∀ s t, IsOpen s → IsOpen t → IsOpen (s ∩ t)
  open_sUnion : ∀ S : Set (Set α), (∀ s, s ∈ S → IsOpen s) → IsOpen (sUnion S)

variable {α β γ : Type}

namespace TopSpace

variable (T : TopSpace α)

theorem open_empty : T.IsOpen ∅ := by
  have h := T.open_sUnion (fun _ => False) (fun _ h => absurd h id)
  have e : sUnion (fun (_ : Set α) => False) = (∅ : Set α) :=
    Set.ext fun _ => ⟨fun ⟨_, h, _⟩ => absurd h id, fun h => absurd h id⟩
  rwa [e] at h

theorem open_union {s t : Set α} (hs : T.IsOpen s) (ht : T.IsOpen t) : T.IsOpen (s ∪ t) := by
  have h := T.open_sUnion (fun u => u = s ∨ u = t) (fun u hu => hu.elim (fun e => e ▸ hs) (fun e => e ▸ ht))
  have e : sUnion (fun u => u = s ∨ u = t) = s ∪ t := Set.ext fun a =>
    ⟨fun ⟨u, hu, ha⟩ => hu.elim (fun e => Or.inl (e ▸ ha)) (fun e => Or.inr (e ▸ ha)),
     fun h => h.elim (fun h => ⟨s, Or.inl rfl, h⟩) (fun h => ⟨t, Or.inr rfl, h⟩)⟩
  rwa [e] at h

/-- 閉集：補集是開集。 -/
def IsClosed (s : Set α) : Prop := T.IsOpen (compl s)

/-- 串列中有限多個集合的聯集。 -/
def lUnion : List (Set α) → Set α
  | [] => ∅
  | s :: l => s ∪ lUnion l

/-- **緊緻**：每個開覆蓋都有有限子覆蓋。 -/
def IsCompact (K : Set α) : Prop :=
  ∀ S : Set (Set α), (∀ s, s ∈ S → T.IsOpen s) → K ⊆ sUnion S →
    ∃ L : List (Set α), (∀ s, s ∈ L → S s) ∧ K ⊆ lUnion L

/-- **Hausdorff**：相異兩點可用不交開集分開。 -/
def IsHausdorff : Prop :=
  ∀ x y : α, x ≠ y → ∃ U V, T.IsOpen U ∧ T.IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ ∀ z, z ∈ U → z ∈ V → False

end TopSpace

/-- **連續**：開集的原像是開集。 -/
def Continuous (T : TopSpace α) (T' : TopSpace β) (f : α → β) : Prop :=
  ∀ V, T'.IsOpen V → T.IsOpen (preimage f V)

theorem continuous_comp {T : TopSpace α} {T' : TopSpace β} {T'' : TopSpace γ} {f : α → β} {g : β → γ}
    (hf : Continuous T T' f) (hg : Continuous T' T'' g) : Continuous T T'' (fun x => g (f x)) :=
  fun V hV => hf _ (hg V hV)

theorem continuous_id (T : TopSpace α) : Continuous T T (fun x => x) := fun _ h => h

theorem mem_lUnion {L : List (Set α)} {a : α} : a ∈ TopSpace.lUnion L ↔ ∃ s, s ∈ L ∧ a ∈ s := by
  induction L with
  | nil => exact ⟨fun h => absurd h id, fun ⟨_, h, _⟩ => absurd h (List.not_mem_nil)⟩
  | cons s l ih =>
    constructor
    · rintro (h | h)
      · exact ⟨s, List.mem_cons_self, h⟩
      · obtain ⟨t, ht, ha⟩ := ih.mp h; exact ⟨t, List.mem_cons_of_mem _ ht, ha⟩
    · rintro ⟨t, ht, ha⟩
      rcases List.mem_cons.mp ht with e | ht'
      · exact Or.inl (e ▸ ha)
      · exact Or.inr (ih.mpr ⟨t, ht', ha⟩)

/-- **緊緻集的連續像是緊緻**。 -/
theorem compact_image {T : TopSpace α} {T' : TopSpace β} {f : α → β} (hf : Continuous T T' f)
    {K : Set α} (hK : T.IsCompact K) : T'.IsCompact (image f K) := by
  intro S hS hcov
  -- 原像覆蓋 `K`
  obtain ⟨L, hL, hKL⟩ := hK (fun U => ∃ V, S V ∧ U = preimage f V)
    (fun U ⟨V, hV, e⟩ => e ▸ hf V (hS V hV))
    (fun a ha => by
      obtain ⟨V, hV, hfa⟩ := hcov ⟨a, ha, rfl⟩
      exact ⟨preimage f V, ⟨V, hV, rfl⟩, hfa⟩)
  -- 每個原像選一個 `V`
  have hch : ∀ U, U ∈ L → ∃ V, S V ∧ U = preimage f V := fun U hU => hL U hU
  refine ⟨L.attach.map (fun U => Classical.choose (hch U.1 U.2)), fun V hV => ?_, fun b hb => ?_⟩
  · obtain ⟨⟨U, hU⟩, _, rfl⟩ := List.mem_map.mp hV
    exact (Classical.choose_spec (hch U hU)).1
  · obtain ⟨a, ha, rfl⟩ := hb
    obtain ⟨U, hU, haU⟩ := mem_lUnion.mp (hKL ha)
    have hspec := Classical.choose_spec (hch U hU)
    refine mem_lUnion.mpr ⟨Classical.choose (hch U hU), List.mem_map.mpr ⟨⟨U, hU⟩, List.mem_attach _ _, rfl⟩, ?_⟩
    have : a ∈ preimage f (Classical.choose (hch U hU)) := hspec.2 ▸ haU
    exact this

attribute [local instance] Classical.propDecidable

/-- **緊緻集的閉子集是緊緻**。 -/
theorem compact_of_closed_subset {T : TopSpace α} {K C : Set α} (hK : T.IsCompact K) (hC : T.IsClosed C)
    (hCK : C ⊆ K) : T.IsCompact C := by
  intro S hS hcov
  obtain ⟨L, hL, hKL⟩ := hK (fun s => S s ∨ s = compl C)
    (fun s hs => hs.elim (hS s) (fun e => e ▸ hC))
    (fun a ha => Classical.byCases (fun haC : a ∈ C => let ⟨s, hs, has⟩ := hcov haC; ⟨s, Or.inl hs, has⟩)
      (fun haC => ⟨compl C, Or.inr rfl, haC⟩))
  refine ⟨L.filter (fun s => decide (S s)), fun s hs => ?_, fun a ha => ?_⟩
  · exact of_decide_eq_true (List.mem_filter.mp hs).2
  · obtain ⟨s, hs, has⟩ := mem_lUnion.mp (hKL (hCK ha))
    refine mem_lUnion.mpr ⟨s, List.mem_filter.mpr ⟨hs, decide_eq_true ?_⟩, has⟩
    exact (hL s hs).elim id (fun e => by rw [e] at has; exact absurd ha has)

/-- 串列中開集的交集（空串列為全集）。 -/
def lInter : List (Set α) → Set α
  | [] => univ
  | s :: l => s ∩ lInter l

theorem open_lInter {T : TopSpace α} : ∀ L : List (Set α), (∀ s, s ∈ L → T.IsOpen s) → T.IsOpen (lInter L)
  | [], _ => T.open_univ
  | s :: l, h => T.open_inter _ _ (h s List.mem_cons_self) (open_lInter l fun t ht => h t (List.mem_cons_of_mem _ ht))

theorem mem_lInter {L : List (Set α)} {a : α} : a ∈ lInter L ↔ ∀ s, s ∈ L → a ∈ s := by
  induction L with
  | nil => exact ⟨fun _ _ h => absurd h List.not_mem_nil, fun _ => trivial⟩
  | cons s l ih =>
    constructor
    · rintro ⟨h1, h2⟩ t ht
      rcases List.mem_cons.mp ht with e | ht'
      · exact e ▸ h1
      · exact ih.mp h2 t ht'
    · intro h; exact ⟨h s List.mem_cons_self, ih.mpr fun t ht => h t (List.mem_cons_of_mem _ ht)⟩

/-- **Hausdorff 空間中的緊緻集是閉集**。 -/
theorem closed_of_compact {T : TopSpace α} (hT : T.IsHausdorff) {K : Set α} (hK : T.IsCompact K) :
    T.IsClosed K := by
  -- 每個 `x ∉ K` 有開鄰域與 `K` 不交
  have key : ∀ x, x ∉ K → ∃ V, T.IsOpen V ∧ x ∈ V ∧ ∀ z, z ∈ V → z ∉ K := fun x hx => by
    have hsep : ∀ y : {y // y ∈ K}, ∃ UV : Set α × Set α, T.IsOpen UV.1 ∧ T.IsOpen UV.2 ∧ y.1 ∈ UV.1 ∧ x ∈ UV.2 ∧
        ∀ z, z ∈ UV.1 → z ∈ UV.2 → False := fun y => by
      obtain ⟨U, V, h1, h2, h3, h4, h5⟩ := hT y.1 x (fun e => hx (e ▸ y.2))
      exact ⟨(U, V), h1, h2, h3, h4, h5⟩
    obtain ⟨P, hP⟩ := Classical.axiomOfChoice hsep
    obtain ⟨L, hL, hKL⟩ := hK (fun U => ∃ y : {y // y ∈ K}, U = (P y).1)
      (fun U ⟨y, e⟩ => e ▸ (hP y).1)
      (fun a ha => ⟨(P ⟨a, ha⟩).1, ⟨⟨a, ha⟩, rfl⟩, (hP ⟨a, ha⟩).2.2.1⟩)
    have hch : ∀ U, U ∈ L → ∃ y : {y // y ∈ K}, U = (P y).1 := fun U hU => hL U hU
    refine ⟨lInter (L.attach.map fun U => (P (Classical.choose (hch U.1 U.2))).2), ?_, ?_, ?_⟩
    · exact open_lInter _ fun V hV => by
        obtain ⟨⟨U, hU⟩, _, rfl⟩ := List.mem_map.mp hV; exact (hP _).2.1
    · exact mem_lInter.mpr fun V hV => by
        obtain ⟨⟨U, hU⟩, _, rfl⟩ := List.mem_map.mp hV; exact (hP _).2.2.2.1
    · intro z hz hzK
      obtain ⟨U, hU, hzU⟩ := mem_lUnion.mp (hKL hzK)
      have hspec := Classical.choose_spec (hch U hU)
      have h1 : z ∈ (P (Classical.choose (hch U hU))).1 := hspec ▸ hzU
      have h2 : z ∈ (P (Classical.choose (hch U hU))).2 :=
        mem_lInter.mp hz _ (List.mem_map.mpr ⟨⟨U, hU⟩, List.mem_attach _ _, rfl⟩)
      exact (hP _).2.2.2.2 z h1 h2
  -- `Kᶜ` 是這些開集的聯集
  have h := T.open_sUnion (fun V => T.IsOpen V ∧ ∀ z, z ∈ V → z ∉ K) (fun V hV => hV.1)
  have e : sUnion (fun V => T.IsOpen V ∧ ∀ z, z ∈ V → z ∉ K) = compl K := Set.ext fun a =>
    ⟨fun ⟨V, ⟨_, hV⟩, ha⟩ => hV a ha, fun ha => let ⟨V, h1, h2, h3⟩ := key a ha; ⟨V, ⟨h1, h3⟩, h2⟩⟩
  unfold TopSpace.IsClosed; rwa [e] at h

/-- **度量拓樸**：帶距離的空間（`Topology.IsOpen`）是拓樸空間。 -/
def metricTop (F : Type) [LinearOrderedField F] (X : Type) [DistSpace X F] : TopSpace X where
  IsOpen := Topology.IsOpen (F := F)
  open_univ := Topology.isOpen_univ
  open_inter _ _ hs ht := Topology.isOpen_inter hs ht
  open_sUnion S hS := fun x ⟨s, hs, hx⟩ => by
    obtain ⟨δ, hδ, hb⟩ := hS s hs x hx
    exact ⟨δ, hδ, fun y hy => ⟨s, hs, hb y hy⟩⟩

end TopSp

end Minilib
