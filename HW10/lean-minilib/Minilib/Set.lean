/-
# Minilib.Set

謂詞式集合：`Set α := α → Prop`。

## 公理清單（本層零公理）

所有運算皆為定義，恆等式皆為定理。僅 `union_compl`（`s ∪ sᶜ = univ`）
依賴 Logic 層的排中律 `em`。
-/

import Minilib.Logic

set_option autoImplicit false

namespace Minilib

universe u
universe v

/-- 集合＝謂詞。 -/
abbrev Set (α : Type u) := α → Prop

namespace Set

variable {α : Type u}
variable {β : Type v}

/-- 屬於集合＝謂詞成立。 -/
instance : Membership α (Set α) where
  mem s a := s a

/-- 子集。 -/
instance : HasSubset (Set α) where
  Subset s t := ∀ ⦃a⦄, a ∈ s → a ∈ t

/-- 空集。 -/
def empty : Set α := fun _ => False

/-- 全集。 -/
def univ : Set α := fun _ => True

/-- 聯集。 -/
def union (s t : Set α) : Set α := fun a => a ∈ s ∨ a ∈ t

/-- 交集。 -/
def inter (s t : Set α) : Set α := fun a => a ∈ s ∧ a ∈ t

/-- 補集。 -/
def compl (s : Set α) : Set α := fun a => ¬ a ∈ s

/-- 差集。 -/
def diff (s t : Set α) : Set α := fun a => a ∈ s ∧ ¬ a ∈ t

/-- 單元集。 -/
def singleton (a : α) : Set α := fun x => x = a

/-- 映像。 -/
def image (f : α → β) (s : Set α) : Set β := fun b => ∃ a, a ∈ s ∧ f a = b

/-- 原像。 -/
def preimage (f : α → β) (t : Set β) : Set α := fun a => f a ∈ t

/-- `∪` 運算。 -/
instance : Union (Set α) := ⟨union⟩

/-- `∩` 運算。 -/
instance : Inter (Set α) := ⟨inter⟩

/-- `\` 運算。 -/
instance : SDiff (Set α) := ⟨diff⟩

/-- `∅` 記號。 -/
instance : EmptyCollection (Set α) := ⟨empty⟩

/-! ## 外延性 -/

/-- 集合外延性：逐點等價則相等。 -/
theorem ext {s t : Set α} (h : ∀ a, a ∈ s ↔ a ∈ t) : s = t := by
  apply funext
  intro a
  exact propext (h a)

theorem mem_union {s t : Set α} {a : α} : a ∈ s ∪ t ↔ a ∈ s ∨ a ∈ t := Iff.rfl

theorem mem_inter {s t : Set α} {a : α} : a ∈ s ∩ t ↔ a ∈ s ∧ a ∈ t := Iff.rfl

theorem mem_compl {s : Set α} {a : α} : a ∈ compl s ↔ ¬ a ∈ s := Iff.rfl

theorem mem_diff {s t : Set α} {a : α} : a ∈ s \ t ↔ a ∈ s ∧ ¬ a ∈ t := Iff.rfl

theorem mem_singleton {a b : α} : b ∈ singleton a ↔ b = a := Iff.rfl

theorem mem_image {f : α → β} {s : Set α} {b : β} :
    b ∈ image f s ↔ ∃ a, a ∈ s ∧ f a = b := Iff.rfl

/-- 差集包含於原集合。 -/
theorem diff_subset (s t : Set α) : s \ t ⊆ s := fun _a h => h.left

/-- 映像對子集單調。 -/
theorem image_mono {f : α → β} {s t : Set α} (h : s ⊆ t) : image f s ⊆ image f t :=
  fun _b hb => Exists.elim hb fun a ha => ⟨a, h ha.left, ha.right⟩

theorem mem_preimage {f : α → β} {t : Set β} {a : α} :
    a ∈ preimage f t ↔ f a ∈ t := Iff.rfl

theorem not_mem_empty (a : α) : a ∉ (∅ : Set α) := id

theorem mem_univ (a : α) : a ∈ univ := trivial

/-! ## 子集 -/

theorem subset_refl (s : Set α) : s ⊆ s := fun _ h => h

theorem subset_trans {s t u : Set α} (h1 : s ⊆ t) (h2 : t ⊆ u) : s ⊆ u :=
  fun _ h => h2 (h1 h)

theorem subset_antisymm {s t : Set α} (h1 : s ⊆ t) (h2 : t ⊆ s) : s = t :=
  ext fun _a => ⟨fun h => h1 h, fun h => h2 h⟩

theorem subset_union_left (s t : Set α) : s ⊆ s ∪ t := fun _ h => Or.inl h

theorem subset_union_right (s t : Set α) : t ⊆ s ∪ t := fun _ h => Or.inr h

theorem inter_subset_left (s t : Set α) : s ∩ t ⊆ s := fun _ h => h.left

theorem inter_subset_right (s t : Set α) : s ∩ t ⊆ t := fun _ h => h.right

/-! ## 冪等律、單位律、吸收律 -/

/-- 冪等律（交）。 -/
theorem inter_self (s : Set α) : s ∩ s = s :=
  ext fun _a => ⟨fun h => h.left, fun h => ⟨h, h⟩⟩

/-- 冪等律（聯）。 -/
theorem union_self (s : Set α) : s ∪ s = s :=
  ext fun _a => ⟨fun h => h.elim id id, fun h => Or.inl h⟩

/-- 單位律（交全集）。 -/
theorem inter_univ (s : Set α) : s ∩ univ = s :=
  ext fun _a => ⟨fun h => h.left, fun h => ⟨h, trivial⟩⟩

/-- 單位律（交空集）。 -/
theorem inter_empty (s : Set α) : s ∩ ∅ = ∅ :=
  ext fun _a => ⟨fun h => absurd h.right (not_mem_empty _), fun h => absurd h (not_mem_empty _)⟩

/-- 單位律（聯空集）。 -/
theorem union_empty (s : Set α) : s ∪ ∅ = s :=
  ext fun _a =>
    ⟨fun h => h.elim id fun h => absurd h (not_mem_empty _), fun h => Or.inl h⟩

/-- 自差為空。 -/
theorem diff_self (s : Set α) : s \ s = ∅ :=
  ext fun _a => ⟨fun h => h.right h.left, fun h => absurd h (not_mem_empty _)⟩

/-- 吸收律（聯交）。 -/
theorem union_inter_self (s t : Set α) : s ∪ (s ∩ t) = s :=
  ext fun _a => ⟨fun h => h.elim id fun hst => hst.left, fun h => Or.inl h⟩

/-- 吸收律（交聯）。 -/
theorem inter_union_self (s t : Set α) : s ∩ (s ∪ t) = s :=
  ext fun _a => ⟨fun h => h.left, fun h => ⟨h, Or.inl h⟩⟩

/-! ## 交換律與結合律 -/

theorem inter_comm (s t : Set α) : s ∩ t = t ∩ s :=
  ext fun _a => ⟨fun h => ⟨h.right, h.left⟩, fun h => ⟨h.right, h.left⟩⟩

theorem union_comm (s t : Set α) : s ∪ t = t ∪ s :=
  ext fun _a => ⟨Or.symm, Or.symm⟩

theorem inter_assoc (s t u : Set α) : (s ∩ t) ∩ u = s ∩ (t ∩ u) :=
  ext fun _a => ⟨fun h => ⟨h.left.left, h.left.right, h.right⟩,
    fun h => ⟨⟨h.left, h.right.left⟩, h.right.right⟩⟩

theorem union_assoc (s t u : Set α) : (s ∪ t) ∪ u = s ∪ (t ∪ u) := by
  refine ext fun _a => ?_
  constructor
  · intro h
    cases h with
    | inl h1 =>
      cases h1 with
      | inl hs => exact Or.inl hs
      | inr ht => exact Or.inr (Or.inl ht)
    | inr hu => exact Or.inr (Or.inr hu)
  · intro h
    cases h with
    | inl hs => exact Or.inl (Or.inl hs)
    | inr h1 =>
      cases h1 with
      | inl ht => exact Or.inl (Or.inr ht)
      | inr hu => exact Or.inr hu

/-! ## 分配律 -/

theorem inter_distrib_left (s t u : Set α) : s ∩ (t ∪ u) = (s ∩ t) ∪ (s ∩ u) := by
  refine ext fun a => ?_
  constructor
  · intro h
    cases h.right with
    | inl ht => exact Or.inl ⟨h.left, ht⟩
    | inr hu => exact Or.inr ⟨h.left, hu⟩
  · intro h
    cases h with
    | inl ht => exact ⟨ht.left, Or.inl ht.right⟩
    | inr hu => exact ⟨hu.left, Or.inr hu.right⟩

theorem union_distrib_left (s t u : Set α) : s ∪ (t ∩ u) = (s ∪ t) ∩ (s ∪ u) := by
  refine ext fun a => ?_
  constructor
  · intro h
    cases h with
    | inl hs => exact ⟨Or.inl hs, Or.inl hs⟩
    | inr h1 => exact ⟨Or.inr h1.left, Or.inr h1.right⟩
  · intro h
    cases h.left with
    | inl hs => exact Or.inl hs
    | inr ht =>
      cases h.right with
      | inl hs => exact Or.inl hs
      | inr hu => exact Or.inr ⟨ht, hu⟩

/-- 分配律（右版本，由左版本與交換律導出）。 -/
theorem inter_distrib_right (s t u : Set α) : (t ∪ u) ∩ s = (t ∩ s) ∪ (u ∩ s) := by
  rw [inter_comm (t ∪ u) s, inter_distrib_left s t u, inter_comm s t, inter_comm s u]

/-- 分配律（右版本，由左版本與交換律導出）。 -/
theorem union_distrib_right (s t u : Set α) : (t ∩ u) ∪ s = (t ∪ s) ∩ (u ∪ s) := by
  rw [union_comm (t ∩ u) s, union_distrib_left s t u, union_comm s t, union_comm s u]

/-! ## 補集與德摩根律 -/

theorem compl_inter (s t : Set α) : compl (s ∩ t) = compl s ∪ compl t := by
  refine ext fun a => ?_
  constructor
  · intro h
    cases em (a ∈ s) with
    | inl hs => exact Or.inr fun ht => h ⟨hs, ht⟩
    | inr hns => exact Or.inl hns
  · intro h hp
    cases h with
    | inl hns => exact hns hp.left
    | inr hnt => exact hnt hp.right

theorem compl_union (s t : Set α) : compl (s ∪ t) = compl s ∩ compl t :=
  ext fun a =>
    ⟨fun h => ⟨fun hs => h (Or.inl hs), fun ht => h (Or.inr ht)⟩,
     fun h hp => by
       cases hp with
       | inl hs => exact h.left hs
       | inr ht => exact h.right ht⟩

/-- 排中律的集合形式：`s ∪ sᶜ = univ`（依賴 `em`）。 -/
theorem union_compl (s : Set α) : s ∪ compl s = univ :=
  ext fun a => ⟨fun _h => trivial, fun _ => em (a ∈ s)⟩

/-- 子集的差集分解：`s ⊆ t` 時 `t` 可拆成 `s` 與 `t \ s`（依賴 `em`）。 -/
theorem eq_union_diff {s t : Set α} (h : s ⊆ t) : t = s ∪ (t \ s) :=
  ext fun a =>
    ⟨fun ha => (em (a ∈ s)).elim Or.inl fun hns => Or.inr ⟨ha, hns⟩,
     fun hst => hst.elim (fun hs => h hs) fun hd => hd.left⟩

/-- 差集只補上不在 `s` 的部分（無條件成立，依賴 `em`）。 -/
theorem union_diff_self (s t : Set α) : s ∪ (t \ s) = s ∪ t :=
  ext fun a =>
    ⟨fun h => h.elim Or.inl fun hd => Or.inr hd.left,
     fun h =>
       (em (a ∈ s)).elim Or.inl fun hns => Or.inr ⟨h.resolve_left hns, hns⟩⟩

/-- `s ∩ sᶜ = ∅`。 -/
theorem inter_compl_self (s : Set α) : s ∩ compl s = ∅ :=
  ext fun a => ⟨fun h => h.right h.left, fun h => absurd h (not_mem_empty a)⟩

/-- 雙重補集回到原集合（依賴 `em`）。 -/
theorem compl_compl (s : Set α) : compl (compl s) = s :=
  ext fun a =>
    ⟨fun h => (em (a ∈ s)).elim id fun hns => absurd hns h, fun h hn => hn h⟩

/-- 空集的補集是全集。 -/
theorem compl_empty : compl (∅ : Set α) = univ :=
  ext fun _a => ⟨fun _ => trivial, fun _ h => h⟩

/-- 全集的補集是空集。 -/
theorem compl_univ : compl (univ : Set α) = ∅ :=
  ext fun _a => ⟨fun h => h trivial, fun h => absurd h (not_mem_empty _)⟩

/-! ## 映像與原像 -/

theorem image_union (f : α → β) (s t : Set α) :
    image f (s ∪ t) = image f s ∪ image f t := by
  refine ext fun b => ?_
  constructor
  · intro h
    refine Exists.elim h fun a ha => ?_
    cases ha.left with
    | inl hs => exact Or.inl ⟨a, hs, ha.right⟩
    | inr ht => exact Or.inr ⟨a, ht, ha.right⟩
  · intro h
    cases h with
    | inl hx =>
      exact Exists.elim hx fun a ha => ⟨a, Or.inl ha.left, ha.right⟩
    | inr hx =>
      exact Exists.elim hx fun a ha => ⟨a, Or.inr ha.left, ha.right⟩

theorem preimage_union (f : α → β) (s t : Set β) :
    preimage f (s ∪ t) = preimage f s ∪ preimage f t := by
  refine ext fun a => ?_
  simp only [mem_preimage, mem_union]

theorem preimage_inter (f : α → β) (s t : Set β) :
    preimage f (s ∩ t) = preimage f s ∩ preimage f t := by
  refine ext fun _a => ?_
  simp only [mem_preimage, mem_inter]

theorem preimage_compl (f : α → β) (t : Set β) :
    preimage f (compl t) = compl (preimage f t) := by
  refine ext fun _a => ?_
  simp only [mem_preimage, mem_compl]

/-- 原像對子集單調。 -/
theorem preimage_mono {f : α → β} {s t : Set β} (h : s ⊆ t) :
    preimage f s ⊆ preimage f t :=
  fun _a ha => h ha

end Set

end Minilib
