/-
# Minilib.Logic

命題邏輯與一階邏輯的最小核心。

## 公理清單（本層唯一公理）
- `em`：排中律 `p ∨ ¬p`（經典邏輯）。

其餘全部為定理。
-/

set_option autoImplicit false

universe u

namespace Minilib

/-! ## 經典公理 -/

/-- 排中律：每個命題非真即假。 -/
axiom em (p : Prop) : p ∨ ¬ p

/-- 反證法。 -/
theorem by_contra {p : Prop} (h : ¬ p → False) : p := by
  cases em p with
  | inl hp => exact hp
  | inr hnp => exact absurd hnp h

/-- 雙重否定消去。 -/
theorem dne {p : Prop} (h : ¬ ¬ p) : p := by
  refine by_contra fun hn => h ?_
  exact fun hp => hn hp

/-- `¬¬p ↔ p`。 -/
theorem not_not {p : Prop} : ¬ ¬ p ↔ p := ⟨dne, fun h hn => hn h⟩

/-! ## 蘊含 -/

theorem imp_refl (p : Prop) : p → p := id

theorem imp_trans {p q r : Prop} (h1 : p → q) (h2 : q → r) : p → r :=
  fun hp => h2 (h1 hp)

/-! ## 合取與析取 -/

theorem and_comm {p q : Prop} : p ∧ q ↔ q ∧ p :=
  ⟨fun h => ⟨h.right, h.left⟩, fun h => ⟨h.right, h.left⟩⟩

theorem and_assoc {p q r : Prop} : (p ∧ q) ∧ r ↔ p ∧ (q ∧ r) :=
  ⟨fun h => ⟨h.left.left, h.left.right, h.right⟩,
   fun h => ⟨⟨h.left, h.right.left⟩, h.right.right⟩⟩

theorem or_comm {p q : Prop} : p ∨ q ↔ q ∨ p :=
  ⟨Or.symm, Or.symm⟩

theorem or_assoc {p q r : Prop} : (p ∨ q) ∨ r ↔ p ∨ (q ∨ r) :=
  ⟨fun h => by
    cases h with
    | inl h1 =>
      cases h1 with
      | inl hp => exact Or.inl hp
      | inr hq => exact Or.inr (Or.inl hq)
    | inr hr => exact Or.inr (Or.inr hr),
   fun h => by
    cases h with
    | inl hp => exact Or.inl (Or.inl hp)
    | inr h1 =>
      cases h1 with
      | inl hq => exact Or.inl (Or.inr hq)
      | inr hr => exact Or.inr hr⟩

/-! ## 德摩根律 -/

/-- 德摩根律（析取版），直覺主義可證。 -/
theorem demorgan_or {p q : Prop} : ¬ (p ∨ q) ↔ ¬ p ∧ ¬ q :=
  ⟨fun h => ⟨fun hp => h (Or.inl hp), fun hq => h (Or.inr hq)⟩,
   fun h hpq => by
    cases hpq with
    | inl hp => exact h.left hp
    | inr hq => exact h.right hq⟩

/-- 德摩根律（合取版），需排中律。 -/
theorem demorgan_and {p q : Prop} : ¬ (p ∧ q) ↔ ¬ p ∨ ¬ q :=
  ⟨fun h => by
    cases em (¬ p) with
    | inl hnp => exact Or.inl hnp
    | inr hnp =>
      exact Or.inr fun hq =>
        h ⟨dne fun hnpp => hnp fun hp => hnpp hp, hq⟩,
   fun h hpq => by
    cases h with
    | inl hnp => exact hnp hpq.left
    | inr hnq => exact hnq hpq.right⟩

/-! ## 否定與蘊含 -/

/-- 逆否命題。 -/
theorem contraposition {p q : Prop} (h : p → q) : ¬ q → ¬ p :=
  fun hnq hp => hnq (h hp)

/-- 否定蘊含的分解，需排中律。 -/
theorem not_imp {p q : Prop} : ¬ (p → q) ↔ p ∧ ¬ q :=
  ⟨fun h =>
    have hp : p := dne fun hnp => h fun hp => absurd hp hnp
    have hnq : ¬ q := fun hq => h fun _ => hq
    ⟨hp, hnq⟩,
   fun h hi => h.right (hi h.left)⟩

/-- 非假即真。 -/
theorem not_false_iff_true {p : Prop} : (¬ p → False) ↔ p :=
  ⟨by_contra, fun hp hnp => absurd hp hnp⟩

/-! ## 全稱與存在量詞 -/

/-- 全稱對合取分配。 -/
theorem forall_and_distrib {α : Sort u} {p q : α → Prop} :
    (∀ x, p x ∧ q x) ↔ (∀ x, p x) ∧ (∀ x, q x) :=
  ⟨fun h => ⟨fun x => (h x).left, fun x => (h x).right⟩,
   fun h x => ⟨h.left x, h.right x⟩⟩

/-- 合取對析取的分配。 -/
theorem and_or_distrib_left {p q r : Prop} : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) :=
  ⟨fun h =>
    (em q).elim
      (fun hq => Or.inl ⟨h.left, hq⟩)
      (fun hnq => Or.inr ⟨h.left, h.right.resolve_left hnq⟩),
   fun h =>
    h.elim (fun hpq => ⟨hpq.left, Or.inl hpq.right⟩)
      (fun hpr => ⟨hpr.left, Or.inr hpr.right⟩)⟩

/-- 析取對合取的分配。 -/
theorem or_and_distrib_left {p q r : Prop} : p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r) :=
  ⟨fun h =>
    h.elim (fun hp => ⟨Or.inl hp, Or.inl hp⟩)
      (fun hqr => ⟨Or.inr hqr.left, Or.inr hqr.right⟩),
   fun h =>
    (em p).elim (fun hp => Or.inl hp)
      (fun hnp => Or.inr ⟨h.left.resolve_left hnp, h.right.resolve_left hnp⟩)⟩

/-- 存在量詞對析取分配。 -/
theorem exists_or_distrib {α : Sort u} {p q : α → Prop} :
    (∃ x, p x ∨ q x) ↔ (∃ x, p x) ∨ (∃ x, q x) :=
  ⟨fun h => by
    refine h.elim fun x hx => ?_
    cases hx with
    | inl hp => exact Or.inl ⟨x, hp⟩
    | inr hq => exact Or.inr ⟨x, hq⟩,
   fun h => by
    cases h with
    | inl hx => exact Exists.elim hx fun x hp => ⟨x, Or.inl hp⟩
    | inr hx => exact Exists.elim hx fun x hq => ⟨x, Or.inr hq⟩⟩

/-- `¬∀` 與 `∃¬` 的等價，需排中律。 -/
theorem not_forall {α : Sort u} {p : α → Prop} :
    ¬ (∀ x, p x) ↔ ∃ x, ¬ p x :=
  ⟨fun h => by
    cases em (∃ x, ¬ p x) with
    | inl hex => exact hex
    | inr hnex =>
      exact absurd (fun x => dne fun hnp => hnex ⟨x, hnp⟩) h,
   fun ⟨x, hnp⟩ hall => hnp (hall x)⟩

/-! ## Peano 公理（由內建 `Nat` 實現）-/

/-- Peano 第三公理：後繼不為零。 -/
theorem succ_ne_zero (n : Nat) : n + 1 ≠ 0 := Nat.succ_ne_zero n

/-- Peano 歸納公理。 -/
theorem peano_induction {P : Nat → Prop} (h0 : P 0) (hs : ∀ n, P n → P (n + 1)) :
    ∀ n, P n := Nat.rec h0 hs

/-- **Russell 悖論**（一般的「理髮師」形式）：對任何關係 `r`，
    不存在 `s` 使得「`x` 與 `s` 有關係 ⇔ `x` 與自己沒有關係」對所有 `x` 成立。
    取 `x = s` 即得 `r s s ⇔ ¬ r s s`。不需要排中律。 -/
theorem russell {α : Type} (r : α → α → Prop) : ¬ ∃ s, ∀ x, r x s ↔ ¬ r x x := by
  intro ⟨s, hs⟩
  have h := hs s
  have hn : ¬ r s s := fun hr => h.mp hr hr
  exact hn (h.mpr hn)

end Minilib
