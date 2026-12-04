/-
# Minilib.SetTheory

集合論的經典結果。**本層零公理**（只用 `Logic` 的排中律與 Lean 標準公理）。

- **Knaster–Tarski 不動點定理**（`lfp_fixed`）：單調映射 `F : Set α → Set α` 的最小不動點
  是所有「`F s ⊆ s`」的集合之交。
- **Schröder–Bernstein 定理**（`schroeder_bernstein`，v0.70）：兩個方向都有單射 ⇒ 有雙射。
- **可數性**（v0.87）：`Countable α`（有到 `ℕ` 的單射）；**Cantor 配對** `pair : ℕ × ℕ → ℕ` 是雙射
  （`T(a + b) + b`，三角數遞迴定義）、`ℤ ≅ ℕ`（`zigzag`）、可數集的乘積可數、
  **可數個可數集的併可數**（`countable_iUnion`，用選擇）、**`Set ℕ` 不可數**（由 Cantor 定理）。
-/

import Minilib.Function

set_option autoImplicit false

namespace Minilib

namespace SetTheory

universe u

open Set

variable {α : Type u}

/-! ## Knaster–Tarski 不動點定理 -/

/-- `F` 單調：`s ⊆ t ⇒ F s ⊆ F t`。 -/
def Monotone (F : Set α → Set α) : Prop := ∀ s t, s ⊆ t → F s ⊆ F t

/-- 最小不動點：所有滿足 `F s ⊆ s` 的集合之交。 -/
def lfp (F : Set α → Set α) : Set α := fun a => ∀ s, F s ⊆ s → a ∈ s

/-- `lfp` 包含於任何前不動點：`F s ⊆ s ⇒ lfp F ⊆ s`。 -/
theorem lfp_le {F : Set α → Set α} {s : Set α} (h : F s ⊆ s) : lfp F ⊆ s :=
  fun _ ha => ha s h

/-- `F (lfp F) ⊆ lfp F`。 -/
theorem lfp_prefixed {F : Set α → Set α} (hF : Monotone F) : F (lfp F) ⊆ lfp F :=
  fun _ ha s hs => hs (hF (lfp F) s (lfp_le hs) ha)

/-- **Knaster–Tarski**：單調映射的 `lfp` 是不動點。 -/
theorem lfp_fixed {F : Set α → Set α} (hF : Monotone F) : F (lfp F) = lfp F := by
  apply Set.subset_antisymm (lfp_prefixed hF)
  exact lfp_le (hF _ _ (lfp_prefixed hF))

/-- `lfp` 是**最小**的不動點：任何不動點都包含它。 -/
theorem lfp_least {F : Set α → Set α} {s : Set α} (h : F s = s) : lfp F ⊆ s :=
  lfp_le (by rw [h]; exact Set.subset_refl s)

/-! ## Schröder–Bernstein 定理 -/

section SB

universe v

variable {β : Type v}

attribute [local instance] Classical.propDecidable

/-- 補集反序：`s ⊆ t ⇒ tᶜ ⊆ sᶜ`。 -/
theorem compl_subset_compl {s t : Set α} (h : s ⊆ t) : Set.compl t ⊆ Set.compl s :=
  fun _ ha hs => ha (h hs)

/-- Schröder–Bernstein 用的單調映射 `F(S) = (g((f S)ᶜ))ᶜ`。 -/
def sbMap (f : α → β) (g : β → α) (S : Set α) : Set α :=
  Set.compl (Set.image g (Set.compl (Set.image f S)))

theorem sbMap_mono (f : α → β) (g : β → α) : Monotone (sbMap f g) := fun _ _ h =>
  compl_subset_compl (Set.image_mono (compl_subset_compl (Set.image_mono h)))

/-- **Schröder–Bernstein 定理**：`f : α → β`、`g : β → α` 都是單射 ⇒ 存在雙射 `α → β`。
    取 `sbMap` 的最小不動點 `S`：在 `S` 上用 `f`，在 `Sᶜ = g((f S)ᶜ)` 上用 `g⁻¹`。 -/
theorem schroeder_bernstein {f : α → β} {g : β → α} (hf : Function.Injective f)
    (hg : Function.Injective g) : ∃ h : α → β, Fn.Bijective h := by
  let S := lfp (sbMap f g)
  have hS : sbMap f g S = S := lfp_fixed (sbMap_mono f g)
  -- `a ∉ S` ⇒ `a = g b`，其中 `b ∉ f(S)`
  have hout : ∀ a, ¬ a ∈ S → ∃ b, ¬ b ∈ Set.image f S ∧ g b = a := fun a ha => by
    refine by_contra fun hno => ha ?_
    rw [← hS]
    intro ⟨b, hb, hba⟩
    exact hno ⟨b, hb, hba⟩
  let ginv : α → β := fun a => if h : a ∈ S then f a else Classical.choose (hout a h)
  have hginv_out : ∀ a (h : ¬ a ∈ S), ginv a = Classical.choose (hout a h) := fun a h => by
    show (if h' : a ∈ S then f a else _) = _
    split
    · next h' => exact absurd h' h
    · rfl
  have hginv_in : ∀ a, a ∈ S → ginv a = f a := fun a h => by
    show (if h' : a ∈ S then f a else _) = _
    split
    · rfl
    · next h' => exact absurd h h'
  refine ⟨ginv, fun a a' heq => ?_, fun b => ?_⟩
  · -- 單射
    by_cases ha : a ∈ S <;> by_cases ha' : a' ∈ S
    · rw [hginv_in a ha, hginv_in a' ha'] at heq; exact hf heq
    · exfalso
      rw [hginv_in a ha, hginv_out a' ha'] at heq
      exact (Classical.choose_spec (hout a' ha')).left (heq ▸ ⟨a, ha, rfl⟩)
    · exfalso
      rw [hginv_out a ha, hginv_in a' ha'] at heq
      exact (Classical.choose_spec (hout a ha)).left (heq ▸ ⟨a', ha', rfl⟩)
    · rw [hginv_out a ha, hginv_out a' ha'] at heq
      rw [← (Classical.choose_spec (hout a ha)).right, ← (Classical.choose_spec (hout a' ha')).right,
        heq]
  · -- 滿射
    by_cases hb : b ∈ Set.image f S
    · obtain ⟨a, ha, hab⟩ := hb
      exact ⟨a, by rw [hginv_in a ha, hab]⟩
    · have hgb : ¬ g b ∈ S := by
        rw [← hS]
        intro hc
        exact hc ⟨b, hb, rfl⟩
      refine ⟨g b, ?_⟩
      rw [hginv_out (g b) hgb]
      exact hg (Classical.choose_spec (hout (g b) hgb)).right

end SB

/-! ## 可數性 -/

section Countable

/-- 可數：存在到 `ℕ` 的單射。 -/
def Countable (α : Type u) : Prop := ∃ f : α → Nat, Function.Injective f

/-- 三角數 `T d = 0 + 1 + ⋯ + d`（遞迴定義，免除法）。 -/
def tri : Nat → Nat
  | 0 => 0
  | d + 1 => tri d + (d + 1)

/-- `s < t` ⇒ `T s + s < T t`：對角線 `s` 上的編號都小於下一條對角線。 -/
theorem tri_add_lt {s t : Nat} (h : s < t) : tri s + s < tri t := by
  induction t with
  | zero => exact absurd h (Nat.not_lt_zero s)
  | succ t ih =>
    show tri s + s < tri t + (t + 1)
    rcases Nat.lt_or_ge s t with h' | h'
    · have := ih h'; omega
    · have : s = t := by omega
      subst this; omega

/-- **Cantor 配對**：`(a, b) ↦ T(a + b) + b`（沿對角線編號）。 -/
def pair (x : Nat × Nat) : Nat := tri (x.1 + x.2) + x.2

/-- 配對的逆：沿對角線走 `n` 步。 -/
def unpair : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 =>
    match unpair n with
    | (0, b) => (b + 1, 0)
    | (a + 1, b) => (a, b + 1)

/-- `pair (unpair n) = n`。 -/
theorem pair_unpair (n : Nat) : pair (unpair n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show pair (match unpair n with | (0, b) => (b + 1, 0) | (a + 1, b) => (a, b + 1)) = n + 1
    revert ih
    cases unpair n with
    | mk a b =>
      cases a with
      | zero =>
        intro ih
        show tri (b + 1 + 0) + 0 = n + 1
        have : tri (0 + b) + b = n := ih
        rw [Nat.zero_add] at this
        show tri b + (b + 1) + 0 = n + 1
        omega
      | succ a =>
        intro ih
        have : tri (a + 1 + b) + b = n := ih
        show tri (a + (b + 1)) + (b + 1) = n + 1
        rw [show a + (b + 1) = a + 1 + b by omega]
        omega

/-- 配對是單射：對角線編號區間互不重疊。 -/
theorem pair_injective : Function.Injective pair := by
  intro ⟨a, b⟩ ⟨c, d⟩ h
  have h' : tri (a + b) + b = tri (c + d) + d := h
  have hs : a + b = c + d := by
    rcases Nat.lt_trichotomy (a + b) (c + d) with hlt | heq | hgt
    · have := tri_add_lt hlt; omega
    · exact heq
    · have := tri_add_lt hgt; omega
  rw [hs] at h'
  have hbd : b = d := by omega
  subst hbd
  have : a = c := by omega
  subst this; rfl

/-- **`ℕ × ℕ` 與 `ℕ` 一一對應**（Cantor 配對是雙射）。 -/
theorem pair_bijective : Fn.Bijective pair :=
  ⟨pair_injective, fun n => ⟨unpair n, pair_unpair n⟩⟩

/-- `ℤ → ℕ` 的「之字形」編號：`0, −1, 1, −2, 2, …` ↦ `0, 1, 2, 3, 4, …`。 -/
def zigzag : Int → Nat
  | Int.ofNat n => 2 * n
  | Int.negSucc n => 2 * n + 1

/-- **`ℤ` 與 `ℕ` 一一對應**。 -/
theorem zigzag_bijective : Fn.Bijective zigzag := by
  refine ⟨fun x y h => ?_, fun n => ?_⟩
  · cases x <;> cases y <;> simp only [zigzag] at h
    all_goals first | (congr 1; omega) | omega
  · rcases Nat.mod_two_eq_zero_or_one n with h | h
    · exact ⟨Int.ofNat (n / 2), by show 2 * (n / 2) = n; omega⟩
    · exact ⟨Int.negSucc (n / 2), by show 2 * (n / 2) + 1 = n; omega⟩

theorem countable_nat : Countable Nat := ⟨fun n => n, fun _ _ h => h⟩

theorem countable_int : Countable Int := ⟨zigzag, zigzag_bijective.left⟩

/-- **可數集的乘積可數**。 -/
theorem countable_prod {α β : Type u} (hα : Countable α) (hβ : Countable β) :
    Countable (α × β) := by
  obtain ⟨f, hf⟩ := hα
  obtain ⟨g, hg⟩ := hβ
  refine ⟨fun x => pair (f x.1, g x.2), fun x y h => ?_⟩
  have h' := pair_injective h
  simp only [Prod.mk.injEq] at h'
  exact Prod.ext (hf h'.1) (hg h'.2)

/-- 集合 `s` 可數：在 `s` 上有到 `ℕ` 的單射。 -/
def CountableSet {α : Type u} (s : Set α) : Prop :=
  ∃ f : α → Nat, ∀ x y, x ∈ s → y ∈ s → f x = f y → x = y

open scoped Classical in
/-- **可數個可數集的併仍可數**（用選擇公理挑出每個集合的單射與每點所屬的集合）。 -/
theorem countable_iUnion {α : Type u} (S : Nat → Set α) (h : ∀ i, CountableSet (S i)) :
    CountableSet (fun x => ∃ i, x ∈ S i) := by
  let f := fun i => Classical.choose (h i)
  have hf := fun i => Classical.choose_spec (h i)
  let idx := fun x => if hx : ∃ i, x ∈ S i then Classical.choose hx else 0
  have hidx : ∀ x (hx : ∃ i, x ∈ S i), x ∈ S (idx x) := fun x hx => by
    show x ∈ S (if hx : ∃ i, x ∈ S i then Classical.choose hx else 0)
    simp only [hx, ↓reduceDIte]; exact Classical.choose_spec hx
  refine ⟨fun x => pair (idx x, f (idx x) x), fun x y hx hy hxy => ?_⟩
  have h' := pair_injective hxy
  simp only [Prod.mk.injEq] at h'
  have hy' := hidx y hy
  have h2 := h'.2
  rw [← h'.1] at hy' h2
  exact hf (idx x) x y (hidx x hx) hy' h2

/-- **`ℕ` 的子集全體不可數**（由 Cantor 定理）：沒有 `Set ℕ → ℕ` 的單射。 -/
theorem not_countable_set_nat : ¬ Countable (Set Nat) := by
  intro ⟨g, hg⟩
  apply Fn.cantor (fun n : Nat => (fun x : Nat => ∃ s, g s = n ∧ x ∈ s))
  intro s
  refine ⟨g s, funext fun x => propext ⟨fun ⟨t, ht, hx⟩ => ?_, fun hx => ⟨s, rfl, hx⟩⟩⟩
  rw [← hg ht]; exact hx

end Countable

end SetTheory

end Minilib
