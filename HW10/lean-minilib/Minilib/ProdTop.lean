/-
# Minilib.ProdTop

**一般拓樸 (4)：乘積拓樸、商拓樸、道路連通**。**本層零公理**（用到完備性），依賴 `Connected`。

- `prodTop T T'`：`U` 開 ⇔ 每點都有開盒 `A × B ⊆ U`；**投影連續**、**`continuous_pair`**（泛性質：
  `f` 連續 ⇔ 兩個分量都連續）。
- `quotTop T q`：`V` 開 ⇔ `q⁻¹(V)` 開；`q` 連續、**`quot_universal`**：`g` 連續 ⇔ `g ∘ q` 連續。
- **`path_connected_connected`**：道路連通 ⇒ 連通（`[0, 1]` 連通的連續像）。
-/

import Minilib.Connected

set_option autoImplicit false

namespace Minilib

namespace TopSp

open Set LinearOrderedField Ring CommRing Field Real RealAnalysis

variable {α β γ : Type}

/-- **乘積拓樸**。 -/
def prodTop (T : TopSpace α) (T' : TopSpace β) : TopSpace (α × β) where
  IsOpen U := ∀ p, p ∈ U → ∃ A B, T.IsOpen A ∧ T'.IsOpen B ∧ p.1 ∈ A ∧ p.2 ∈ B ∧ ∀ q : α × β, q.1 ∈ A → q.2 ∈ B → q ∈ U
  open_univ := fun p _ => ⟨univ, univ, T.open_univ, T'.open_univ, trivial, trivial, fun _ _ _ => trivial⟩
  open_inter s t hs ht := fun p ⟨h1, h2⟩ => by
    obtain ⟨A, B, hA, hB, a1, b1, hsub⟩ := hs p h1
    obtain ⟨A', B', hA', hB', a2, b2, hsub'⟩ := ht p h2
    exact ⟨A ∩ A', B ∩ B', T.open_inter _ _ hA hA', T'.open_inter _ _ hB hB', ⟨a1, a2⟩, ⟨b1, b2⟩,
      fun q hq1 hq2 => ⟨hsub q hq1.1 hq2.1, hsub' q hq1.2 hq2.2⟩⟩
  open_sUnion S hS := fun p ⟨s, hs, hp⟩ => by
    obtain ⟨A, B, hA, hB, a, b, hsub⟩ := hS s hs p hp
    exact ⟨A, B, hA, hB, a, b, fun q h1 h2 => ⟨s, hs, hsub q h1 h2⟩⟩

theorem continuous_fst (T : TopSpace α) (T' : TopSpace β) : Continuous (prodTop T T') T (fun p => p.1) :=
  fun U hU p hp => ⟨U, univ, hU, T'.open_univ, hp, trivial, fun q h _ => h⟩

theorem continuous_snd (T : TopSpace α) (T' : TopSpace β) : Continuous (prodTop T T') T' (fun p => p.2) :=
  fun U hU p hp => ⟨univ, U, T.open_univ, hU, trivial, hp, fun q _ h => h⟩

/-- **乘積的泛性質**。 -/
theorem continuous_pair {T : TopSpace α} {T' : TopSpace β} {T'' : TopSpace γ} {f : γ → α} {g : γ → β}
    (hf : Continuous T'' T f) (hg : Continuous T'' T' g) : Continuous T'' (prodTop T T') (fun z => (f z, g z)) := by
  intro U hU
  -- `(f, g)⁻¹(U) = ⋃ { f⁻¹(A) ∩ g⁻¹(B) : A × B ⊆ U }`
  have e : preimage (fun z => (f z, g z)) U = sUnion (fun W => ∃ A B, T.IsOpen A ∧ T'.IsOpen B ∧
      (∀ q : α × β, q.1 ∈ A → q.2 ∈ B → q ∈ U) ∧ W = preimage f A ∩ preimage g B) := by
    apply Set.ext; intro z; constructor
    · intro hz
      obtain ⟨A, B, hA, hB, a, b, hsub⟩ := hU (f z, g z) hz
      exact ⟨preimage f A ∩ preimage g B, ⟨A, B, hA, hB, hsub, rfl⟩, ⟨a, b⟩⟩
    · rintro ⟨W, ⟨A, B, _, _, hsub, rfl⟩, ⟨h1, h2⟩⟩
      exact hsub (f z, g z) h1 h2
  rw [e]
  exact T''.open_sUnion _ fun W ⟨A, B, hA, hB, _, hW⟩ => by rw [hW]; exact T''.open_inter _ _ (hf A hA) (hg B hB)

/-- **商拓樸**。 -/
def quotTop (T : TopSpace α) (q : α → β) : TopSpace β where
  IsOpen V := T.IsOpen (preimage q V)
  open_univ := T.open_univ
  open_inter s t hs ht := T.open_inter _ _ hs ht
  open_sUnion S hS := by
    have e : preimage q (sUnion S) = sUnion (fun W => ∃ V, V ∈ S ∧ W = preimage q V) := by
      apply Set.ext; intro x; constructor
      · rintro ⟨V, hV, hx⟩; exact ⟨preimage q V, ⟨V, hV, rfl⟩, hx⟩
      · rintro ⟨W, ⟨V, hV, rfl⟩, hx⟩; exact ⟨V, hV, hx⟩
    show T.IsOpen (preimage q (sUnion S))
    rw [e]; exact T.open_sUnion _ fun W ⟨V, hV, hW⟩ => by rw [hW]; exact hS V hV

theorem continuous_quot (T : TopSpace α) (q : α → β) : Continuous T (quotTop T q) q := fun _ h => h

/-- **商拓樸的泛性質**：`g` 連續 ⇔ `g ∘ q` 連續。 -/
theorem quot_universal (T : TopSpace α) (q : α → β) {T'' : TopSpace γ} (g : β → γ) :
    Continuous (quotTop T q) T'' g ↔ Continuous T T'' (fun x => g (q x)) :=
  ⟨fun h U hU => h U hU, fun h U hU => h U hU⟩

/-- **道路連通**：任兩點都有連續路徑 `[0, 1] → K` 連接。 -/
def PathConnected (T : TopSpace α) (K : Set α) : Prop :=
  ∀ x y, x ∈ K → y ∈ K → ∃ p : Real → α, Continuous (metricTop Real Real) T p ∧ p 0 = x ∧ p 1 = y ∧
    ∀ t, 0 ≤ t → t ≤ 1 → p t ∈ K

/-- **道路連通 ⇒ 連通**。 -/
theorem path_connected_connected {T : TopSpace α} {K : Set α} (hK : PathConnected T K) : IsConnected T K := by
  intro U V hU hV hcov hdis ⟨x, hx, hxU⟩ ⟨y, hy, hyV⟩
  obtain ⟨p, hp, h0, h1, hpK⟩ := hK x y hx hy
  have hI := connected_image hp (connected_Icc (show (0 : Real) ≤ 1 from le_of_lt zero_lt_one))
  refine hI U V hU hV (fun z ⟨t, ht, hz⟩ => hz ▸ hcov _ (hpK t ht.1 ht.2))
    (fun z ⟨t, ht, hz⟩ h1' h2' => hdis z (hz ▸ hpK t ht.1 ht.2) h1' h2') ⟨x, ⟨0, ⟨le_refl _, le_of_lt zero_lt_one⟩, h0⟩, hxU⟩
    ⟨y, ⟨1, ⟨le_of_lt zero_lt_one, le_refl _⟩, h1⟩, hyV⟩

end TopSp

end Minilib
