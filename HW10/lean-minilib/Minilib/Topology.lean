/-
# Minilib.Topology

度量拓撲的骨幹。**本層零公理**。

- **開集**（`IsOpen`，任意 `DistSpace X F`）：每點有一個球落在集合內；全空間、空集、
  兩個開集的交、任意多個開集的併都是開集。有序域中的**開球是開集**。
- **閉集**（`IsClosed`）：補集是開集；閉區間 `[a, b]` 是閉集。
- **連續 ⇔ 開集的原像是開集**（`continuous_iff_isOpen_preimage`）。
- 實數中：**閉集包含其中數列的極限**（`IsClosed.mem_of_tendsTo`）；
  **Heine–Borel（數列版）**：有界閉集中的數列必有聚點落在集合內（`heine_borel`，由 Bolzano–Weierstrass）。
-/

import Minilib.Sequence
import Minilib.RealAnalysis

set_option autoImplicit false

namespace Minilib

namespace Topology

open LinearOrderedField Ring CommRing Field DistSpace Set

variable {F : Type} [LinearOrderedField F] {X : Type} [DistSpace X F]

/-! ## 開集 -/

/-- 開集：每點 `x ∈ U` 都有 `δ > 0` 使 `dist y x < δ ⇒ y ∈ U`。 -/
def IsOpen (U : Set X) : Prop := ∀ x, x ∈ U → ∃ δ : F, 0 < δ ∧ ∀ y, dist y x < δ → y ∈ U

theorem isOpen_univ : IsOpen (F := F) (fun _ : X => True) :=
  fun _ _ => ⟨1, zero_lt_one, fun _ _ => trivial⟩

theorem isOpen_empty : IsOpen (F := F) (fun _ : X => False) := fun _ h => h.elim

/-- 兩個開集的交是開集（取較小的半徑）。 -/
theorem isOpen_inter {U V : Set X} (hU : IsOpen (F := F) U) (hV : IsOpen (F := F) V) :
    IsOpen (F := F) (U ∩ V) := fun x ⟨hxU, hxV⟩ => by
  obtain ⟨δ₁, h₁, hb₁⟩ := hU x hxU
  obtain ⟨δ₂, h₂, hb₂⟩ := hV x hxV
  exact ⟨min δ₁ δ₂, lt_min h₁ h₂, fun y hy =>
    ⟨hb₁ y (lt_of_lt_of_le hy (min_le_left _ _)), hb₂ y (lt_of_lt_of_le hy (min_le_right _ _))⟩⟩

/-- 任意多個開集的併是開集。 -/
theorem isOpen_iUnion {ι : Type} {U : ι → Set X} (h : ∀ i, IsOpen (F := F) (U i)) :
    IsOpen (F := F) (fun x => ∃ i, x ∈ U i) := fun x ⟨i, hx⟩ => by
  obtain ⟨δ, hδ, hb⟩ := h i x hx
  exact ⟨δ, hδ, fun y hy => ⟨i, hb y hy⟩⟩

/-- **開球是開集**：`{z | |z − c| < r}`。 -/
theorem isOpen_ball (c r : F) : IsOpen (F := F) (fun z : F => abs (z - c) < r) := fun x hx => by
  refine ⟨r - abs (x - c), sub_pos hx, fun y hy => ?_⟩
  have hy' : abs (y - x) < r - abs (x - c) := hy
  have e : y - c = (y - x) + (x - c) := by grind
  show abs (y - c) < r
  rw [e]
  refine lt_of_le_of_lt (abs_triangle _ _) ?_
  have := add_lt_add_right hy' (abs (x - c))
  rwa [Ring.sub_add_cancel] at this

/-! ## 閉集 -/

/-- 閉集：補集是開集。 -/
def IsClosed (S : Set X) : Prop := IsOpen (F := F) (fun x => ¬ x ∈ S)

/-! ## 連續 ⇔ 開集的原像是開集 -/

/-- **連續 ⇔ 開集的原像是開集**。 -/
theorem continuous_iff_isOpen_preimage {f : X → F} :
    (∀ x, ContinuousAt f x) ↔ ∀ V : Set F, IsOpen (F := F) V → IsOpen (F := F) (fun x => f x ∈ V) := by
  constructor
  · intro hf V hV x hx
    obtain ⟨ε, hε, hb⟩ := hV (f x) hx
    obtain ⟨δ, hδ, hc⟩ := hf x ε hε
    refine ⟨δ, hδ, fun y hy => hb (f y) ?_⟩
    cases em (y = x) with
    | inl e => rw [e]; show abs (f x - f x) < ε; rw [sub_self, abs_of_nonneg (le_refl 0)]; exact hε
    | inr hne => exact hc y hne hy
  · intro h x ε hε
    obtain ⟨δ, hδ, hb⟩ := h _ (isOpen_ball (f x) ε) x
      (by show abs (f x - f x) < ε; rw [sub_self, abs_of_nonneg (le_refl 0)]; exact hε)
    exact ⟨δ, hδ, fun y _ hy => hb y hy⟩

/-! ## 實數：閉集、Heine–Borel、緊集上的最大值 -/

section RealTopology

open RealAnalysis

/-- 閉區間 `[a, b]` 是閉集。 -/
theorem isClosed_Icc (a b : Real) : IsClosed (F := Real) (fun x : Real => a ≤ x ∧ x ≤ b) := by
  intro x hx
  cases em (a ≤ x) with
  | inl hax =>
    have hbx : b < x := lt_of_not_ge (fun h => hx ⟨hax, h⟩)
    refine ⟨x - b, sub_pos hbx, fun y hy h => ?_⟩
    have := lt_of_abs_sub_lt_lo (show abs (y - x) < x - b from hy)
    rw [show x - (x - b) = b by grind] at this
    exact lt_irrefl _ (lt_of_lt_of_le this h.2)
  | inr hnax =>
    have hxa : x < a := lt_of_not_ge hnax
    refine ⟨a - x, sub_pos hxa, fun y hy h => ?_⟩
    have := lt_of_abs_sub_lt_hi (show abs (y - x) < a - x from hy)
    rw [show x + (a - x) = a by grind] at this
    exact lt_irrefl _ (lt_of_le_of_lt h.1 this)

/-- **閉集包含其中數列的極限**。 -/
theorem mem_of_tendsTo {S : Set Real} (hS : IsClosed (F := Real) S) {u : Nat → Real} {L : Real}
    (hu : ∀ n, u n ∈ S) (hL : SeqTendsTo u L) : L ∈ S := by
  refine by_contra fun hn => ?_
  obtain ⟨δ, hδ, hb⟩ := hS L hn
  obtain ⟨N, hN⟩ := hL δ hδ
  exact hb (u N) (hN N (Nat.le_refl N)) (hu N)

/-- **Heine–Borel（數列版）**：有界閉集中的數列有聚點，且聚點在集合內。 -/
theorem heine_borel {S : Set Real} (hS : IsClosed (F := Real) S) {B : Real}
    (hB : ∀ x, x ∈ S → abs x ≤ B) {u : Nat → Real} (hu : ∀ n, u n ∈ S) :
    ∃ L, L ∈ S ∧ ∀ ε, 0 < ε → ∀ N, ∃ n, N ≤ n ∧ abs (u n - L) < ε := by
  obtain ⟨L, hL⟩ := bolzano_weierstrass (fun n => hB (u n) (hu n))
  refine ⟨L, by_contra fun hn => ?_, hL⟩
  obtain ⟨δ, hδ, hb⟩ := hS L hn
  obtain ⟨n, _, hn'⟩ := hL δ hδ 0
  exact hb (u n) hn' (hu n)

/-- 連續點附近：`|y − L| < δ ⇒ f y < f L + ε`（含 `y = L`）。 -/
theorem lt_of_continuousAt {f : Real → Real} {L ε : Real} (hf : ContinuousAt f L) (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ y, abs (y - L) < δ → f y < f L + ε := by
  obtain ⟨δ, hδ, hb⟩ := hf ε hε
  refine ⟨δ, hδ, fun y hy => ?_⟩
  cases em (y = L) with
  | inl e => rw [e]; exact lt_add_of_pos hε
  | inr hne => exact lt_of_abs_sub_lt_hi (hb y hne hy)

/-- **緊集上的最大值定理**：有界閉集 `S` 非空、`f` 在 `S` 上連續 ⇒ `f` 在 `S` 上取到最大值。 -/
theorem exists_max {S : Set Real} (hS : IsClosed (F := Real) S) {B : Real}
    (hB : ∀ x, x ∈ S → abs x ≤ B) (hne : ∃ x, x ∈ S) {f : Real → Real}
    (hf : ∀ x, x ∈ S → ContinuousAt f x) : ∃ x, x ∈ S ∧ ∀ y, y ∈ S → f y ≤ f x := by
  -- 第一步：`f(S)` 有上界（否則取 `f(uₙ) > n`，聚點處的連續性矛盾）
  have hbdd : ∃ M, ∀ y, y ∈ S → f y ≤ M := by
    refine by_contra fun hn => ?_
    have hbig : ∀ n : Nat, ∃ y, y ∈ S ∧ natCast n < f y := fun n =>
      by_contra fun h => hn ⟨natCast n, fun y hy => by
        refine by_contra fun hle => h ⟨y, hy, lt_of_not_ge hle⟩⟩
    let u := fun n => Classical.choose (hbig n)
    have hu : ∀ n, u n ∈ S ∧ natCast n < f (u n) := fun n => Classical.choose_spec (hbig n)
    obtain ⟨L, hLS, hL⟩ := heine_borel hS hB (fun n => (hu n).1)
    obtain ⟨δ, hδ, hc⟩ := lt_of_continuousAt (hf L hLS) zero_lt_one
    obtain ⟨N, hN⟩ := Real.archimedean (f L + 1)
    obtain ⟨n, hn, hd⟩ := hL δ hδ N
    exact lt_irrefl _ (lt_trans (lt_trans (hc (u n) hd) (lt_of_lt_of_le hN (Real.natCast_le_natCast hn)))
      (hu n).2)
  -- 第二步：取上確界 `M`，逼近 `M` 的數列的聚點就是最大值點
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨M, hMub, hMleast⟩ := completeness (fun v => ∃ y, y ∈ S ∧ f y = v) ⟨f x₀, x₀, hx₀, rfl⟩
    (let ⟨M, hM⟩ := hbdd; ⟨M, fun v ⟨y, hy, e⟩ => e ▸ hM y hy⟩)
  have happ : ∀ n : Nat, ∃ y, y ∈ S ∧ M - inv (natCast n + 1) < f y := fun n => by
    refine by_contra fun hn => ?_
    have hle : M ≤ M - inv (natCast n + 1) := hMleast _ (fun v ⟨y, hy, e⟩ => by
      rw [← e]; exact le_of_not_lt (fun h => hn ⟨y, hy, h⟩))
    exact lt_irrefl _ (lt_of_le_of_lt hle (sub_lt_self (inv_pos (lt_of_le_of_lt (Real.natCast_nonneg n) (lt_add_one _)))))
  let u := fun n => Classical.choose (happ n)
  have hu : ∀ n, u n ∈ S ∧ M - inv (natCast n + 1) < f (u n) := fun n => Classical.choose_spec (happ n)
  obtain ⟨L, hLS, hL⟩ := heine_borel hS hB (fun n => (hu n).1)
  refine ⟨L, hLS, fun y hy => ?_⟩
  have hfL : f L ≤ M := hMub _ ⟨L, hLS, rfl⟩
  -- 若 `f L < M`，取 `ε = (M − f L)/2` 得矛盾
  have hML : M ≤ f L := by
    refine by_contra fun hlt => ?_
    have hgap : 0 < M - f L := sub_pos (lt_of_not_ge hlt)
    obtain ⟨δ, hδ, hc⟩ := lt_of_continuousAt (hf L hLS) (half_pos hgap)
    obtain ⟨N, hN⟩ := seq_inv_nat (half (M - f L)) (half_pos hgap)
    obtain ⟨n, hn, hd⟩ := hL δ hδ N
    have h1 := hc (u n) hd
    have := hN n hn
    have := inv_pos (lt_of_le_of_lt (Real.natCast_nonneg n) (lt_add_one _))
    have := half_add (M - f L)
    -- `f(uₙ) > M − 1/(n+1) > M − (M − f L)/2 = f L + (M − f L)/2 > f(uₙ)`
    have h3 : f L + half (M - f L) < M - inv (natCast n + 1) := by grind [abs]
    exact lt_irrefl _ (lt_trans (lt_trans h1 h3) (hu n).2)
  exact le_trans _ _ _ (hMub _ ⟨y, hy, rfl⟩) hML

end RealTopology

end Topology

end Minilib
