/-
# Minilib.Real

實數 `Real` 的**直接公理化**，不從有理數構造。

## 公理清單（本層三條）
- `Real`：實數型別。
- `instLinearOrderedFieldReal`：實數是線性有序域（序公理見 `Order` 的類別欄位）。
- `completeness`：Dedekind 完備性（非空有上界集合有最小上界）。

內容：自然數嵌入 `natCast` 與字面值 `2..9`、Archimedean 性質、上確界刻劃、√2 的存在性。
-/

import Minilib.Grind
import Minilib.Set

set_option autoImplicit false

namespace Minilib

/-- 實數型別（公理化）。 -/
axiom Real : Type

/-- 實數的有序域結構（公理）。 -/
axiom instLinearOrderedFieldReal : LinearOrderedField Real

attribute [instance] instLinearOrderedFieldReal

/-! ## 自然數嵌入 -/

/-- 自然數嵌入實數（遞迴定義，零新公理）。 -/
noncomputable def natCast : Nat → Real
  | 0 => 0
  | n + 1 => natCast n + 1

/-- 所有 `≥ 2` 的自然數字面值（`0`、`1` 由 `Zero`/`One` 實例提供）：
    `(n : Real)` 就是 `natCast n`，例如 `4 * a * c` 可直接書寫。 -/
noncomputable instance (n : Nat) : OfNat Real (n + 2) := ⟨natCast (n + 2)⟩

/-- Dedekind 完備性：非空且有上界的實數子集必有最小上界。 -/
axiom completeness (s : Set Real) :
    (∃ x, x ∈ s) → (∃ b, ∀ x ∈ s, x ≤ b) →
    ∃ L, (∀ x ∈ s, x ≤ L) ∧ (∀ b, (∀ x ∈ s, x ≤ b) → L ≤ b)

namespace Real

/-! ## 嵌入的基本性質 -/

section NatCast

open LinearOrderedField Ring

/-- 嵌入非負。 -/
theorem natCast_nonneg (n : Nat) : 0 ≤ natCast n := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih => show 0 ≤ natCast n + 1; grind

/-- 嵌入正實數。 -/
theorem natCast_pos (n : Nat) (h : 0 < n) : 0 < natCast n := by
  cases n with
  | zero => exact absurd h (by decide)
  | succ n => have := natCast_nonneg n; show 0 < natCast n + 1; grind

/-- 嵌入與加法相容。 -/
theorem natCast_add (m n : Nat) : natCast (m + n) = natCast m + natCast n := by
  induction n with
  | zero => show natCast m = natCast m + 0; grind
  | succ n ih => show natCast (m + n) + 1 = natCast m + (natCast n + 1); grind

/-- 嵌入與乘法相容。 -/
theorem natCast_mul (m n : Nat) : natCast (m * n) = natCast m * natCast n := by
  induction n with
  | zero => show (0 : Real) = natCast m * 0; grind
  | succ n ih =>
    rw [Nat.mul_succ, natCast_add, ih]; show _ = natCast m * (natCast n + 1); grind

/-- 嵌入保持 ≤。 -/
theorem natCast_le_natCast {m n : Nat} (h : m ≤ n) : natCast m ≤ natCast n := by
  induction n with
  | zero => rw [Nat.le_zero.mp h]; exact le_refl 0
  | succ n ih =>
    cases Nat.eq_or_lt_of_le h with
    | inl heq => rw [heq]; exact le_refl _
    | inr hlt => have := ih (Nat.lt_succ_iff.mp hlt); show _ ≤ natCast n + 1; grind

/-- 嵌入保持 <。 -/
theorem natCast_lt_natCast {m n : Nat} (h : m < n) : natCast m < natCast n := by
  have h2 : natCast (m + 1) ≤ natCast n := natCast_le_natCast (Nat.succ_le_of_lt h)
  change natCast m + 1 ≤ natCast n at h2
  grind

/-- 嵌入單射。 -/
theorem natCast_inj {m n : Nat} (h : natCast m = natCast n) : m = n := by
  cases Nat.lt_or_ge m n with
  | inl hlt => exact absurd h (natCast_lt_natCast hlt).right
  | inr hge =>
    cases Nat.lt_or_ge n m with
    | inl hlt => exact absurd h.symm (natCast_lt_natCast hlt).right
    | inr hle => exact Nat.le_antisymm hle hge

/-- `natCast 1 = 1`。 -/
theorem natCast_one : natCast 1 = 1 := by
  show natCast 0 + 1 = 1; show (0 : Real) + 1 = 1; grind

open LinearOrderedField Field in
/-- 兩半之和為一（`natCast` 形式，供幾何中點使用）。 -/
theorem inv_natCast_pair : inv (natCast 2) + inv (natCast 2) = 1 := by
  have h2 : natCast 2 = 1 + 1 := by
    show natCast (1 + 1) = One.one + One.one
    rw [natCast_add, natCast_one]
    rfl
  rw [h2]
  exact inv_half_add_half

end NatCast


section Archimedean

open LinearOrderedField Ring

/-- **Archimedean 性質**：每個實數嚴格小於某個自然數的嵌入
    （完備性公理的第一次兌現）。 -/
theorem archimedean (x : Real) : ∃ n : Nat, x < natCast n := by
  cases le_total x 0 with
  | inl h => exact ⟨1, lt_of_le_of_lt h (natCast_pos 1 (by decide))⟩
  | inr h0 =>
    -- `S = {natCast n | natCast n ≤ x}` 有上確界 `L`；`L − 1` 不是上界
    let S : Set Real := fun y => ∃ n : Nat, y = natCast n ∧ y ≤ x
    obtain ⟨L, hL⟩ := completeness S ⟨natCast 0, 0, rfl, h0⟩
      ⟨x, fun y (hy : ∃ n : Nat, y = natCast n ∧ y ≤ x) => hy.elim fun _ h => h.2⟩
    have hnotub : ¬ ∀ y ∈ S, y ≤ L - 1 := fun hub => by
      have := hL.right (L - 1) hub; grind
    obtain ⟨y, hy⟩ := not_forall.mp hnotub
    obtain ⟨⟨n, rfl, -⟩, hny⟩ := not_imp.mp hy
    -- `natCast (n + 1) > L`，所以它不在 `S` 裡，即 `> x`
    have hn1 : natCast (n + 1) = natCast n + 1 := rfl
    refine ⟨n + 1, lt_of_not_ge fun hle => ?_⟩
    have := hL.left _ ⟨n + 1, rfl, hle⟩
    grind

end Archimedean

/-- **上確界刻劃**：若 `L` 是非空有上界集合 `s` 的最小上界，則對任意
    `ε > 0` 存在 `x ∈ s` 使 `L − ε < x`（ε-δ 時代的地基）。 -/
theorem exists_lt_of_sup {s : Set Real} {L ε : Real} (hε : 0 < ε)
    (_hne : ∃ x, x ∈ s) (_hbd : ∃ b, ∀ x ∈ s, x ≤ b)
    (hL : (∀ x ∈ s, x ≤ L) ∧ (∀ b, (∀ x ∈ s, x ≤ b) → L ≤ b)) :
    ∃ x, x ∈ s ∧ L - ε < x := by
  refine by_contra fun hcon => ?_
  have hub : ∀ x ∈ s, x ≤ L - ε := fun x hx =>
    LinearOrderedField.le_of_not_lt fun hlt => hcon ⟨x, hx, hlt⟩
  have := hL.right (L - ε) hub
  grind

/-! ## √2 的存在性 -/

section SqrtTwo

open LinearOrderedField Ring CommRing Field

/-- `2 = 1 + 1`。 -/
theorem two_eq : (2 : Real) = 1 + 1 := by grind

/-- `4 = 2 · 2`（字面值與乘法接軌的例子）。 -/
theorem four_eq : (4 : Real) = 2 * 2 := by
  show natCast (2 * 2) = natCast 2 * natCast 2
  rw [natCast_mul]

/-- `0 < 2`。 -/
theorem two_pos : (0 : Real) < 2 := by grind

/-- `a * 2 = a + a`。 -/
theorem mul_two (a : Real) : a * 2 = a + a := by grind

/-- `2 < 2 * 2`。 -/
theorem two_lt_two_mul_two : (2 : Real) < 2 * 2 := by grind

/-- `2 ≤ y` 則 `2 < y²`。 -/
theorem two_lt_sq_of_le {y : Real} (h : (2 : Real) ≤ y) : (2 : Real) < sq y := by
  have := mul_le_mul_right h (show (0 : Real) ≤ y by grind)
  unfold sq; grind

/-- 集合 `{y | 0 ≤ y ∧ y² < 2}`。 -/
def sqrtTwoSet : Set Real := fun y => 0 ≤ y ∧ sq y < 2

/-- √2 第一步：`L = sup S` 時 `L² < 2` 不可能——取 `δ = (2 − L²)/5`，
    則 `(L + δ)² < 2`，`L + δ ∈ S` 與 `L` 為上界矛盾。 -/
theorem sqrt2_not_lt {L : Real} (hL0 : 0 ≤ L)
    (hL : (∀ x ∈ sqrtTwoSet, x ≤ L) ∧ (∀ b, (∀ x ∈ sqrtTwoSet, x ≤ b) → L ≤ b)) :
    ¬ sq L < 2 := by
  intro hlt
  have hdpos : (0 : Real) < 2 * 2 + 1 := by grind
  obtain ⟨δ, hδ5, hδpos⟩ : ∃ δ : Real, δ * (2 * 2 + 1) = 2 - sq L ∧ 0 < δ :=
    ⟨_, div_mul_cancel _ _ (Ne.symm hdpos.right), div_pos (sub_pos hlt) hdpos⟩
  have hδle1 : δ ≤ 1 := by have := sq_nonneg L; unfold sq at *; grind
  have hδsq : sq δ ≤ δ := sq_le_self (le_of_lt hδpos) hδle1
  have hLlt2 : L < 2 := lt_of_not_ge fun h2L => by have := two_lt_sq_of_le h2L; grind
  have hLδ : L * δ < 2 * δ := mul_lt_mul_right hLlt2 hδpos
  -- `(L + δ)² = L² + 2Lδ + δ² < L² + 5δ = 2`，所以 `L + δ ∈ S`，與 `L` 是上界矛盾
  have := hL.left (L + δ) ⟨by grind, by unfold sq at *; grind⟩
  grind

/-- √2 第二步：`L = sup S` 時 `L² > 2` 不可能——取 `η = (L² − 2)/(2L)`，
    由 sup 刻劃得 `x ∈ S` 且 `L − η < x`，推出 `x² > 2` 矛盾。 -/
theorem sqrt2_not_gt {L : Real} (hL0 : 0 ≤ L)
    (hSne : ∃ x, x ∈ sqrtTwoSet) (hSbd : ∃ b, ∀ y ∈ sqrtTwoSet, y ≤ b)
    (hL : (∀ x ∈ sqrtTwoSet, x ≤ L) ∧ (∀ b, (∀ x ∈ sqrtTwoSet, x ≤ b) → L ≤ b)) :
    ¬ 2 < sq L := by
  intro hgt
  have hLpos : 0 < L := ⟨hL0, fun heq => by subst heq; unfold sq at hgt; grind⟩
  have hdenpos : 0 < 2 * L := mul_pos two_pos hLpos
  obtain ⟨η, hη2L, hηpos⟩ : ∃ η : Real, η * (2 * L) = sq L - 2 ∧ 0 < η :=
    ⟨_, div_mul_cancel _ _ (Ne.symm hdenpos.right), div_pos (sub_pos hgt) hdenpos⟩
  obtain ⟨x, hxmem, hLηx⟩ := exists_lt_of_sup hηpos hSne hSbd hL
  have hx : 0 ≤ x ∧ sq x < 2 := hxmem
  have hxle : x ≤ L := hL.left x hxmem
  -- `L² − x² = (L − x)(L + x) < η(L + x) ≤ η·2L = L² − 2`，與 `x² < 2` 矛盾
  have h1 : (L - x) * (L + x) < η * (L + x) := mul_lt_mul_right (by grind) (by grind)
  have h2 : η * (L + x) ≤ η * (2 * L) := mul_le_mul_left (by grind) η (le_of_lt hηpos)
  unfold sq at *; grind

/-- **√2 的存在性**：存在實數 `L` 使 `L² = 2`（完備性第二次兌現）。 -/
theorem sqrt2_exists : ∃ L : Real, sq L = 2 := by
  have h0S : (0 : Real) ∈ sqrtTwoSet := ⟨le_refl 0, by unfold sq; grind⟩
  have hSne : ∃ x, x ∈ sqrtTwoSet := ⟨0, h0S⟩
  have hSbd : ∃ b, ∀ y ∈ sqrtTwoSet, y ≤ b := ⟨2, fun y (hy : 0 ≤ y ∧ sq y < 2) =>
    le_of_not_lt fun h2y => by have := two_lt_sq_of_le (le_of_lt h2y); grind⟩
  obtain ⟨L, hL⟩ := completeness sqrtTwoSet hSne hSbd
  have hL0 : (0 : Real) ≤ L := hL.left 0 h0S
  exact ⟨L, le_antisymm (sq L) 2 (le_of_not_lt (sqrt2_not_gt hL0 hSne hSbd hL))
    (le_of_not_lt (sqrt2_not_lt hL0 hL))⟩

end SqrtTwo

open LinearOrderedField Ring CommRing Field in
/-- **Bernoulli 不等式**：`x ≥ −1` ⇒ `(1 + x)ⁿ ≥ 1 + n·x`。 -/
theorem bernoulli {x : Real} (hx : -1 ≤ x) (n : Nat) : 1 + natCast n * x ≤ npow (1 + x) n := by
  have h1x : 0 ≤ 1 + x := by
    have := add_le_add_left hx 1
    rwa [add_right_neg] at this
  induction n with
  | zero =>
    show 1 + (0 : Real) * x ≤ One.one
    rw [zero_mul, add_zero]; exact le_refl _
  | succ n ih =>
    -- `(1 + x)ⁿ⁺¹ ≥ (1 + nx)(1 + x) = 1 + (n+1)x + nx² ≥ 1 + (n+1)x`
    have h := mul_le_mul_right ih h1x
    rw [← npow_succ] at h
    refine le_trans _ _ _ ?_ h
    have e : (1 + natCast n * x) * (1 + x) = 1 + (natCast n + 1) * x + natCast n * (x * x) := by
      grind
    rw [e]
    exact le_add_of_nonneg_right (mul_nonneg (natCast_nonneg n) (sq_nonneg x))

end Real

end Minilib
