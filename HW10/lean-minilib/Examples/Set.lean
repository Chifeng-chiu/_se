/-
# Examples.Set

集合、函數、集合論的範例（同時是迴歸測試：編譯通過即所有範例成立）。
-/

import Minilib

set_option autoImplicit false

/-! ## 2. 集合（`Minilib.Set`） -/

namespace Examples.Set

open Minilib Set

/-- 偶數集。 -/
def evens : Set Nat := fun n => n % 2 = 0

/-- 奇數集。 -/
def odds : Set Nat := fun n => n % 2 = 1

/-- 屬於集合＝謂詞成立，可直接 `rfl` 計算。 -/
example : 4 ∈ evens := rfl

/-- 不屬於：先脫去 `Membership` 包裝，交給 `omega` 處理餘式。 -/
example : 5 ∉ evens := fun h => by
  have h' : (5 : Nat) % 2 = 0 := h
  omega

/-- 聯集：屬於其一即可。 -/
example : 4 ∈ evens ∪ odds := Or.inl rfl

/-- 交集：兩個條件都要成立。 -/
example : 4 ∈ evens ∩ univ := ⟨rfl, trivial⟩

/-- 補集：`5 ∈ evensᶜ` 表示 `5 ∉ evens`。 -/
example : 5 ∈ compl evens := fun h => by
  have h' : (5 : Nat) % 2 = 0 := h
  omega

/-- 原像：`3` 映到 `5`，屬於 `{5}` 的原像。 -/
example : (3 : Nat) ∈ preimage (fun n => n + 2) (singleton 5) := rfl

/-- 映像對子集單調。 -/
example (s t : Set Nat) (h : s ⊆ t) :
    image (fun n : Nat => n + 1) s ⊆ image (fun n : Nat => n + 1) t := image_mono h

/-- 映像：把 `{1}` 平移一格得到 `{2}`。 -/
example : 2 ∈ image (fun n : Nat => n + 1) (singleton 1) := ⟨1, rfl, rfl⟩

/-- 映像的否定：`3` 不在 `{1}` 的平移像中。 -/
example : 3 ∉ image (fun n : Nat => n + 1) (singleton 1) := by
  intro h
  cases h with
  | intro a ha =>
    cases ha with
    | intro ha hab =>
      have h1 : a = 1 := ha
      have h2 : a + 1 = 3 := hab
      omega

/-- 用外延性證明集合等式：`{1} + 1 的映像 = {2}`。 -/
example : image (fun n : Nat => n + 1) (singleton 1) = singleton 2 := by
  refine ext fun b => ?_
  show b ∈ image (fun n : Nat => n + 1) (singleton 1) ↔ b = 2
  constructor
  · intro h
    cases h with
    | intro a ha =>
      cases ha with
      | intro ha hab =>
        have h1 : a = 1 := ha
        calc b = (fun n : Nat => n + 1) a := hab.symm
          _ = (fun n : Nat => n + 1) 1 := by rw [h1]
          _ = 2 := rfl
  · intro h
    exact ⟨1, rfl, by rw [h]⟩

/-- 合成保持雙射；雙射 ⇔ 有雙邊反函數。 -/
example (f : Nat → Nat) (g : Nat → Nat) (hf : Fn.Bijective f) (hg : Fn.Bijective g) :
    Fn.Bijective (fun x => g (f x)) := Fn.bijective_comp hg hf

/-- **Cantor 定理**：`ℕ` 到 `Set ℕ` 沒有滿射。 -/
example (f : Nat → Set Nat) : ¬ Function.Surjective f := Fn.cantor f

/-- **Schröder–Bernstein**：兩個方向都有單射 ⇒ 有雙射。 -/
example (f : Nat → Bool) (g : Bool → Nat) (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ h : Nat → Bool, Fn.Bijective h := SetTheory.schroeder_bernstein hf hg

/-- **Knaster–Tarski**：單調映射 `Set α → Set α` 的最小不動點。 -/
example (F : Set Nat → Set Nat) (hF : SetTheory.Monotone F) :
    F (SetTheory.lfp F) = SetTheory.lfp F := SetTheory.lfp_fixed hF

/-! ## 可數性（`Minilib.SetTheory`） -/

/-- **`ℕ × ℕ` 與 `ℕ` 一一對應**；`ℤ` 可數；`Set ℕ` 不可數。 -/
example : Fn.Bijective SetTheory.pair := SetTheory.pair_bijective
example : SetTheory.pair (2, 1) = 7 := rfl
example : SetTheory.Countable Int := SetTheory.countable_int
example : ¬ SetTheory.Countable (Set Nat) := SetTheory.not_countable_set_nat

/-- **可數個可數集的併可數**。 -/
example {α : Type} (S : Nat → Set α) (h : ∀ i, SetTheory.CountableSet (S i)) :
    SetTheory.CountableSet (fun x => ∃ i, x ∈ S i) := SetTheory.countable_iUnion S h

/-! ## 鴿籠原理（`Minilib.Finite`） -/

/-- `Fin n → Fin m` 單射 ⇒ `n ≤ m`。 -/
example (n m : Nat) (f : Fin n → Fin m) (hf : Function.Injective f) : n ≤ m :=
  Fin.le_of_injective f hf

/-- 13 個人中必有兩人同月生日。 -/
example (birthMonth : Fin 13 → Fin 12) : ∃ i j, i ≠ j ∧ birthMonth i = birthMonth j :=
  pigeonhole birthMonth (by decide)

/-- **σ-代數對可數交集封閉**（v1.89）。 -/
example (M : Minilib.MeasureTheory.SigmaAlgebra Nat) (A : Nat → Set Nat) (hA : ∀ n, M.meas (A n)) :
    M.meas (Minilib.MeasureTheory.iInter A) := M.iInter_meas A hA

/-- **測度的單調性**（v1.90）。 -/
example (M : Minilib.MeasureTheory.SigmaAlgebra Nat) (m : Minilib.MeasureTheory.FiniteMeasure M)
    (s t : Set Nat) (hs : M.meas s) (ht : M.meas t) (h : s ⊆ t) : m.μ s ≤ m.μ t := m.mono hs ht h

/-- **由下連續**（v1.91）。 -/
example (M : Minilib.MeasureTheory.SigmaAlgebra Nat) (m : Minilib.MeasureTheory.FiniteMeasure M)
    (A : Nat → Set Nat) (hA : ∀ n, M.meas (A n)) (h : ∀ n, A n ⊆ A (n + 1)) :
    Minilib.LinearOrderedField.SeqTendsTo (fun n => m.μ (A n)) (m.μ (Minilib.MeasureTheory.iUnion A)) :=
  m.tendsTo_mono hA h

/-- **Borel–Cantelli 第一引理**（v1.92）。 -/
example (M : Minilib.MeasureTheory.SigmaAlgebra Nat) (m : Minilib.MeasureTheory.FiniteMeasure M)
    (A : Nat → Set Nat) (hA : ∀ n, M.meas (A n)) (S : Minilib.Real)
    (hS : Minilib.Series.HasSum (fun n => m.μ (A n)) S) :
    m.μ (Minilib.MeasureTheory.limsupSet A) = 0 := m.borel_cantelli hA hS

/-- **Dirac 測度是機率測度**（v1.93）。 -/
example (x : Nat) : (Minilib.MeasureTheory.dirac x).IsProb := Minilib.MeasureTheory.dirac_isProb x

/-- **外測度的有限次可加**（v1.94）。 -/
example (m : Minilib.MeasureTheory.OuterMeasure Nat) (s t : Set Nat) :
    m.μ (s ∪ t) ≤ m.μ s + m.μ t := m.union_le s t

/-- **Carathéodory 可測集對聯集封閉**（v1.95）。 -/
example (m : Minilib.MeasureTheory.OuterMeasure Nat) (s t : Set Nat) (hs : m.IsCara s) (ht : m.IsCara t) :
    m.IsCara (s ∪ t) := m.isCara_union hs ht

/-- **Carathéodory 定理**（v1.96）。 -/
example (m : Minilib.MeasureTheory.OuterMeasure Nat) : Minilib.MeasureTheory.FiniteMeasure m.caraSigma :=
  m.toMeasure

/-- **Lebesgue 外測度：`λ*(∅) = 0`**（v1.98）。 -/
example : Minilib.MeasureTheory.lebOuterMeasure.μ ∅ = 0 := Minilib.MeasureTheory.lebOuter_empty

/-- **`λ*([p, q]) = q − p`**（v1.100）。 -/
example (p q : Minilib.Real) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    Minilib.MeasureTheory.lebOuter (Minilib.MeasureTheory.Icc p q) = q - p :=
  Minilib.MeasureTheory.lebOuter_Icc hp hpq hq

/-- **`λ((p, q]) = q − p`**（v1.101）。 -/
example (p q : Minilib.Real) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    Minilib.MeasureTheory.lebesgue.μ (Minilib.MeasureTheory.Ioc p q) = q - p :=
  Minilib.MeasureTheory.lebesgue_Ioc hp hpq hq

end Examples.Set
