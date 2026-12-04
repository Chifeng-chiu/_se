/-
# Minilib.LebesgueMeasure

**`[0, 1]` 上的 Lebesgue 測度**。**本層零公理**（用到完備性），依賴 `IntervalLength`、`CaraTheorem`。

- **`isCara_Iic`**：半直線 `(−∞, c]` 是 Carathéodory 可測的——覆蓋 `t` 的每個區間 `(a, b)` 依 `c` 切成兩段
  （跨過 `c` 時取 `(a, c + δ)` 與 `(c, b)`），總長只多 `Σ δₙ = ε`。
- `Ioc p q = (p, q]` 可測，**`lebesgue_Ioc`**：其測度為 `q − p`（`0 ≤ p ≤ q ≤ 1`）。
- **`lebesgue`**：Carathéodory σ-代數上的 Lebesgue 測度；**`lebesgue_isProb`**：`λ(ℝ) = λ([0, 1]) = 1`。
-/

import Minilib.IntervalLength
import Minilib.CaraTheorem

set_option autoImplicit false

namespace Minilib

namespace MeasureTheory

open Set LinearOrderedField Ring CommRing Field Real Series RealAnalysis

/-- 半直線 `(−∞, c]`。 -/
def Iic (c : Real) : Set Real := fun x => x ≤ c

/-- 一個區間依 `c` 切成兩段，總長至多多 `δ`。 -/
theorem split_length (a b c δ : Real) (hab : a ≤ b) (hδ : 0 < δ) :
    ∃ p : (Real × Real) × (Real × Real), p.1.1 ≤ p.1.2 ∧ p.2.1 ≤ p.2.2 ∧
      (p.1.2 - p.1.1) + (p.2.2 - p.2.1) ≤ (b - a) + δ ∧
      (∀ x, a < x → x < b → x ≤ c → p.1.1 < x ∧ x < p.1.2) ∧
      (∀ x, a < x → x < b → c < x → p.2.1 < x ∧ x < p.2.2) := by
  by_cases h1 : b ≤ c
  · exact ⟨((a, b), (b, b)), hab, le_refl b, by grind, fun x h2 h3 _ => ⟨h2, h3⟩, fun x _ h3 h4 => by grind⟩
  · by_cases h2 : c ≤ a
    · exact ⟨((a, a), (a, b)), le_refl a, hab, by grind, fun x h3 _ h5 => by grind, fun x h3 h4 _ => ⟨h3, h4⟩⟩
    · exact ⟨((a, c + δ), (c, b)), by grind, by grind, by grind, fun x h3 _ h5 => ⟨h3, by grind⟩,
        fun x _ h4 h5 => ⟨h5, h4⟩⟩

theorem le_of_forall_pos_le2 {x y : Real} (h : ∀ ε, 0 < ε → x ≤ y + (ε + ε)) : x ≤ y := by
  apply le_of_forall_pos_le; intro ε hε
  have h2 : (0 : Real) < 1 + 1 := by grind
  have i2 : (1 + 1) * inv (1 + 1 : Real) = 1 := mul_inv_cancel _ (fun e => h2.2 e.symm)
  have := h (ε * inv (1 + 1)) (mul_pos hε (inv_pos h2))
  have e : ε * inv (1 + 1) + ε * inv (1 + 1) = ε := by
    have : ε * inv (1 + 1) + ε * inv (1 + 1) = ε * ((1 + 1) * inv (1 + 1)) := by grind
    rw [this, i2, mul_one]
  rwa [e] at this

/-- 非負級數的部分和有界 ⇒ 收斂，且和不超過界。 -/
theorem exists_hasSum_le {u : Nat → Real} (hu : ∀ n, 0 ≤ u n) {B : Real} (hB : ∀ n, partialSum u n ≤ B) :
    ∃ S, HasSum u S ∧ S ≤ B := by
  obtain ⟨S, hS, _⟩ := monotone_convergence (partialSum_mono hu) ⟨B, hB⟩
  exact ⟨S, hS, lim_le_of_le hB hS⟩

/-- **半直線 `(−∞, c]` 是 Carathéodory 可測的**。 -/
theorem isCara_Iic (c : Real) : lebOuterMeasure.IsCara (Iic c) := by
  apply OuterMeasure.isCara_of_le; intro t
  show lebOuter (t ∩ Iic c) + lebOuter (t \ Iic c) ≤ lebOuter t
  apply le_of_forall_pos_le2; intro ε hε
  obtain ⟨S, ⟨a, b, ⟨hab, hcov⟩, hS⟩, hSlt⟩ := exists_cover_lt t hε
  obtain ⟨w, hw, hwS⟩ := exists_pos_weights hε
  obtain ⟨P, hP⟩ := Classical.axiomOfChoice fun n => split_length (a n) (b n) c (w n) (hab n) (hw n)
  have hl1 : ∀ n, 0 ≤ (P n).1.2 - (P n).1.1 := fun n => by have := (hP n).1; grind
  have hl2 : ∀ n, 0 ≤ (P n).2.2 - (P n).2.1 := fun n => by have := (hP n).2.1; grind
  have hbig : HasSum (fun n => (b n - a n) + w n) (S + ε) := by
    have := seq_add hS hwS
    intro δ hδ; obtain ⟨N, hN⟩ := this δ hδ
    exact ⟨N, fun n hn => by rw [partialSum_add]; exact hN n hn⟩
  have hbig0 : ∀ n, 0 ≤ (b n - a n) + w n := fun n => by have := hab n; have := hw n; grind
  have hsumle : ∀ n, partialSum (fun k => ((P k).1.2 - (P k).1.1) + ((P k).2.2 - (P k).2.1)) n ≤ S + ε :=
    fun n => le_trans _ _ _ (partialSum_le_termwise (fun k => (hP k).2.2.1) n)
      (le_lim_of_mono (partialSum_mono hbig0) hbig n)
  obtain ⟨S1, hS1, _⟩ := exists_hasSum_le hl1 (B := S + ε) fun n => le_trans _ _ _
    (partialSum_le_termwise (fun k => by have := hl2 k; grind) n) (hsumle n)
  obtain ⟨S2, hS2, _⟩ := exists_hasSum_le hl2 (B := S + ε) fun n => le_trans _ _ _
    (partialSum_le_termwise (fun k => by have := hl1 k; grind) n) (hsumle n)
  have h12 : S1 + S2 ≤ S + ε := by
    have hs := seq_add hS1 hS2
    refine lim_le_of_le (u := fun n => partialSum (fun k => ((P k).1.2 - (P k).1.1) + ((P k).2.2 - (P k).2.1)) n)
      hsumle ?_
    intro δ hδ; obtain ⟨N, hN⟩ := hs δ hδ
    exact ⟨N, fun n hn => by
      have := hN n hn
      show abs (partialSum (fun k => ((P k).1.2 - (P k).1.1) + ((P k).2.2 - (P k).2.1)) n - (S1 + S2)) < δ
      rw [partialSum_add]; exact this⟩
  have c1 : S1 ∈ coverSums (t ∩ Iic c) := ⟨fun n => (P n).1.1, fun n => (P n).1.2,
    ⟨fun n => (hP n).1, fun x hx h0 h1 => by
      obtain ⟨n, hn1, hn2⟩ := hcov x hx.1 h0 h1
      exact ⟨n, (hP n).2.2.2.1 x hn1 hn2 hx.2⟩⟩, hS1⟩
  have c2 : S2 ∈ coverSums (t \ Iic c) := ⟨fun n => (P n).2.1, fun n => (P n).2.2,
    ⟨fun n => (hP n).2.1, fun x hx h0 h1 => by
      obtain ⟨n, hn1, hn2⟩ := hcov x hx.1 h0 h1
      exact ⟨n, (hP n).2.2.2.2 x hn1 hn2 (lt_of_not_ge hx.2)⟩⟩, hS2⟩
  have := lebOuter_le c1; have := lebOuter_le c2
  grind

/-- 半開區間 `(p, q]`。 -/
def Ioc (p q : Real) : Set Real := fun x => p < x ∧ x ≤ q

theorem isCara_Ioc (p q : Real) : lebOuterMeasure.IsCara (Ioc p q) := by
  have h := lebOuterMeasure.isCara_diff (isCara_Iic q) (isCara_Iic p)
  have e : Iic q \ Iic p = Ioc p q := Set.ext fun x => ⟨fun h => ⟨lt_of_not_ge h.2, h.1⟩, fun h => ⟨h.2, fun h' => by
    have h1 : p < x := h.1; have h2 : x ≤ p := h'; grind⟩⟩
  rwa [e] at h

/-- **Lebesgue 測度**（定義在 Carathéodory 可測集上）。 -/
noncomputable def lebesgue : FiniteMeasure lebOuterMeasure.caraSigma := lebOuterMeasure.toMeasure

/-- **`λ((p, q]) = q − p`**。 -/
theorem lebesgue_Ioc {p q : Real} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) : lebesgue.μ (Ioc p q) = q - p := by
  show lebOuter (Ioc p q) = q - p
  apply le_antisymm
  · have := lebOuter_mono (A := Ioc p q) (B := Icc p q) (fun x h => ⟨le_of_lt h.1, h.2⟩)
    rwa [lebOuter_Icc hp hpq hq] at this
  · have h1 := lebOuterMeasure.union_le (Ioc p q) (Icc p p)
    have h2 := lebOuter_mono (A := Icc p q) (B := Ioc p q ∪ Icc p p) (fun x h =>
      Classical.byCases (fun hx : p < x => Or.inl ⟨hx, h.2⟩) (fun hx => Or.inr ⟨h.1, by grind⟩))
    have h3 := lebOuter_Icc hp (le_refl p) (le_trans _ _ _ hpq hq)
    show q - p ≤ lebOuter (Ioc p q)
    rw [lebOuter_Icc hp hpq hq] at h2
    have : lebOuterMeasure.μ (Ioc p q ∪ Icc p p) = lebOuter (Ioc p q ∪ Icc p p) := rfl
    have : lebOuterMeasure.μ (Ioc p q) = lebOuter (Ioc p q) := rfl
    have : lebOuterMeasure.μ (Icc p p) = lebOuter (Icc p p) := rfl
    grind

/-- **Lebesgue 測度是機率測度**：`λ(ℝ) = λ([0, 1]) = 1`。 -/
theorem lebesgue_isProb : lebesgue.IsProb := by
  show lebOuter univ = 1
  have e : coverSums univ = coverSums (Icc 0 1) := funext fun S => propext
    ⟨fun ⟨a, b, ⟨hab, hc⟩, hS⟩ => ⟨a, b, ⟨hab, fun x _ h0 h1 => hc x (mem_univ x) h0 h1⟩, hS⟩,
     fun ⟨a, b, ⟨hab, hc⟩, hS⟩ => ⟨a, b, ⟨hab, fun x _ h0 h1 => hc x ⟨h0, h1⟩ h0 h1⟩, hS⟩⟩
  have : lebOuter univ = lebOuter (Icc 0 1) := by unfold lebOuter; simp only [e]
  rw [this, lebOuter_Icc (le_refl 0) (le_of_lt zero_lt_one) (le_refl 1)]; grind

end MeasureTheory

end Minilib
