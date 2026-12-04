/-
# Minilib.DCT

**Lebesgue 積分 (5)：控制收斂定理**。**本層零公理**（用到完備性），依賴 `MeasClosure`。

- `hasLInt_dom`：`0 ≤ h ≤ g`、`g` 可積 ⇒ `h` 可積。
- **`dct`**（非負版的控制收斂定理）：`0 ≤ Fₙ ≤ g`、`g` 可積、`Fₙ → f` 逐點 ⇒ `∫ Fₙ → ∫ f`。

證明：`Gₙ = sup_{k≥n} |Fₖ − f| ≤ 2g` 遞減到 0；`2g − Gₙ ↑ 2g`，由單調收斂定理與加法性得 `∫ Gₙ → 0`；
而 `|∫ Fₙ − ∫ f| ≤ ∫ Gₙ`（`Fₙ ≤ f + Gₙ`、`f ≤ Fₙ + Gₙ`）。
-/

import Minilib.MeasClosure

set_option autoImplicit false

namespace Minilib

namespace MeasureTheory

open Set LinearOrderedField Ring CommRing Field Real Series RealAnalysis

variable {α : Type} {M : SigmaAlgebra α} (m : FiniteMeasure M)

theorem lim_nonneg {u : Nat → Real} {L : Real} (h : ∀ n, 0 ≤ u n) (hu : SeqTendsTo u L) : 0 ≤ L := by
  have := lim_le_of_le (u := fun n => -u n) (T := 0) (fun n => by have := h n; grind) (seq_neg hu); grind

/-- 被可積函數控制 ⇒ 可積。 -/
theorem hasLInt_dom {h g : α → Real} (hh : Measurable M h) (hg : Measurable M g) (hdom : ∀ x, h x ≤ g x)
    {G : Real} (hG : HasLInt m g G) : ∃ I, HasLInt m h I ∧ I ≤ G := by
  obtain ⟨I, hI, hIG⟩ := hasLInt_of_bdd m hh (fun n => le_trans _ _ _ (L_mono_f m n hh hg hdom) (L_le_int m hg hG n))
  exact ⟨I, hI, hIG⟩

/-- **控制收斂定理**（非負版）。 -/
theorem dct {F : Nat → α → Real} {f g : α → Real} (hF : ∀ n, Measurable M (F n)) (hf : Measurable M f)
    (hg : Measurable M g) (h0 : ∀ n x, 0 ≤ F n x) (hdom : ∀ n x, F n x ≤ g x)
    (hlim : ∀ x, SeqTendsTo (fun n => F n x) (f x)) {G : Real} (hG : HasLInt m g G) :
    ∃ I : Nat → Real, ∃ J, (∀ n, HasLInt m (F n) (I n)) ∧ HasLInt m f J ∧ SeqTendsTo I J := by
  have hf0 : ∀ x, 0 ≤ f x := fun x => lim_nonneg (fun n => h0 n x) (hlim x)
  have hfg : ∀ x, f x ≤ g x := fun x => lim_le_of_le (fun n => hdom n x) (hlim x)
  have hg0 : ∀ x, 0 ≤ g x := fun x => le_trans _ _ _ (hf0 x) (hfg x)
  -- 差與上確界
  have hD : ∀ k, Measurable M (fun x => abs (F k x - f x)) := fun k => meas_abs (meas_sub (hF k) hf)
  have hDb : ∀ k x, abs (F k x - f x) ≤ g x + g x := fun k x => by
    have := h0 k x; have := hdom k x; have := hf0 x; have := hfg x; grind [LinearOrderedField.abs]
  have hb : ∀ n x, ∃ b, ∀ k, abs (F (n + k) x - f x) ≤ b := fun n x => ⟨g x + g x, fun k => hDb (n + k) x⟩
  obtain ⟨Gs, hGsd⟩ : ∃ Gs : Nat → α → Real, Gs = fun n x => supSeq (fun k => abs (F (n + k) x - f x)) (hb n x) :=
    ⟨_, rfl⟩
  have hGs : ∀ n, Measurable M (Gs n) := fun n => by
    rw [hGsd]; exact meas_sup (F := fun k x => abs (F (n + k) x - f x)) (fun k => hD (n + k)) (hb n)
  have spec : ∀ n x, (∀ k, abs (F (n + k) x - f x) ≤ Gs n x) ∧ (∀ b, (∀ k, abs (F (n + k) x - f x) ≤ b) → Gs n x ≤ b) :=
    fun n x => by rw [hGsd]; exact supSeq_spec _ (hb n x)
  have hG0 : ∀ n x, 0 ≤ Gs n x := fun n x => le_trans _ _ _ (LinearOrderedField.abs_nonneg _) ((spec n x).1 0)
  have hG2 : ∀ n x, Gs n x ≤ g x + g x := fun n x => (spec n x).2 _ (fun k => hDb (n + k) x)
  have hGanti : ∀ n x, Gs (n + 1) x ≤ Gs n x := fun n x =>
    (spec (n + 1) x).2 _ (fun k => by rw [show n + 1 + k = n + (k + 1) by omega]; exact (spec n x).1 (k + 1))
  have hGlim : ∀ x, SeqTendsTo (fun n => Gs n x) 0 := fun x ε hε => by
    obtain ⟨N, hN⟩ := hlim x (ε * Field.inv (1 + 1)) (mul_pos hε (inv_pos (by grind)))
    refine ⟨N, fun n hn => ?_⟩
    have i2 := Field.mul_inv_cancel (1 + 1 : Real) (fun e => (show (0 : Real) < 1 + 1 by grind).2 e.symm)
    have hb2 := (spec n x).2 (ε * Field.inv (1 + 1)) (fun k => le_of_lt (hN (n + k) (by omega)))
    rw [show Gs n x - 0 = Gs n x by grind, abs_of_nonneg (hG0 n x)]
    have e2 : ε * Field.inv (1 + 1) + ε * Field.inv (1 + 1) = ε := by
      rw [show ε * Field.inv (1 + 1) + ε * Field.inv (1 + 1) = ε * ((1 + 1) * Field.inv (1 + 1)) by grind, i2, mul_one]
    have := mul_pos hε (inv_pos (show (0 : Real) < 1 + 1 by grind)); grind
  -- `2g − Gₙ ↑ 2g`
  have h2g : Measurable M (fun x => g x + g x) := meas_add hg hg
  have hH : ∀ n, Measurable M (fun x => (g x + g x) - Gs n x) := fun n => meas_sub h2g (hGs n)
  have hHint : ∀ n, ∃ A, HasLInt m (fun x => (g x + g x) - Gs n x) A := fun n => by
    obtain ⟨A, hA, _⟩ := hasLInt_dom m (hH n) h2g (fun x => by have := hG0 n x; grind) (hasLInt_add m hg hg h2g hg0 hg0 hG hG)
    exact ⟨A, hA⟩
  have hGint : ∀ n, ∃ B, HasLInt m (Gs n) B := fun n => by
    obtain ⟨B, hB, _⟩ := hasLInt_dom m (hGs n) h2g (hG2 n) (hasLInt_add m hg hg h2g hg0 hg0 hG hG)
    exact ⟨B, hB⟩
  obtain ⟨A, hA⟩ : ∃ A : Nat → Real, ∀ n, HasLInt m (fun x => (g x + g x) - Gs n x) (A n) :=
    ⟨fun n => Classical.choose (hHint n), fun n => Classical.choose_spec (hHint n)⟩
  obtain ⟨B, hBn⟩ : ∃ B : Nat → Real, ∀ n, HasLInt m (Gs n) (B n) :=
    ⟨fun n => Classical.choose (hGint n), fun n => Classical.choose_spec (hGint n)⟩
  -- `Aₙ + Bₙ = 2G`
  have hAB : ∀ n, A n + B n = G + G := fun n => by
    have := hasLInt_add m (hH n) (hGs n) (by
      rw [show (fun x => (g x + g x) - Gs n x + Gs n x) = fun x => g x + g x from funext fun x => by grind]; exact h2g)
      (fun x => by have := hG2 n x; grind) (hG0 n) (hA n) (hBn n)
    rw [show (fun x => (g x + g x) - Gs n x + Gs n x) = fun x => g x + g x from funext fun x => by grind] at this
    exact hasLInt_unique m this (hasLInt_add m hg hg h2g hg0 hg0 hG hG)
  -- 單調收斂：`Aₙ → 2G`
  have hAle : ∀ n, A n ≤ G + G := fun n => by
    have := hAB n; have b0 := lim_nonneg (fun k => L_nonneg m k (Gs n) (hGs n)) (hBn n); grind
  have hHlim : ∀ x, SeqTendsTo (fun n => (g x + g x) - Gs n x) (g x + g x) := fun x => by
    have := seq_add (seq_const (g x + g x)) (seq_neg (hGlim x))
    intro ε hε; obtain ⟨N, hN⟩ := this ε hε
    exact ⟨N, fun n hn => by
      have h1 := hN n hn
      show abs ((g x + g x) - Gs n x - (g x + g x)) < ε
      rw [show (g x + g x) - Gs n x - (g x + g x) = (g x + g x) + -Gs n x - ((g x + g x) + -0) by grind]; exact h1⟩
  obtain ⟨_, J2, hJ2, hAJ⟩ := mct m hH (fun n x => by have := hGanti n x; grind) hHlim hA hAle
  have hJ2' : J2 = G + G := hasLInt_unique m hJ2 (hasLInt_add m hg hg h2g hg0 hg0 hG hG)
  have hBlim : SeqTendsTo B 0 := fun ε hε => by
    obtain ⟨N, hN⟩ := hAJ ε hε
    exact ⟨N, fun n hn => by
      have h1 := hN n hn; have h2 := hAB n; rw [hJ2'] at h1
      show abs (B n - 0) < ε; grind [LinearOrderedField.abs]⟩
  -- `Fₙ`、`f` 可積
  have hFint : ∀ n, ∃ I, HasLInt m (F n) I := fun n => by
    obtain ⟨I, hI, _⟩ := hasLInt_dom m (hF n) hg (hdom n) hG; exact ⟨I, hI⟩
  obtain ⟨J, hJ, _⟩ := hasLInt_dom m hf hg hfg hG
  obtain ⟨I, hI⟩ : ∃ I : Nat → Real, ∀ n, HasLInt m (F n) (I n) :=
    ⟨fun n => Classical.choose (hFint n), fun n => Classical.choose_spec (hFint n)⟩
  refine ⟨I, J, hI, hJ, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hBlim ε hε
  refine ⟨N, fun n hn => ?_⟩
  have hBn' := hN n hn
  -- `Iₙ ≤ J + Bₙ` 與 `J ≤ Iₙ + Bₙ`
  have hfG : HasLInt m (fun x => f x + Gs n x) (J + B n) := hasLInt_add m hf (hGs n) (meas_add hf (hGs n)) hf0 (hG0 n) hJ (hBn n)
  have hFG : HasLInt m (fun x => F n x + Gs n x) (I n + B n) :=
    hasLInt_add m (hF n) (hGs n) (meas_add (hF n) (hGs n)) (h0 n) (hG0 n) (hI n) (hBn n)
  have u1 := hasLInt_mono m (hF n) (meas_add hf (hGs n)) (fun x => by
    have := (spec n x).1 0; rw [Nat.add_zero] at this; grind [LinearOrderedField.abs]) (hI n) hfG
  have u2 := hasLInt_mono m hf (meas_add (hF n) (hGs n)) (fun x => by
    have := (spec n x).1 0; rw [Nat.add_zero] at this; grind [LinearOrderedField.abs]) hJ hFG
  have b0 : 0 ≤ B n := lim_nonneg (fun k => L_nonneg m k (Gs n) (hGs n)) (hBn n)
  rw [show B n - 0 = B n by grind, abs_of_nonneg b0] at hBn'
  grind [LinearOrderedField.abs]

end MeasureTheory

end Minilib
