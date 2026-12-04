/-
# Minilib.MCT

**Lebesgue 積分 (2)：單調收斂定理**。**本層零公理**（用到完備性），依賴 `LebesgueInt`。

- `hasLInt_unique`、**`hasLInt_mono`**：積分唯一、`f ≤ g` ⇒ `∫ f ≤ ∫ g`。
- `above_iUnion`：`Fⱼ ↑ f` ⇒ `{f > c} = ⋃ⱼ {Fⱼ > c}`（所以 `f` 可測，且由測度的連續性 `Lₙ Fⱼ → Lₙ f`）。
- **`mct`**（單調收斂定理）：`0 ≤ Fⱼ ↑ f`、`∫ Fⱼ` 有界 ⇒ `f` 可測、`∫ f` 存在，且 `∫ Fⱼ → ∫ f`。
-/

import Minilib.LebesgueInt

set_option autoImplicit false

namespace Minilib

namespace MeasureTheory

open Set LinearOrderedField Ring CommRing Field Real Series RealAnalysis

variable {α : Type} {M : SigmaAlgebra α} (m : FiniteMeasure M)

theorem hasLInt_unique {f : α → Real} {I J : Real} (hI : HasLInt m f I) (hJ : HasLInt m f J) : I = J :=
  seq_unique hI hJ

/-- **積分的單調性**。 -/
theorem hasLInt_mono {f g : α → Real} (hf : Measurable M f) (hg : Measurable M g) (h : ∀ x, f x ≤ g x)
    {I J : Real} (hI : HasLInt m f I) (hJ : HasLInt m g J) : I ≤ J :=
  lim_le_of_le (fun n => le_trans _ _ _ (L_mono_f m n hf hg h) (L_le_int m hg hJ n)) hI

/-- 有限和的極限。 -/
theorem partialSum_tendsTo {u : Nat → Nat → Real} {v : Nat → Real} (h : ∀ k, SeqTendsTo (fun j => u j k) (v k)) :
    ∀ N, SeqTendsTo (fun j => partialSum (u j) N) (partialSum v N)
  | 0 => seq_const 0
  | N + 1 => seq_add (partialSum_tendsTo h N) (h N)

theorem above_iUnion {F : Nat → α → Real} {f : α → Real} (hmono : ∀ j x, F j x ≤ F (j + 1) x)
    (hlim : ∀ x, SeqTendsTo (fun j => F j x) (f x)) (c : Real) :
    above f c = iUnion (fun j => above (F j) c) := Set.ext fun x => by
  constructor
  · intro hx
    have hx' : c < f x := hx
    obtain ⟨N, hN⟩ := hlim x (f x - c) (by grind)
    have := hN N (Nat.le_refl N)
    exact ⟨N, show c < F N x by grind [LinearOrderedField.abs]⟩
  · rintro ⟨j, hj⟩
    have hj' : c < F j x := hj
    have := le_lim_of_mono (fun j => hmono j x) (hlim x) j
    show c < f x; grind

/-- **單調收斂定理**。 -/
theorem mct {F : Nat → α → Real} {f : α → Real} (hF : ∀ j, Measurable M (F j)) (hmono : ∀ j x, F j x ≤ F (j + 1) x)
    (hlim : ∀ x, SeqTendsTo (fun j => F j x) (f x)) {I : Nat → Real} (hI : ∀ j, HasLInt m (F j) (I j))
    {C : Real} (hC : ∀ j, I j ≤ C) : Measurable M f ∧ ∃ J, HasLInt m f J ∧ SeqTendsTo I J := by
  have hmeas : Measurable M f := fun c => by
    rw [show (fun x => c < f x) = above f c from rfl, above_iUnion hmono hlim c]
    exact M.iUnion_meas _ (fun j => hF j c)
  refine ⟨hmeas, ?_⟩
  -- `Lₙ Fⱼ → Lₙ f`（測度的連續性）
  have hLn : ∀ n, SeqTendsTo (fun j => L m n (F j)) (L m n f) := fun n => by
    unfold L
    refine partialSum_tendsTo (fun k => ?_) _
    have := m.tendsTo_mono (A := fun j => above (F j) (natCast (k + 1) * dy n)) (fun j => hF j _)
      (fun j x hx => lt_of_lt_of_le hx (hmono j x))
    rw [← above_iUnion hmono hlim] at this
    exact seq_const_mul (dy n) this
  -- `Iⱼ` 遞增
  have hFF : ∀ j x, F j x ≤ F (j + 1) x := hmono
  have hImono : ∀ j, I j ≤ I (j + 1) := fun j => hasLInt_mono m (hF j) (hF (j + 1)) (hFF j) (hI j) (hI (j + 1))
  obtain ⟨Js, hJs⟩ := monotone_convergence hImono ⟨C, hC⟩
  have hJs' := hJs.1
  -- `Lₙ f ≤ lim Iⱼ`
  have hLf : ∀ n, L m n f ≤ Js := fun n =>
    lim_le_of_le (fun j => le_trans _ _ _ (L_le_int m (hF j) (hI j) n) (le_lim_of_mono hImono hJs' j)) (hLn n)
  obtain ⟨J, hJ, _⟩ := hasLInt_of_bdd m hmeas hLf
  refine ⟨J, hJ, ?_⟩
  -- `J = lim Iⱼ`
  have hFf : ∀ j x, F j x ≤ f x := fun j x => le_lim_of_mono (fun j => hmono j x) (hlim x) j
  have h1 : Js ≤ J := lim_le_of_le (fun j => hasLInt_mono m (hF j) hmeas (hFf j) (hI j) hJ) hJs'
  have h2 : J ≤ Js := lim_le_of_le hLf hJ
  rw [LinearOrderedField.le_antisymm _ _ h2 h1]; exact hJs'

end MeasureTheory

end Minilib
