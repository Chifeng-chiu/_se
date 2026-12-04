/-
# Minilib.RingHom

環同態與理想。**本層零公理**，只依賴 `Algebra` 與 `Set`（仿 `GroupHom`）。

- 環同態 `IsRingHom`：保加法、乘法與 `1`；推得保 `0`、負元、減法（`hom_zero`、`hom_neg`、`hom_sub`）；合成仍是環同態。
- 理想 `IsIdeal`（交換環）：含 `0`、對加法封閉、吸收乘法；推得對負元封閉。
- **核是理想**（`ker_isIdeal`）；**同態是單射 ⇔ 核只有 `0`**（`injective_iff_ker`）。
- 主理想 `span a = {r·a}` 是理想；含 `1` 的理想是整個環；理想的交集是理想。
- **域只有平凡理想**（`field_ideal`）；**從域出發的環同態必是單射**（`field_hom_injective`）。
-/

import Minilib.Algebra
import Minilib.Set

set_option autoImplicit false

namespace Minilib

namespace RingHom

open Ring

variable {R S T : Type} [Ring R] [Ring S] [Ring T]

/-- 環同態：保加法、乘法與 `1`。 -/
def IsRingHom (f : R → S) : Prop :=
  (∀ a b, f (a + b) = f a + f b) ∧ (∀ a b, f (a * b) = f a * f b) ∧ f 1 = 1

/-- **環同態保 `0`**。 -/
theorem hom_zero {f : R → S} (hf : IsRingHom f) : f 0 = 0 := by
  have h : f 0 + f 0 = f 0 + 0 := by rw [← hf.left, add_zero, add_zero]
  exact add_left_cancel _ _ _ h

/-- **環同態保負元**：`f(−a) = −f(a)`。 -/
theorem hom_neg {f : R → S} (hf : IsRingHom f) (a : R) : f (-a) = -(f a) := by
  apply neg_unique
  rw [← hf.left, add_left_neg, hom_zero hf]

/-- 環同態保減法。 -/
theorem hom_sub {f : R → S} (hf : IsRingHom f) (a b : R) : f (a - b) = f a - f b := by
  rw [sub_eq_add_neg, hf.left, hom_neg hf]; rfl

/-- 環同態的合成是環同態。 -/
theorem isRingHom_comp {g : S → T} {f : R → S} (hg : IsRingHom g) (hf : IsRingHom f) :
    IsRingHom (fun x => g (f x)) :=
  ⟨fun a b => by show g (f (a + b)) = _; rw [hf.left, hg.left],
   fun a b => by show g (f (a * b)) = _; rw [hf.right.left, hg.right.left],
   by show g (f 1) = 1; rw [hf.right.right, hg.right.right]⟩

/-- 核：被送到 `0` 的元素。 -/
def ker (f : R → S) : Set R := fun a => f a = 0

/-- **環同態是單射 ⇔ 核只有 `0`**。 -/
theorem injective_iff_ker {f : R → S} (hf : IsRingHom f) :
    Function.Injective f ↔ ∀ a, f a = 0 → a = 0 := by
  constructor
  · intro hinj a ha
    exact hinj (by rw [ha, hom_zero hf])
  · intro hker a b hab
    -- `f(a − b) = f a − f b = 0` ⇒ `a − b = 0` ⇒ `a = b`
    have h : f (a - b) = 0 := by rw [hom_sub hf, hab, sub_self]
    exact sub_eq_zero (hker _ h)

/-! ## 理想（交換環） -/

section Ideal

open CommRing

variable {A B : Type} [CommRing A] [Ring B]

/-- 理想：含 `0`、對加法封閉、吸收乘法。 -/
def IsIdeal (I : Set A) : Prop :=
  (0 : A) ∈ I ∧ (∀ a b, a ∈ I → b ∈ I → a + b ∈ I) ∧ (∀ r a, a ∈ I → r * a ∈ I)

/-- 理想對負元封閉：`−a = (−1)·a`。 -/
theorem ideal_neg {I : Set A} (hI : IsIdeal I) {a : A} (ha : a ∈ I) : -a ∈ I := by
  have h := hI.right.right (-1) a ha
  rwa [neg_mul, Ring.one_mul] at h

/-- **核是理想**。 -/
theorem ker_isIdeal {f : A → B} (hf : IsRingHom f) : IsIdeal (ker f) := by
  refine ⟨hom_zero hf, fun a b ha hb => ?_, fun r a ha => ?_⟩
  · show f (a + b) = 0
    have ha' : f a = 0 := ha
    have hb' : f b = 0 := hb
    rw [hf.left, ha', hb', add_zero]
  · show f (r * a) = 0
    have ha' : f a = 0 := ha
    rw [hf.right.left, ha', mul_zero]

/-- 主理想 `(a) = {r·a}`。 -/
def span (a : A) : Set A := fun x => ∃ r, x = r * a

/-- **主理想是理想**，且含 `a`。 -/
theorem span_isIdeal (a : A) : IsIdeal (span a) ∧ a ∈ span a := by
  refine ⟨⟨⟨0, (zero_mul a).symm⟩, fun x y ⟨r, hr⟩ ⟨s, hs⟩ => ⟨r + s, ?_⟩,
    fun t x ⟨r, hr⟩ => ⟨t * r, ?_⟩⟩, ⟨1, (Ring.one_mul a).symm⟩⟩
  · rw [hr, hs, right_distrib]
  · rw [hr, Ring.mul_assoc]

/-- 含 `1` 的理想是整個環。 -/
theorem ideal_eq_univ {I : Set A} (hI : IsIdeal I) (h1 : (1 : A) ∈ I) (a : A) : a ∈ I := by
  have h := hI.right.right a 1 h1
  rwa [Ring.mul_one] at h

/-- **理想的交集是理想**。 -/
theorem isIdeal_inter {I J : Set A} (hI : IsIdeal I) (hJ : IsIdeal J) : IsIdeal (I ∩ J) :=
  ⟨⟨hI.left, hJ.left⟩,
    fun a b ha hb => ⟨hI.right.left a b ha.left hb.left, hJ.right.left a b ha.right hb.right⟩,
    fun r a ha => ⟨hI.right.right r a ha.left, hJ.right.right r a ha.right⟩⟩

end Ideal

/-! ## 域的理想與同態 -/

section FieldIdeal

variable {F B : Type} [Field F] [Ring B]

/-- **域只有平凡理想**：理想含非零元素 ⇒ 是整個域。 -/
theorem field_ideal {I : Set F} (hI : IsIdeal I) {a : F} (ha : a ∈ I) (hne : a ≠ 0) (x : F) :
    x ∈ I := by
  apply ideal_eq_univ hI _ x
  have h := hI.right.right (Field.inv a) a ha
  rwa [CommRing.mul_comm, Field.mul_inv_cancel a hne] at h

/-- **從域出發的環同態必是單射**：`f a = 0`、`a ≠ 0` ⇒ `1 = f(a·a⁻¹) = 0`，矛盾。 -/
theorem field_hom_injective {f : F → B} (hf : IsRingHom f) : Function.Injective f := by
  refine (injective_iff_ker hf).mpr fun a ha => ?_
  refine by_contra fun hne => (zero_ne_one : (0 : B) ≠ 1) ?_
  rw [← hf.right.right, ← Field.mul_inv_cancel a hne, hf.right.left, ha, zero_mul]

end FieldIdeal

end RingHom

end Minilib
