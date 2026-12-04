/-
# Examples.RingHom

環同態與理想的範例（同時是迴歸測試：編譯通過即所有範例成立）。
-/

import Minilib

set_option autoImplicit false

namespace Examples.RingHom

open Minilib RingHom

/-- **複數共軛是環同態**。 -/
theorem conj_isRingHom : IsRingHom Complex.conj :=
  ⟨Complex.conj_add, Complex.conj_mul, Complex.ext rfl Ring.neg_zero⟩

/-- 從域出發的環同態必是單射——所以共軛是單射。 -/
example : Function.Injective Complex.conj := field_hom_injective conj_isRingHom

/-- **核是理想**；單射 ⇔ 核只有 `0`。 -/
example {A B : Type} [CommRing A] [Ring B] (f : A → B) (hf : IsRingHom f) :
    IsIdeal (ker f) := ker_isIdeal hf
example {A B : Type} [Ring A] [Ring B] (f : A → B) (hf : IsRingHom f) :
    Function.Injective f ↔ ∀ a, f a = 0 → a = 0 := injective_iff_ker hf

/-- 主理想 `(a)` 是含 `a` 的理想。 -/
example {A : Type} [CommRing A] (a : A) : IsIdeal (span a) ∧ a ∈ span a := span_isIdeal a

/-- **域只有平凡理想**。 -/
example {F : Type} [Field F] (I : Set F) (hI : IsIdeal I) (a : F) (ha : a ∈ I) (hne : a ≠ 0)
    (x : F) : x ∈ I := field_ideal hI ha hne x

end Examples.RingHom
