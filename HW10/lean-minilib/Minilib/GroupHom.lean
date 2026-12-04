/-
# Minilib.GroupHom

群同態、子群、核與像。**本層零公理**，只依賴 `Algebra` 與 `Set`。

- 同態保單位元（`hom_one`）、保反元素（`hom_inv`）；合成仍是同態。
- 子群 `IsSubgroup`；**核**（`ker_isSubgroup`）與**像**（`range_isSubgroup`）都是子群。
- **同態是單射 ⇔ 核只有單位元**（`injective_iff_ker`）。
-/

import Minilib.Algebra
import Minilib.Set

set_option autoImplicit false

namespace Minilib

namespace GroupHom

open Group Monoid

variable {G H K : Type} [Group G] [Group H] [Group K]

/-- 群同態：`f(ab) = f(a)f(b)`。 -/
def IsHom (f : G → H) : Prop := ∀ a b, f (a * b) = f a * f b

/-- **同態保單位元**：`f(1) = 1`。 -/
theorem hom_one {f : G → H} (hf : IsHom f) : f one = one := by
  have h : f one * f one = f one * one := by
    rw [← hf, Monoid.one_mul, Monoid.mul_one]
  exact Group.mul_left_cancel _ _ _ h

/-- **同態保反元素**：`f(a⁻¹) = f(a)⁻¹`。 -/
theorem hom_inv {f : G → H} (hf : IsHom f) (a : G) : f (inv a) = inv (f a) := by
  have h : f (inv a) * f a = one := by rw [← hf, mul_left_inv, hom_one hf]
  exact inv_unique h (mul_right_inv (f a))

/-- 同態的合成是同態。 -/
theorem isHom_comp {g : H → K} {f : G → H} (hg : IsHom g) (hf : IsHom f) :
    IsHom (fun x => g (f x)) := fun a b => by
  show g (f (a * b)) = g (f a) * g (f b)
  rw [hf, hg]

/-! ## 子群、核與像 -/

/-- 子群：含單位元、對乘法與反元素封閉。 -/
def IsSubgroup (S : Set G) : Prop :=
  one ∈ S ∧ (∀ a b, a ∈ S → b ∈ S → a * b ∈ S) ∧ (∀ a, a ∈ S → inv a ∈ S)

/-- 核：被送到單位元的元素。 -/
def ker (f : G → H) : Set G := fun a => f a = one

/-- 像。 -/
def range (f : G → H) : Set H := fun b => ∃ a, f a = b

/-- **核是子群**。 -/
theorem ker_isSubgroup {f : G → H} (hf : IsHom f) : IsSubgroup (ker f) := by
  refine ⟨hom_one hf, fun a b ha hb => ?_, fun a ha => ?_⟩
  · show f (a * b) = one
    have ha' : f a = one := ha
    have hb' : f b = one := hb
    rw [hf, ha', hb', Monoid.one_mul]
  · show f (inv a) = one
    have ha' : f a = one := ha
    rw [hom_inv hf, ha', one_inv]

/-- **像是子群**。 -/
theorem range_isSubgroup {f : G → H} (hf : IsHom f) : IsSubgroup (range f) := by
  refine ⟨⟨one, hom_one hf⟩, fun a b ⟨x, hx⟩ ⟨y, hy⟩ => ⟨x * y, ?_⟩, fun a ⟨x, hx⟩ => ⟨inv x, ?_⟩⟩
  · rw [hf, hx, hy]
  · rw [hom_inv hf, hx]

/-- **同態是單射 ⇔ 核只有單位元**。 -/
theorem injective_iff_ker {f : G → H} (hf : IsHom f) :
    Function.Injective f ↔ ∀ a, f a = one → a = one := by
  constructor
  · intro hinj a ha
    exact hinj (by rw [ha, hom_one hf])
  · intro hker a b hab
    -- `f(a b⁻¹) = f(a) f(b)⁻¹ = 1` ⇒ `a b⁻¹ = 1` ⇒ `a = b`
    have h1 : f (a * inv b) = one := by rw [hf, hom_inv hf, hab, mul_right_inv]
    have h2 : a * inv b * b = one * b := by rw [hker _ h1]
    rwa [Monoid.mul_assoc, mul_left_inv, Monoid.mul_one, Monoid.one_mul] at h2

/-- **子群的交集是子群**。 -/
theorem isSubgroup_inter {S T : Set G} (hS : IsSubgroup S) (hT : IsSubgroup T) :
    IsSubgroup (S ∩ T) :=
  ⟨⟨hS.left, hT.left⟩,
    fun a b ha hb => ⟨hS.right.left a b ha.left hb.left, hT.right.left a b ha.right hb.right⟩,
    fun a ha => ⟨hS.right.right a ha.left, hT.right.right a ha.right⟩⟩

end GroupHom

end Minilib
