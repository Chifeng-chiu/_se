/-
# Minilib.FiniteGroup

有限群與 **Lagrange 定理**。**本層零公理**（計數用古典可判定性）。

有限群以「不重複且含全部元素的串列」`elems` 表示（`IsEnum`），子集 `P` 的元素個數是
`card elems P = (elems 中滿足 P 的個數)`。

- 左乘 `x ↦ a·x` 把 `elems` 重排（`perm_mul_left`），所以**每個陪集 `aH` 與 `H` 一樣大**（`card_coset`）。
- **Lagrange 定理**（`lagrange`）：子群的大小整除群的大小。對「陪集的聯集」`S` 的大小做強歸納：
  拿掉 `S` 中一個陪集，剩下的仍是陪集的聯集。
- 推論：**質數階群的子群只有平凡子群與整個群**（`subgroup_of_prime`）。
-/

import Minilib.GroupHom
import Minilib.NumberTheory

set_option autoImplicit false

namespace Minilib

namespace FiniteGroup

open Group Monoid GroupHom

variable {G : Type} [Group G]

open scoped Classical

/-- `elems` 列舉了整個群：不重複、含所有元素。 -/
def IsEnum (elems : List G) : Prop := elems.Nodup ∧ ∀ g, g ∈ elems

/-- 子集 `P` 的元素個數。 -/
noncomputable def card (elems : List G) (P : Set G) : Nat := elems.countP (fun x => decide (P x))

/-- 左乘重排整個群。 -/
theorem perm_mul_left {elems : List G} (he : IsEnum elems) (a : G) :
    (elems.map (fun x => a * x)).Perm elems := by
  refine (List.perm_ext_iff_of_nodup ?_ he.1).mpr (fun g => ⟨fun _ => he.2 g, fun _ => ?_⟩)
  · exact he.1.map (fun x => a * x) (fun x y hxy h => hxy (mul_left_cancel a x y h))
  · exact List.mem_map.mpr ⟨inv a * g, he.2 _, by rw [← Monoid.mul_assoc, mul_right_inv, Monoid.one_mul]⟩

/-- **平移不改變大小**：`|{x | P(a⁻¹x)}| = |P|`。 -/
theorem card_translate {elems : List G} (he : IsEnum elems) (a : G) (P : Set G) :
    card elems (fun x => P (inv a * x)) = card elems P := by
  unfold card
  rw [← (perm_mul_left he a).countP_eq, List.countP_map]
  apply List.countP_congr
  intro x _
  show decide (P (inv a * (a * x))) = true ↔ decide (P x) = true
  rw [← Monoid.mul_assoc, mul_left_inv, Monoid.one_mul]

/-- 陪集 `aH = {x | a⁻¹x ∈ H}`。 -/
def coset (a : G) (H : Set G) : Set G := fun x => inv a * x ∈ H

/-- **每個陪集與 `H` 一樣大**。 -/
theorem card_coset {elems : List G} (he : IsEnum elems) (a : G) (H : Set G) :
    card elems (coset a H) = card elems H := card_translate he a H

omit [Group G] in
/-- 計數的拆分：`|S| = |S ∩ T| + |S \ T|`。 -/
theorem card_split (elems : List G) (S T : Set G) :
    card elems S = card elems (fun x => S x ∧ T x) + card elems (fun x => S x ∧ ¬ T x) := by
  unfold card
  induction elems with
  | nil => rfl
  | cons x l ih =>
    simp only [List.countP_cons]
    rw [ih]
    by_cases hS : S x <;> by_cases hT : T x <;> simp [hS, hT] <;> omega

omit [Group G] in
/-- 計數為正 ⇒ 有元素。 -/
theorem exists_of_card_pos {elems : List G} {S : Set G} (h : 0 < card elems S) : ∃ a, S a := by
  obtain ⟨a, _, ha⟩ := List.countP_pos_iff.mp h
  exact ⟨a, of_decide_eq_true ha⟩

/-- `(x⁻¹y)⁻¹ = y⁻¹x`。 -/
theorem inv_inv_mul (x y : G) : inv (inv x * y) = inv y * x :=
  (inv_unique (by rw [Monoid.mul_assoc, ← Monoid.mul_assoc x, mul_right_inv, Monoid.one_mul,
    mul_left_inv]) (mul_right_inv _)).symm

/-- **Lagrange 定理**：有限群 `G` 的子群 `H` 的大小整除 `|G|`。 -/
theorem lagrange {elems : List G} (he : IsEnum elems) {H : Set G} (hH : IsSubgroup H) :
    card elems H ∣ elems.length := by
  -- `S` 是陪集的聯集 ⇒ `|H|` 整除 `|S|`（對 `|S|` 強歸納）
  have key : ∀ n (S : Set G), card elems S = n →
      (∀ x y, S x → inv x * y ∈ H → S y) → card elems H ∣ card elems S := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro S hn hS
      cases Nat.eq_zero_or_pos (card elems S) with
      | inl h0 => rw [h0]; exact Nat.dvd_zero _
      | inr hpos =>
        obtain ⟨a, ha⟩ := exists_of_card_pos hpos
        -- `aH ⊆ S`
        have hsub : ∀ x, coset a H x → S x := fun x hx => hS a x ha hx
        have hsplit := card_split elems S (coset a H)
        have hinter : card elems (fun x => S x ∧ coset a H x) = card elems H := by
          rw [← card_coset he a H]
          unfold card
          exact List.countP_congr (fun x _ => by simp only [decide_eq_true_eq]; exact ⟨fun h => h.2, fun h => ⟨hsub x h, h⟩⟩)
        -- `|H| > 0`（`1 ∈ H`）
        have hHpos : 0 < card elems H := List.countP_pos_iff.mpr ⟨one, he.2 one, decide_eq_true hH.1⟩
        have hrest : card elems H ∣ card elems (fun x => S x ∧ ¬ coset a H x) := by
          refine ih _ (by rw [← hn, hsplit, hinter]; omega) _ rfl (fun x y hx hxy => ⟨hS x y hx.1 hxy, fun hy => hx.2 ?_⟩)
          -- `a⁻¹y ∈ H`、`x⁻¹y ∈ H` ⇒ `a⁻¹x = (a⁻¹y)(x⁻¹y)⁻¹ ∈ H`
          have e : inv a * x = inv a * y * inv (inv x * y) := by
            rw [inv_inv_mul, Monoid.mul_assoc, ← Monoid.mul_assoc y, mul_right_inv, Monoid.one_mul]
          show inv a * x ∈ H
          rw [e]; exact hH.2.1 _ _ hy (hH.2.2 _ hxy)
        rw [hsplit, hinter]
        exact Nat.dvd_add (Nat.dvd_refl _) hrest
  have huniv := key _ (fun _ => True) rfl (fun _ _ _ _ => trivial)
  have hlen : card elems (fun _ => True) = elems.length := by
    unfold card; exact List.countP_eq_length.mpr (fun _ _ => by simp)
  rwa [hlen] at huniv

/-- **質數階群的子群只有兩種**：`|H| = 1` 或 `|H| = p`。 -/
theorem subgroup_of_prime {elems : List G} (he : IsEnum elems) {H : Set G} (hH : IsSubgroup H)
    (hp : NumberTheory.Prime elems.length) : card elems H = 1 ∨ card elems H = elems.length :=
  hp.2 _ (lagrange he hH)

end FiniteGroup

end Minilib
