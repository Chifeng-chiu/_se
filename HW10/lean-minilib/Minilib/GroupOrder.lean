/-
# Minilib.GroupOrder

有限群中**元素的階**。**本層零公理**（計數用古典可判定性），依賴 `FiniteGroup` 與 `Finite`。

- **有正的 `k` 使 `aᵏ = 1`**（`exists_pow_eq_one`）：`a⁰, …, aⁿ` 共 `n + 1` 個落在 `n` 個元素裡（鴿籠原理）。
- **階** `d`：最小的這種 `k`；`{aᵏ | k < d}` 是子群（`isSubgroup_powers`），恰有 `d` 個元素（`card_powers`）。
- **`a^|G| = 1`**（`pow_card_eq_one`）：由 Lagrange 定理 `d ∣ |G|`。
- **質數階群是循環群**（`cyclic_of_prime`）：任何 `a ≠ 1` 的冪就是整個群。
-/

import Minilib.FiniteGroup
import Minilib.Finite

set_option autoImplicit false

namespace Minilib

namespace FiniteGroup

open Group Monoid GroupHom

variable {G : Type} [Group G]

open scoped Classical

theorem one_npow : ∀ c : Nat, npow (one : G) c = one
  | 0 => rfl
  | c + 1 => by show npow one c * one = one; rw [one_npow c, Monoid.mul_one]

theorem pow_mul' (a : G) (d : Nat) : ∀ c, npow a (d * c) = npow (npow a d) c
  | 0 => rfl
  | c + 1 => by rw [Nat.mul_succ, pow_add, pow_mul' a d c]; rfl

/-- 自然數上的最小元：有 `P n` ⇒ 有最小的 `d` 使 `P d`。 -/
theorem exists_least {P : Nat → Prop} : ∀ n, P n → ∃ d, P d ∧ ∀ k, k < d → ¬ P k := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    by_cases h : ∃ k, k < n ∧ P k
    · obtain ⟨k, hk, hpk⟩ := h; exact ih k hk hpk
    · exact ⟨n, hn, fun k hk hpk => h ⟨k, hk, hpk⟩⟩

/-- `aⁱ = aʲ`（`i < j`）⇒ `a^{j − i} = 1`。 -/
theorem pow_sub_eq_one {a : G} {i j : Nat} (hij : i < j) (h : npow a i = npow a j) :
    npow a (j - i) = one := by
  have e : npow a j = npow a i * npow a (j - i) := by rw [← pow_add]; congr 1; omega
  rw [e] at h
  exact (mul_left_cancel (npow a i) _ _ (by rw [← h, Monoid.mul_one])).symm

/-- **有正的 `k` 使 `aᵏ = 1`**（鴿籠原理）。 -/
theorem exists_pow_eq_one {elems : List G} (he : IsEnum elems) (a : G) :
    ∃ k, 0 < k ∧ npow a k = one := by
  let n := elems.length
  let f : Nat → Nat := fun i => elems.idxOf (npow a i)
  have hf : ∀ i, i < n + 1 → f i < n := fun i _ => List.idxOf_lt_length_of_mem (he.2 _)
  obtain ⟨i, j, hi, hj, hfij, hne⟩ : ∃ i j, i < n + 1 ∧ j < n + 1 ∧ f i = f j ∧ i ≠ j :=
    by_contra fun hno => absurd (pigeonhole_nat n (n + 1) f hf fun i j hi hj hfij =>
      by_contra fun hne => hno ⟨i, j, hi, hj, hfij, hne⟩) (by omega)
  have heq : npow a i = npow a j := by
    have e1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem (he.2 (npow a i)))
    have e2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem (he.2 (npow a j)))
    rw [← e1, ← e2]; simp only [show elems.idxOf (npow a i) = elems.idxOf (npow a j) from hfij]
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact ⟨j - i, by omega, pow_sub_eq_one h heq⟩
  · exact ⟨i - j, by omega, pow_sub_eq_one h heq.symm⟩

/-- **階**：最小的正 `d` 使 `aᵈ = 1`。 -/
theorem exists_order {elems : List G} (he : IsEnum elems) (a : G) :
    ∃ d, 0 < d ∧ npow a d = one ∧ ∀ k, 0 < k → k < d → npow a k ≠ one := by
  obtain ⟨k, hk, hak⟩ := exists_pow_eq_one he a
  obtain ⟨d, ⟨hd, had⟩, hmin⟩ := exists_least (P := fun k => 0 < k ∧ npow a k = one) k ⟨hk, hak⟩
  exact ⟨d, hd, had, fun k h1 h2 h3 => hmin k h2 ⟨h1, h3⟩⟩

theorem pow_mod {a : G} {d : Nat} (had : npow a d = one) (k : Nat) : npow a k = npow a (k % d) := by
  conv => lhs; rw [← Nat.div_add_mod k d]
  rw [pow_add, pow_mul', had, one_npow, Monoid.one_mul]

/-- `{aᵏ | k < d}`。 -/
def powers (a : G) (d : Nat) : Set G := fun x => ∃ k, k < d ∧ x = npow a k

/-- 階為 `d` ⇒ `{aᵏ | k < d}` 是子群。 -/
theorem isSubgroup_powers {a : G} {d : Nat} (hd : 0 < d) (had : npow a d = one) :
    IsSubgroup (powers a d) := by
  refine ⟨⟨0, hd, rfl⟩, fun x y ⟨i, hi, hx⟩ ⟨j, hj, hy⟩ => ⟨(i + j) % d, Nat.mod_lt _ hd, ?_⟩,
    fun x ⟨i, hi, hx⟩ => ⟨(d - i) % d, Nat.mod_lt _ hd, ?_⟩⟩
  · rw [hx, hy, ← pow_add, ← pow_mod had]
  · rw [hx, ← pow_mod had]
    refine inv_unique (mul_left_inv (npow a i)) ?_
    rw [← pow_add, show i + (d - i) = d by omega, had]

/-- 階為 `d` ⇒ `a⁰, …, a^{d−1}` 兩兩不同，所以子群恰有 `d` 個元素。 -/
theorem card_powers {elems : List G} (he : IsEnum elems) {a : G} {d : Nat}
    (hmin : ∀ k, 0 < k → k < d → npow a k ≠ one) : card elems (powers a d) = d := by
  have hdist : ∀ i j, i < d → j < d → npow a i = npow a j → i = j := fun i j hi hj h => by
    refine by_contra fun hne => ?_
    rcases Nat.lt_or_gt_of_ne hne with hl | hl
    · exact hmin (j - i) (by omega) (by omega) (pow_sub_eq_one hl h)
    · exact hmin (i - j) (by omega) (by omega) (pow_sub_eq_one hl h.symm)
  have hperm : (elems.filter (fun x => decide (powers a d x))).Perm ((List.range d).map (npow a)) := by
    refine (List.perm_ext_iff_of_nodup (List.Pairwise.filter _ he.1) ?_).mpr fun x => ?_
    · refine List.pairwise_map.mpr (List.nodup_range.imp_of_mem fun hi hj hne he' => hne ?_)
      exact hdist _ _ (List.mem_range.mp hi) (List.mem_range.mp hj) he'
    · simp only [List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
      exact ⟨fun ⟨_, k, hk, hx⟩ => ⟨k, hk, hx.symm⟩, fun ⟨k, hk, hx⟩ => ⟨he.2 x, k, hk, hx.symm⟩⟩
  unfold card
  rw [List.countP_eq_length_filter, hperm.length_eq, List.length_map, List.length_range]

/-- **`a^|G| = 1`**：階 `d` 整除 `|G|`（Lagrange）。 -/
theorem pow_card_eq_one {elems : List G} (he : IsEnum elems) (a : G) : npow a elems.length = one := by
  obtain ⟨d, hd, had, hmin⟩ := exists_order he a
  have hdvd := lagrange he (isSubgroup_powers hd had)
  rw [card_powers he hmin] at hdvd
  obtain ⟨c, hc⟩ := hdvd
  rw [hc, pow_mul', had, one_npow]

/-- **質數階群是循環群**：`a ≠ 1` ⇒ 每個元素都是 `a` 的冪。 -/
theorem cyclic_of_prime {elems : List G} (he : IsEnum elems) (hp : NumberTheory.Prime elems.length)
    {a : G} (ha : a ≠ one) : ∀ g, ∃ k, g = npow a k := by
  obtain ⟨d, hd, had, hmin⟩ := exists_order he a
  have hcard := card_powers he hmin
  rcases subgroup_of_prime he (isSubgroup_powers hd had) hp with h | h
  · -- `d = 1` ⇒ `a = a¹ = 1`
    rw [hcard] at h; subst h
    exact absurd (by rw [← npow_one a]; exact had) ha
  · intro g
    have hall := List.countP_eq_length.mp (show elems.countP (fun x => decide (powers a d x)) = elems.length
      from h)
    obtain ⟨k, _, hk⟩ := of_decide_eq_true (hall g (he.2 g))
    exact ⟨k, hk⟩

end FiniteGroup

end Minilib
