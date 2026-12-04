/-
# Minilib.DiscreteProb

把機率公理（`Prob`）與有限統計（`Stats`）接起來的離散機率。**本層零公理**。

- **均勻分佈** `uniformProbSpace`：非空串列上的均勻模型滿足全部機率公理（公理的具體模型）。
- **n-ary 全機率公式** `p_total_list`。
- **期望值** `expectation` 與其線性性、**Markov 不等式**、**Chebyshev 不等式**、
  平均數平移、變異數的平移與縮放。
- **二項分布** `binomPmf`：機率非負、總和為 1（二項式定理）、**期望值 `np`**（`binom_mean`，用吸收恆等式）、
  **變異數 `np(1 − p)`**（`binom_var`）、Chebyshev 不等式、**弱大數法則**（`weak_lln`、`weak_lln_tendsTo`）。
-/

import Minilib.Prob
import Minilib.Stats
import Minilib.Binomial
import Minilib.Sequence

set_option autoImplicit false

namespace Minilib

/-! ## 均勻分佈：`ProbSpace` 公理的具體模型 -/

namespace Stats

open scoped Classical
open LinearOrderedField Ring Field Real

variable {α : Type}

/-- 依集合過濾列表（用古典可判定性，故 `noncomputable`）。 -/
noncomputable def setFilter (s : Set α) : List α → List α
  | [] => []
  | x :: xs => if s x then x :: setFilter s xs else setFilter s xs

theorem setFilter_cons (s : Set α) (x : α) (xs : List α) :
    setFilter s (x :: xs) = if s x then x :: setFilter s xs else setFilter s xs :=
  rfl

/-- 過濾空集：什麼都留不下。 -/
theorem setFilter_empty (xs : List α) : setFilter ∅ xs = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : (∅ : Set α) x
    · exact absurd h id
    · rw [setFilter_cons, ite_eq_right h, ih]

/-- 過濾全集：原列表不變。 -/
theorem length_setFilter_univ (xs : List α) :
    (setFilter Set.univ xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [setFilter_cons, ite_eq_left (show Set.univ x from trivial)]
    simp only [List.length_cons, ih]

/-- 過濾不相交聯集：計數可加。 -/
theorem length_setFilter_union {s t : Set α} (hd : Set.Disjoint s t) (xs : List α) :
    (setFilter (s ∪ t) xs).length
      = (setFilter s xs).length + (setFilter t xs).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [setFilter_cons, setFilter_cons, setFilter_cons,
      show (s ∪ t) x = (s x ∨ t x) from rfl]
    by_cases hs : s x
    · have htn : ¬ t x := fun ht => hd x ⟨hs, ht⟩
      rw [ite_eq_left (Or.inl hs), ite_eq_left hs, ite_eq_right htn]
      simp only [List.length_cons, ih]
      omega
    · by_cases ht : t x
      · rw [ite_eq_left (Or.inr ht), ite_eq_right hs, ite_eq_left ht]
        simp only [List.length_cons, ih]
        omega
      · rw [ite_eq_right (fun hst => hst.elim hs ht), ite_eq_right hs, ite_eq_right ht, ih]

/-- 非空列表上的均勻分佈：`P s = #{x ∈ xs | s x} / xs.length`。 -/
noncomputable def uniform (xs : List α) (s : Set α) : Real :=
  natCast (setFilter s xs).length / natCast xs.length

theorem uniform_empty (xs : List α) : uniform xs ∅ = 0 := by
  show natCast (setFilter ∅ xs).length / natCast xs.length = 0
  rw [setFilter_empty]
  show (0 : Real) / natCast xs.length = 0
  rw [Field.div_eq_mul_inv, Ring.zero_mul]

theorem uniform_full (xs : List α) (hne : xs ≠ []) :
    uniform xs Set.univ = 1 := by
  show natCast (setFilter Set.univ xs).length / natCast xs.length = 1
  rw [length_setFilter_univ]
  have hpos : 0 < natCast xs.length := natCast_pos _ (list_length_pos hne)
  exact mul_inv_cancel (natCast xs.length) (Ne.symm hpos.right)

/-- 支撐引理：`s` 命中列表中的元素，則過濾結果非空。 -/
theorem setFilter_ne_nil_of_mem {s : Set α} {xs : List α}
    (h : ∃ x, x ∈ xs ∧ s x) : setFilter s xs ≠ [] := by
  induction xs with
  | nil =>
    cases h with
    | intro x hx => cases hx.left
  | cons y ys ih =>
    intro hnil
    cases h with
    | intro x hx =>
      cases hx.left with
      | head =>
        rw [setFilter_cons, ite_eq_left hx.right] at hnil
        exact List.cons_ne_nil _ _ hnil
      | tail _ hy' =>
        cases em (s y) with
        | inl hsy =>
          rw [setFilter_cons, ite_eq_left hsy] at hnil
          exact List.cons_ne_nil _ _ hnil
        | inr hnsy =>
          rw [setFilter_cons, ite_eq_right hnsy] at hnil
          exact ih ⟨x, hy', hx.right⟩ hnil

/-- 均勻分佈：事件命中樣本點則機率嚴格為正。 -/
theorem uniform_pos {xs : List α} (hne : xs ≠ []) {s : Set α}
    (h : ∃ x, x ∈ xs ∧ s x) : 0 < uniform xs s := by
  show 0 < natCast (setFilter s xs).length * inv (natCast xs.length)
  have h1 : 0 < natCast (setFilter s xs).length :=
    natCast_pos _ (list_length_pos (setFilter_ne_nil_of_mem h))
  have h2 : 0 < natCast xs.length := natCast_pos _ (list_length_pos hne)
  exact mul_pos h1 (inv_pos h2)

set_option warn.classDefReducibility false in
/-- **`ProbSpace` 公理的具體模型**：非空列表上的均勻分佈。
    這證明五條公理至少是相對一致的。 -/
noncomputable def uniformProbSpace (xs : List α) (hne : xs ≠ []) :
    ProbSpace α where
  P := uniform xs
  p_nonneg := by
    intro s
    refine mul_nonneg (natCast_nonneg _) ?_
    exact le_of_lt (inv_pos (natCast_pos _ (list_length_pos hne)))
  p_empty := uniform_empty xs
  p_full := uniform_full xs hne
  p_add := by
    intro s t hd
    show natCast (setFilter s xs).length * inv (natCast xs.length)
        + natCast (setFilter t xs).length * inv (natCast xs.length)
      = natCast (setFilter (s ∪ t) xs).length * inv (natCast xs.length)
    rw [length_setFilter_union hd, natCast_add, Ring.right_distrib]

end Stats

/-! ## n-ary 全機率公式 -/

namespace ProbSpace

open Set Ring CommRing Field LinearOrderedField ProbSpace Real Stats

variable {Ω : Type} [ProbSpace Ω]

/-- 事件列表兩兩不相交。 -/
def PairwiseDisjoint : List (Set Ω) → Prop
  | [] => True
  | t :: ts' => (∀ s' ∈ ts', Disjoint t s') ∧ PairwiseDisjoint ts'

/-- 屬於列表聯集則屬於列表中某個集合。 -/
theorem mem_foldr_union {α : Type} (a : α) (ts : List (Set α))
    (h : a ∈ ts.foldr (· ∪ ·) ∅) : ∃ t, t ∈ ts ∧ a ∈ t := by
  induction ts with
  | nil => exact absurd h (not_mem_empty a)
  | cons t ts ih =>
    cases em (a ∈ t) with
    | inl hm => exact ⟨t, List.Mem.head _, hm⟩
    | inr hnm =>
      have h2 : a ∈ ts.foldr (· ∪ ·) ∅ :=
        (mem_union.mp h).resolve_left hnm
      cases ih h2 with
      | intro t' ht' => exact ⟨t', List.Mem.tail _ ht'.left, ht'.right⟩

/-- **n-ary 全機率公式**（相對形式）：事件列表兩兩不相交時，
    交集的機率等於機率的列表總和。 -/
theorem p_total_list (s : Set Ω) (ts : List (Set Ω)) (hdisj : PairwiseDisjoint ts) :
    P (s ∩ ts.foldr (· ∪ ·) ∅) = listSum (ts.map fun t => P (s ∩ t)) := by
  induction ts with
  | nil =>
    show P (s ∩ ∅) = listSum []
    rw [inter_empty, p_empty]
    rfl
  | cons t ts ih =>
    have hdisj2 : (∀ s' ∈ ts, Disjoint t s') ∧ PairwiseDisjoint ts := hdisj
    have hd : Disjoint (s ∩ t) (s ∩ (ts.foldr (· ∪ ·) ∅)) := by
      intro a hpair
      have h1 : a ∈ s ∧ a ∈ t := hpair.left
      have h2 : a ∈ s ∧ a ∈ ts.foldr (· ∪ ·) ∅ := hpair.right
      cases mem_foldr_union a ts h2.right with
      | intro t' ht' =>
        have hd' : Set.Disjoint t t' := hdisj2.left t' ht'.left
        exact hd' a ⟨h1.right, ht'.right⟩
    rw [List.foldr_cons, inter_distrib_left,
      ← p_add (s ∩ t) (s ∩ (ts.foldr (· ∪ ·) ∅)) hd, ih hdisj2.right,
      List.map_cons, listSum]

/-- **n-ary 全機率公式**：事件列表兩兩不相交且聯集為全集時，
    `P s = Σ P (s ∩ tᵢ)`。 -/
theorem p_total_list_univ (s : Set Ω) (ts : List (Set Ω))
    (hdisj : PairwiseDisjoint ts) (hcov : ts.foldr (· ∪ ·) ∅ = univ) :
    P s = listSum (ts.map fun t => P (s ∩ t)) := by
  have h1 : P s = P (s ∩ univ) := by rw [inter_univ]
  rw [h1, ← hcov]
  exact p_total_list s ts hdisj

end ProbSpace

/-! ## 期望值與 Markov 不等式 -/

namespace Stats

open Set Ring CommRing Field LinearOrderedField Real

variable {α : Type}

/-- 逐點不超過則過濾後的總和不超過全部總和（需非負）。 -/
theorem listSum_filter_le (s : Set α) (xs : List α) (f : α → Real)
    (hpos : ∀ x ∈ xs, 0 ≤ f x) :
    listSum ((setFilter s xs).map f) ≤ listSum (xs.map f) := by
  induction xs with
  | nil => exact le_refl _
  | cons y ys ih =>
    cases em (s y) with
    | inl hsy =>
      rw [setFilter_cons, ite_eq_left hsy, List.map_cons, List.map_cons]
      refine add_le_add (le_refl _) ?_
      exact ih fun z hz => hpos z (List.Mem.tail _ hz)
    | inr hnsy =>
      rw [setFilter_cons, ite_eq_right hnsy, List.map_cons]
      have h2 := ih fun z hz => hpos z (List.Mem.tail _ hz)
      refine le_trans _ _ _ h2 ?_
      exact le_add_of_nonneg_left (hpos y (List.Mem.head ys))

/-- 過濾列表中的元素都滿足條件且屬於原列表。 -/
theorem mem_setFilter_iff {s : Set α} {xs : List α} {x : α}
    (h : x ∈ setFilter s xs) : x ∈ xs ∧ s x := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    cases em (s y) with
    | inl hsy =>
      rw [setFilter_cons, ite_eq_left hsy] at h
      cases h with
      | head => exact ⟨List.Mem.head _, hsy⟩
      | tail _ h' =>
        have h2 := ih h'
        exact ⟨List.Mem.tail _ h2.left, h2.right⟩
    | inr hnsy =>
      rw [setFilter_cons, ite_eq_right hnsy] at h
      have h2 := ih h
      exact ⟨List.Mem.tail _ h2.left, h2.right⟩

/-- 列表元素皆 ≥ c 時，總和 ≥ 長度 × c。 -/
theorem listSum_ge_mul_const (c : Real) {ys : List Real}
    (h : ∀ x ∈ ys, c ≤ x) : natCast ys.length * c ≤ listSum ys := by
  induction ys with
  | nil =>
    show (0 : Real) * c ≤ listSum ([] : List Real)
    rw [Ring.zero_mul]
    exact le_refl _
  | cons x ys ih =>
    show natCast (ys.length + 1) * c ≤ x + listSum ys
    rw [natCast_add, natCast_one, Ring.right_distrib, one_mul, Ring.add_comm]
    exact add_le_add (h x (List.Mem.head ys)) (ih fun z hz => h z (List.Mem.tail _ hz))

/-- 除法轉乘法：`a ≤ b / c ↔ a · c ≤ b`（`c > 0`）。 -/
theorem le_div_iff_mul_le {c : Real} (hc : 0 < c) {a b : Real} :
    a ≤ b / c ↔ a * c ≤ b := by
  rw [Field.div_eq_mul_inv]
  constructor
  · intro h
    have h2 : a * c ≤ b * inv c * c := mul_le_mul_right h (le_of_lt hc)
    rw [mul_assoc, inv_mul_cancel c (Ne.symm hc.right), mul_one] at h2
    exact h2
  · intro h
    have h2 : a * c * inv c ≤ b * inv c :=
      mul_le_mul_right h (le_of_lt (inv_pos hc))
    rw [mul_assoc, mul_inv_cancel c (Ne.symm hc.right), mul_one] at h2
    exact h2

/-- 期望值：均勻模型上隨機變數的平均。 -/
noncomputable def expectation (xs : List α) (f : α → Real) : Real :=
  mean (xs.map f)

/-- 和的總和（任意樣本型別）。 -/
theorem listSum_map_add (xs : List α) (f g : α → Real) :
    listSum (xs.map fun x => f x + g x) = listSum (xs.map f) + listSum (xs.map g) := by
  induction xs with
  | nil => show (0 : Real) = 0 + 0; rw [Ring.add_zero]
  | cons x xs ih =>
    show f x + g x + listSum (xs.map fun x => f x + g x)
      = f x + listSum (xs.map f) + (g x + listSum (xs.map g))
    rw [ih]; grind

/-- 常數倍的總和（任意樣本型別）。 -/
theorem listSum_map_const_mul (xs : List α) (c : Real) (f : α → Real) :
    listSum (xs.map fun x => c * f x) = c * listSum (xs.map f) := by
  induction xs with
  | nil => show (0 : Real) = c * 0; rw [Ring.mul_zero]
  | cons x xs ih =>
    show c * f x + listSum (xs.map fun x => c * f x) = c * (f x + listSum (xs.map f))
    rw [ih, Ring.left_distrib]

/-- **期望值的線性性（加法）**：`E[f + g] = E[f] + E[g]`。 -/
theorem expectation_add (xs : List α) (f g : α → Real) :
    expectation xs (fun x => f x + g x) = expectation xs f + expectation xs g := by
  show listSum (xs.map fun x => f x + g x) * inv (natCast (xs.map fun x => f x + g x).length)
    = listSum (xs.map f) * inv (natCast (xs.map f).length)
      + listSum (xs.map g) * inv (natCast (xs.map g).length)
  rw [List.length_map, List.length_map, List.length_map, listSum_map_add, Ring.right_distrib]

/-- **期望值的線性性（常數倍）**：`E[c·f] = c·E[f]`。 -/
theorem expectation_const_mul (xs : List α) (c : Real) (f : α → Real) :
    expectation xs (fun x => c * f x) = c * expectation xs f := by
  show listSum (xs.map fun x => c * f x) * inv (natCast (xs.map fun x => c * f x).length)
    = c * (listSum (xs.map f) * inv (natCast (xs.map f).length))
  rw [List.length_map, List.length_map, listSum_map_const_mul, Ring.mul_assoc]

/-- **Markov 不等式**（均勻模型）：非負隨機變數超過門檻 `c` 的
    樣本點比例不超過 `E[f] / c`。 -/
theorem markov (xs : List α) (hne : xs ≠ []) (f : α → Real)
    (hpos : ∀ x ∈ xs, 0 ≤ f x) (c : Real) (hc : 0 < c) :
    uniform xs (fun x => c ≤ f x) ≤ expectation xs f / c := by
  have hexp : expectation xs f
      = listSum (xs.map f) * inv (natCast xs.length : Real) := by
    show listSum (xs.map f) / natCast (xs.map f).length
        = listSum (xs.map f) * inv (natCast xs.length : Real)
    rw [Field.div_eq_mul_inv, List.length_map]
  rw [le_div_iff_mul_le hc]
  have huniform : uniform xs (fun x => c ≤ f x)
      = natCast (setFilter (fun x => c ≤ f x) xs).length
        * inv (natCast xs.length : Real) := rfl
  have h1 : natCast (setFilter (fun x => c ≤ f x) xs).length
        * inv (natCast xs.length) * c
      = natCast (setFilter (fun x => c ≤ f x) xs).length * c
        * inv (natCast xs.length) := by
    rw [mul_assoc, CommRing.mul_comm (inv (natCast xs.length)) c, ← mul_assoc]
  have hcount : natCast ((setFilter (fun x => c ≤ f x) xs).map f).length * c
      ≤ listSum ((setFilter (fun x => c ≤ f x) xs).map f) := by
    refine listSum_ge_mul_const c fun x hx => ?_
    have hx2 := List.mem_map.mp hx
    cases hx2 with
    | intro z hz =>
      rw [← hz.right]
      exact (mem_setFilter_iff hz.left).right
  rw [List.length_map] at hcount
  have hall : listSum ((setFilter (fun x => c ≤ f x) xs).map f)
      ≤ listSum (xs.map f) :=
    listSum_filter_le (fun x => c ≤ f x) xs f hpos
  rw [huniform, h1]
  refine le_trans _ _ _ (mul_le_mul_right hcount
    (le_of_lt (inv_pos (natCast_pos _ (list_length_pos hne))))) ?_
  refine le_trans _ _ _ (mul_le_mul_right hall
    (le_of_lt (inv_pos (natCast_pos _ (list_length_pos hne))))) ?_
  rw [← hexp.symm]
  exact le_refl (listSum (xs.map f) * inv (natCast xs.length : Real))


/-! ## 平均數平移與 Chebyshev -/

section Chebyshev

open Set Ring CommRing Field LinearOrderedField Real

/-- 平均數平移不變性：`mean (map (·+c) xs) = mean xs + c`。 -/
theorem mean_add_const {xs : List Real} (hne : xs ≠ []) (c : Real) :
    mean (xs.map fun x => x + c) = mean xs + c := by
  have hexp : ∀ ys : List Real, ys ≠ [] →
      mean ys = listSum ys * inv (natCast ys.length : Real) := by
    intro ys _
    show listSum ys / natCast ys.length
        = listSum ys * inv (natCast ys.length : Real)
    rw [Field.div_eq_mul_inv]
  have hne' : (xs.map fun x => x + c) ≠ [] := by
    cases xs with
    | nil => exact absurd rfl hne
    | cons x xs => exact List.cons_ne_nil _ _
  rw [hexp _ hne', hexp xs hne, listSum_add_map, listSum_map_id, listSum_map_const]
  simp only [List.length_map]
  rw [right_distrib, mul_comm (natCast xs.length) c, mul_assoc,
    mul_inv_cancel (natCast xs.length)
      (Ne.symm (natCast_pos _ (list_length_pos hne)).right), mul_one]

/-- **Chebyshev 不等式**（平方形式）：`c > 0` 時，偏離平均平方超過 `c`
    的樣本點比例不超過 `variance xs / c`。 -/
theorem chebyshev (xs : List Real) (hne : xs ≠ []) (c : Real) (hc : 0 < c) :
    uniform xs (fun x => c ≤ Ring.sq (x - mean xs)) ≤ variance xs / c :=
  markov xs hne (fun x => Ring.sq (x - mean xs))
    (fun x (_ : x ∈ xs) => sq_nonneg (x - mean xs)) c hc

/-- 平均數的常數倍：`mean(k·f(x)) = k·mean(f(x))`。 -/
theorem mean_map_mul (xs : List Real) (k : Real) (f : Real → Real) :
    mean (xs.map fun x => k * f x) = k * mean (xs.map f) := by
  show listSum (xs.map fun x => k * f x) * inv (natCast (xs.map fun x => k * f x).length)
    = k * (listSum (xs.map f) * inv (natCast (xs.map f).length))
  rw [List.length_map, List.length_map, listSum_map_const_mul, Ring.mul_assoc]

/-- `mean(c·x) = c·mean(x)`。 -/
theorem mean_const_mul (xs : List Real) (c : Real) :
    mean (xs.map fun x => c * x) = c * mean xs := by
  have h := mean_map_mul xs c (fun x => x)
  rwa [List.map_id'] at h

/-- **變異數平移不變**：`Var(X + c) = Var(X)`。 -/
theorem variance_add_const {xs : List Real} (hne : xs ≠ []) (c : Real) :
    variance (xs.map fun x => x + c) = variance xs := by
  show mean ((xs.map fun x => x + c).map fun y => Ring.sq (y - mean (xs.map fun x => x + c)))
    = mean (xs.map fun x => Ring.sq (x - mean xs))
  rw [mean_add_const hne, List.map_map]
  apply mean_congr hne
  intro x _
  show Ring.sq (x + c - (mean xs + c)) = Ring.sq (x - mean xs)
  congr 1; grind

/-- **變異數的縮放**：`Var(cX) = c²·Var(X)`。 -/
theorem variance_const_mul (xs : List Real) (c : Real) :
    variance (xs.map fun x => c * x) = c * c * variance xs := by
  show mean ((xs.map fun x => c * x).map fun y => Ring.sq (y - mean (xs.map fun x => c * x)))
    = c * c * mean (xs.map fun x => Ring.sq (x - mean xs))
  rw [mean_const_mul, List.map_map, ← mean_map_mul]
  congr 1
  apply List.map_congr_left
  intro x _
  show Ring.sq (c * x - c * mean xs) = c * c * Ring.sq (x - mean xs)
  unfold Ring.sq; grind

end Chebyshev

end Stats

/-! ## 二項分布 -/

namespace Stats

open Ring CommRing Field LinearOrderedField Real Binomial

/-- **二項分布** `B(n, p)` 的機率質量：`P(X = k) = C(n, k)·pᵏ·(1 − p)ⁿ⁻ᵏ`。 -/
noncomputable def binomPmf (n : Nat) (p : Real) (k : Nat) : Real := term p (1 - p) n k

/-- `natCast m = m·1`。 -/
theorem natCast_eq_nsmul (m : Nat) : natCast m = nsmul m (1 : Real) := by
  induction m with
  | zero => rfl
  | succ m ih => show natCast m + 1 = nsmul m 1 + 1; rw [ih]

/-- `0 ≤ p ≤ 1` ⇒ 每個機率非負。 -/
theorem binomPmf_nonneg {p : Real} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n k : Nat) :
    0 ≤ binomPmf n p k := by
  show 0 ≤ nsmul (choose n k) (npow p k * npow (1 - p) (n - k))
  rw [nsmul_eq_mul, ← natCast_eq_nsmul]
  exact mul_nonneg (natCast_nonneg _)
    (mul_nonneg (npow_nonneg hp0 k) (npow_nonneg (sub_nonneg hp1) (n - k)))

/-- 機率總和為 1：`Σ_k C(n, k)·pᵏ·(1 − p)ⁿ⁻ᵏ = (p + (1 − p))ⁿ = 1`（二項式定理）。 -/
theorem binomPmf_sum (n : Nat) (p : Real) : sumRange (binomPmf n p) (n + 1) = 1 := by
  show sumRange (term p (1 - p) n) (n + 1) = 1
  rw [← binomial, add_comm, sub_add_cancel, one_npow]

/-- **二項分布的期望值** `E[X] = Σ_k k·P(X = k) = np`。 -/
theorem binom_mean (n : Nat) (p : Real) :
    sumRange (fun k => natCast k * binomPmf n p k) (n + 1) = natCast n * p := by
  cases n with
  | zero =>
    show (0 : Real) + natCast 0 * binomPmf 0 p 0 = natCast 0 * p
    rw [show natCast 0 = (0 : Real) from rfl, zero_mul, zero_mul, add_zero]
  | succ m =>
    have h := sum_nsmul_term p (1 - p) m
    rw [add_comm p (1 - p), sub_add_cancel, one_npow, mul_one] at h
    rw [natCast_eq_nsmul, ← nsmul_eq_mul, ← h]
    apply sumRange_congr
    intro k _
    show natCast k * term p (1 - p) (m + 1) k = nsmul k (term p (1 - p) (m + 1) k)
    rw [natCast_eq_nsmul, ← nsmul_eq_mul]

/-- `k(k − 1) + k = k²`（嵌入實數）。 -/
theorem natCast_sq_eq (k : Nat) : natCast (k * (k - 1)) + natCast k = natCast k * (natCast k : Real) := by
  rw [← natCast_add, ← natCast_mul]
  congr 1
  cases k with
  | zero => rfl
  | succ k => rw [Nat.add_sub_cancel, Nat.mul_succ]

/-- **二項分布的二階階乘動差** `E[X(X − 1)] = n(n − 1)p²`。 -/
theorem binom_fact2 (n : Nat) (p : Real) :
    sumRange (fun k => natCast (k * (k - 1)) * binomPmf n p k) (n + 1) = natCast (n * (n - 1)) * (p * p) := by
  match n with
  | 0 =>
    show (0 : Real) + natCast (0 * (0 - 1)) * binomPmf 0 p 0 = natCast (0 * (0 - 1)) * (p * p)
    rw [show natCast (0 * (0 - 1)) = (0 : Real) from rfl, zero_mul, zero_mul, add_zero]
  | 1 =>
    show (0 : Real) + natCast (0 * (0 - 1)) * binomPmf 1 p 0 + natCast (1 * (1 - 1)) * binomPmf 1 p 1
      = natCast (1 * (1 - 1)) * (p * p)
    rw [show natCast (0 * (0 - 1)) = (0 : Real) from rfl, zero_mul, zero_mul, zero_mul, add_zero,
      add_zero]
  | m + 2 =>
    have h := sum_nsmul2_term p (1 - p) m
    rw [add_comm p (1 - p), sub_add_cancel, one_npow, mul_one] at h
    rw [show m + 2 - 1 = m + 1 by omega, natCast_eq_nsmul, ← nsmul_eq_mul, ← h]
    apply sumRange_congr
    intro k _
    show natCast (k * (k - 1)) * term p (1 - p) (m + 2) k = nsmul (k * (k - 1)) (term p (1 - p) (m + 2) k)
    rw [natCast_eq_nsmul, ← nsmul_eq_mul]

/-- **二項分布的變異數** `Var X = Σ (k − np)²·P(X = k) = np(1 − p)`。 -/
theorem binom_var (n : Nat) (p : Real) :
    sumRange (fun k => (natCast k - natCast n * p) * (natCast k - natCast n * p) * binomPmf n p k) (n + 1)
      = natCast n * p * (1 - p) := by
  have hpt : ∀ k, (natCast k - natCast n * p) * (natCast k - natCast n * p) * binomPmf n p k
      = natCast (k * (k - 1)) * binomPmf n p k
        + (1 + -(natCast n * p + natCast n * p)) * (natCast k * binomPmf n p k)
        + natCast n * p * (natCast n * p) * binomPmf n p k := fun k => by
    have := natCast_sq_eq k
    grind
  rw [sumRange_congr (fun k _ => hpt k), sumRange_add, sumRange_add, ← mul_sumRange, ← mul_sumRange,
    binom_fact2, binom_mean, binomPmf_sum, mul_one]
  have := natCast_sq_eq n
  grind

/-- 逐項 `≤` ⇒ 有限和 `≤`。 -/
theorem sumRange_le {f g : Nat → Real} (h : ∀ k, f k ≤ g k) (n : Nat) : sumRange f n ≤ sumRange g n := by
  induction n with
  | zero => exact le_refl _
  | succ n ih => exact add_le_add ih (h n)

theorem sumRange_nonneg {f : Nat → Real} (h : ∀ k, 0 ≤ f k) (n : Nat) : 0 ≤ sumRange f n := by
  induction n with
  | zero => exact le_refl _
  | succ n ih => exact add_nonneg ih (h n)

open scoped Classical in
/-- **二項分布的 Chebyshev 不等式**：`c² · P(|X − np| ≥ c) ≤ np(1 − p)`。 -/
theorem binom_chebyshev {p c : Real} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc : 0 < c) (n : Nat) :
    c * c * sumRange (fun k => if c ≤ abs (natCast k - natCast n * p) then binomPmf n p k else 0) (n + 1)
      ≤ natCast n * p * (1 - p) := by
  rw [← binom_var, mul_sumRange]
  apply sumRange_le
  intro k
  have hq := binomPmf_nonneg hp0 hp1 n k
  generalize natCast k - natCast n * p = d
  by_cases h : c ≤ abs d
  · rw [ite_eq_left h]
    refine mul_le_mul_right ?_ hq
    have h1 : c * c ≤ abs d * abs d :=
      le_trans _ _ _ (mul_le_mul_left h c (le_of_lt hc)) (mul_le_mul_right h (abs_nonneg d))
    rwa [← abs_mul, abs_of_nonneg (sq_nonneg d)] at h1
  · rw [ite_eq_right h, mul_zero]
    exact mul_nonneg (sq_nonneg d) hq

open scoped Classical in
/-- `n` 次試驗中「`|X − np| ≥ nε`」的機率（即 `|X/n − p| ≥ ε`）。 -/
noncomputable def devProb (n : Nat) (p ε : Real) : Real :=
  sumRange (fun k => if natCast n * ε ≤ abs (natCast k - natCast n * p) then binomPmf n p k else 0) (n + 1)

/-- **弱大數法則（Bernoulli）**：`n·ε²·P(|X/n − p| ≥ ε) ≤ p(1 − p)`。 -/
theorem weak_lln {p ε : Real} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 < ε) (n : Nat) :
    natCast (n + 1) * (ε * ε) * devProb (n + 1) p ε ≤ p * (1 - p) := by
  have hN : (0 : Real) < natCast (n + 1) := natCast_pos _ (Nat.succ_pos n)
  have h := binom_chebyshev hp0 hp1 (mul_pos hN hε) (n + 1)
  -- 兩邊除以 `N`
  have h2 := mul_le_mul_left h (inv (natCast (n + 1))) (le_of_lt (inv_pos hN))
  have e1 : inv (natCast (n + 1)) * (natCast (n + 1) * ε * (natCast (n + 1) * ε) * devProb (n + 1) p ε)
      = natCast (n + 1) * (ε * ε) * devProb (n + 1) p ε := by
    rw [show natCast (n + 1) * ε * (natCast (n + 1) * ε) * devProb (n + 1) p ε
        = natCast (n + 1) * (natCast (n + 1) * (ε * ε) * devProb (n + 1) p ε) by grind,
      ← mul_assoc, Field.inv_mul_cancel _ (Ne.symm hN.right), one_mul]
  have e2 : inv (natCast (n + 1)) * (natCast (n + 1) * p * (1 - p)) = p * (1 - p) := by
    rw [mul_assoc (natCast (n + 1)), ← mul_assoc, Field.inv_mul_cancel _ (Ne.symm hN.right), one_mul]
  unfold devProb at e1 ⊢
  rwa [e1, e2] at h2

/-- **弱大數法則（極限形式）**：`P(|X/n − p| ≥ ε) → 0`。 -/
theorem weak_lln_tendsTo {p ε : Real} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 < ε) :
    SeqTendsTo (fun n => devProb (n + 1) p ε) 0 := by
  let K := p * (1 - p) * inv (ε * ε)
  have hεε : 0 < ε * ε := mul_pos hε hε
  have hupper : ∀ n, devProb (n + 1) p ε ≤ K * inv (natCast n + 1) := fun n => by
    have hN : (0 : Real) < natCast (n + 1) := natCast_pos _ (Nat.succ_pos n)
    have h := mul_le_mul_right (weak_lln hp0 hp1 hε n)
      (le_of_lt (mul_pos (inv_pos hεε) (inv_pos hN)))
    have e : natCast (n + 1) * (ε * ε) * devProb (n + 1) p ε * (inv (ε * ε) * inv (natCast (n + 1)))
        = devProb (n + 1) p ε := by
      have := Field.mul_inv_cancel _ (Ne.symm hεε.right)
      have := Field.mul_inv_cancel _ (Ne.symm hN.right)
      grind
    rw [e] at h
    refine le_trans _ _ _ h (le_of_eq ?_)
    exact (mul_assoc (p * (1 - p)) (inv (ε * ε)) (inv (natCast n + 1))).symm
  have hnn : ∀ n, 0 ≤ devProb (n + 1) p ε := fun n =>
    sumRange_nonneg (fun k => by
      split
      · exact binomPmf_nonneg hp0 hp1 _ _
      · exact le_refl 0) _
  have hw := seq_const_mul K RealAnalysis.seq_inv_nat
  rw [mul_zero] at hw
  exact seq_squeeze hnn hupper (seq_const 0) hw

end Stats

end Minilib
