/-
# Minilib.Perfect

**因數和 `σ`** 與 **完全數（Euclid 方向）**：`q = 2ᵏ⁺¹ − 1` 是質數 ⇒ `N = 2ᵏ·q` 滿足 `σ(N) = 2N`。
**本層零公理**，依賴 `Mersenne`。

- `divisors n`：`[0, n]` 中整除 `n` 的數（串列）；`sigma n` 為其和。
- `dvd_two_pow`：`d ∣ 2ᵏ` ⇒ `d = 2ⁱ`（`i ≤ k`）。
- `dvd_two_pow_mul`：`q` 為奇質數、`d ∣ 2ᵏq` ⇒ `d = 2ⁱ` 或 `d = 2ⁱq`。
- `sigma_two_pow_mul`：`σ(2ᵏq) = (2ᵏ⁺¹ − 1)(1 + q)`（`divisors` 與明列的串列互為排列）。
- **`euclid_perfect`**：`σ(2ᵏ(2ᵏ⁺¹ − 1)) = 2·2ᵏ(2ᵏ⁺¹ − 1)`。
-/

import Minilib.Mersenne

set_option autoImplicit false

namespace Minilib

namespace NumberTheory

/-- `n` 的所有因數（`n ≥ 1` 時）。 -/
def divisors (n : Nat) : List Nat := (List.range (n + 1)).filter (fun d => decide (d ∣ n))

/-- **因數和** `σ(n)`。 -/
def sigma (n : Nat) : Nat := (divisors n).sum

theorem mem_divisors {n d : Nat} (hn : 0 < n) : d ∈ divisors n ↔ d ∣ n := by
  unfold divisors; rw [List.mem_filter, List.mem_range]
  constructor
  · intro ⟨_, h⟩; exact of_decide_eq_true h
  · intro h; exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hn h), decide_eq_true h⟩

theorem nodup_divisors (n : Nat) : (divisors n).Nodup := List.Pairwise.filter _ List.nodup_range

/-- `d ∣ 2ᵏ` ⇒ `d = 2ⁱ`（`i ≤ k`）。 -/
theorem dvd_two_pow {d : Nat} : ∀ k, d ∣ 2 ^ k → ∃ i, i ≤ k ∧ d = 2 ^ i
  | 0, h => ⟨0, Nat.le_refl 0, Nat.eq_one_of_dvd_one h⟩
  | k + 1, h => by
    by_cases hd : d % 2 = 0
    · obtain ⟨e, rfl⟩ : ∃ e, d = 2 * e := ⟨d / 2, by omega⟩
      have : e ∣ 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ k)] at h; exact Nat.dvd_of_mul_dvd_mul_left (show 0 < 2 by decide) h
      obtain ⟨i, hi, rfl⟩ := dvd_two_pow k this
      exact ⟨i + 1, by omega, by rw [Nat.pow_succ, Nat.mul_comm]⟩
    · -- `d` 奇數：與 2 互質
      have hc : Nat.Coprime d 2 := by
        show Nat.gcd d 2 = 1
        rw [Nat.gcd_comm, Nat.gcd_rec, show d % 2 = 1 by omega]; rfl
      have := hc.dvd_of_dvd_mul_right (by rw [← Nat.pow_succ]; exact h)
      obtain ⟨i, hi, rfl⟩ := dvd_two_pow k this
      exact ⟨i, by omega, rfl⟩

/-- `q` 為奇質數、`d ∣ 2ᵏq` ⇒ `d = 2ⁱ` 或 `d = 2ⁱq`（`i ≤ k`）。 -/
theorem dvd_two_pow_mul {q d k : Nat} (hq : Prime q) (h : d ∣ 2 ^ k * q) :
    (∃ i, i ≤ k ∧ d = 2 ^ i) ∨ (∃ i, i ≤ k ∧ d = 2 ^ i * q) := by
  have hq0 : 0 < q := by have := hq.left; omega
  by_cases hqd : q ∣ d
  · obtain ⟨e, rfl⟩ := hqd
    have : e ∣ 2 ^ k := by
      rw [Nat.mul_comm q e] at h; exact Nat.dvd_of_mul_dvd_mul_right hq0 h
    obtain ⟨i, hi, rfl⟩ := dvd_two_pow k this
    exact Or.inr ⟨i, hi, Nat.mul_comm _ _⟩
  · have hc : Nat.Coprime d q := by
      rcases hq.right (Nat.gcd d q) (Nat.gcd_dvd_right d q) with e | e
      · exact e
      · exact absurd (e ▸ Nat.gcd_dvd_left d q) hqd
    exact Or.inl (dvd_two_pow k (hc.dvd_of_dvd_mul_right h))

/-- 明列的因數串列 `[2⁰, …, 2ᵏ, 2⁰q, …, 2ᵏq]`。 -/
def divList (k q : Nat) : List Nat :=
  (List.range (k + 1)).map (fun i => 2 ^ i) ++ (List.range (k + 1)).map (fun i => 2 ^ i * q)

theorem two_pow_inj {i j : Nat} (h : 2 ^ i = 2 ^ j) : i = j := (Nat.pow_right_inj (by decide)).mp h

theorem nodup_divList {k q : Nat} (hq : Prime q) (hodd : q % 2 = 1) : (divList k q).Nodup := by
  have hq2 := hq.left
  unfold divList
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · exact (List.pairwise_map).mpr (List.nodup_range.imp fun hne e => hne (two_pow_inj e))
  · exact (List.pairwise_map).mpr (List.nodup_range.imp fun hne e =>
      hne (two_pow_inj (Nat.eq_of_mul_eq_mul_right (by omega) e)))
  · intro a ha b hb hab
    rw [List.mem_map] at ha hb
    obtain ⟨i, _, rfl⟩ := ha; obtain ⟨j, _, rfl⟩ := hb
    -- `2ⁱ = 2ʲq` ⇒ `q ∣ 2ⁱ` ⇒ `q` 是 2 的冪，與「奇質數」矛盾
    have : q ∣ 2 ^ i := ⟨2 ^ j, by rw [hab, Nat.mul_comm]⟩
    obtain ⟨m, _, hm⟩ := dvd_two_pow i this
    rcases m with _ | m
    · simp at hm; omega
    · rw [Nat.pow_succ] at hm; omega

theorem mem_divList {k q d : Nat} (hq : Prime q) : d ∈ divList k q ↔ d ∣ 2 ^ k * q := by
  unfold divList
  rw [List.mem_append, List.mem_map, List.mem_map]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) <;> rw [List.mem_range] at hi
    · exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (Nat.dvd_mul_right _ _)
    · exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 (by omega)) q
  · intro h
    rcases dvd_two_pow_mul hq h with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact Or.inl ⟨i, List.mem_range.mpr (by omega), rfl⟩
    · exact Or.inr ⟨i, List.mem_range.mpr (by omega), rfl⟩

theorem sum_two_pow : ∀ n, ((List.range n).map (fun i => 2 ^ i)).sum + 1 = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, Nat.pow_succ]
    have := sum_two_pow n
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

theorem sum_two_pow_mul (q : Nat) : ∀ n,
    ((List.range n).map (fun i => 2 ^ i * q)).sum = ((List.range n).map (fun i => 2 ^ i)).sum * q
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.sum_append,
      sum_two_pow_mul q n]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [Nat.add_zero, Nat.add_zero, Nat.add_mul]

/-- **`σ(2ᵏq) + (1 + q) = 2ᵏ⁺¹(1 + q)`**，即 `σ(2ᵏq) = (2ᵏ⁺¹ − 1)(1 + q)`（`q` 奇質數）。 -/
theorem sigma_two_pow_mul {k q : Nat} (hq : Prime q) (hodd : q % 2 = 1) :
    sigma (2 ^ k * q) + (1 + q) = 2 ^ (k + 1) * (1 + q) := by
  have hpos : 0 < 2 ^ k * q := Nat.mul_pos (Nat.two_pow_pos k) (by have := hq.left; omega)
  have hp : (divisors (2 ^ k * q)).Perm (divList k q) :=
    (List.perm_ext_iff_of_nodup (nodup_divisors _) (nodup_divList hq hodd)).mpr fun d => by
      rw [mem_divisors hpos, mem_divList hq]
  unfold sigma; rw [List.Perm.sum_nat hp]
  unfold divList; rw [List.sum_append, sum_two_pow_mul, ← sum_two_pow (k + 1)]
  grind

/-- **Euclid**：`2ᵏ⁺¹ − 1` 是質數 ⇒ `N = 2ᵏ(2ᵏ⁺¹ − 1)` 是完全數，`σ(N) = 2N`。 -/
theorem euclid_perfect {k : Nat} (hq : Prime (2 ^ (k + 1) - 1)) :
    sigma (2 ^ k * (2 ^ (k + 1) - 1)) = 2 * (2 ^ k * (2 ^ (k + 1) - 1)) := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hodd : (2 ^ (k + 1) - 1) % 2 = 1 := by rw [Nat.pow_succ]; omega
  have h := sigma_two_pow_mul (k := k) hq hodd
  rw [show 1 + (2 ^ (k + 1) - 1) = 2 ^ (k + 1) by rw [Nat.pow_succ]; omega] at h
  rw [Nat.pow_succ] at h ⊢
  generalize 2 ^ k = x at *
  have hx : x * 2 - 1 + 1 = x * 2 := by omega
  -- `σ + 2x = 2x·2x`，`N = x(2x − 1)`
  obtain ⟨y, hy⟩ : ∃ y, x * 2 - 1 = y := ⟨_, rfl⟩
  rw [hy] at h ⊢
  have : x * 2 = y + 1 := by omega
  rw [this] at h
  grind

end NumberTheory

end Minilib
