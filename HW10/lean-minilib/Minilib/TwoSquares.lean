/-
# Minilib.TwoSquares

**Fermat 二平方和定理**：質數 `p ≡ 1 (mod 4)` 是兩個平方數的和。**本層零公理**，依賴 `NumberTheory` 與 `Finite`。

- **`−1` 是模 `p` 的平方**（`sq_eq_neg_one`）：`p = 4m + 1`，`x = (2m)!`。
  `(4m)! = (2m)! · Π_{i<2m} (2m + 1 + i)`，而 `2m + 1 + i ≡ −(2m − i)`，所以 `(4m)! ≡ ((2m)!)²`；
  由 Wilson 定理 `(4m)! ≡ −1`。
- **Thue 引理**（鴿籠原理）：`s = ⌊√p⌋`，`(s + 1)²` 對 `(u, v) ∈ [0, s]²` 中必有兩對使 `u + y v` 模 `p` 相同
  （`y ≡ −x`），得 `a ≡ x b`、`|a|, |b| ≤ s`、不全為 0。
- **二平方和**（`two_squares`）：`p ∣ a² + b²` 且 `0 < a² + b² ≤ 2s² < 2p`，所以 `a² + b² = p`。
-/

import Minilib.NumberTheory
import Minilib.Finite

set_option autoImplicit false

namespace Minilib

namespace NumberTheory

/-- `Π_{i<k} g i`（自然數）。 -/
def prodN (g : Nat → Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => prodN g k * g k

/-- `(n + k)! = n! · Π_{i<k} (n + 1 + i)`。 -/
theorem fact_add (n : Nat) : ∀ k, fact (n + k) = fact n * prodN (fun i => n + 1 + i) k
  | 0 => by show fact n = fact n * 1; omega
  | k + 1 => by
    show (n + k + 1) * fact (n + k) = fact n * (prodN (fun i => n + 1 + i) k * (n + 1 + k))
    rw [fact_add n k, Nat.mul_comm (n + k + 1), Nat.mul_assoc, show n + k + 1 = n + 1 + k by omega]

/-- `Π_{i<j} (n − i) · (n − j)! = n!`（`j ≤ n`）。 -/
theorem prodN_desc (n : Nat) : ∀ j, j ≤ n → prodN (fun i => n - i) j * fact (n - j) = fact n
  | 0, _ => by show 1 * fact (n - 0) = fact n; rw [Nat.sub_zero, Nat.one_mul]
  | j + 1, h => by
    have ih := prodN_desc n j (by omega)
    have e : fact (n - j) = (n - j) * fact (n - (j + 1)) := by
      rw [show n - j = (n - (j + 1)) + 1 by omega]; rfl
    show prodN (fun i => n - i) j * (n - j) * fact (n - (j + 1)) = fact n
    rw [Nat.mul_assoc, ← e]; exact ih

/-- `Π_{i<j} (2m + 1 + i) ≡ (−1)ʲ Π_{i<j} (2m − i)`（模 `4m + 1`）：每個因數 `2m + 1 + i ≡ −(2m − i)`。 -/
theorem prod_congr_neg (m : Nat) : ∀ j, j ≤ 2 * m →
    ((4 * m + 1 : Nat) : Int) ∣ (prodN (fun i => 2 * m + 1 + i) j : Int)
      - (-1) ^ j * (prodN (fun i => 2 * m - i) j : Int)
  | 0, _ => ⟨0, by simp [prodN]⟩
  | j + 1, h => by
    obtain ⟨c, hc⟩ := prod_congr_neg m j (by omega)
    have e1 : ((2 * m - j : Nat) : Int) = 2 * m - j := by omega
    refine ⟨c * (2 * m + 1 + j) + (-1) ^ j * (prodN (fun i => 2 * m - i) j : Int), ?_⟩
    show ((prodN (fun i => 2 * m + 1 + i) j * (2 * m + 1 + j) : Nat) : Int)
      - (-1) ^ (j + 1) * ((prodN (fun i => 2 * m - i) j * (2 * m - j) : Nat) : Int) = _
    rw [Int.natCast_mul, Int.natCast_mul, e1, Int.pow_succ]
    push_cast
    grind

theorem neg_one_pow_even (m : Nat) : (-1 : Int) ^ (2 * m) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Int.pow_succ, Int.pow_succ, ih]; rfl

/-- **`−1` 是模 `p` 的平方**：`p = 4m + 1` 質數 ⇒ `p ∣ ((2m)!)² + 1`。 -/
theorem sq_eq_neg_one {m : Nat} (hp : Prime (4 * m + 1)) :
    ((4 * m + 1 : Nat) : Int) ∣ (fact (2 * m) : Int) * fact (2 * m) + 1 := by
  have hw := Nat.dvd_of_mod_eq_zero (wilson hp)
  rw [show 4 * m + 1 - 1 = 2 * m + 2 * m by omega, fact_add] at hw
  obtain ⟨c, hc⟩ := prod_congr_neg m (2 * m) (Nat.le_refl _)
  have hQ := prodN_desc (2 * m) (2 * m) (Nat.le_refl _)
  rw [Nat.sub_self, show fact 0 = 1 from rfl, Nat.mul_one] at hQ
  rw [hQ, neg_one_pow_even, Int.one_mul] at hc
  obtain ⟨d, hd⟩ := Int.natCast_dvd_natCast.mpr hw
  refine ⟨d - (fact (2 * m) : Int) * c, ?_⟩
  rw [Int.natCast_add, Int.natCast_mul] at hd
  grind

/-! ## Thue 引理與二平方和 -/

/-- 整數平方根：`s² ≤ n < (s + 1)²`。 -/
theorem exists_sqrt_nat : ∀ n : Nat, ∃ s, s * s ≤ n ∧ n < (s + 1) * (s + 1)
  | 0 => ⟨0, Nat.le_refl 0, by decide⟩
  | n + 1 => by
    obtain ⟨s, h1, h2⟩ := exists_sqrt_nat n
    by_cases h : n + 1 < (s + 1) * (s + 1)
    · exact ⟨s, by omega, h⟩
    · exact ⟨s + 1, by omega, by
        have : (s + 1 + 1) * (s + 1 + 1) = (s + 1) * (s + 1) + 2 * s + 3 := by grind
        omega⟩

/-- 模相等 ⇒ 差被整除（整數）。 -/
theorem dvd_sub_of_mod_eq {a b p : Nat} (h : a % p = b % p) : (p : Int) ∣ (a : Int) - b := by
  have ha := Nat.div_add_mod a p
  have hb := Nat.div_add_mod b p
  refine ⟨(a / p : Nat) - (b / p : Nat), ?_⟩
  have ha' : (a : Int) = p * (a / p : Nat) + (a % p : Nat) := by exact_mod_cast ha.symm
  have hb' : (b : Int) = p * (b / p : Nat) + (b % p : Nat) := by exact_mod_cast hb.symm
  rw [ha', hb', h]; grind

/-- `p ∣ n`、`0 < n < 2p` ⇒ `n = p`。 -/
theorem eq_of_dvd_lt_two_mul {p n : Nat} (h : p ∣ n) (h0 : 0 < n) (h2 : n < 2 * p) : n = p := by
  obtain ⟨k, rfl⟩ := h
  rcases k with _ | _ | k
  · simp at h0
  · simp
  · exfalso; rw [Nat.mul_succ, Nat.mul_succ] at h2; omega

/-- 代數恆等式：`A + yB ≡ 0`、`x + y ≡ 0`、`x² + 1 ≡ 0` ⇒ `A² + B² ≡ 0`。 -/
theorem two_sq_alg {P A B X Y c1 c2 c3 : Int} (h1 : A + Y * B = P * c1) (h2 : X + Y = P * c2)
    (h3 : X * X + 1 = P * c3) : A * A + B * B = P * ((c1 - c2 * B) * (A + X * B) + c3 * B * B) := by
  grind

/-- **Fermat 二平方和定理**：質數 `p ≡ 1 (mod 4)` ⇒ `p = a² + b²`。 -/
theorem two_squares {p : Nat} (hp : Prime p) (h4 : p % 4 = 1) : ∃ a b : Nat, a * a + b * b = p := by
  obtain ⟨m, hm⟩ : ∃ m, p = 4 * m + 1 := ⟨p / 4, by omega⟩
  subst hm
  have hx := sq_eq_neg_one hp
  obtain ⟨x, hxd⟩ : ∃ x, x = fact (2 * m) := ⟨_, rfl⟩
  rw [← hxd] at hx
  have hp2 := hp.left
  obtain ⟨s, hs1, hs2⟩ := exists_sqrt_nat (4 * m + 1)
  -- `s² ≠ p`（`p` 是質數）
  have hs3 : s * s < 4 * m + 1 := by
    refine Nat.lt_of_le_of_ne hs1 fun e => ?_
    rcases hp.right s ⟨s, e.symm⟩ with h | h
    · subst h; omega
    · rw [h] at e
      have : (4 * m + 1) * 2 ≤ (4 * m + 1) * (4 * m + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
  -- `y ≡ −x`
  obtain ⟨y, hy⟩ : ∃ y, y = 4 * m + 1 - x % (4 * m + 1) := ⟨_, rfl⟩
  have hxy : ((4 * m + 1 : Nat) : Int) ∣ (x : Int) + y := by
    have := Nat.mod_lt x (show 0 < 4 * m + 1 by omega)
    have := Nat.div_add_mod x (4 * m + 1)
    refine ⟨(x / (4 * m + 1) : Nat) + 1, ?_⟩
    have hy' : (y : Int) = (4 * m + 1 : Nat) - (x % (4 * m + 1) : Nat) := by rw [hy]; omega
    have hx' : (x : Int) = ((4 * m + 1 : Nat) : Int) * (x / (4 * m + 1) : Nat) + (x % (4 * m + 1) : Nat) := by
      exact_mod_cast this.symm
    rw [hy', hx']; grind
  -- 鴿籠：`(s + 1)²` 對 `(u, v)` 送進 `p` 個餘數，必有碰撞
  let N := (s + 1) * (s + 1)
  let f : Nat → Nat := fun i => (i / (s + 1) + y * (i % (s + 1))) % (4 * m + 1)
  have hcoll : ¬ ∀ i j, i < N → j < N → f i = f j → i = j := fun hinj =>
    absurd (pigeonhole_nat (4 * m + 1) N f (fun i _ => Nat.mod_lt _ (by omega)) hinj) (by omega)
  obtain ⟨i, j, hi, hj, hfij, hne⟩ : ∃ i j, i < N ∧ j < N ∧ f i = f j ∧ i ≠ j := by
    refine by_contra fun hno => hcoll fun i j hi hj hf => by_contra fun hne => hno ⟨i, j, hi, hj, hf, hne⟩
  have hu : i / (s + 1) < s + 1 := Nat.div_lt_of_lt_mul hi
  have hu' : j / (s + 1) < s + 1 := Nat.div_lt_of_lt_mul hj
  have hv := Nat.mod_lt i (show 0 < s + 1 by omega)
  have hv' := Nat.mod_lt j (show 0 < s + 1 by omega)
  have hdi := Nat.div_add_mod i (s + 1)
  have hdj := Nat.div_add_mod j (s + 1)
  have hij : i / (s + 1) = j / (s + 1) → i % (s + 1) = j % (s + 1) → i = j := fun e1 e2 => by
    rw [← hdi, ← hdj, e1, e2]
  have hf : (i / (s + 1) + y * (i % (s + 1))) % (4 * m + 1) = (j / (s + 1) + y * (j % (s + 1))) % (4 * m + 1) := hfij
  clear hfij
  generalize i / (s + 1) = u at hu hij hf
  generalize j / (s + 1) = u' at hu' hij hf
  generalize i % (s + 1) = v at hv hij hf
  generalize j % (s + 1) = v' at hv' hij hf
  -- `A = u − u'`、`B = v − v'`：`A + yB ≡ 0`，所以 `A ≡ xB`
  obtain ⟨A, hA⟩ : ∃ A : Int, A = (u : Nat) - (u' : Nat) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Int, B = (v : Nat) - (v' : Nat) := ⟨_, rfl⟩
  have h2 : ((4 * m + 1 : Nat) : Int) ∣ A * A + B * B := by
    obtain ⟨c1, hc1⟩ := dvd_sub_of_mod_eq hf
    obtain ⟨c2, hc2⟩ := hxy
    obtain ⟨c3, hc3⟩ := hx
    push_cast at hc1
    have e1 : A + (y : Int) * B = ((4 * m + 1 : Nat) : Int) * c1 := by rw [hA, hB]; grind
    exact ⟨_, two_sq_alg e1 hc2 hc3⟩
  -- 化成自然數 `a = |A|`、`b = |B|`
  have hab : ((A.natAbs * A.natAbs + B.natAbs * B.natAbs : Nat) : Int) = A * A + B * B := by
    push_cast; rw [Int.natAbs_mul_self' A, Int.natAbs_mul_self' B]
  refine ⟨A.natAbs, B.natAbs, eq_of_dvd_lt_two_mul ?_ ?_ ?_⟩
  · exact Int.natCast_dvd_natCast.mp (hab ▸ h2)
  · -- 不全為 0：否則 `i = j`
    refine Nat.pos_of_ne_zero fun h0 => hne ?_
    have hA0 : A.natAbs = 0 := by
      rcases Nat.eq_zero_or_pos A.natAbs with h | h
      · exact h
      · exfalso; have := Nat.mul_le_mul h h; omega
    have hB0 : B.natAbs = 0 := by
      rcases Nat.eq_zero_or_pos B.natAbs with h | h
      · exact h
      · exfalso; have := Nat.mul_le_mul h h; omega
    exact hij (by omega) (by omega)
  · have ha : A.natAbs ≤ s := by omega
    have hb : B.natAbs ≤ s := by omega
    have := Nat.mul_le_mul ha ha
    have := Nat.mul_le_mul hb hb
    omega

end NumberTheory

end Minilib
