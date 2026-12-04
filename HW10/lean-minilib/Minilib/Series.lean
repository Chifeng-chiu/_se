/-
# Minilib.Series

實數**級數**與指數函數 `exp`。**本層零公理**。

- 部分和 `partialSum`、級數和 `HasSum u S`（部分和收斂到 `S`）；**等差數列求和** `gauss_sum`。
- 收斂判別：非負且部分和有界 ⇒ 收斂；**比較判別法**；**絕對收斂 ⇒ 收斂**（拆成正部與負部）；
  **比值判別法（1/2 版）**：從某項起 `2·uₙ₊₁ ≤ uₙ`（以不變量 `Sₙ + 2uₙ` 遞減證明，不需幾何級數）；
  一般比值 `r < 1` 版 `hasSum_of_ratio_le`（不變量 `(1 − r)Sₙ + uₙ`）與**極限形式** `ratio_test`、`ratio_test_abs`。
- **幾何級數** `Σ rⁿ = 1/(1 − r)`（`|r| < 1`，`hasSum_geom`）、**調和級數發散**（`harmonic_diverges`）、
  **交錯級數判別法**（`alternating_series`）、**n 維 Cauchy–Schwarz**（`cauchy_schwarz_sum`）。
- **`exp x = Σ xⁿ/n!`**：收斂、`exp 0 = 1`、`x ≥ 0` 時 `exp x ≥ 1 + x`。

全部建立在 `Sequence` 的單調收斂定理上，不另做 Cauchy 數列。
刻意暫緩：`exp(x + y) = exp x · exp y`（需級數乘積）、`exp' = exp`（需逐項微分）。
-/

import Minilib.Sequence

set_option autoImplicit false

namespace Minilib

namespace Series

open LinearOrderedField Ring CommRing Field Real RealAnalysis

attribute [local instance] Classical.propDecidable

/-! ## 數列的兩個序性質 -/

/-- 數列每項 `≤ T` 且收斂到 `S` ⇒ `S ≤ T`。 -/
theorem lim_le_of_le {u : Nat → Real} {S T : Real} (h : ∀ n, u n ≤ T)
    (hu : SeqTendsTo u S) : S ≤ T := by
  refine by_contra fun hn => ?_
  have hlt : T < S := lt_of_not_ge hn
  obtain ⟨N, hN⟩ := hu (S - T) (sub_pos hlt)
  have h1 : S - u N < S - T :=
    lt_of_le_of_lt (by rw [sub_swap]; exact neg_le_abs_self _) (hN N (Nat.le_refl N))
  exact lt_irrefl _ (lt_of_le_of_lt (h N) (lt_of_sub_lt_sub h1))

/-- 遞增數列收斂到 `L` ⇒ 每項 `≤ L`。 -/
theorem le_lim_of_mono {u : Nat → Real} {L : Real} (hmono : ∀ n, u n ≤ u (n + 1))
    (hu : SeqTendsTo u L) (n : Nat) : u n ≤ L := by
  refine by_contra fun hn => ?_
  have hlt : L < u n := lt_of_not_ge hn
  obtain ⟨N, hN⟩ := hu (u n - L) (sub_pos hlt)
  have h1 : u (N + n) - L < u n - L :=
    lt_of_le_of_lt (le_abs_self _) (hN (N + n) (Nat.le_add_right N n))
  have h2 : u n ≤ u (N + n) := mono_le hmono (Nat.le_add_left n N)
  have h3 := add_lt_add_right h1 L
  rw [Ring.sub_add_cancel, Ring.sub_add_cancel] at h3
  exact lt_irrefl _ (lt_of_le_of_lt h2 h3)

/-! ## 部分和與級數和 -/

/-- 前 `n` 項和 `u₀ + ⋯ + uₙ₋₁`。 -/
noncomputable def partialSum (u : Nat → Real) : Nat → Real
  | 0 => 0
  | n + 1 => partialSum u n + u n

/-- 級數 `Σ uₙ` 的和是 `S`：部分和收斂到 `S`。 -/
def HasSum (u : Nat → Real) (S : Real) : Prop := SeqTendsTo (partialSum u) S

/-- 級數和唯一。 -/
theorem hasSum_unique {u : Nat → Real} {S T : Real} (hS : HasSum u S) (hT : HasSum u T) :
    S = T := seq_unique hS hT

/-- 非負項 ⇒ 部分和遞增。 -/
theorem partialSum_mono {u : Nat → Real} (h : ∀ n, 0 ≤ u n) (n : Nat) :
    partialSum u n ≤ partialSum u (n + 1) :=
  le_add_of_nonneg_right (h n)

/-- 逐項相等 ⇒ 部分和相等。 -/
theorem partialSum_congr {u v : Nat → Real} (h : ∀ n, u n = v n) (n : Nat) :
    partialSum u n = partialSum v n := by
  induction n with
  | zero => rfl
  | succ n ih => show partialSum u n + u n = partialSum v n + v n; rw [ih, h n]

/-- 部分和對減法線性。 -/
theorem partialSum_sub (u v : Nat → Real) (n : Nat) :
    partialSum (fun k => u k - v k) n = partialSum u n - partialSum v n := by
  induction n with
  | zero => show (0 : Real) = 0 - 0; rw [sub_self]
  | succ n ih =>
    show partialSum (fun k => u k - v k) n + (u n - v n)
      = partialSum u n + u n - (partialSum v n + v n)
    rw [ih]; grind

/-- **非負且部分和有界 ⇒ 收斂**（單調收斂定理）。 -/
theorem hasSum_of_nonneg_bdd {u : Nat → Real} (h0 : ∀ n, 0 ≤ u n)
    (hB : ∃ B, ∀ n, partialSum u n ≤ B) : ∃ S, HasSum u S ∧ ∀ n, partialSum u n ≤ S :=
  monotone_convergence (partialSum_mono h0) hB

/-- **比較判別法**：`0 ≤ uₙ ≤ vₙ` 且 `Σ vₙ = T` ⇒ `Σ uₙ` 收斂，和 `≤ T`。 -/
theorem hasSum_of_le {u v : Nat → Real} {T : Real} (h0 : ∀ n, 0 ≤ u n)
    (hle : ∀ n, u n ≤ v n) (hv : HasSum v T) : ∃ S, HasSum u S ∧ S ≤ T := by
  have hv0 : ∀ n, 0 ≤ v n := fun n => le_trans _ _ _ (h0 n) (hle n)
  have hpart : ∀ n, partialSum u n ≤ partialSum v n := by
    intro n
    induction n with
    | zero => exact le_refl _
    | succ n ih => exact add_le_add ih (hle n)
  have hvT := le_lim_of_mono (partialSum_mono hv0) hv
  obtain ⟨S, hS, _⟩ := hasSum_of_nonneg_bdd h0 ⟨T, fun n => le_trans _ _ _ (hpart n) (hvT n)⟩
  exact ⟨S, hS, lim_le_of_le (fun n => le_trans _ _ _ (hpart n) (hvT n)) hS⟩

/-- **絕對收斂 ⇒ 收斂**：`Σ |uₙ|` 收斂 ⇒ `Σ uₙ` 收斂。
    拆成正部 `max uₙ 0` 與負部 `max (−uₙ) 0`，兩者都被 `|uₙ|` 控制。 -/
theorem hasSum_of_abs {u : Nat → Real} {T : Real}
    (habs : HasSum (fun n => LinearOrderedField.abs (u n)) T) : ∃ S, HasSum u S := by
  have hpos0 : ∀ n, 0 ≤ max (u n) 0 := fun n => le_max_right _ _
  have hneg0 : ∀ n, 0 ≤ max (-u n) 0 := fun n => le_max_right _ _
  have hposle : ∀ n, max (u n) 0 ≤ LinearOrderedField.abs (u n) :=
    fun n => max_le (le_abs_self _) (abs_nonneg _)
  have hnegle : ∀ n, max (-u n) 0 ≤ LinearOrderedField.abs (u n) :=
    fun n => max_le (neg_le_abs_self _) (abs_nonneg _)
  obtain ⟨P, hP, _⟩ := hasSum_of_le hpos0 hposle habs
  obtain ⟨Q, hQ, _⟩ := hasSum_of_le hneg0 hnegle habs
  have hsplit : ∀ n, max (u n) 0 - max (-u n) 0 = u n := fun n => by
    grind [LinearOrderedField.max]

  refine ⟨P - Q, ?_⟩
  have h := seq_add hP (seq_neg hQ)
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn => ?_⟩
  have e : partialSum u n = partialSum (fun k => max (u k) 0) n
      + -partialSum (fun k => max (-u k) 0) n := by
    rw [← sub_eq_add_neg, ← partialSum_sub]
    exact (partialSum_congr (fun k => hsplit k) n).symm
  rw [e]
  exact hN n hn

/-- **比值判別法（1/2 版）**：非負項，且從第 `N` 項起 `2·uₙ₊₁ ≤ uₙ` ⇒ 收斂。
    不變量：`Sₙ + 2uₙ` 從 `N` 起遞減，所以部分和以 `S_N + 2u_N` 為上界。 -/
theorem hasSum_of_ratio_half {u : Nat → Real} (h0 : ∀ n, 0 ≤ u n) (N : Nat)
    (hr : ∀ n, N ≤ n → u (n + 1) + u (n + 1) ≤ u n) :
    ∃ S, HasSum u S ∧ ∀ n, partialSum u n ≤ S := by
  have hinv : ∀ k, partialSum u (N + k) + (u (N + k) + u (N + k))
      ≤ partialSum u N + (u N + u N) := by
    intro k
    induction k with
    | zero => exact le_refl _
    | succ k ih =>
      have h1 := hr (N + k) (Nat.le_add_right N k)
      have e : partialSum u (N + (k + 1)) + (u (N + (k + 1)) + u (N + (k + 1)))
          = partialSum u (N + k) + u (N + k) + (u (N + k + 1) + u (N + k + 1)) := rfl
      rw [e, add_assoc]
      refine le_trans _ _ _ (add_le_add_left (add_le_add_left h1 _) _) ?_
      exact ih
  refine hasSum_of_nonneg_bdd h0 ⟨partialSum u N + (u N + u N), fun n => ?_⟩
  have hB0 : partialSum u N ≤ partialSum u N + (u N + u N) :=
    le_add_of_nonneg_right (add_nonneg (h0 N) (h0 N))
  cases Nat.le_total n N with
  | inl hn => exact le_trans _ _ _ (mono_le (partialSum_mono h0) hn) hB0
  | inr hn =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact le_trans _ _ _ (le_add_of_nonneg_right (add_nonneg (h0 _) (h0 _))) (hinv k)

/-- **比值判別法**（一般比值 `r < 1`）：非負項，且從第 `N` 項起 `uₙ₊₁ ≤ r·uₙ` ⇒ 收斂。
    令 `c = 1 − r > 0`，不變量 `c·Sₙ + uₙ` 從 `N` 起遞減，所以部分和有界。 -/
theorem hasSum_of_ratio_le {u : Nat → Real} {r : Real} (h0 : ∀ n, 0 ≤ u n) (hr1 : r < 1)
    (N : Nat) (hr : ∀ n, N ≤ n → u (n + 1) ≤ r * u n) :
    ∃ S, HasSum u S ∧ ∀ n, partialSum u n ≤ S := by
  have hc : 0 < 1 - r := sub_pos hr1
  have hinv : ∀ k, (1 - r) * partialSum u (N + k) + u (N + k)
      ≤ (1 - r) * partialSum u N + u N := by
    intro k
    induction k with
    | zero => exact le_refl _
    | succ k ih =>
      have h1 := hr (N + k) (Nat.le_add_right N k)
      have e : (1 - r) * partialSum u (N + (k + 1)) + u (N + (k + 1))
          = (1 - r) * partialSum u (N + k) + ((1 - r) * u (N + k) + u (N + k + 1)) := by
        show (1 - r) * (partialSum u (N + k) + u (N + k)) + u (N + k + 1) = _
        grind
      rw [e]; grind
  -- `c·Sₙ ≤ B` ⇒ `Sₙ ≤ B·c⁻¹`
  have hdiv : ∀ x B : Real, (1 - r) * x ≤ B → x ≤ inv (1 - r) * B := by
    intro x B h
    have h2 := mul_le_mul_left h (inv (1 - r)) (le_of_lt (inv_pos hc))
    rwa [← mul_assoc, inv_mul_cancel _ (Ne.symm hc.right), one_mul] at h2
  let B := (1 - r) * partialSum u N + u N
  refine hasSum_of_nonneg_bdd h0 ⟨inv (1 - r) * B, fun n => hdiv _ _ ?_⟩
  have hSN : (1 - r) * partialSum u N ≤ B := le_add_of_nonneg_right (h0 N)
  cases Nat.le_total n N with
  | inl hn =>
    exact le_trans _ _ _
      (mul_le_mul_left (mono_le (partialSum_mono h0) hn) _ (le_of_lt hc)) hSN
  | inr hn =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact le_trans _ _ _ (le_add_of_nonneg_right (h0 _)) (hinv k)

/-- **比值判別法（極限形式）**：正項，且 `uₙ₊₁/uₙ → L < 1` ⇒ `Σ uₙ` 收斂。
    取 `r = L + (1 − L)/2`，從某項起比值 `< r`，再用 `hasSum_of_ratio_le`。 -/
theorem ratio_test {u : Nat → Real} {L : Real} (h0 : ∀ n, 0 < u n)
    (hL : SeqTendsTo (fun n => u (n + 1) * inv (u n)) L) (hL1 : L < 1) :
    ∃ S, HasSum u S := by
  have hε : 0 < half (1 - L) := half_pos (sub_pos hL1)
  obtain ⟨N, hN⟩ := hL _ hε
  have hr1 : L + half (1 - L) < 1 := by
    have h := add_lt_add_left (half_lt_self (sub_pos hL1)) L
    rwa [add_comm L (1 - L), sub_add_cancel] at h
  obtain ⟨S, hS, _⟩ := hasSum_of_ratio_le (fun n => le_of_lt (h0 n)) hr1 N fun n hn => by
    have hlt := lt_of_abs_sub_lt_hi (hN n hn)
    have h2 := mul_le_mul_right (le_of_lt hlt) (le_of_lt (h0 n))
    rwa [mul_assoc, inv_mul_cancel _ (Ne.symm (h0 n).right), mul_one] at h2
  exact ⟨S, hS⟩

/-- **比值判別法（絕對值、極限形式）**：`aₙ ≠ 0` 且 `|aₙ₊₁|/|aₙ| → L < 1` ⇒ `Σ aₙ` 收斂（絕對收斂）。 -/
theorem ratio_test_abs {a : Nat → Real} {L : Real} (h0 : ∀ n, a n ≠ 0)
    (hL : SeqTendsTo (fun n => abs (a (n + 1)) * inv (abs (a n))) L) (hL1 : L < 1) :
    ∃ S, HasSum a S := by
  obtain ⟨T, hT⟩ := ratio_test (fun n => abs_pos_of_ne (h0 n)) hL hL1
  exact hasSum_of_abs hT

/-- **等差數列求和（Gauss）**：`2·(0 + 1 + ⋯ + n) = n(n + 1)`。 -/
theorem gauss_sum (n : Nat) :
    2 * partialSum (fun k => natCast k) (n + 1) = natCast n * (natCast n + 1) := by
  induction n with
  | zero =>
    show 2 * ((0 : Real) + natCast 0) = natCast 0 * (natCast 0 + 1)
    show 2 * ((0 : Real) + 0) = (0 : Real) * (0 + 1)
    rw [zero_add, mul_zero, zero_mul]
  | succ n ih =>
    show 2 * (partialSum (fun k => natCast k) (n + 1) + natCast (n + 1))
      = natCast (n + 1) * (natCast (n + 1) + 1)
    rw [left_distrib, ih]
    show natCast n * (natCast n + 1) + 2 * (natCast n + 1) = (natCast n + 1) * (natCast n + 1 + 1)
    rw [two_eq]; grind

/-- **奇數和**：`1 + 3 + ⋯ + (2n − 1) = n²`。 -/
theorem sum_odd (n : Nat) : partialSum (fun k => 2 * natCast k + 1) n = natCast n * natCast n := by
  induction n with
  | zero => show (0 : Real) = natCast 0 * natCast 0; exact (zero_mul _).symm
  | succ n ih =>
    show partialSum (fun k => 2 * natCast k + 1) n + (2 * natCast n + 1)
      = (natCast n + 1) * (natCast n + 1)
    rw [ih, two_eq]
    generalize natCast n = x
    grind

/-- `6 = 1 + 1 + 1 + 1 + 1 + 1`。 -/
theorem six_eq : (6 : Real) = 1 + 1 + 1 + 1 + 1 + 1 := by
  show natCast 6 = _
  show (0 : Real) + 1 + 1 + 1 + 1 + 1 + 1 = _
  rw [zero_add]

/-- 平方和的歸納步：`(x + 2)(2(x + 1) + 1) = x(2x + 1) + 6(x + 1)`。 -/
theorem sum_sq_step (x : Real) :
    (x + 1 + 1) * (2 * (x + 1) + 1) = x * (2 * x + 1) + 6 * (x + 1) := by
  rw [six_eq, two_eq]; grind

/-- **平方和**：`6·(0² + 1² + ⋯ + n²) = n(n + 1)(2n + 1)`。 -/
theorem sum_sq (n : Nat) :
    6 * partialSum (fun k => natCast k * natCast k) (n + 1)
      = natCast n * (natCast n + 1) * (2 * natCast n + 1) := by
  induction n with
  | zero =>
    show 6 * ((0 : Real) + natCast 0 * natCast 0) = natCast 0 * (natCast 0 + 1) * (2 * natCast 0 + 1)
    show 6 * ((0 : Real) + 0 * 0) = 0 * (0 + 1) * (2 * 0 + 1)
    rw [zero_mul, add_zero, mul_zero, zero_mul, zero_mul]
  | succ n ih =>
    show 6 * (partialSum (fun k => natCast k * natCast k) (n + 1) + (natCast n + 1) * (natCast n + 1))
      = (natCast n + 1) * (natCast n + 1 + 1) * (2 * (natCast n + 1) + 1)
    rw [left_distrib, ih]
    generalize natCast n = x
    rw [mul_assoc (x + 1), sum_sq_step]
    grind

/-! ## n 維 Cauchy–Schwarz -/

theorem partialSum_add (u v : Nat → Real) (n : Nat) :
    partialSum (fun k => u k + v k) n = partialSum u n + partialSum v n := by
  induction n with
  | zero => show (0 : Real) = 0 + 0; rw [add_zero]
  | succ n ih =>
    show partialSum (fun k => u k + v k) n + (u n + v n) = partialSum u n + u n + (partialSum v n + v n)
    rw [ih]; grind

theorem partialSum_const_mul (c : Real) (u : Nat → Real) (n : Nat) :
    partialSum (fun k => c * u k) n = c * partialSum u n := by
  induction n with
  | zero => show (0 : Real) = c * 0; rw [mul_zero]
  | succ n ih =>
    show partialSum (fun k => c * u k) n + c * u n = c * (partialSum u n + u n)
    rw [ih, left_distrib]

theorem partialSum_nonneg {u : Nat → Real} (h : ∀ k, 0 ≤ u k) (n : Nat) : 0 ≤ partialSum u n := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih => exact add_nonneg ih (h n)

theorem partialSum_zero (n : Nat) : partialSum (fun _ => (0 : Real)) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => show partialSum (fun _ => (0 : Real)) n + 0 = 0; rw [ih, add_zero]

/-- 非負項的和為零 ⇒ 前 `n` 項都是零。 -/
theorem eq_zero_of_partialSum_eq_zero {u : Nat → Real} (h : ∀ k, 0 ≤ u k) {n : Nat}
    (hs : partialSum u n = 0) : ∀ k, k < n → u k = 0 := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    have h2 := add_eq_zero_of_nonneg (partialSum_nonneg h n) (h n) hs
    intro k hk
    cases Nat.lt_or_ge k n with
    | inl hlt => exact ih h2.left k hlt
    | inr hge => have : k = n := by omega
                 rw [this]; exact h2.right

/-- 只有前 `n` 項相等也足以讓部分和相等。 -/
theorem partialSum_congr_lt {u v : Nat → Real} {n : Nat} (h : ∀ k, k < n → u k = v k) :
    partialSum u n = partialSum v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show partialSum u n + u n = partialSum v n + v n
    rw [ih (fun k hk => h k (by omega)), h n (Nat.lt_succ_self n)]

/-- **n 維 Cauchy–Schwarz**：`(Σ aᵢbᵢ)² ≤ (Σ aᵢ²)(Σ bᵢ²)`。
    判別式法：`Σ(aᵢt + bᵢ)² = At² + 2Bt + C ≥ 0`，取 `t = −B/A`。 -/
theorem cauchy_schwarz_sum (a b : Nat → Real) (n : Nat) :
    partialSum (fun k => a k * b k) n * partialSum (fun k => a k * b k) n
      ≤ partialSum (fun k => a k * a k) n * partialSum (fun k => b k * b k) n := by
  generalize hA : partialSum (fun k => a k * a k) n = A
  generalize hB : partialSum (fun k => a k * b k) n = B
  generalize hC : partialSum (fun k => b k * b k) n = C
  have hA0 : 0 ≤ A := by rw [← hA]; exact partialSum_nonneg (fun k => sq_nonneg (a k)) n
  have hC0 : 0 ≤ C := by rw [← hC]; exact partialSum_nonneg (fun k => sq_nonneg (b k)) n
  -- 對所有 `t`：`A t² + (t B + t B) + C ≥ 0`
  have hquad : ∀ t, 0 ≤ A * (t * t) + (t * B + t * B) + C := fun t => by
    have e : partialSum (fun k => (a k * t + b k) * (a k * t + b k)) n
        = A * (t * t) + (t * B + t * B) + C := by
      have hpt : ∀ k, (a k * t + b k) * (a k * t + b k)
          = (t * t) * (a k * a k) + ((t * (a k * b k) + t * (a k * b k)) + b k * b k) := fun k => by
        grind
      rw [← hA, ← hB, ← hC, partialSum_congr (fun k => hpt k), partialSum_add,
        partialSum_const_mul, partialSum_add, partialSum_add, partialSum_const_mul]
      grind
    rw [← e]; exact partialSum_nonneg (fun k => sq_nonneg _) n
  cases em (A = 0) with
  | inl hA00 =>
    -- `A = 0` ⇒ 每個 `aₖ = 0` ⇒ `B = 0`
    have ha : ∀ k, k < n → a k = 0 := fun k hk =>
      Field.sq_eq_zero (eq_zero_of_partialSum_eq_zero (fun j => sq_nonneg (a j))
        (by rw [hA]; exact hA00) k hk)
    have hB0 : B = 0 := by
      rw [← hB, partialSum_congr_lt (v := fun _ => 0) (fun k hk => by rw [ha k hk, zero_mul])]
      exact partialSum_zero n
    rw [hB0, hA00, mul_zero, zero_mul]; exact le_refl 0
  | inr hAne =>
    -- 取 `t = −B/A`：`0 ≤ A·(A t² + 2tB + C) = AC − B²`
    have h := mul_nonneg hA0 (hquad (-(B * inv A)))
    have hk := Field.mul_inv_cancel A hAne
    have e : A * (A * (-(B * inv A) * -(B * inv A)) + (-(B * inv A) * B + -(B * inv A) * B) + C)
        = A * C - B * B := by grind
    rw [e] at h; grind

/-! ## 交錯級數判別法 -/

/-- `(−1)²ⁿ = 1`。 -/
theorem npow_neg_one_even (n : Nat) : npow (-1 : Real) (2 * n) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, npow_succ, npow_succ, ih, one_mul,
      neg_mul, one_mul, neg_neg]

/-- `(−1)²ⁿ⁺¹ = −1`。 -/
theorem npow_neg_one_odd (n : Nat) : npow (-1 : Real) (2 * n + 1) = -1 := by
  rw [npow_succ, npow_neg_one_even, one_mul]

/-- **交錯級數判別法（Leibniz）**：`aₙ ≥ 0` 遞減且 `aₙ → 0` ⇒ `Σ (−1)ⁿ aₙ` 收斂。
    偶數項部分和遞增、奇數項部分和遞減且夾住前者，兩者收斂到同一極限。 -/
theorem alternating_series {a : Nat → Real} (h0 : ∀ n, 0 ≤ a n) (hdec : ∀ n, a (n + 1) ≤ a n)
    (hlim : SeqTendsTo a 0) : ∃ S, HasSum (fun k => npow (-1) k * a k) S := by
  let u : Nat → Real := fun k => npow (-1) k * a k
  let E : Nat → Real := fun n => partialSum u (2 * n)
  -- `S(2n + 1) = E n + a(2n)`、`S(2n + 2) = E n + a(2n) − a(2n + 1)`
  have hO : ∀ n, partialSum u (2 * n + 1) = E n + a (2 * n) := fun n => by
    show partialSum u (2 * n) + npow (-1) (2 * n) * a (2 * n) = _
    rw [npow_neg_one_even, one_mul]
  have hE : ∀ n, E (n + 1) = E n + a (2 * n) - a (2 * n + 1) := fun n => by
    show partialSum u (2 * (n + 1)) = _
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
    show partialSum u (2 * n + 1) + npow (-1) (2 * n + 1) * a (2 * n + 1) = _
    rw [hO, npow_neg_one_odd, neg_mul, one_mul]; rfl
  have hEmono : ∀ n, E n ≤ E (n + 1) := fun n => by rw [hE]; have := hdec (2 * n); grind
  -- 上界：`E n ≤ E n + a(2n) = S(2n + 1) ≤ S(1) = a 0`
  have hObound : ∀ n, E n + a (2 * n) ≤ a 0 := by
    intro n
    induction n with
    | zero => show (0 : Real) + a 0 ≤ a 0; rw [zero_add]; exact le_refl _
    | succ n ih =>
      refine le_trans _ _ _ ?_ ih
      rw [hE, show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
      have := hdec (2 * n + 1)
      grind
  obtain ⟨L, hL, _⟩ := monotone_convergence hEmono
    ⟨a 0, fun n => le_trans _ _ _ (le_add_of_nonneg_right (h0 (2 * n))) (hObound n)⟩
  -- `a(2n) → 0`
  have ha2 : SeqTendsTo (fun n => a (2 * n)) 0 := fun ε hε => by
    obtain ⟨N, hN⟩ := hlim ε hε
    exact ⟨N, fun n hn => hN (2 * n) (by omega)⟩
  have hOlim : SeqTendsTo (fun n => E n + a (2 * n)) (L + 0) := seq_add hL ha2
  rw [add_zero] at hOlim
  refine ⟨L, fun ε hε => ?_⟩
  obtain ⟨N1, h1⟩ := hL ε hε
  obtain ⟨N2, h2⟩ := hOlim ε hε
  refine ⟨2 * (N1 + N2), fun m hm => ?_⟩
  cases Nat.mod_two_eq_zero_or_one m with
  | inl he =>
    obtain ⟨q, rfl⟩ : ∃ q, m = 2 * q := ⟨m / 2, by omega⟩
    exact h1 q (by omega)
  | inr ho =>
    obtain ⟨q, rfl⟩ : ∃ q, m = 2 * q + 1 := ⟨m / 2, by omega⟩
    show abs (partialSum u (2 * q + 1) - L) < ε
    rw [hO]; exact h2 q (by omega)

/-! ## 指數函數 `exp` -/

/-- `exp` 的第 `n` 項 `xⁿ/n!`（遞迴：`t₀ = 1`，`tₙ₊₁ = tₙ · x/(n+1)`）。 -/
noncomputable def expTerm (x : Real) : Nat → Real
  | 0 => 1
  | n + 1 => expTerm x n * x * inv (natCast n + 1)

theorem natCast_succ_pos (n : Nat) : (0 : Real) < natCast n + 1 := by
  have := natCast_nonneg n; grind

/-- `x ≥ 0` ⇒ 每項非負。 -/
theorem expTerm_nonneg {x : Real} (hx : 0 ≤ x) (n : Nat) : 0 ≤ expTerm x n := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih =>
    exact mul_nonneg (mul_nonneg ih hx) (le_of_lt (inv_pos (natCast_succ_pos n)))

/-- `|xⁿ/n!| = |x|ⁿ/n!`。 -/
theorem abs_expTerm (x : Real) (n : Nat) :
    LinearOrderedField.abs (expTerm x n) = expTerm (LinearOrderedField.abs x) n := by
  induction n with
  | zero => exact abs_of_nonneg zero_le_one
  | succ n ih =>
    show LinearOrderedField.abs (expTerm x n * x * inv (natCast n + 1))
      = expTerm (LinearOrderedField.abs x) n * LinearOrderedField.abs x * inv (natCast n + 1)
    rw [LinearOrderedField.abs_mul, LinearOrderedField.abs_mul, ih,
      abs_of_nonneg (le_of_lt (inv_pos (natCast_succ_pos n)))]

/-- 比值條件：`y ≥ 0` 時，從某項起 `2·tₙ₊₁ ≤ tₙ`。 -/
theorem expTerm_ratio {y : Real} (hy : 0 ≤ y) :
    ∃ N, ∀ n, N ≤ n → expTerm y (n + 1) + expTerm y (n + 1) ≤ expTerm y n := by
  obtain ⟨N, hN⟩ := archimedean (y + y)
  refine ⟨N, fun n hn => ?_⟩
  have hpos := natCast_succ_pos n
  have hle : y + y ≤ natCast n + 1 :=
    le_of_lt (lt_trans (lt_of_lt_of_le hN (natCast_le_natCast hn)) (lt_add_one _))
  have hq : (y + y) * inv (natCast n + 1) ≤ 1 := by
    have h := mul_le_mul_right hle (le_of_lt (inv_pos hpos))
    rwa [Field.mul_inv_cancel _ (Ne.symm hpos.right)] at h
  have e : expTerm y (n + 1) + expTerm y (n + 1)
      = expTerm y n * ((y + y) * inv (natCast n + 1)) := by
    show expTerm y n * y * inv (natCast n + 1) + expTerm y n * y * inv (natCast n + 1) = _
    grind
  rw [e]
  have h := mul_le_mul_left hq (expTerm y n) (expTerm_nonneg hy n)
  rwa [mul_one] at h

/-- **指數級數收斂**（對所有實數 `x`）：比值判別法＋絕對收斂。 -/
theorem exp_summable (x : Real) : ∃ S, HasSum (expTerm x) S := by
  have hy := abs_nonneg x
  obtain ⟨N, hN⟩ := expTerm_ratio hy
  obtain ⟨T, hT, _⟩ := hasSum_of_ratio_half (expTerm_nonneg hy) N hN
  have habs : HasSum (fun n => LinearOrderedField.abs (expTerm x n)) T := by
    have e : (fun n => LinearOrderedField.abs (expTerm x n)) = expTerm (LinearOrderedField.abs x) :=
      funext (abs_expTerm x)
    rw [e]; exact hT
  exact hasSum_of_abs habs

/-- **指數函數** `exp x = Σ xⁿ/n!`。 -/
noncomputable def exp (x : Real) : Real := Classical.choose (exp_summable x)

theorem hasSum_exp (x : Real) : HasSum (expTerm x) (exp x) :=
  Classical.choose_spec (exp_summable x)

/-- **`exp 0 = 1`**：除第一項外都是 0。 -/
theorem exp_zero : exp 0 = 1 := by
  have hps : ∀ n, partialSum (expTerm 0) (n + 1) = 1 := by
    intro n
    induction n with
    | zero => show (0 : Real) + 1 = 1; exact zero_add 1
    | succ n ih =>
      show partialSum (expTerm 0) (n + 1) + expTerm 0 n * 0 * inv (natCast n + 1) = 1
      rw [ih, mul_zero, zero_mul, add_zero]
  have h1 : HasSum (expTerm 0) 1 := by
    intro ε hε
    refine ⟨1, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm, hps k]
    exact abs_sub_self_lt hε
  exact hasSum_unique (hasSum_exp 0) h1

/-- 前兩項：`1 + x`。 -/
theorem partialSum_expTerm_two (x : Real) : partialSum (expTerm x) 2 = 1 + x := by
  show (0 : Real) + 1 + 1 * x * inv (natCast 0 + 1) = 1 + x
  rw [zero_add, one_mul]
  show 1 + x * inv ((0 : Real) + 1) = 1 + x
  rw [zero_add, LinearOrderedField.inv_one, mul_one]

/-- **`x ≥ 0` ⇒ `1 + x ≤ exp x`**。 -/
theorem one_add_le_exp {x : Real} (hx : 0 ≤ x) : 1 + x ≤ exp x := by
  rw [← partialSum_expTerm_two]
  exact le_lim_of_mono (partialSum_mono (expTerm_nonneg hx)) (hasSum_exp x) 2

/-- `x ≥ 0` ⇒ `exp x ≥ 1 > 0`。 -/
theorem one_le_exp {x : Real} (hx : 0 ≤ x) : 1 ≤ exp x :=
  le_trans _ _ _ (le_add_of_nonneg_right hx) (one_add_le_exp hx)

/-! ## 幾何級數與調和級數 -/

/-- `|xⁿ| = |x|ⁿ`。 -/
theorem abs_npow (x : Real) (n : Nat) :
    LinearOrderedField.abs (npow x n) = npow (LinearOrderedField.abs x) n := by
  induction n with
  | zero => show LinearOrderedField.abs (One.one : Real) = One.one; exact abs_of_nonneg zero_le_one
  | succ n ih => rw [npow_succ, npow_succ, LinearOrderedField.abs_mul, ih]

/-- `0 ≤ s < 1` ⇒ `sⁿ → 0`：遞減有界收斂到 `L`，且 `L = s·L`，所以 `L = 0`。 -/
theorem npow_tendsto_zero {s : Real} (h0 : 0 ≤ s) (h1 : s < 1) :
    SeqTendsTo (fun n => npow s n) 0 := by
  have hanti : ∀ n, npow s (n + 1) ≤ npow s n := fun n => by
    rw [npow_succ]
    have := mul_le_mul_left (le_of_lt h1) (npow s n) (npow_nonneg h0 n)
    rwa [mul_one] at this
  obtain ⟨L, hL, _⟩ := antitone_convergence hanti ⟨0, npow_nonneg h0⟩
  have hshift : (fun n => npow s (n + 1)) = (fun n => s * npow s n) := by
    funext n; rw [npow_succ, mul_comm]
  have h2 := seq_shift hL
  rw [hshift] at h2
  have hLs : L = s * L := seq_unique h2 (seq_const_mul s hL)
  have hprod : L * (1 - s) = 0 := by
    have e : L * (1 - s) = L - s * L := by grind
    rw [e, ← hLs, sub_self]
  cases Field.mul_eq_zero _ _ hprod with
  | inl h => rw [h] at hL; exact hL
  | inr h => exact absurd (sub_eq_zero h) (Ne.symm h1.right)

/-- 有限幾何和：`(Σ_{k<n} rᵏ)·(1 − r) = 1 − rⁿ`。 -/
theorem partialSum_geom (r : Real) (n : Nat) :
    partialSum (fun k => npow r k) n * (1 - r) = 1 - npow r n := by
  induction n with
  | zero => show (0 : Real) * (1 - r) = 1 - One.one; rw [zero_mul]; exact (sub_self 1).symm
  | succ n ih =>
    show (partialSum (fun k => npow r k) n + npow r n) * (1 - r) = 1 - npow r (n + 1)
    rw [right_distrib, ih, npow_succ]
    grind

/-- **幾何級數**：`|r| < 1` ⇒ `Σ rⁿ = 1/(1 − r)`。 -/
theorem hasSum_geom {r : Real} (hr : LinearOrderedField.abs r < 1) :
    HasSum (fun k => npow r k) (Field.inv (1 - r)) := by
  have hr1 : r < 1 := lt_of_le_of_lt (le_abs_self r) hr
  have hne : 1 - r ≠ 0 := Ne.symm (sub_pos hr1).right
  -- `rⁿ → 0`
  have hz : SeqTendsTo (fun n => npow r n) 0 := by
    intro ε hε
    obtain ⟨N, hN⟩ := npow_tendsto_zero (abs_nonneg r) hr ε hε
    refine ⟨N, fun n hn => ?_⟩
    have h := hN n hn
    show LinearOrderedField.abs (npow r n - 0) < ε
    rw [sub_zero, abs_npow]
    rwa [sub_zero, abs_of_nonneg (npow_nonneg (abs_nonneg r) n)] at h
  have hlim := seq_const_mul (Field.inv (1 - r)) (seq_add (seq_const 1) (seq_neg hz))
  have hfun : (fun n => Field.inv (1 - r) * (1 + -npow r n)) = partialSum (fun k => npow r k) := by
    funext n
    have h := partialSum_geom r n
    have e : partialSum (fun k => npow r k) n
        = partialSum (fun k => npow r k) n * (1 - r) * Field.inv (1 - r) := by
      rw [mul_assoc, Field.mul_inv_cancel _ hne, mul_one]
    rw [e, h, mul_comm]; rfl
  rw [hfun, neg_zero, add_zero, mul_one] at hlim
  exact hlim

/-- 部分和拆段：`S(n + m) = S(n) + Σ_{i<m} u(n + i)`。 -/
theorem partialSum_split (u : Nat → Real) (n m : Nat) :
    partialSum u (n + m) = partialSum u n + partialSum (fun i => u (n + i)) m := by
  induction m with
  | zero => show partialSum u n = partialSum u n + 0; rw [add_zero]
  | succ m ih =>
    show partialSum u (n + m) + u (n + m) = partialSum u n + (partialSum (fun i => u (n + i)) m + u (n + m))
    rw [ih, add_assoc]

/-- 每項 `≥ c` ⇒ 前 `m` 項和 `≥ m·c`。 -/
theorem le_partialSum {u : Nat → Real} {c : Real} {m : Nat} (h : ∀ i, i < m → c ≤ u i) :
    natCast m * c ≤ partialSum u m := by
  induction m with
  | zero => show (0 : Real) * c ≤ 0; rw [zero_mul]; exact le_refl 0
  | succ m ih =>
    show (natCast m + 1) * c ≤ partialSum u m + u m
    rw [right_distrib, one_mul]
    exact add_le_add (ih fun i hi => h i (by omega)) (h m (Nat.lt_succ_self m))

/-- 調和級數的項 `1/(k + 1)`。 -/
noncomputable def harm (k : Nat) : Real := Field.inv (natCast k + 1)

/-- `H(2n) ≥ H(n) + 1/2`（`n ≥ 1`）：後半段的 `n` 項都 `≥ 1/(2n)`。 -/
theorem harm_double {n : Nat} (hn : 1 ≤ n) :
    partialSum harm n + Field.inv (1 + 1) ≤ partialSum harm (n + n) := by
  rw [partialSum_split]
  refine add_le_add_left ?_ _
  have hpos : (0 : Real) < natCast n := natCast_pos n hn
  have h2n : (0 : Real) < natCast n + natCast n := add_pos hpos hpos
  have hlow : ∀ i, i < n → Field.inv (natCast n + natCast n) ≤ harm (n + i) := fun i hi => by
    refine inv_le_inv (natCast_succ_pos (n + i)) ?_
    have := natCast_le_natCast (show n + i + 1 ≤ n + n by omega)
    rwa [natCast_add n n] at this
  refine le_trans _ _ _ ?_ (le_partialSum hlow)
  have e : natCast n * Field.inv (natCast n + natCast n) = Field.inv (1 + 1) := by
    have h := Field.div_eq_div_of_mul_eq (Ne.symm h2n.right) (Ne.symm one_add_one_pos.right)
      (show natCast n * (1 + 1) = (1 : Real) * (natCast n + natCast n) by grind)
    rw [div_eq_mul_inv, div_eq_mul_inv, one_mul] at h
    exact h
  rw [e]; exact le_refl _

/-- `H(2ᵏ) ≥ 1 + k/2`。 -/
theorem harm_pow_two (k : Nat) :
    1 + natCast k * Field.inv (1 + 1) ≤ partialSum harm (2 ^ k) := by
  induction k with
  | zero =>
    show 1 + (0 : Real) * Field.inv (1 + 1) ≤ 0 + Field.inv ((0 : Real) + 1)
    rw [zero_mul, add_zero, zero_add, zero_add, LinearOrderedField.inv_one]; exact le_refl _
  | succ k ih =>
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    rw [h2]
    refine le_trans _ _ _ ?_ (harm_double (Nat.one_le_two_pow))
    show 1 + (natCast k + 1) * Field.inv (1 + 1) ≤ _
    rw [right_distrib, one_mul, ← add_assoc]
    exact add_le_add_right ih _

/-- **調和級數發散**：`Σ 1/(k + 1)` 不收斂。 -/
theorem harmonic_diverges : ¬ ∃ S, HasSum harm S := by
  intro ⟨S, hS⟩
  have h0 : ∀ k, 0 ≤ harm k := fun k => le_of_lt (inv_pos (natCast_succ_pos k))
  have hbd := le_lim_of_mono (partialSum_mono h0) hS
  obtain ⟨k, hk⟩ := archimedean (S + S)
  have hc : (0 : Real) < Field.inv (1 + 1) := inv_pos one_add_one_pos
  have h1 : S < natCast k * Field.inv (1 + 1) := by
    have h := mul_lt_mul_right hk hc
    have e : (S + S) * Field.inv (1 + 1) = S := by
      have : (S + S) * Field.inv (1 + 1) = S * ((1 + 1) * Field.inv (1 + 1)) := by grind
      rw [this, Field.mul_inv_cancel _ (Ne.symm one_add_one_pos.right), mul_one]
    rwa [e] at h
  have h2 := lt_of_lt_of_le h1 (le_trans _ _ _ (le_add_of_nonneg_left zero_le_one) (harm_pow_two k))
  exact lt_irrefl S (lt_of_lt_of_le h2 (hbd (2 ^ k)))

end Series

end Minilib
