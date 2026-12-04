/-
# Minilib.BinomLog

**二項機率的對數分解**（局部極限定理用）。**本層零公理**，依賴 `Stirling`、`BernoulliProc`。

- **`choose_mul_fact`**：`C(n, k)·k!·(n − k)! = n!`（`k ≤ n`）。
- `log_npow`：`log(xᵏ) = k log x`（`x > 0`）。
- **`two_log_binom`**：`2 log(C(n,k) pᵏ qⁿ⁻ᵏ) = Dₙ − D_k − D_{n−k} + (2n+1) log n − (2k+1) log k
  − (2(n−k)+1) log(n−k) + 2k log p + 2(n−k) log q`（`D_m = 2 log m! − (2m+1) log m + 2m`）。
-/

import Minilib.Stirling
import Minilib.BernoulliProc
import Minilib.ExpPowBound

set_option autoImplicit false

namespace Minilib

namespace Log

open LinearOrderedField Ring CommRing Field Real RealAnalysis Series Exp

/-- **`C(n, k)·k!·(n − k)! = n!`**。 -/
theorem choose_mul_fact : ∀ n k, k ≤ n →
    Binomial.choose n k * NumberTheory.fact k * NumberTheory.fact (n - k) = NumberTheory.fact n
  | n, 0, _ => by rw [Binomial.choose_zero_right, Nat.sub_zero]; show 1 * 1 * _ = _; omega
  | 0, _ + 1, h => absurd h (by omega)
  | n + 1, k + 1, h => by
    rw [Binomial.choose_succ_succ, show n + 1 - (k + 1) = n - k by omega]
    have h1 := choose_mul_fact n k (by omega)
    show (Binomial.choose n k + Binomial.choose n (k + 1)) * ((k + 1) * NumberTheory.fact k) * NumberTheory.fact (n - k)
      = (n + 1) * NumberTheory.fact n
    rcases Nat.lt_or_ge k n with hk | hk
    · have h2 := choose_mul_fact n (k + 1) (by omega)
      have e : NumberTheory.fact (n - k) = (n - k) * NumberTheory.fact (n - (k + 1)) := by
        rw [show n - k = (n - (k + 1)) + 1 by omega]; rfl
      rw [e] at h1 ⊢
      have e2 : NumberTheory.fact (k + 1) = (k + 1) * NumberTheory.fact k := rfl
      rw [e2] at h2
      generalize NumberTheory.fact k = a at *
      generalize NumberTheory.fact (n - (k + 1)) = b at *
      generalize NumberTheory.fact n = c at *
      generalize Binomial.choose n k = x at *
      generalize Binomial.choose n (k + 1) = y at *
      obtain ⟨d, rfl⟩ : ∃ d, n = k + 1 + d := ⟨n - (k + 1), by omega⟩
      rw [show k + 1 + d - k = d + 1 by omega] at *
      grind
    · obtain rfl : k = n := by omega
      rw [Binomial.choose_eq_zero_of_lt (Nat.lt_succ_self k), Nat.sub_self, Binomial.choose_self]
      show (1 + 0) * ((k + 1) * NumberTheory.fact k) * 1 = (k + 1) * NumberTheory.fact k
      simp

theorem log_npow {x : Real} (hx : 0 < x) (k : Nat) : log (npow x k) = natCast k * log x := by
  have := npow_exp (log x) k
  rw [exp_log hx] at this
  rw [this, log_exp]

/-- `2 log m! = Dm m + (2m + 1) log m − 2m`。 -/
theorem two_log_fact (m : Nat) :
    (1 + 1) * log (natCast (NumberTheory.fact m)) = Dm m + (natCast m + natCast m + 1) * log (natCast m)
      - (natCast m + natCast m) := by
  unfold Dm; grind

/-- **二項機率的對數分解**。 -/
theorem two_log_binom {n k : Nat} (hk : k ≤ n) {p : Real} (hp : 0 < p) (hq : 0 < 1 - p) :
    (1 + 1) * log (natCast (Binomial.choose n k) * npow p k * npow (1 - p) (n - k))
      = Dm n - Dm k - Dm (n - k) + (natCast n + natCast n + 1) * log (natCast n)
        - (natCast k + natCast k + 1) * log (natCast k)
        - (natCast (n - k) + natCast (n - k) + 1) * log (natCast (n - k))
        + (1 + 1) * (natCast k * log p) + (1 + 1) * (natCast (n - k) * log (1 - p)) := by
  have hc := choose_mul_fact n k hk
  have fk := fact_pos_real k; have fnk := fact_pos_real (n - k); have fn := fact_pos_real n
  have hC : (0 : Real) < natCast (Binomial.choose n k) := by
    refine natCast_pos _ (Nat.pos_of_ne_zero fun e => ?_)
    rw [e] at hc; have := NumberTheory.fact_pos n; simp at hc; omega
  have hcR : natCast (Binomial.choose n k) * natCast (NumberTheory.fact k) * natCast (NumberTheory.fact (n - k))
      = natCast (NumberTheory.fact n) := by rw [← natCast_mul, ← natCast_mul, hc]
  have hlogC : log (natCast (Binomial.choose n k)) = log (natCast (NumberTheory.fact n))
      - log (natCast (NumberTheory.fact k)) - log (natCast (NumberTheory.fact (n - k))) := by
    rw [← hcR, log_mul (mul_pos hC fk) fnk, log_mul hC fk]; grind
  have hpk := npow_pos' hp k; have hqk := npow_pos' hq (n - k)
  rw [log_mul (mul_pos hC hpk) hqk, log_mul hC hpk, hlogC, log_npow hp, log_npow hq]
  have a := two_log_fact n; have b := two_log_fact k; have c := two_log_fact (n - k)
  have e : natCast n = natCast k + natCast (n - k) := by rw [← natCast_add]; congr 1; omega
  grind
where
  npow_pos' {t : Real} (ht : 0 < t) : ∀ n : Nat, 0 < npow t n
    | 0 => zero_lt_one
    | n + 1 => mul_pos (npow_pos' ht n) ht

end Log

end Minilib
