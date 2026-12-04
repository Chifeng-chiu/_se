/-
# Minilib.EIrrational

**`e` 是無理數**。**本層零公理**（用到完備性），依賴 `Series` 與 `NumberTheory`。

- `n! · (1/n!) = 1`（`fact_mul_expTerm`）；`N! · Σ_{k ≤ N} 1/k!` 是自然數（`fact_mul_partialSum`）。
- **尾項估計**：`0 < e − Σ_{k ≤ N} 1/k! ≤ 2/(N + 1)!`（相鄰項的比 `≤ 1/2`，`tail_le`）。
- **`e` 是無理數**（`e_irrational`）：若 `e = p/q`，取 `N = q + 2`，則 `N!·e` 與 `N!·Σ_{k≤N} 1/k!` 都是自然數，
  差卻落在 `(0, 2/(N + 1)] ⊂ (0, 1)`，矛盾。
-/

import Minilib.Series
import Minilib.NumberTheory

set_option autoImplicit false

namespace Minilib

namespace Series

open LinearOrderedField Ring CommRing Field Real RealAnalysis NumberTheory

/-- `e = exp 1`。 -/
noncomputable def e : Real := exp 1

theorem fact_succ' (n : Nat) : fact (n + 1) = (n + 1) * fact n := rfl

theorem fact_dvd_fact {a : Nat} : ∀ b, a ≤ b → fact a ∣ fact b
  | 0, h => by rw [Nat.le_zero.mp h]; exact Nat.dvd_refl _
  | b + 1, h => by
    rcases Nat.lt_or_ge a (b + 1) with hl | hg
    · exact Nat.dvd_trans (fact_dvd_fact b (by omega)) ⟨b + 1, by rw [fact_succ']; exact Nat.mul_comm _ _⟩
    · rw [show a = b + 1 by omega]; exact Nat.dvd_refl _

/-- `n! · (1/n!) = 1`。 -/
theorem fact_mul_expTerm : ∀ n : Nat, natCast (fact n) * expTerm 1 n = 1
  | 0 => by show natCast 1 * (1 : Real) = 1; rw [natCast_one]; grind
  | n + 1 => by
    have ih := fact_mul_expTerm n
    have hk := Field.mul_inv_cancel _ (Ne.symm (natCast_succ_pos n).right)
    rw [fact_succ', natCast_mul, show natCast (n + 1) = natCast n + 1 from rfl]
    show (natCast n + 1) * natCast (fact n) * (expTerm 1 n * 1 * inv (natCast n + 1)) = 1
    grind

/-- `N! · Σ_{k < n} 1/k!`（`n ≤ N + 1`）是自然數。 -/
theorem fact_mul_partialSum (N : Nat) : ∀ n, n ≤ N + 1 →
    ∃ m : Nat, natCast (fact N) * partialSum (expTerm 1) n = natCast m
  | 0, _ => ⟨0, by show _ * (0 : Real) = 0; grind⟩
  | n + 1, h => by
    obtain ⟨m, hm⟩ := fact_mul_partialSum N n (by omega)
    obtain ⟨c, hc⟩ := fact_dvd_fact N (show n ≤ N by omega)
    refine ⟨m + c, ?_⟩
    have := fact_mul_expTerm n
    show natCast (fact N) * (partialSum (expTerm 1) n + expTerm 1 n) = _
    rw [natCast_add, ← hm, hc, natCast_mul]
    grind

theorem expTerm_one_pos : ∀ n : Nat, 0 < expTerm 1 n
  | 0 => zero_lt_one
  | n + 1 => by
    show 0 < expTerm 1 n * 1 * inv (natCast n + 1)
    exact mul_pos (by grind [expTerm_one_pos n]) (inv_pos (natCast_succ_pos n))

/-- 相鄰項的比 `≤ 1/2`（`k ≥ 1`）：`2·t_{k+1} ≤ t_k`。 -/
theorem two_mul_expTerm_le {k : Nat} (hk : 1 ≤ k) : 2 * expTerm 1 (k + 1) ≤ expTerm 1 k := by
  have hpos := expTerm_one_pos k
  have hc : (2 : Real) ≤ natCast k + 1 := by
    have := natCast_le_natCast hk; rw [natCast_one] at this; grind
  have hi := Field.mul_inv_cancel _ (Ne.symm (natCast_succ_pos k).right)
  have h1 := mul_le_mul_right hc (le_of_lt (inv_pos (natCast_succ_pos k)))
  have h2 := mul_le_mul_left h1 (expTerm 1 k) (le_of_lt hpos)
  show 2 * (expTerm 1 k * 1 * inv (natCast k + 1)) ≤ expTerm 1 k
  grind

/-- 尾項的部分和 `≤ 2 t_{K}`（`K ≥ 1`）。 -/
theorem tail_partialSum_le {K : Nat} (hK : 1 ≤ K) : ∀ m,
    partialSum (fun i => expTerm 1 (K + i)) m + 2 * expTerm 1 (K + m) ≤ 2 * expTerm 1 K
  | 0 => by show (0 : Real) + 2 * expTerm 1 (K + 0) ≤ _; grind
  | m + 1 => by
    have ih := tail_partialSum_le hK m
    have := two_mul_expTerm_le (k := K + m) (by omega)
    show partialSum _ m + expTerm 1 (K + m) + 2 * expTerm 1 (K + m + 1) ≤ _
    grind

/-- **尾項估計**：`t_{N+1} ≤ e − Σ_{k ≤ N} 1/k! ≤ 2 t_{N+1}`。 -/
theorem tail_bounds (N : Nat) :
    expTerm 1 (N + 1) ≤ e - partialSum (expTerm 1) (N + 1) ∧
    e - partialSum (expTerm 1) (N + 1) ≤ 2 * expTerm 1 (N + 1) := by
  have hs := hasSum_exp 1
  have h0 : ∀ n, 0 ≤ expTerm 1 n := fun n => le_of_lt (expTerm_one_pos n)
  constructor
  · have := le_lim_of_mono (partialSum_mono h0) hs (N + 2)
    show _ ≤ exp 1 - _
    have e2 : partialSum (expTerm 1) (N + 2) = partialSum (expTerm 1) (N + 1) + expTerm 1 (N + 1) := rfl
    grind
  · -- 沿 `N + 1 + m` 取極限
    have hshift : SeqTendsTo (fun m => partialSum (expTerm 1) (N + 1 + m)) (exp 1) := fun ε hε => by
      obtain ⟨M, hM⟩ := hs ε hε
      exact ⟨M, fun n hn => hM (N + 1 + n) (by omega)⟩
    have := lim_le_of_le (T := partialSum (expTerm 1) (N + 1) + 2 * expTerm 1 (N + 1)) (fun m => by
      rw [partialSum_split]
      have := tail_partialSum_le (K := N + 1) (by omega) m
      have := h0 (N + 1 + m)
      grind) hshift
    show exp 1 - _ ≤ _; grind

/-- 兩個自然數的差不可能落在 `(0, 1)`。 -/
theorem natCast_sub_not_mem (a b : Nat) (h0 : natCast b < natCast a) (h1 : natCast a - natCast b < (1 : Real)) :
    False := by
  rcases Nat.lt_or_ge b a with h | h
  · have := natCast_le_natCast (show b + 1 ≤ a from h)
    rw [natCast_add, natCast_one] at this; grind
  · have := natCast_le_natCast h; grind

/-- **`e` 是無理數**：對任何自然數 `p`、`q ≥ 1`，`q·e ≠ p`。 -/
theorem e_irrational (p q : Nat) (hq : 0 < q) : natCast q * e ≠ natCast p := by
  intro he
  obtain ⟨N, hN⟩ : ∃ N, N = q + 2 := ⟨_, rfl⟩
  -- `N!·e = (N!/q)·p` 是自然數
  obtain ⟨c, hc⟩ := (show q ∣ fact N from Nat.dvd_trans (dvd_fact hq (by omega)) (Nat.dvd_refl _))
  have hA : natCast (fact N) * e = natCast (c * p) := by
    rw [hc, natCast_mul, natCast_mul, ← he]; grind
  obtain ⟨m, hm⟩ := fact_mul_partialSum N (N + 1) (Nat.le_refl _)
  obtain ⟨hlo, hhi⟩ := tail_bounds N
  have hf := fact_mul_expTerm (N + 1)
  have hfpos : (0 : Real) < natCast (fact N) := natCast_pos _ (fact_pos N)
  have hlo' := mul_lt_mul_left (lt_of_lt_of_le (expTerm_one_pos (N + 1)) hlo) hfpos
  have hhi' := mul_le_mul_left hhi (natCast (fact N)) (le_of_lt hfpos)
  -- `N!·2 t_{N+1} = 2/(N + 1) < 1`
  have hsmall : natCast (fact N) * (2 * expTerm 1 (N + 1)) < 1 := by
    rw [fact_succ', natCast_mul, show natCast (N + 1) = natCast N + 1 from rfl] at hf
    have hN2 : (2 : Real) ≤ natCast N := by
      have := natCast_le_natCast (show 2 ≤ N by omega)
      rw [show natCast 2 = (2 : Real) from rfl] at this; exact this
    have hx := expTerm_one_pos (N + 1)
    have h3 := mul_le_mul_right (show (3 : Real) ≤ natCast N + 1 by grind) (le_of_lt (mul_pos hfpos hx))
    grind
  exact natCast_sub_not_mem (c * p) m (by grind) (by grind)

end Series

end Minilib
