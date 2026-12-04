/-
# Minilib.StrongLLN

**強大數法則**（Bernoulli 試驗）：存在零測集 `N`，使得 `x ∉ N` 時 **`Sₙ(x)/n → p`**。
**本層零公理**（用到完備性），依賴 `BernoulliMarkov`、`BorelCantelli`、`InvSquares`、`LebesgueMeasure`。

- `Bad j n = {|S_{n+1} − (n+1)p| ≥ (n+1)/(j+1)}`；四階 Markov 給 `P(Bad j n) ≤ 3(j+1)⁴/(n+1)²`。
- `Σₙ 1/(n+1)²` 收斂 ⇒ `Σₙ P(Bad j n)` 收斂 ⇒ **Borel–Cantelli**：`P(limsupₙ Bad j n) = 0`。
- `N = ⋃ⱼ limsupₙ Bad j n` 仍是零測集；`x ∉ N` 時對每個 `j`，`|Sₙ/n − p| < 1/(j+1)` 最終成立。
-/

import Minilib.BernoulliMarkov
import Minilib.BorelCantelli
import Minilib.InvSquares
import Minilib.LebesgueMeasure

set_option autoImplicit false

namespace Minilib

namespace MeasureTheory

open Set LinearOrderedField Ring CommRing Field Real Series

variable {α : Type}

namespace BernoulliProc

variable {M : SigmaAlgebra α} {m : FiniteMeasure M} (B : BernoulliProc m)

/-- 壞事件 `{|S_{n+1} − (n+1)p| ≥ (n+1)/(j+1)}`。 -/
def Bad (j n : Nat) : Set α :=
  B.Ev (n + 1) fun k => (natCast n + 1) * inv (natCast j + 1) ≤ LinearOrderedField.abs (B.dev (n + 1) k)

/-- `P(Bad j n) ≤ 3(j+1)⁴/(n+1)²`。 -/
theorem prob_Bad_le (j n : Nat) :
    m.μ (B.Bad j n) ≤ 3 * ((natCast j + 1) * (natCast j + 1) * (natCast j + 1) * (natCast j + 1)) * invSq n := by
  obtain ⟨J, hJ⟩ : ∃ J, J = natCast j + 1 := ⟨_, rfl⟩
  obtain ⟨μb, hμ⟩ : ∃ μb, μb = m.μ (B.Bad j n) := ⟨_, rfl⟩
  have hJ0 : 0 < J := by rw [hJ]; exact natCast_succ_pos j
  have hm0 : (0 : Real) < natCast n + 1 := natCast_succ_pos n
  obtain ⟨M', hM⟩ : ∃ M', M' = natCast n + 1 := ⟨_, rfl⟩
  rw [← hM] at hm0
  have iJ : J * inv J = 1 := mul_inv_cancel J (fun e => hJ0.2 e.symm)
  have iM : M' * inv M' = 1 := mul_inv_cancel M' (fun e => hm0.2 e.symm)
  have ht : 0 ≤ M' * inv J := le_of_lt (mul_pos hm0 (inv_pos hJ0))
  have h := B.markov4 (n + 1) ht
  have e1 : natCast (n + 1) = M' := by rw [hM]; rfl
  rw [e1] at h
  have e2 : B.Ev (n + 1) (fun k => M' * inv J ≤ LinearOrderedField.abs (B.dev (n + 1) k)) = B.Bad j n := by
    unfold Bad; rw [← hJ, ← hM]
  rw [e2, ← hμ] at h
  -- 兩邊乘上 `(M⁻¹ J)⁴ ≥ 0`
  have hk : 0 ≤ inv M' * J * (inv M' * J) * (inv M' * J) * (inv M' * J) := by
    have := mul_nonneg (le_of_lt (inv_pos hm0)) (le_of_lt hJ0)
    exact mul_nonneg (mul_nonneg (mul_nonneg this this) this) this
  have h2 := mul_le_mul_right h hk
  have eL : M' * inv J * (M' * inv J) * (M' * inv J) * (M' * inv J) * μb
      * (inv M' * J * (inv M' * J) * (inv M' * J) * (inv M' * J))
      = (M' * inv M') * (M' * inv M') * (M' * inv M') * (M' * inv M')
        * ((J * inv J) * (J * inv J) * (J * inv J) * (J * inv J)) * μb := by grind
  have eR : 3 * (M' * M') * (inv M' * J * (inv M' * J) * (inv M' * J) * (inv M' * J))
      = 3 * (J * J * J * J) * ((M' * inv M') * (M' * inv M') * (inv M' * inv M')) := by grind
  rw [eL, eR, iM, iJ] at h2
  have e3 : invSq n = inv M' * inv M' := by unfold invSq; rw [hM]
  rw [← hJ, e3, ← hμ]; grind

/-- 對固定的 `j`，`Σₙ P(Bad j n)` 收斂。 -/
theorem bad_summable (j : Nat) : ∃ S, HasSum (fun n => m.μ (B.Bad j n)) S := by
  obtain ⟨L, hL, _⟩ := invSq_summable
  have hc0 : 0 ≤ 3 * ((natCast j + 1) * (natCast j + 1) * (natCast j + 1) * (natCast j + 1) : Real) := by
    have := le_of_lt (natCast_succ_pos j)
    exact mul_nonneg (by grind) (mul_nonneg (mul_nonneg (mul_nonneg this this) this) this)
  obtain ⟨S, hS, _⟩ := exists_hasSum_le (u := fun n => m.μ (B.Bad j n))
    (fun n => m.nonneg _ (B.Ev_meas _ _)) (B := _ * L) fun N => by
      have h1 := partialSum_le_termwise (fun n => B.prob_Bad_le j n) N
      rw [partialSum_const_mul] at h1
      have h2 := le_lim_of_mono (partialSum_mono invSq_nonneg) hL N
      exact le_trans _ _ _ h1 (mul_le_mul_left' h2 hc0)
  exact ⟨S, hS⟩
where
  mul_le_mul_left' {a b c : Real} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
    have := mul_le_mul_right h hc; grind

/-- **強大數法則**（Bernoulli）：存在零測集 `N`，`x ∉ N` ⇒ `Sₙ(x)/n → p`。 -/
theorem strong_lln : ∃ N, M.meas N ∧ m.μ N = 0 ∧ ∀ x, x ∉ N →
    SeqTendsTo (fun n => natCast (B.cnt (n + 1) x) * inv (natCast n + 1)) B.p := by
  have hBad : ∀ j n, M.meas (B.Bad j n) := fun j n => B.Ev_meas _ _
  have hNj : ∀ j, M.meas (limsupSet (B.Bad j)) := fun j =>
    M.iInter_meas _ fun n => M.iUnion_meas _ fun k => hBad j (n + k)
  have hNj0 : ∀ j, m.μ (limsupSet (B.Bad j)) = 0 := fun j =>
    let ⟨_, hS⟩ := B.bad_summable j; m.borel_cantelli (hBad j) hS
  refine ⟨iUnion fun j => limsupSet (B.Bad j), M.iUnion_meas _ hNj, ?_, ?_⟩
  · have hz : HasSum (fun j => m.μ (limsupSet (B.Bad j))) 0 := by
      have := FiniteMeasure.eventually_const_hasSum (u := fun j => m.μ (limsupSet (B.Bad j))) (N := 0)
        (fun j _ => hNj0 j)
      exact this
    have := m.iUnion_le hNj hz
    have := m.nonneg _ (M.iUnion_meas _ hNj)
    grind
  · intro x hx ε hε
    obtain ⟨j, hj⟩ := archimedean (inv ε)
    have hJ0 : (0 : Real) < natCast j + 1 := natCast_succ_pos j
    have iJ : (natCast j + 1) * inv (natCast j + 1) = 1 := mul_inv_cancel _ (fun e => hJ0.2 e.symm)
    have ie : ε * inv ε = 1 := mul_inv_cancel ε (fun e => hε.2 e.symm)
    -- `1/(j+1) < ε`
    have hiJ : inv (natCast j + 1) < ε := by
      have h1 := mul_lt_mul_right (show inv ε < natCast j + 1 by grind) hε
      rw [CommRing.mul_comm (inv ε), ie] at h1
      have h2 := mul_lt_mul_right h1 (inv_pos hJ0)
      rw [one_mul] at h2
      have e : (natCast j + 1) * ε * inv (natCast j + 1) = ε := by
        rw [CommRing.mul_comm (natCast j + 1) ε, mul_assoc, iJ, mul_one]
      rwa [e] at h2
    have hnot : ¬ ∀ n, ∃ k, x ∈ B.Bad j (n + k) := fun h => hx ⟨j, h⟩
    obtain ⟨n0, hn0⟩ : ∃ n0, ∀ k, x ∉ B.Bad j (n0 + k) :=
      Classical.byContradiction fun h => hnot fun n => Classical.byContradiction fun h' =>
        h ⟨n, fun k hk => h' ⟨k, hk⟩⟩
    refine ⟨n0, fun n hn => ?_⟩
    have hb := hn0 (n - n0)
    rw [show n0 + (n - n0) = n by omega] at hb
    have hlt : LinearOrderedField.abs (B.dev (n + 1) (B.cnt (n + 1) x)) < (natCast n + 1) * inv (natCast j + 1) :=
      lt_of_not_ge hb
    have hm0 : (0 : Real) < natCast n + 1 := natCast_succ_pos n
    have iM : (natCast n + 1) * inv (natCast n + 1) = 1 := mul_inv_cancel _ (fun e => hm0.2 e.symm)
    have e : natCast (B.cnt (n + 1) x) * inv (natCast n + 1) - B.p
        = B.dev (n + 1) (B.cnt (n + 1) x) * inv (natCast n + 1) := by
      unfold dev
      show _ = (natCast (B.cnt (n + 1) x) - (natCast n + 1) * B.p) * inv (natCast n + 1)
      have : B.p = B.p * ((natCast n + 1) * inv (natCast n + 1)) := by rw [iM, mul_one]
      grind
    show LinearOrderedField.abs (natCast (B.cnt (n + 1) x) * inv (natCast n + 1) - B.p) < ε
    rw [e, LinearOrderedField.abs_mul, abs_of_nonneg (le_of_lt (inv_pos hm0))]
    have h3 := mul_lt_mul_right hlt (inv_pos hm0)
    have e4 : (natCast n + 1) * inv (natCast j + 1) * inv (natCast n + 1) = inv (natCast j + 1) := by
      rw [CommRing.mul_comm (natCast n + 1), mul_assoc, iM, mul_one]
    rw [e4] at h3
    exact lt_trans h3 hiJ

end BernoulliProc

end MeasureTheory

end Minilib
