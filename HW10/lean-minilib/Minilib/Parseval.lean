/-
# Minilib.Parseval

**Hilbert 空間 (5)：Parseval 恆等式**。**本層零公理**（用到完備性），依賴 `Riesz`、`BanachSeries`。

`(eᵢ)` 標準正交，`cᵢ = ⟨u, eᵢ⟩`，`Sₙ = Σ_{i<n} cᵢeᵢ`：

- **`dist_sq_partial`**：`‖u − Sₙ‖² = ‖u‖² − Σ_{i<n} cᵢ²`。
- **`bessel_h`**：`Σ_{i<n} cᵢ² ≤ ‖u‖²`。
- **`parseval_iff`**：`Sₙ → u` ⇔ `Σ cᵢ² = ‖u‖²`（Parseval）。所以標準正交系**完備**（每個 `u` 都能展開）
  ⇔ 對每個 `u` 都有 Parseval 恆等式。
-/

import Minilib.Riesz

set_option autoImplicit false

namespace Minilib

namespace Functional

open LinearOrderedField Ring CommRing Field Real RealAnalysis Series NormedVS HilbertVS

attribute [local instance] Classical.propDecidable

variable {V : Type} [HilbertVS V]

/-- 部分和 `Σ_{i<n} cᵢeᵢ`。 -/
noncomputable def psumV (c : Nat → Real) (e : Nat → V) (n : Nat) : V := vsum (fun i => smul (c i) (e i)) n

theorem inner_psumV_right (w : V) (c : Nat → Real) (e : Nat → V) :
    ∀ n, inner w (psumV c e n) = partialSum (fun i => c i * inner w (e i)) n
  | 0 => by show inner w (zero : V) = 0; exact inner_zero_right' w
  | n + 1 => by
    show inner w (add (psumV c e n) (smul (c n) (e n))) = partialSum _ n + c n * inner w (e n)
    rw [inner_add_right, inner_smul_right, inner_psumV_right w c e n]

/-- `Σ_{j<n} cⱼ δᵢⱼ = cᵢ`（`i < n`）。 -/
theorem kron_sum (c : Nat → Real) (i : Nat) : ∀ n, i < n → partialSum (fun j => c j * (if j = i then 1 else 0)) n = c i
  | 0, h => absurd h (by omega)
  | n + 1, h => by
    show partialSum _ n + c n * (if n = i then 1 else 0) = c i
    rcases Nat.lt_or_ge i n with h' | h'
    · rw [kron_sum c i n h', ite_eq_right (by omega)]; grind
    · have hi : i = n := by omega
      subst hi
      have : partialSum (fun j => c j * (if j = i then 1 else 0)) i = 0 := by
        have : ∀ M, M ≤ i → partialSum (fun j => c j * (if j = i then 1 else 0)) M = 0 := by
          intro M; induction M with
          | zero => intro _; rfl
          | succ M ih => intro hM; show partialSum _ M + c M * (if M = i then 1 else 0) = 0
                         rw [ih (by omega), ite_eq_right (by omega)]; grind
        exact this i (Nat.le_refl i)
      rw [this, ite_eq_left rfl]; grind

theorem partialSum_congr' {u v : Nat → Real} (h : ∀ k, u k = v k) : ∀ n, partialSum u n = partialSum v n
  | 0 => rfl
  | n + 1 => by show partialSum u n + u n = partialSum v n + v n; rw [partialSum_congr' h n, h n]

/-- **`‖u − Sₙ‖² = ‖u‖² − Σ cᵢ²`**。 -/
theorem dist_sq_partial (e : Nat → V) (horth : ∀ i j, inner (e i) (e j) = if i = j then 1 else 0) (u : V) (n : Nat) :
    norm (sub u (psumV (fun i => inner u (e i)) e n)) * norm (sub u (psumV (fun i => inner u (e i)) e n))
      = norm u * norm u - partialSum (fun i => inner u (e i) * inner u (e i)) n := by
  rw [← inner_self, ← inner_self, inner_sub_left, inner_sub_right, inner_sub_right, inner_psumV_right,
    inner_comm (psumV _ e n) u, inner_psumV_right, inner_psumV_right]
  -- `⟨Sₙ, eᵢ⟩ = cᵢ`
  have hS : ∀ i, i < n → inner (psumV (fun i => inner u (e i)) e n) (e i) = inner u (e i) := fun i hi => by
    rw [inner_comm, inner_psumV_right]
    rw [partialSum_congr' (v := fun j => inner u (e j) * (if j = i then 1 else 0)) (fun j => by
      show inner u (e j) * inner (e i) (e j) = _
      rw [horth i j]
      by_cases h : i = j
      · rw [ite_eq_left h, ite_eq_left h.symm]
      · rw [ite_eq_right h, ite_eq_right (fun e => h e.symm)])]
    exact kron_sum _ i n hi
  have hS' : partialSum (fun i => inner u (e i) * inner (psumV (fun i => inner u (e i)) e n) (e i)) n
      = partialSum (fun i => inner u (e i) * inner u (e i)) n := by
    have : ∀ M, M ≤ n → partialSum (fun i => inner u (e i) * inner (psumV (fun i => inner u (e i)) e n) (e i)) M
        = partialSum (fun i => inner u (e i) * inner u (e i)) M := by
      intro M; induction M with
      | zero => intro _; rfl
      | succ M ih =>
        intro hM
        show partialSum (fun i => inner u (e i) * inner (psumV (fun i => inner u (e i)) e n) (e i)) M
            + inner u (e M) * inner (psumV (fun i => inner u (e i)) e n) (e M)
          = partialSum (fun i => inner u (e i) * inner u (e i)) M + inner u (e M) * inner u (e M)
        rw [ih (by omega), hS M (by omega)]
    exact this n (Nat.le_refl n)
  rw [hS']; grind

/-- **Bessel 不等式**。 -/
theorem bessel_h (e : Nat → V) (horth : ∀ i j, inner (e i) (e j) = if i = j then 1 else 0) (u : V) (n : Nat) :
    partialSum (fun i => inner u (e i) * inner u (e i)) n ≤ norm u * norm u := by
  have := dist_sq_partial e horth u n; have := sq_nonneg (norm (sub u (psumV (fun i => inner u (e i)) e n))); grind

/-- **Parseval**：展開收斂 ⇔ `Σ ⟨u, eᵢ⟩² = ‖u‖²`。 -/
theorem parseval_iff (e : Nat → V) (horth : ∀ i j, inner (e i) (e j) = if i = j then 1 else 0) (u : V) :
    Tendsto (psumV (fun i => inner u (e i)) e) u ↔ HasSum (fun i => inner u (e i) * inner u (e i)) (norm u * norm u) := by
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h (LinearOrderedField.min 1 ε) (lt_min zero_lt_one hε)
    refine ⟨N, fun n hn => ?_⟩
    have a := hN n hn
    have d := dist_sq_partial e horth u n
    rw [norm_sub_comm] at a
    have b1 := lt_of_lt_of_le a (min_le_left _ _); have b2 := lt_of_lt_of_le a (min_le_right _ _)
    have sq := sq_le_sq' (norm_nonneg _) (le_of_lt b1)
    have := mul_le_mul_right (le_of_lt b1) (norm_nonneg (sub u (psumV (fun i => inner u (e i)) e n)))
    have := norm_nonneg (sub u (psumV (fun i => inner u (e i)) e n))
    generalize norm (sub u (psumV (fun i => inner u (e i)) e n)) = X at *
    have := sq_nonneg X
    grind [LinearOrderedField.abs]
  · intro h ε hε
    obtain ⟨N, hN⟩ := h (ε * ε) (mul_pos hε hε)
    refine ⟨N, fun n hn => ?_⟩
    have a := hN n hn
    have d := dist_sq_partial e horth u n
    rw [norm_sub_comm]
    have hsq : norm (sub u (psumV (fun i => inner u (e i)) e n)) * norm (sub u (psumV (fun i => inner u (e i)) e n)) < ε * ε := by
      grind [LinearOrderedField.abs]
    rcases le_total ε (norm (sub u (psumV (fun i => inner u (e i)) e n))) with h' | h'
    · exfalso; have := sq_le_sq' (le_of_lt hε) h'; grind
    · rcases em (norm (sub u (psumV (fun i => inner u (e i)) e n)) = ε) with e' | e'
      · exfalso; rw [e'] at hsq; grind
      · exact ⟨h', e'⟩

end Functional

end Minilib
