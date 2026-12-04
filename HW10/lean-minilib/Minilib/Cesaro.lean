/-
# Minilib.Cesaro

**Cesàro 平均**：`aₙ → L` ⇒ `(a₀ + ⋯ + aₙ)/(n + 1) → L`。**本層零公理**（用到完備性：Archimedes），依賴 `Exp`。

- 記 `dₖ = aₖ − L`。取 `N` 使 `k ≥ N` 時 `|dₖ| < δ = ε/2`，`C = Σ_{k<N} |dₖ|`。
- `m ≥ N` 時 `|Σ_{k<m} dₖ| ≤ C + m·δ`（`partialSum_split`＋三角不等式）。
- 再取 `m > C/δ`：`|Sₘ/m − L| ≤ C/m + δ < ε`。
-/

import Minilib.Exp

set_option autoImplicit false

namespace Minilib

namespace Series

open LinearOrderedField Ring CommRing Field Real RealAnalysis Exp

theorem partialSum_const (c : Real) (n : Nat) : partialSum (fun _ => c) n = natCast n * c := by
  induction n with
  | zero => show (0 : Real) = 0 * c; rw [zero_mul]
  | succ n ih => show partialSum (fun _ => c) n + c = (natCast n + 1) * c; rw [ih]; grind

/-- 尾段估計：`m ≥ N` 且 `k ≥ N` 時 `|dₖ| ≤ δ` ⇒ `|Σ_{k<m} dₖ| ≤ Σ_{k<N} |dₖ| + m·δ`。 -/
theorem abs_partialSum_tail {d : Nat → Real} {N : Nat} {δ : Real} (hδ : 0 ≤ δ)
    (hd : ∀ k, N ≤ k → LinearOrderedField.abs (d k) ≤ δ) (r : Nat) :
    LinearOrderedField.abs (partialSum d (N + r))
      ≤ partialSum (fun k => LinearOrderedField.abs (d k)) N + natCast (N + r) * δ := by
  rw [partialSum_split]
  have h1 := abs_partialSum_le d N
  have h2 := abs_partialSum_le (fun i => d (N + i)) r
  have h3 := partialSum_le (u := fun i => LinearOrderedField.abs (d (N + i))) (v := fun _ => δ)
    (fun i => hd (N + i) (by omega)) r
  rw [partialSum_const] at h3
  have h4 := abs_triangle (partialSum d N) (partialSum (fun i => d (N + i)) r)
  have h5 := mul_le_mul_right (natCast_le_natCast (show r ≤ N + r by omega)) hδ
  grind

/-- **Cesàro 平均** `aₙ → L` ⇒ `(Σ_{k ≤ n} aₖ)/(n + 1) → L`。 -/
theorem cesaro {a : Nat → Real} {L : Real} (ha : SeqTendsTo a L) :
    SeqTendsTo (fun n => partialSum a (n + 1) * inv (natCast n + 1)) L := by
  intro ε hε
  have h2 : (0 : Real) < 1 + 1 := by grind
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ε * inv (1 + 1) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact mul_pos hε (inv_pos h2)
  have h2δ : δ + δ = ε := by
    have : (1 + 1) * inv (1 + 1 : Real) = 1 := mul_inv_cancel _ (fun e => h2.2 e.symm)
    rw [hδ]; grind
  obtain ⟨N, hN⟩ := ha δ hδ0
  obtain ⟨C, hC⟩ : ∃ C, C = partialSum (fun k => LinearOrderedField.abs (a k - L)) N := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ := archimedean (C * inv δ)
  refine ⟨N + M, fun n hn => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, n + 1 = N + r := ⟨n + 1 - N, by omega⟩
  have ht := abs_partialSum_tail (d := fun k => a k - L) (le_of_lt hδ0)
    (fun k hk => le_of_lt (hN k hk)) r
  rw [← hC, ← hr, partialSum_sub, partialSum_const] at ht
  obtain ⟨m, hm⟩ : ∃ m, m = natCast n + 1 := ⟨_, rfl⟩
  have hm' : natCast (n + 1) = m := hm.symm
  rw [hm'] at ht
  have hm0 : 0 < m := by rw [hm]; exact natCast_succ_pos n
  have im : m * inv m = 1 := mul_inv_cancel m (fun e => hm0.2 e.symm)
  -- `C < δ·m`
  have hMm : natCast M ≤ m := by
    rw [← hm']; exact natCast_le_natCast (by omega)
  have hiδ : inv δ * δ = 1 := inv_mul_cancel δ (fun e => hδ0.2 e.symm)
  have hCm : C < m * δ := by
    have := mul_lt_mul_right (show C * inv δ < m by grind) hδ0
    rw [mul_assoc, hiδ, mul_one] at this; exact this
  show LinearOrderedField.abs (partialSum a (n + 1) * inv (natCast n + 1) - L) < ε
  rw [← hm]
  have e : partialSum a (n + 1) * inv m - L = (partialSum a (n + 1) - m * L) * inv m := by
    have : L = L * (m * inv m) := by rw [im, mul_one]
    grind
  rw [e, abs_mul, abs_of_nonneg (le_of_lt (inv_pos hm0))]
  have k1 := mul_le_mul_right ht (le_of_lt (inv_pos hm0))
  have k2 := mul_lt_mul_right hCm (inv_pos hm0)
  have e2 : m * δ * inv m = δ := by rw [CommRing.mul_comm m, mul_assoc, im, mul_one]
  rw [e2] at k2
  have e3 : (C + m * δ) * inv m = C * inv m + δ := by
    have : m * δ * inv m = δ := e2
    grind
  rw [e3] at k1
  grind

end Series

end Minilib
