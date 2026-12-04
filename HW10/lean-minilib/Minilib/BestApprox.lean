/-
# Minilib.BestApprox

**最佳逼近與正交分解**（Hilbert 空間）。**本層零公理**，依賴 `InnerProduct`。

標準正交族 `e₀, …, eₙ₋₁`，`aᵢ = ⟨u, eᵢ⟩`，投影 `Pu = Σ aᵢeᵢ`。
- `inner_lsum_lsum`：`⟨Σ cᵢeᵢ, Σ dᵢeᵢ⟩ = Σ cᵢdᵢ`。
- **`dist_sq_expand`**：`‖u − Σ cᵢeᵢ‖² = ‖u‖² − Σ aᵢ² + Σ (cᵢ − aᵢ)²`。
- **`best_approx`**：`‖u − Pu‖ ≤ ‖u − Σ cᵢeᵢ‖`（對任何係數）。
- **`proj_orth`**：`u − Pu ⊥ eⱼ`（`j < n`）。
-/

import Minilib.InnerProduct

set_option autoImplicit false

namespace Minilib

namespace Functional

open LinearOrderedField Ring CommRing Field Real RealAnalysis Series

namespace InnerVS

variable {V : Type} [InnerVS V]

attribute [local instance] Classical.propDecidable

variable (e : Nat → V) (horth : ∀ i j, inner (e i) (e j) = if i = j then 1 else 0)

include horth in

/-- `⟨eᵢ, Σ dⱼeⱼ⟩ = dᵢ`（`i < n`）。 -/
theorem inner_e_lsum (d : Nat → Real) (n i : Nat) (hi : i < n) : inner (e i) (lsum d e n) = d i := by
  rw [inner_comm, inner_lsum_left]
  have : (fun j => d j * inner (e j) (e i)) = fun j => d j * (if i = j then 1 else 0) := by
    funext j; rw [horth]; by_cases h : j = i
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (fun x => h x.symm)]
  rw [this, kronecker_sum, ite_eq_left hi]

include horth in

/-- `⟨Σ cᵢeᵢ, Σ dᵢeᵢ⟩ = Σ cᵢdᵢ`。 -/
theorem inner_lsum_lsum (c d : Nat → Real) (n : Nat) :
    inner (lsum c e n) (lsum d e n) = partialSum (fun i => c i * d i) n := by
  rw [inner_lsum_left]
  exact partialSum_congr' fun i hi => by rw [inner_e_lsum e horth d n i hi]

include horth in

/-- **`‖u − Σ cᵢeᵢ‖² = ‖u‖² − Σ aᵢ² + Σ (cᵢ − aᵢ)²`**。 -/
theorem dist_sq_expand (u : V) (c : Nat → Real) (n : Nat) :
    inner (add u (smul (-1) (lsum c e n))) (add u (smul (-1) (lsum c e n)))
      = inner u u - partialSum (fun i => inner u (e i) * inner u (e i)) n
        + partialSum (fun i => (c i - inner u (e i)) * (c i - inner u (e i))) n := by
  have h1 : inner u (lsum c e n) = partialSum (fun i => c i * inner u (e i)) n := by
    rw [inner_comm, inner_lsum_left]; exact partialSum_congr' fun i _ => by rw [inner_comm]
  have h2 := inner_lsum_lsum e horth c c n
  rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left, inner_smul_right,
    inner_smul_right, inner_comm (lsum c e n) u, h1, h2]
  have e3 : partialSum (fun i => (c i - inner u (e i)) * (c i - inner u (e i))) n
      = partialSum (fun i => c i * c i) n - (1 + 1) * partialSum (fun i => c i * inner u (e i)) n
        + partialSum (fun i => inner u (e i) * inner u (e i)) n := by
    rw [← partialSum_const_mul, ← partialSum_sub, ← partialSum_add]
    exact partialSum_congr' fun i _ => by grind
  rw [e3]; grind

include horth in

/-- **最佳逼近**：投影 `Pu = Σ⟨u, eᵢ⟩eᵢ` 是 `span{eᵢ}` 中離 `u` 最近的點。 -/
theorem best_approx (u : V) (c : Nat → Real) (n : Nat) :
    inner (add u (smul (-1) (lsum (fun i => inner u (e i)) e n))) (add u (smul (-1) (lsum (fun i => inner u (e i)) e n)))
      ≤ inner (add u (smul (-1) (lsum c e n))) (add u (smul (-1) (lsum c e n))) := by
  rw [dist_sq_expand e horth, dist_sq_expand e horth]
  have h0 : partialSum (fun i => (inner u (e i) - inner u (e i)) * (inner u (e i) - inner u (e i))) n = 0 := by
    rw [partialSum_congr' (v := fun _ => 0) fun i _ => by grind]
    clear horth; induction n with
    | zero => rfl
    | succ n ih => show partialSum (fun _ => (0 : Real)) n + 0 = 0; rw [ih]; grind
  have hnn := partialSum_nonneg (fun i => sq_nonneg (c i - inner u (e i))) n
  rw [h0]; grind

include horth in

/-- **正交分解**：`u − Pu` 與每個 `eⱼ`（`j < n`）正交。 -/
theorem proj_orth (u : V) (n j : Nat) (hj : j < n) :
    inner (add u (smul (-1) (lsum (fun i => inner u (e i)) e n))) (e j) = 0 := by
  rw [inner_add_left, inner_smul_left, inner_comm (lsum _ e n), inner_e_lsum e horth _ n j hj]; grind

end InnerVS

end Functional

end Minilib
