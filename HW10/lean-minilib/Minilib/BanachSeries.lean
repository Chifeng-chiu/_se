/-
# Minilib.BanachSeries

**Banach 空間中絕對收斂的級數收斂**。**本層零公理**（用到完備性），依賴 `BanachFixed`。

- `vsum u n = u₀ + ⋯ + uₙ₋₁`；`‖Σ_{n≤i<n+j} uᵢ‖ ≤ Σ_{n≤i<n+j} ‖uᵢ‖`（三角不等式）。
- **`abs_convergent`**：`Σ ‖uₙ‖` 收斂 ⇒ 部分和是 Cauchy 數列 ⇒（完備）`Σ uₙ` 收斂。
-/

import Minilib.BanachFixed

set_option autoImplicit false

namespace Minilib

namespace Functional

open LinearOrderedField Ring CommRing Field Real RealAnalysis Series

namespace NormedVS

variable {V : Type} [NormedVS V]

/-- 部分和 `u₀ + ⋯ + uₙ₋₁`。 -/
def vsum (u : Nat → V) : Nat → V
  | 0 => zero
  | n + 1 => add (vsum u n) (u n)

theorem sub_add_right (P Q w : V) : sub (add P w) Q = add (sub P Q) w := by
  unfold sub; rw [add_assoc, add_comm w, ← add_assoc]

/-- `‖Σ_{n≤i<n+j} uᵢ‖ ≤ Σ_{n≤i<n+j} ‖uᵢ‖`。 -/
theorem norm_vsum_tail (u : Nat → V) (n : Nat) : ∀ j,
    norm (sub (vsum u (n + j)) (vsum u n)) ≤ partialSum (fun i => norm (u i)) (n + j) - partialSum (fun i => norm (u i)) n
  | 0 => by rw [Nat.add_zero, sub_self', norm_zero']; grind
  | j + 1 => by
    have ih := norm_vsum_tail u n j
    show norm (sub (add (vsum u (n + j)) (u (n + j))) (vsum u n))
      ≤ partialSum (fun i => norm (u i)) (n + j) + norm (u (n + j)) - partialSum (fun i => norm (u i)) n
    rw [sub_add_right]
    have := norm_add (sub (vsum u (n + j)) (vsum u n)) (u (n + j))
    grind

/-- **絕對收斂 ⇒ 收斂**（Banach 空間）。 -/
theorem abs_convergent (hC : Complete V) {u : Nat → V} {S : Real} (hS : HasSum (fun i => norm (u i)) S) :
    ∃ L, Tendsto (vsum u) L := by
  apply hC
  intro ε hε
  obtain ⟨N, hN⟩ := cauchy_of_tendsTo hS ε hε
  refine ⟨N, fun m n hm hn => ?_⟩
  have key : ∀ a j, N ≤ a → norm (sub (vsum u (a + j)) (vsum u a)) < ε := fun a j ha => by
    have h1 := norm_vsum_tail u a j
    have h2 := hN (a + j) a (by omega) ha
    have h3 := le_abs_self (partialSum (fun i => norm (u i)) (a + j) - partialSum (fun i => norm (u i)) a)
    grind
  rcases Nat.le_total n m with h | h
  · obtain ⟨j, rfl⟩ : ∃ j, m = n + j := ⟨m - n, by omega⟩; exact key n j hn
  · obtain ⟨j, rfl⟩ : ∃ j, n = m + j := ⟨n - m, by omega⟩
    rw [norm_sub_comm]; exact key m j hm

end NormedVS

end Functional

end Minilib
