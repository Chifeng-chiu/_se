/-
# Minilib.InnerProduct

**內積空間**（Hilbert 空間入門）。**本層零公理**，依賴 `NormedSpace`。

- `InnerVS V`：實向量空間＋內積（對稱、對第一個變數線性、正定）。
- **Cauchy–Schwarz** `⟨u,v⟩² ≤ ⟨u,u⟩⟨v,v⟩`（判別式，不用除法）。
- **平行四邊形律** `‖u+v‖² + ‖u−v‖² = 2‖u‖² + 2‖v‖²`；**Pythagoras**（`⟨u,v⟩ = 0`）。
- **Bessel 不等式**：標準正交族 `e₀, …, eₙ₋₁` 滿足 `Σ ⟨u, eᵢ⟩² ≤ ‖u‖²`。
- `ℝ`（`⟨a, b⟩ = ab`）是內積空間。
-/

import Minilib.NormedSpace
import Minilib.DoubleSeries

set_option autoImplicit false

namespace Minilib

namespace Functional

open LinearOrderedField Ring CommRing Field Real RealAnalysis Series

/-- **實內積空間**。 -/
class InnerVS (V : Type) where
  add : V → V → V
  zero : V
  smul : Real → V → V
  inner : V → V → Real
  add_assoc : ∀ u v w, add (add u v) w = add u (add v w)
  add_comm : ∀ u v, add u v = add v u
  add_zero : ∀ u, add u zero = u
  inner_comm : ∀ u v, inner u v = inner v u
  inner_add_left : ∀ u v w, inner (add u v) w = inner u w + inner v w
  inner_smul_left : ∀ (c : Real) u v, inner (smul c u) v = c * inner u v
  inner_self_nonneg : ∀ u, 0 ≤ inner u u

namespace InnerVS

variable {V : Type} [InnerVS V]

theorem inner_add_right (u v w : V) : inner u (add v w) = inner u v + inner u w := by
  rw [inner_comm, inner_add_left, inner_comm v, inner_comm w]

theorem inner_smul_right (c : Real) (u v : V) : inner u (smul c v) = c * inner u v := by
  rw [inner_comm, inner_smul_left, inner_comm]

/-- `‖u + t v‖² = ‖u‖² + 2t⟨u,v⟩ + t²‖v‖²`。 -/
theorem inner_expand (u v : V) (s t : Real) :
    inner (add (smul s u) (smul t v)) (add (smul s u) (smul t v))
      = s * s * inner u u + (s * t + s * t) * inner u v + t * t * inner v v := by
  rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left, inner_smul_left,
    inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right, inner_comm v u]
  grind

/-- **Cauchy–Schwarz** `⟨u,v⟩² ≤ ⟨u,u⟩⟨v,v⟩`。 -/
theorem cauchy_schwarz (u v : V) : inner u v * inner u v ≤ inner u u * inner v v := by
  have Q : ∀ s t : Real, 0 ≤ s * s * inner u u + (s * t + s * t) * inner u v + t * t * inner v v :=
    fun s t => by rw [← inner_expand]; exact inner_self_nonneg _
  have hA := inner_self_nonneg u; have hC := inner_self_nonneg v
  generalize inner u u = A at *
  generalize inner u v = Bv at *
  generalize inner v v = C at *
  have q1 := Q C (-Bv); have q2 := Q Bv (-A); have q3 := Q 1 1; have q4 := Q 1 (-1)
  have nz : ∀ {c x : Real}, 0 < c → 0 ≤ c * x → 0 ≤ x := fun {c x} hc h => by
    by_cases hx : x < 0
    · have := LinearOrderedField.mul_lt_mul_left hx hc; grind
    · grind
  by_cases hCp : 0 < C
  · have := nz hCp (x := A * C - Bv * Bv) (by grind); grind
  · by_cases hAp : 0 < A
    · have := nz hAp (x := A * C - Bv * Bv) (by grind); grind
    · have : Bv = 0 := by grind
      subst this; grind

/-- **平行四邊形律**（`u − v` 寫成 `u + (−1)v`）。 -/
theorem parallelogram (u v : V) :
    inner (add u v) (add u v) + inner (add u (smul (-1) v)) (add u (smul (-1) v))
      = (1 + 1) * inner u u + (1 + 1) * inner v v := by
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, inner_comm v u]
  grind

/-- **Pythagoras**：`⟨u,v⟩ = 0` ⇒ `‖u+v‖² = ‖u‖² + ‖v‖²`。 -/
theorem pythagoras {u v : V} (h : inner u v = 0) : inner (add u v) (add u v) = inner u u + inner v v := by
  rw [inner_add_left, inner_add_right, inner_add_right, inner_comm v u, h]; grind

/-- 有限線性組合 `Σ_{i<n} cᵢ eᵢ`。 -/
def lsum (c : Nat → Real) (e : Nat → V) : Nat → V
  | 0 => zero
  | n + 1 => add (lsum c e n) (smul (c n) (e n))

theorem inner_zero_left (w : V) : inner (zero : V) w = 0 := by
  have h := inner_add_left (zero : V) zero w
  rw [add_zero] at h; grind

attribute [local instance] Classical.propDecidable

/-- `⟨Σ cᵢ eᵢ, w⟩ = Σ cᵢ ⟨eᵢ, w⟩`。 -/
theorem inner_lsum_left (c : Nat → Real) (e : Nat → V) (w : V) :
    ∀ n, inner (lsum c e n) w = partialSum (fun i => c i * inner (e i) w) n
  | 0 => inner_zero_left w
  | n + 1 => by
    show inner (add (lsum c e n) (smul (c n) (e n))) w = partialSum _ n + _
    rw [inner_add_left, inner_smul_left, inner_lsum_left c e w n]

theorem kronecker_sum (c : Nat → Real) (i : Nat) :
    ∀ n, partialSum (fun j => c j * (if i = j then 1 else 0)) n = if i < n then c i else 0
  | 0 => by show (0 : Real) = if i < 0 then c i else 0; rw [ite_eq_right (by omega)]
  | n + 1 => by
    show partialSum _ n + c n * (if i = n then 1 else 0) = _
    rw [kronecker_sum c i n]
    by_cases h1 : i < n
    · rw [ite_eq_left h1, ite_eq_right (by omega : ¬ i = n), ite_eq_left (by omega)]; grind
    · by_cases h2 : i = n
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (by omega), h2]; grind
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by omega)]; grind

/-- **Bessel 不等式**：標準正交族 `Σ_{i<n} ⟨u, eᵢ⟩² ≤ ‖u‖²`。 -/
theorem bessel (e : Nat → V) (horth : ∀ i j, inner (e i) (e j) = if i = j then 1 else 0) (u : V) (n : Nat) :
    partialSum (fun i => inner u (e i) * inner u (e i)) n ≤ inner u u := by
  obtain ⟨p, hp⟩ : ∃ p, p = lsum (fun i => inner u (e i)) e n := ⟨_, rfl⟩
  -- `⟨p, eᵢ⟩ = ⟨u, eᵢ⟩`（`i < n`）
  have hpe : ∀ i, i < n → inner p (e i) = inner u (e i) := fun i hi => by
    rw [hp, inner_lsum_left]
    have : (fun j => inner u (e j) * inner (e j) (e i)) = fun j => inner u (e j) * (if i = j then 1 else 0) := by
      funext j; rw [horth]; by_cases h : j = i
      · rw [ite_eq_left h, ite_eq_left h.symm]
      · rw [ite_eq_right h, ite_eq_right (fun e => h e.symm)]
    rw [this, kronecker_sum, ite_eq_left hi]
  have hup : inner u p = partialSum (fun i => inner u (e i) * inner u (e i)) n := by
    rw [inner_comm, hp, inner_lsum_left]
    exact partialSum_congr' fun i _ => by rw [inner_comm]
  have hpp : inner p p = partialSum (fun i => inner u (e i) * inner u (e i)) n := by
    conv => lhs; rw [hp]
    rw [inner_lsum_left]
    exact partialSum_congr' fun i hi => by rw [← hp, inner_comm (e i), hpe i hi]
  have h0 := inner_self_nonneg (add u (smul (-1) p))
  rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left, inner_smul_right,
    inner_smul_right, inner_comm p u, hup, hpp] at h0
  grind

end InnerVS

/-- **`ℝ` 是內積空間**（`⟨a, b⟩ = ab`）。 -/
noncomputable instance realInner : InnerVS Real where
  add := fun a b => a + b
  zero := 0
  smul := fun c a => c * a
  inner := fun a b => a * b
  add_assoc := by intros; grind
  add_comm := by intros; grind
  add_zero := by intros; grind
  inner_comm := by intros; grind
  inner_add_left := by intros; grind
  inner_smul_left := by intros; grind
  inner_self_nonneg := fun u => sq_nonneg u

end Functional

end Minilib
