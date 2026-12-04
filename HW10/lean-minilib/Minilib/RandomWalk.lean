/-
# Minilib.RandomWalk

**簡單隨機漫步、鞅性質與離散 Itô 公式**（隨機微積分入門）。**本層零公理**，依賴 `BernoulliMoments`。

在 Bernoulli 過程上令 `Xₖ = +1`（`x ∈ Aₖ`）或 `−1`，`Sₙ = X₀ + ⋯ + Xₙ₋₁`。

- `S_eq`：`Sₙ = 2·(成功數) − n`。
- **離散 Itô 公式**（逐路徑）：`2 Σ_{k<n} Sₖ Xₖ = Sₙ² − n`（因為 `Xₖ² = 1`）——連續版 `∫ W dW = (W² − t)/2` 的離散形式。
- **鞅性質**（`p = 1/2`）：對任何由前 `n` 步決定的可測事件 `E`，`P(E ∩ {Xₙ = 1}) = P(E ∩ {Xₙ = −1})`，
  即增量 `Xₙ` 在過去的每個事件上平均為 0。
- `E Sₙ² = n`（`p = 1/2`）。
-/

import Minilib.BernoulliMoments

set_option autoImplicit false

namespace Minilib

namespace MeasureTheory

open Set LinearOrderedField Ring CommRing Field Real Series

attribute [local instance] Classical.propDecidable

variable {α : Type}

namespace BernoulliProc

variable {M : SigmaAlgebra α} {m : FiniteMeasure M} (B : BernoulliProc m)

/-- 第 `k` 步 `Xₖ = ±1`。 -/
noncomputable def X (k : Nat) (x : α) : Real := if x ∈ B.A k then 1 else -1

/-- 隨機漫步 `Sₙ = Σ_{k<n} Xₖ`。 -/
noncomputable def S (n : Nat) (x : α) : Real := partialSum (fun k => B.X k x) n

theorem X_sq (k : Nat) (x : α) : B.X k x * B.X k x = 1 := by
  unfold X; split <;> grind

theorem S_eq (x : α) : ∀ n, B.S n x = (1 + 1) * natCast (B.cnt n x) - natCast n
  | 0 => by show (0 : Real) = (1 + 1) * natCast 0 - natCast 0; rw [show natCast 0 = (0 : Real) from rfl]; grind
  | n + 1 => by
    show B.S n x + B.X n x = (1 + 1) * natCast (B.cnt n x + (if x ∈ B.A n then 1 else 0)) - (natCast n + 1)
    rw [S_eq x n]; unfold X
    by_cases h : x ∈ B.A n
    · rw [ite_eq_left h, ite_eq_left h, show natCast (B.cnt n x + 1) = natCast (B.cnt n x) + (1 : Real) from rfl]; grind
    · rw [ite_eq_right h, ite_eq_right h, Nat.add_zero]; grind

/-- **離散 Itô 公式** `2 Σ_{k<n} Sₖ Xₖ = Sₙ² − n`。 -/
theorem discrete_ito (x : α) : ∀ n,
    (1 + 1) * partialSum (fun k => B.S k x * B.X k x) n = B.S n x * B.S n x - natCast n
  | 0 => by
    show (1 + 1) * (0 : Real) = (0 : Real) * 0 - natCast 0; rw [show natCast 0 = (0 : Real) from rfl]; grind
  | n + 1 => by
    show (1 + 1) * (partialSum (fun k => B.S k x * B.X k x) n + B.S n x * B.X n x)
      = (B.S n x + B.X n x) * (B.S n x + B.X n x) - (natCast n + 1)
    have ih := discrete_ito x n; have hx := B.X_sq n x
    grind

/-- **鞅性質**（`p = 1/2`）：增量在過去的每個事件上平均為 0。 -/
theorem martingale_increment (hp : B.p + B.p = 1) (n : Nat) {E : Set α} (hE : M.meas E)
    (hd : Determined B.A n E) : m.μ (E ∩ B.A n) = m.μ (E \ B.A n) := by
  rw [B.indep n E hE hd, B.indep_diff n hE hd]; grind

/-- **`E Sₙ² = n`**（`p = 1/2`），以成功數的分布計算。 -/
theorem E_S_sq (hp : B.p + B.p = 1) (n : Nat) :
    B.E n (fun k => ((1 + 1) * natCast k - natCast n) * ((1 + 1) * natCast k - natCast n)) = natCast n := by
  have h := B.E_dev_sq n
  have e : (fun k : Nat => ((1 + 1) * natCast k - natCast n) * ((1 + 1) * natCast k - natCast n))
      = fun k => (1 + 1 + 1 + 1) * ((natCast k - natCast n * B.p) * (natCast k - natCast n * B.p)) := by
    funext k
    have : natCast n = natCast n * (B.p + B.p) := by rw [hp, mul_one]
    grind
  rw [e, B.E_smul, h]
  have : B.p * (1 - B.p) * (1 + 1 + 1 + 1) = 1 := by
    have h1 : 1 - B.p = B.p := by grind
    rw [h1]
    have : B.p * B.p * (1 + 1 + 1 + 1) = (B.p + B.p) * (B.p + B.p) := by grind
    rw [this, hp, one_mul]
  grind

end BernoulliProc

end MeasureTheory

end Minilib
