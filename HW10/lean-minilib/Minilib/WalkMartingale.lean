/-
# Minilib.WalkMartingale

**`Sₙ² − n` 是鞅**，以及**鞅變換**（離散隨機積分）也是鞅。**本層零公理**，依賴 `RandomWalk`。

`Sₙ` 只取 `2k − n`（`k` = 前 `n` 步的成功數）這些值，所以「在事件 `E` 上對 `g(Sₙ)·Xₙ` 取平均」
可以寫成有限和：

`incr E n g = Σ_{k ≤ n} g(k)·(μ(E ∩ {cnt = k} ∩ {Xₙ = 1}) − μ(E ∩ {cnt = k} ∩ {Xₙ = −1}))`。

- **`transform_martingale`**（`p = 1/2`）：對任何由前 `n` 步決定的事件 `E` 與任何 `g`，`incr E n g = 0`。
  這是「可預測過程對鞅的離散積分 `Σ Hₖ Xₖ` 仍是鞅」。
- `M_step`：逐路徑 `Mₙ₊₁ − Mₙ = 2 Sₙ Xₙ`（`Mₙ = Sₙ² − n`）。
- **`sq_martingale`**：`Mₙ` 的增量在過去的每個事件上平均為 0。
-/

import Minilib.RandomWalk

set_option autoImplicit false

namespace Minilib

namespace MeasureTheory

open Set LinearOrderedField Ring CommRing Field Real Series

attribute [local instance] Classical.propDecidable

variable {α : Type}

namespace BernoulliProc

variable {M : SigmaAlgebra α} {m : FiniteMeasure M} (B : BernoulliProc m)

theorem determined_inter {n : Nat} {E F : Set α} (hE : Determined B.A n E) (hF : Determined B.A n F) :
    Determined B.A n (E ∩ F) := fun x y h => ⟨fun hx => ⟨(hE x y h).1 hx.1, (hF x y h).1 hx.2⟩,
  fun hy => ⟨(hE x y h).2 hy.1, (hF x y h).2 hy.2⟩⟩

/-- 在 `E` 上對 `g(cnt n)·Xₙ` 的「積分」（有限和）。 -/
noncomputable def incr (E : Set α) (n : Nat) (g : Nat → Real) : Real :=
  partialSum (fun k => g k * (m.μ (E ∩ B.Sev n k ∩ B.A n) - m.μ ((E ∩ B.Sev n k) \ B.A n))) (n + 1)

/-- **鞅變換是鞅**（`p = 1/2`）。 -/
theorem transform_martingale (hp : B.p + B.p = 1) (n : Nat) {E : Set α} (hE : M.meas E)
    (hd : Determined B.A n E) (g : Nat → Real) : B.incr E n g = 0 := by
  have h : ∀ k, g k * (m.μ (E ∩ B.Sev n k ∩ B.A n) - m.μ ((E ∩ B.Sev n k) \ B.A n)) = 0 := fun k => by
    rw [B.martingale_increment hp n (M.inter_meas hE (B.Sev_meas n k)) (B.determined_inter hd (B.Sev_determined n k))]
    grind
  unfold incr
  generalize n + 1 = N
  induction N with
  | zero => rfl
  | succ N ih => show _ + _ = (0 : Real); rw [ih]; have := h N; simp only at this ⊢; rw [this]; grind

/-- `Sₙ` 由成功數決定。 -/
theorem S_of_cnt (n : Nat) (x : α) : B.S n x = (1 + 1) * natCast (B.cnt n x) - natCast n := B.S_eq x n

/-- **逐路徑**：`(Sₙ₊₁² − (n + 1)) − (Sₙ² − n) = 2 Sₙ Xₙ`。 -/
theorem M_step (n : Nat) (x : α) :
    (B.S (n + 1) x * B.S (n + 1) x - natCast (n + 1)) - (B.S n x * B.S n x - natCast n)
      = (1 + 1) * B.S n x * B.X n x := by
  show (B.S n x + B.X n x) * (B.S n x + B.X n x) - (natCast n + 1) - _ = _
  have := B.X_sq n x; grind

/-- **`Sₙ² − n` 是鞅**（`p = 1/2`）：在任何由前 `n` 步決定的事件 `E` 上，
增量 `2 Sₙ Xₙ` 的平均（依 `Sₙ = 2k − n` 分格求和）為 0。 -/
theorem sq_martingale (hp : B.p + B.p = 1) (n : Nat) {E : Set α} (hE : M.meas E)
    (hd : Determined B.A n E) :
    B.incr E n (fun k => (1 + 1) * ((1 + 1) * natCast k - natCast n)) = 0 :=
  B.transform_martingale hp n hE hd _

/-- **離散 Itô 和 `Σ Sₖ Xₖ` 是鞅**（`p = 1/2`）。 -/
theorem ito_sum_martingale (hp : B.p + B.p = 1) (n : Nat) {E : Set α} (hE : M.meas E)
    (hd : Determined B.A n E) :
    B.incr E n (fun k => (1 + 1) * natCast k - natCast n) = 0 :=
  B.transform_martingale hp n hE hd _

end BernoulliProc

end MeasureTheory

end Minilib
