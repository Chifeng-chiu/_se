/-
# Minilib.Grind

把本庫的代數與序類別**橋接**到 Lean core 的 `grind` 所用的類別，
讓 `grind` 能直接證明本庫型別上的環恆等式與線性不等式。**本層零公理**：
只有定義與由類別欄位推出的定理。

- `toGrindCommRing`：任意 `Minilib.CommRing R` 都是 `Lean.Grind.CommRing R`
  （`natCastR`、`intCastR`、`ofNatR` 讓字面值 `0`、`1` 與本庫的 `Zero`／`One` 定義上一致）。
- `toIsLinearOrder`、`toLawfulOrderLT`、`toOrderedRing`：任意 `LinearOrderedField F`
  都是 core 的線性序與有序環（本庫的 `<` 定義為 `≤ ∧ ≠`）。

橋接之後 `grind` 能做：

- 任意交換環上的**環恆等式**（含減法、消去）——`ring_ac` 做不到的消去也可以；
- 任意有序域上的**線性不等式**（`linarith` 的功能）；
- `Real` 上帶字面值的式子，例如 `x + x = 2 * x`。

刻意不做：core 的 `Lean.Grind.Field`。它要求 `inv 0 = 0`，本庫的 `Field.inv` 對 `0` 沒有規定；
含除法的式子要先手動化成乘法。使用政策見 `doc/dev-guide.md` §5。

依賴：`Order`（因而也依賴 `Algebra`）。實例的優先度都設為 `low`，不影響既有的實例搜尋。
-/

import Minilib.Order

set_option autoImplicit false

namespace Minilib
namespace GrindBridge

open Ring CommRing

section Ring

variable {R : Type} [CommRing R]

/-- 自然數嵌入（橋接用）：`0 ↦ 0`、`n + 1 ↦ natCastR n + 1`。 -/
def natCastR : Nat → R
  | 0 => 0
  | n + 1 => natCastR n + 1

/-- 整數嵌入（橋接用）。 -/
def intCastR : Int → R
  | .ofNat n => natCastR n
  | .negSucc n => -natCastR (n + 1)

/-- 字面值：`0`、`1` 給本庫既有的 `0`、`1`（定義上一致），其餘給 `natCastR`。 -/
@[instance_reducible] def ofNatR : (n : Nat) → OfNat R n
  | 0 => ⟨0⟩
  | 1 => ⟨1⟩
  | n + 2 => ⟨natCastR (n + 2)⟩

theorem ofNatR_eq (n : Nat) : (ofNatR (R := R) n).ofNat = natCastR n := by
  match n with
  | 0 => rfl
  | 1 => show (1 : R) = 0 + 1; rw [zero_add]
  | _ + 2 => rfl

theorem natCastR_add (m n : Nat) : natCastR (R := R) (m + n) = natCastR m + natCastR n := by
  induction n with
  | zero => show natCastR m = natCastR m + 0; rw [add_zero]
  | succ n ih => show natCastR (m + n) + 1 = natCastR m + (natCastR n + 1); rw [ih, add_assoc]

theorem intCastR_neg (i : Int) : intCastR (R := R) (-i) = -intCastR i := by
  match i with
  | .ofNat 0 => show (0 : R) = -0; rw [neg_zero]
  | .ofNat (n + 1) => rfl
  | .negSucc n => show natCastR (n + 1) = - -natCastR (n + 1); rw [neg_neg]

/-- **交換環的橋接**。必須是 `@[reducible]`：`grind` 只在 reducible 透明度下比對實例。 -/
@[reducible] instance (priority := low) toGrindCommRing : Lean.Grind.CommRing R where
  natCast := ⟨natCastR⟩
  ofNat := ofNatR
  nsmul := ⟨fun n a => natCastR n * a⟩
  npow := ⟨fun a n => npow a n⟩
  intCast := ⟨intCastR⟩
  zsmul := ⟨fun i a => intCastR i * a⟩
  sub := fun a b => a + -b
  add_zero := add_zero
  add_comm := add_comm
  add_assoc := add_assoc
  mul_assoc := mul_assoc
  mul_one := mul_one
  one_mul := one_mul
  left_distrib := left_distrib
  right_distrib := right_distrib
  zero_mul := zero_mul
  mul_zero := mul_zero
  pow_zero := fun _ => rfl
  pow_succ := fun _ _ => rfl
  ofNat_succ := fun n => by
    show (ofNatR (R := R) (n + 1)).ofNat = (ofNatR n).ofNat + (ofNatR 1).ofNat
    rw [ofNatR_eq, ofNatR_eq, ofNatR_eq]; exact natCastR_add n 1
  ofNat_eq_natCast := fun n => ofNatR_eq n
  nsmul_eq_natCast_mul := fun _ _ => rfl
  neg_add_cancel := add_left_neg
  sub_eq_add_neg := fun _ _ => rfl
  neg_zsmul := fun i a => by
    show intCastR (-i) * a = -(intCastR i * a)
    rw [intCastR_neg, neg_mul]
  zsmul_natCast_eq_nsmul := fun _ _ => rfl
  intCast_ofNat := fun n => by
    show intCastR (Int.ofNat n) = (ofNatR n).ofNat
    rw [ofNatR_eq]; rfl
  intCast_neg := intCastR_neg
  mul_comm := mul_comm

end Ring

section Order

open LinearOrderedField

variable {F : Type} [LinearOrderedField F]

/-- **線性序的橋接**。 -/
instance (priority := low) toIsLinearOrder : Std.IsLinearOrder F where
  le_refl := LinearOrderedField.le_refl
  le_trans := LinearOrderedField.le_trans
  le_antisymm := LinearOrderedField.le_antisymm
  le_total := LinearOrderedField.le_total

/-- 本庫的 `<` 是 `≤ ∧ ≠`，與 core 的 `a ≤ b ∧ ¬ b ≤ a` 等價。 -/
instance (priority := low) toLawfulOrderLT : Std.LawfulOrderLT F where
  lt_iff a b := ⟨fun h => ⟨h.1, fun h' => h.2 (LinearOrderedField.le_antisymm a b h.1 h')⟩,
    fun h => ⟨h.1, fun e => h.2 (e ▸ LinearOrderedField.le_refl a)⟩⟩

/-- **有序環的橋接**：加法保序、`0 < 1`、乘正數保持嚴格序。 -/
instance (priority := low) toOrderedRing : Lean.Grind.OrderedRing F where
  add_le_left_iff c := ⟨fun h => add_le_add_right h c, fun h => by
    have := add_le_add_right h (-c)
    rwa [add_assoc, add_right_neg, add_zero, add_assoc, add_right_neg, add_zero] at this⟩
  zero_lt_one := zero_lt_one
  mul_lt_mul_of_pos_left h hc := mul_lt_mul_left h hc
  mul_lt_mul_of_pos_right h hc := mul_lt_mul_right h hc

end Order

end GrindBridge

/-! ## 示範：橋接之後 `grind` 能證的式子 -/

section Demo

open Ring CommRing

/-- 交換環：含減法與消去的恆等式（`ring_ac` 不會消去 `c * a` 與 `-(a * c)`）。 -/
theorem grind_demo_ring {R : Type} [CommRing R] (a b c : R) :
    a * (b - c) + c * a = a * b := by grind

/-- 交換環：由假設代入。 -/
theorem grind_demo_subst {R : Type} [CommRing R] (a b : R) (h : a = b) :
    a * a - b * b = 0 := by grind

open LinearOrderedField in
/-- 有序域：線性不等式（`linarith` 型）。 -/
theorem grind_demo_linear {F : Type} [LinearOrderedField F] (x δ ε : F)
    (h : x < δ) (h2 : δ ≤ ε) : x - ε < 0 := by grind

end Demo

end Minilib
