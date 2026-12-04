/-
# Minilib.LatticeRiemann

**格點上的 Riemann 和**：`yᵢ = c + (k₀ + i)h`，第一個格點落在 `(a, a + h]`、最後一個落在 `(b − h, b]`，
則 `h → 0` 時 `Σᵢ h f(yᵢ) → ∫ₐᵇ f`（對位移 `c` 一致）。**本層零公理**（用到完備性），依賴 `Integral`。

- `telescope_integral`：`∫_{y₀}^{y_m} f = Σ_{i<m} ∫_{yᵢ}^{yᵢ₊₁} f`。
- 每一段 `|h f(yᵢ) − ∫_{yᵢ}^{yᵢ₊₁} f| ≤ hη`（一致連續）；兩端 `∫ₐ^{y₀}`、`∫_b^{y_{m+1}}` 至多 `h(|f| + η)`。
- **`lattice_riemann`**。
-/

import Minilib.Integral

set_option autoImplicit false

namespace Minilib

namespace Integral

open LinearOrderedField Ring CommRing Field Real RealAnalysis Series

variable {f : Real → Real}

theorem continuousOn_of_all (hf : ∀ x, ContinuousAt f x) (a b : Real) : ContinuousOn f a b := fun x _ _ => hf x

/-- 格點 `c + (k₀ + i)h`。 -/
noncomputable def lat (c h : Real) (k0 i : Nat) : Real := c + natCast (k0 + i) * h

theorem lat_succ (c h : Real) (k0 i : Nat) : lat c h k0 (i + 1) = lat c h k0 i + h := by
  unfold lat; rw [show k0 + (i + 1) = (k0 + i) + 1 by omega, show natCast (k0 + i + 1) = natCast (k0 + i) + (1 : Real) from rfl]
  grind

theorem lat_mono {c h : Real} (hh : 0 ≤ h) (k0 : Nat) {i j : Nat} (hij : i ≤ j) : lat c h k0 i ≤ lat c h k0 j := by
  induction j with
  | zero => rw [show i = 0 by omega]; exact le_refl _
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · rw [lat_succ]; have := ih (by omega); grind
    · rw [show i = j + 1 by omega]; exact le_refl _

/-- **伸縮**：`∫_{y₀}^{y_m} f = Σ_{i<m} ∫_{yᵢ}^{yᵢ₊₁} f`。 -/
theorem telescope_integral (hf : ∀ x, ContinuousAt f x) {c h : Real} (hh : 0 ≤ h) (k0 : Nat) : ∀ m,
    integral f (lat c h k0 0) (lat c h k0 m) = partialSum (fun i => integral f (lat c h k0 i) (lat c h k0 (i + 1))) m
  | 0 => by
    show integral f _ _ = 0
    have := integral_bounds (f := f) (m := f (lat c h k0 0)) (M := f (lat c h k0 0)) (le_refl (lat c h k0 0))
      (continuousOn_of_all hf _ _)
      (fun x h1 h2 => by rw [le_antisymm _ _ h2 h1]; exact le_refl _)
      (fun x h1 h2 => by rw [le_antisymm _ _ h2 h1]; exact le_refl _)
    grind
  | m + 1 => by
    show _ = partialSum _ m + _
    rw [← telescope_integral hf hh k0 m]
    exact integral_add_interval (lat_mono hh k0 (Nat.zero_le m)) (lat_mono hh k0 (Nat.le_succ m))
      (continuousOn_of_all hf _ _)

/-- 在 `[y, y + ℓ]` 上 `|f − f(y)| < η` ⇒ `|∫_y^{y+ℓ} f − ℓ f(y)| ≤ ℓη`。 -/
theorem integral_near_const (hf : ∀ x, ContinuousAt f x) {y ℓ η : Real} (hℓ : 0 ≤ ℓ)
    (h : ∀ x, y ≤ x → x ≤ y + ℓ → LinearOrderedField.abs (f x - f y) < η) :
    -(ℓ * η) ≤ integral f y (y + ℓ) - ℓ * f y ∧ integral f y (y + ℓ) - ℓ * f y ≤ ℓ * η := by
  have := integral_bounds (f := f) (m := f y - η) (M := f y + η) (show y ≤ y + ℓ by grind) (continuousOn_of_all hf _ _)
    (fun x h1 h2 => by have := h x h1 h2; grind [LinearOrderedField.abs])
    (fun x h1 h2 => by have := h x h1 h2; grind [LinearOrderedField.abs])
  rw [show y + ℓ - y = ℓ by grind] at this
  constructor <;> grind

/-- 每項 `|tᵢ| ≤ B` ⇒ `|Σ_{i<n} tᵢ| ≤ nB`（兩側形式）。 -/
theorem partialSum_two_sided {t : Nat → Real} {B : Real} : ∀ n, (∀ i, i < n → -B ≤ t i ∧ t i ≤ B) →
    -(natCast n * B) ≤ partialSum t n ∧ partialSum t n ≤ natCast n * B
  | 0, _ => by show -(0 * B) ≤ (0 : Real) ∧ (0 : Real) ≤ 0 * B; constructor <;> grind
  | n + 1, h => by
    have ih := partialSum_two_sided n (fun i hi => h i (by omega))
    have hn := h n (by omega)
    show -((natCast n + 1) * B) ≤ partialSum t n + t n ∧ partialSum t n + t n ≤ (natCast n + 1) * B
    constructor <;> grind

theorem exists_small {x y z : Real} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    ∃ t, 0 < t ∧ t ≤ x ∧ t ≤ y ∧ t ≤ z := by
  rcases le_total x y with h1 | h1 <;> rcases le_total x z with h2 | h2 <;> rcases le_total y z with h3 | h3
  all_goals first
    | exact ⟨x, hx, le_refl x, by grind, by grind⟩
    | exact ⟨y, hy, by grind, le_refl y, by grind⟩
    | exact ⟨z, hz, by grind, by grind, le_refl z⟩

theorem key_alg (S P1 P2 P3 : Real) : S - (P1 + P2) = (S - (P2 + P3)) - P1 + P3 := by grind

theorem abs_two_sided {x B C : Real} (h1 : -B ≤ x) (h2 : x ≤ C) (hBC : B ≤ C) :
    LinearOrderedField.abs x ≤ C := by grind [LinearOrderedField.abs]

/-- 端點積分的界。 -/
theorem bound_end {I ℓ y η h : Real}
    (hb : -(ℓ * η) ≤ I - ℓ * y ∧ I - ℓ * y ≤ ℓ * η)
    (hg : LinearOrderedField.abs (ℓ * y) ≤ ℓ * LinearOrderedField.abs y)
    (h1 : ℓ * LinearOrderedField.abs y ≤ h * LinearOrderedField.abs y) (h2 : ℓ * η ≤ h * η) :
    LinearOrderedField.abs I ≤ h * LinearOrderedField.abs y + h * η := by
  have := le_abs_self (ℓ * y); have := neg_le_abs_self (ℓ * y)
  obtain ⟨b1, b2⟩ := hb
  grind [LinearOrderedField.abs]

theorem final_combine {X Y Z A η ε h F fa fb : Real}
    (T1 : LinearOrderedField.abs X ≤ A * η)
    (T2 : LinearOrderedField.abs Y ≤ h * LinearOrderedField.abs fa + h * η)
    (T3 : LinearOrderedField.abs Z ≤ h * LinearOrderedField.abs fb + h * η)
    (hAη : A * η + A * η = ε) (hFh : h * F + h * F ≤ ε)
    (hF : F = LinearOrderedField.abs fa + LinearOrderedField.abs fb + η + η + 1) (hh : 0 ≤ h) :
    LinearOrderedField.abs (X - Y + Z) ≤ ε := by
  have t1 := abs_triangle (X + -Y) Z
  have t2 := abs_triangle X (-Y)
  have t3 : LinearOrderedField.abs (-Y) = LinearOrderedField.abs Y := abs_neg Y
  have hF' : h * F = h * LinearOrderedField.abs fa + h * LinearOrderedField.abs fb + h * η + h * η + h := by
    rw [hF]; grind
  rw [show X - Y + Z = X + -Y + Z by grind]
  grind

/-- **格點 Riemann 和收斂到積分**（對位移一致）。 -/
theorem lattice_riemann (hf : ∀ x, ContinuousAt f x) {a b : Real} (hab : a < b) {ε : Real} (hε : 0 < ε) :
    ∃ h0, 0 < h0 ∧ ∀ (h c : Real) (k0 m : Nat), 0 < h → h ≤ h0 →
      a < lat c h k0 0 → lat c h k0 0 ≤ a + h → lat c h k0 m ≤ b → b < lat c h k0 (m + 1) →
      LinearOrderedField.abs (partialSum (fun i => h * f (lat c h k0 i)) (m + 1) - integral f a b) ≤ ε := by
  obtain ⟨A, hA⟩ : ∃ A, A = b - a + 1 := ⟨_, rfl⟩
  have hA0 : 0 < A := by grind
  obtain ⟨η, hη⟩ : ∃ η, η = ε * inv (A + A) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; exact mul_pos hε (inv_pos (by grind))
  have hAη : A * η + A * η = ε := by
    rw [hη]; have := mul_inv_cancel (A + A) (fun e => (show (0 : Real) < A + A by grind).2 e.symm); grind
  obtain ⟨δ, hδ0, hδ⟩ := heine_cantor (show a - 1 ≤ b + 1 by grind) (continuousOn_of_all hf _ _) η hη0
  obtain ⟨F, hF⟩ : ∃ F, F = LinearOrderedField.abs (f a) + LinearOrderedField.abs (f b) + η + η + 1 := ⟨_, rfl⟩
  have hF0 : 0 < F := by rw [hF]; have := abs_nonneg (f a); have := abs_nonneg (f b); grind
  have h2 : (0 : Real) < 1 + 1 := by grind
  obtain ⟨h0, h00, h01, h02, h03⟩ := exists_small zero_lt_one (mul_pos hδ0 (inv_pos h2))
    (mul_pos hε (inv_pos (show (0 : Real) < F + F by grind)))
  refine ⟨h0, h00, fun h c k0 m hh hh0 ha1 ha2 hb1 hb2 => ?_⟩
  -- 尺寸
  have hδh : h < δ := by
    have i2 := mul_inv_cancel (1 + 1 : Real) (fun e => h2.2 e.symm)
    have hpos : 0 < δ * inv (1 + 1) := mul_pos hδ0 (inv_pos h2)
    have : δ * inv (1 + 1) + δ * inv (1 + 1) = δ := by
      have : δ * inv (1 + 1) + δ * inv (1 + 1) = δ * ((1 + 1) * inv (1 + 1)) := by grind
      rw [this, i2, mul_one]
    grind
  have hFh : h * F + h * F ≤ ε := by
    have h1 := mul_le_mul_right (le_trans _ _ _ hh0 h03) (le_of_lt hF0)
    have iF := mul_inv_cancel (F + F) (fun e => (show (0 : Real) < F + F by grind).2 e.symm)
    have e : ε * inv (F + F) * F + ε * inv (F + F) * F = ε := by
      have : ε * inv (F + F) * F + ε * inv (F + F) * F = ε * ((F + F) * inv (F + F)) := by grind
      rw [this, iF, mul_one]
    grind
  -- 每一點都在 `[a − 1, b + 1]` 內
  have hin : ∀ i, i ≤ m + 1 → a - 1 ≤ lat c h k0 i ∧ lat c h k0 i ≤ b + 1 := fun i hi => by
    have := lat_mono (c := c) (le_of_lt hh) k0 (Nat.zero_le i)
    have := lat_mono (c := c) (le_of_lt hh) k0 hi
    have := lat_succ c h k0 m
    grind
  have close : ∀ y x, a - 1 ≤ y → y ≤ b + 1 → a - 1 ≤ x → x ≤ b + 1 → y ≤ x → x ≤ y + h →
      LinearOrderedField.abs (f x - f y) < η := fun y x h1 h2 h3 h4 h5 h6 =>
    hδ x y h3 h4 h1 h2 (by grind [LinearOrderedField.abs])
  -- 中間：每一段
  have hterm : ∀ i, i < m + 1 → -(h * η) ≤ h * f (lat c h k0 i) - integral f (lat c h k0 i) (lat c h k0 (i + 1))
      ∧ h * f (lat c h k0 i) - integral f (lat c h k0 i) (lat c h k0 (i + 1)) ≤ h * η := fun i hi => by
    have hi1 := hin i (by omega); have hi2 := hin (i + 1) (by omega)
    rw [lat_succ] at hi2 ⊢
    have := integral_near_const hf (le_of_lt hh) (fun x h1 h3 =>
      close _ x hi1.1 hi1.2 (by grind) (by grind) h1 h3)
    constructor <;> grind
  have hsum := partialSum_two_sided (m + 1) hterm
  rw [show partialSum (fun i => h * f (lat c h k0 i) - integral f (lat c h k0 i) (lat c h k0 (i + 1))) (m + 1)
      = partialSum (fun i => h * f (lat c h k0 i)) (m + 1)
        - partialSum (fun i => integral f (lat c h k0 i) (lat c h k0 (i + 1))) (m + 1) from partialSum_sub _ _ _,
    ← telescope_integral hf (le_of_lt hh) k0 (m + 1)] at hsum
  -- `(m+1)h = y_{m+1} − y₀ ≤ A`
  have hlen : natCast (m + 1) * h = lat c h k0 (m + 1) - lat c h k0 0 := by
    unfold lat; rw [Nat.add_zero, natCast_add k0 (m + 1)]; grind
  have hlenA : natCast (m + 1) * h ≤ A := by rw [hlen, hA]; grind
  have hmη := mul_le_mul_right hlenA (le_of_lt hη0)
  -- 兩端
  have e1 := integral_add_interval (f := f) (le_of_lt ha1) (show lat c h k0 0 ≤ b by
    have := lat_mono (c := c) (le_of_lt hh) k0 (Nat.zero_le m); grind) (continuousOn_of_all hf _ _)
  have e2 := integral_add_interval (f := f) (show lat c h k0 0 ≤ b by
    have := lat_mono (c := c) (le_of_lt hh) k0 (Nat.zero_le m); grind) (le_of_lt hb2) (continuousOn_of_all hf _ _)
  have bA := integral_near_const hf (y := a) (ℓ := lat c h k0 0 - a) (η := η) (by grind) (fun x h1 h3 =>
    close a x (by grind) (by grind) (by grind) (by grind) h1 (by grind))
  have bB := integral_near_const hf (y := b) (ℓ := lat c h k0 (m + 1) - b) (η := η) (by grind) (fun x h1 h3 =>
    close b x (by grind) (by grind) (by grind) (by have := (hin (m + 1) (Nat.le_refl _)).2; grind) h1
      (by rw [lat_succ] at hb2 h3; grind))
  rw [show a + (lat c h k0 0 - a) = lat c h k0 0 by grind] at bA
  rw [show b + (lat c h k0 (m + 1) - b) = lat c h k0 (m + 1) by grind] at bB
  -- `|ℓ f(a)| ≤ h|f(a)|` 等
  have la : lat c h k0 0 - a ≤ h := by grind
  have lb : lat c h k0 (m + 1) - b ≤ h := by rw [lat_succ] at hb2 ⊢; grind
  have fa1 := mul_le_mul_right la (abs_nonneg (f a))
  have fb1 := mul_le_mul_right lb (abs_nonneg (f b))
  have fa2 := mul_le_mul_right la (le_of_lt hη0)
  have fb2 := mul_le_mul_right lb (le_of_lt hη0)
  have ga : LinearOrderedField.abs ((lat c h k0 0 - a) * f a) ≤ (lat c h k0 0 - a) * LinearOrderedField.abs (f a) := by
    rw [LinearOrderedField.abs_mul, abs_of_nonneg (show 0 ≤ lat c h k0 0 - a by grind)]; exact le_refl _
  have gb : LinearOrderedField.abs ((lat c h k0 (m + 1) - b) * f b)
      ≤ (lat c h k0 (m + 1) - b) * LinearOrderedField.abs (f b) := by
    rw [LinearOrderedField.abs_mul, abs_of_nonneg (show 0 ≤ lat c h k0 (m + 1) - b by grind)]; exact le_refl _
  have key : partialSum (fun i => h * f (lat c h k0 i)) (m + 1) - integral f a b
      = (partialSum (fun i => h * f (lat c h k0 i)) (m + 1) - integral f (lat c h k0 0) (lat c h k0 (m + 1)))
        - integral f a (lat c h k0 0) + integral f b (lat c h k0 (m + 1)) := by
    rw [show integral f (lat c h k0 0) (lat c h k0 (m + 1))
        = integral f (lat c h k0 0) b + integral f b (lat c h k0 (m + 1)) from e2]
    rw [e1]; exact key_alg _ _ _ _
  rw [key]
  have hmη' : natCast (m + 1) * (h * η) ≤ A * η := by rw [← mul_assoc]; exact hmη
  have T1 := abs_two_sided hsum.1 (le_trans _ _ _ hsum.2 hmη') hmη'
  have T2 := bound_end bA ga fa1 fa2
  have T3 := bound_end bB gb fb1 fb2
  exact final_combine T1 T2 T3 hAη hFh hF (le_of_lt hh)

end Integral

end Minilib
