/-
# Minilib.LebesgueInt

**Lebesgue 積分 (1)：可測函數與分層和**。**本層零公理**（用到完備性），依賴 `MeasureCont`。

在有限測度空間 `(α, M, μ)` 上：

- `Measurable f`：每個上水平集 `{f > c}` 可測。
- 分層和 **`L n f = Σ_{k < 4ⁿ} 2⁻ⁿ·μ{f > (k + 1)2⁻ⁿ}`**（把 `f` 在 `[0, 2ⁿ]` 內以 `2⁻ⁿ` 為刻度分層）。
- **`L_mono_n`**：`L n f ≤ L (n + 1) f`（每一層拆成兩個半層）；**`L_mono_f`**：`f ≤ g` ⇒ `L n f ≤ L n g`。
- **`HasLInt f I`**：`L n f → I`（非負可測 `f` 的 Lebesgue 積分）；有上界即存在（`hasLInt_of_bdd`）。
- `dy_tendsTo`：`2⁻ⁿ → 0`。
-/

import Minilib.MeasureCont

set_option autoImplicit false

namespace Minilib

namespace MeasureTheory

open Set LinearOrderedField Ring CommRing Field Real Series RealAnalysis

variable {α : Type} {M : SigmaAlgebra α}

/-- 可測函數：每個 `{f > c}` 可測。 -/
def Measurable (M : SigmaAlgebra α) (f : α → Real) : Prop := ∀ c, M.meas (fun x => c < f x)

/-- 上水平集。 -/
def above (f : α → Real) (c : Real) : Set α := fun x => c < f x

/-- `2ⁿ`（實數）。 -/
noncomputable def p2 : Nat → Real
  | 0 => 1
  | n + 1 => (1 + 1) * p2 n

theorem p2_pos : ∀ n, 0 < p2 n
  | 0 => zero_lt_one
  | n + 1 => mul_pos (by grind) (p2_pos n)

/-- 刻度 `2⁻ⁿ`。 -/
noncomputable def dy (n : Nat) : Real := inv (p2 n)

theorem dy_pos (n : Nat) : 0 < dy n := inv_pos (p2_pos n)

theorem dy_succ (n : Nat) : dy n = dy (n + 1) + dy (n + 1) := by
  unfold dy
  have h1 := mul_inv_cancel (p2 n) (fun e => (p2_pos n).2 e.symm)
  have h2 := mul_inv_cancel (p2 (n + 1)) (fun e => (p2_pos (n + 1)).2 e.symm)
  have e : p2 (n + 1) = (1 + 1) * p2 n := rfl
  rw [e] at h2
  -- `inv (2p) = inv p / 2`
  have : inv (p2 n) = (1 + 1) * inv ((1 + 1) * p2 n) := by
    calc inv (p2 n) = inv (p2 n) * ((1 + 1) * p2 n * inv ((1 + 1) * p2 n)) := by rw [h2, mul_one]
      _ = (1 + 1) * inv ((1 + 1) * p2 n) * (p2 n * inv (p2 n)) := by grind
      _ = _ := by rw [h1, mul_one]
  rw [e, this]; grind

theorem dy_p2 (n : Nat) : dy n * p2 n = 1 := by
  unfold dy; rw [CommRing.mul_comm]; exact mul_inv_cancel _ (fun e => (p2_pos n).2 e.symm)

/-- **分層和**。 -/
noncomputable def L (m : FiniteMeasure M) (n : Nat) (f : α → Real) : Real :=
  partialSum (fun k => dy n * m.μ (above f (natCast (k + 1) * dy n))) (4 ^ n)

variable (m : FiniteMeasure M)

theorem above_anti (f : α → Real) {c d : Real} (h : c ≤ d) : above f d ⊆ above f c := fun _ hx =>
  lt_of_le_of_lt h hx

theorem above_meas {f : α → Real} (hf : Measurable M f) (c : Real) : M.meas (above f c) := hf c

theorem partialSum_nonneg {u : Nat → Real} (h : ∀ k, 0 ≤ u k) : ∀ n, 0 ≤ partialSum u n
  | 0 => le_refl _
  | n + 1 => by show 0 ≤ partialSum u n + u n; have := partialSum_nonneg h n; have := h n; grind

theorem partialSum_le {u v : Nat → Real} (h : ∀ k, u k ≤ v k) : ∀ n, partialSum u n ≤ partialSum v n
  | 0 => le_refl _
  | n + 1 => by show partialSum u n + u n ≤ partialSum v n + v n; have := partialSum_le h n; have := h n; grind

theorem partialSum_add_len (u : Nat → Real) (a : Nat) : ∀ b, partialSum u (a + b) = partialSum u a + partialSum (fun k => u (a + k)) b
  | 0 => by show partialSum u a = partialSum u a + 0; grind
  | b + 1 => by
    show partialSum u (a + b) + u (a + b) = partialSum u a + (partialSum (fun k => u (a + k)) b + u (a + b))
    rw [partialSum_add_len u a b]; grind

theorem partialSum_pairs (u : Nat → Real) : ∀ N, partialSum u (N + N) = partialSum (fun k => u (k + k) + u (k + k + 1)) N
  | 0 => rfl
  | N + 1 => by
    rw [show N + 1 + (N + 1) = N + N + 1 + 1 by omega]
    show partialSum u (N + N) + u (N + N) + u (N + N + 1) = partialSum (fun k => u (k + k) + u (k + k + 1)) N + (u (N + N) + u (N + N + 1))
    rw [partialSum_pairs u N]; grind

theorem sumC {u v : Nat → Real} {n : Nat} (h : ∀ k, k < n → u k = v k) : partialSum u n = partialSum v n := by
  induction n with
  | zero => rfl
  | succ n ih => show partialSum u n + u n = partialSum v n + v n; rw [ih (fun k hk => h k (by omega)), h n (by omega)]

theorem L_nonneg (n : Nat) (f : α → Real) (hf : Measurable M f) : 0 ≤ L m n f :=
  partialSum_nonneg (fun k => mul_nonneg (le_of_lt (dy_pos n)) (m.nonneg _ (hf _))) _

/-- **`L n f ≤ L (n + 1) f`**。 -/
theorem L_mono_n (n : Nat) {f : α → Real} (hf : Measurable M f) : L m n f ≤ L m (n + 1) f := by
  unfold L
  have hd := dy_succ n
  have hpos := dy_pos (n + 1)
  rw [show 4 ^ (n + 1) = (4 ^ n + 4 ^ n) + (4 ^ n + 4 ^ n) by rw [Nat.pow_succ]; omega,
    partialSum_add_len, partialSum_pairs]
  have rest : 0 ≤ partialSum (fun k => dy (n + 1) * m.μ (above f (natCast (4 ^ n + 4 ^ n + k + 1) * dy (n + 1))))
      (4 ^ n + 4 ^ n) :=
    partialSum_nonneg (fun k => mul_nonneg (le_of_lt hpos) (m.nonneg _ (hf _))) _
  have pair : ∀ k, dy n * m.μ (above f (natCast (k + 1) * dy n))
      ≤ dy (n + 1) * m.μ (above f (natCast (k + k + 1) * dy (n + 1)))
        + dy (n + 1) * m.μ (above f (natCast (k + k + 1 + 1) * dy (n + 1))) := fun k => by
    have e1 : natCast (k + k + 1 + 1) * dy (n + 1) = natCast (k + 1) * dy n := by
      rw [hd, show k + k + 1 + 1 = (k + 1) + (k + 1) by omega, natCast_add]; grind
    have e2 : natCast (k + k + 1) * dy (n + 1) ≤ natCast (k + 1) * dy n := by
      rw [← e1, show (natCast (k + k + 1 + 1) : Real) = natCast (k + k + 1) + 1 from rfl]
      generalize (natCast (k + k + 1) : Real) = c; grind
    have hμ : m.μ (above f (natCast (k + 1) * dy n)) ≤ m.μ (above f (natCast (k + k + 1) * dy (n + 1))) :=
      m.mono (hf _) (hf _) (above_anti f e2)
    rw [e1]
    generalize m.μ (above f (natCast (k + 1) * dy n)) = A at hμ ⊢
    generalize m.μ (above f (natCast (k + k + 1) * dy (n + 1))) = B at hμ ⊢
    have h1 : dy n * A = dy (n + 1) * A + dy (n + 1) * A := by rw [hd]; grind
    have := mul_le_mul_right hμ (le_of_lt hpos)
    grind
  have := partialSum_le pair (4 ^ n)
  grind

/-- **`f ≤ g` ⇒ `L n f ≤ L n g`**。 -/
theorem L_mono_f (n : Nat) {f g : α → Real} (hf : Measurable M f) (hg : Measurable M g) (h : ∀ x, f x ≤ g x) :
    L m n f ≤ L m n g :=
  partialSum_le (fun k => mul_le_mul_left (m.mono (hf _) (hg _) (fun x hx => lt_of_lt_of_le hx (h x))) _
    (le_of_lt (dy_pos n))) _

/-- **Lebesgue 積分**（非負可測函數）：`∫ f dμ = I`。 -/
def HasLInt (f : α → Real) (I : Real) : Prop := SeqTendsTo (fun n => L m n f) I

theorem L_mono_le {f : α → Real} (hf : Measurable M f) {i j : Nat} (hij : i ≤ j) : L m i f ≤ L m j f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction k with
  | zero => exact le_refl _
  | succ k ih => exact le_trans _ _ _ (ih (by omega)) (L_mono_n m (i + k) hf)

/-- 有上界 ⇒ 積分存在。 -/
theorem hasLInt_of_bdd {f : α → Real} (hf : Measurable M f) {B : Real} (hB : ∀ n, L m n f ≤ B) :
    ∃ I, HasLInt m f I ∧ I ≤ B := by
  obtain ⟨I, hI⟩ := monotone_convergence (fun n => L_mono_n m n hf) ⟨B, hB⟩
  exact ⟨I, hI.1, lim_le_of_le hB hI.1⟩

theorem L_le_int {f : α → Real} (hf : Measurable M f) {I : Real} (hI : HasLInt m f I) (n : Nat) : L m n f ≤ I :=
  le_lim_of_mono (fun n => L_mono_n m n hf) hI n

/-! ## 刻度趨於 0 -/

attribute [local instance] Classical.propDecidable

theorem natCast_pow2 : ∀ n : Nat, (natCast (2 ^ n) : Real) = p2 n
  | 0 => by show natCast 0 + 1 = (1 : Real); rw [show natCast 0 = (0 : Real) from rfl]; grind
  | n + 1 => by
    rw [Nat.pow_succ, show 2 ^ n * 2 = 2 ^ n + 2 ^ n by omega, natCast_add, natCast_pow2 n]
    show p2 n + p2 n = (1 + 1) * p2 n; grind

theorem pow2_le_pow4 : ∀ n : Nat, 2 ^ n ≤ 4 ^ n
  | 0 => Nat.le_refl _
  | n + 1 => by rw [Nat.pow_succ, Nat.pow_succ]; have := pow2_le_pow4 n; omega

theorem one_le_pow2 : ∀ n : Nat, 1 ≤ 2 ^ n
  | 0 => Nat.le_refl _
  | n + 1 => by rw [Nat.pow_succ]; have := one_le_pow2 n; omega

theorem partialSum_const (c : Real) : ∀ n, partialSum (fun _ => c) n = natCast n * c
  | 0 => by show (0 : Real) = 0 * c; grind
  | n + 1 => by show partialSum (fun _ => c) n + c = (natCast n + 1) * c; rw [partialSum_const c n]; grind

theorem partialSum_zero' : ∀ n, partialSum (fun _ => (0 : Real)) n = 0
  | 0 => rfl
  | n + 1 => by show partialSum (fun _ => (0 : Real)) n + 0 = 0; rw [partialSum_zero' n]; grind

theorem succ_le_pow2 : ∀ n : Nat, n + 1 ≤ 2 ^ n
  | 0 => Nat.le_refl _
  | k + 1 => by rw [Nat.pow_succ]; have := succ_le_pow2 k; omega

theorem dy_tendsTo : SeqTendsTo dy 0 := fun ε hε => by
  obtain ⟨N, hN⟩ := archimedean (inv ε)
  refine ⟨N, fun n hn => ?_⟩
  rw [show dy n - 0 = dy n by grind, abs_of_nonneg (le_of_lt (dy_pos n))]
  have hge : (natCast n : Real) + 1 ≤ p2 n := by
    rw [← natCast_pow2]
    have : n + 1 ≤ 2 ^ n := succ_le_pow2 n
    have := natCast_add (n + 1) (2 ^ n - (n + 1)); rw [show n + 1 + (2 ^ n - (n + 1)) = 2 ^ n by omega] at this
    rw [this, natCast_add]; have := natCast_nonneg (2 ^ n - (n + 1))
    have : (natCast 1 : Real) = 1 := by show natCast 0 + 1 = (1 : Real); rw [show natCast 0 = (0 : Real) from rfl]; grind
    grind
  have hNn : (natCast N : Real) ≤ natCast n := by
    have := natCast_add N (n - N); rw [show N + (n - N) = n by omega] at this
    rw [this]; have := natCast_nonneg (n - N); grind
  have ie := mul_inv_cancel ε (fun e => hε.2 e.symm)
  have hp := dy_p2 n
  have m1 := mul_lt_mul_left (show inv ε < p2 n by grind) hε
  rw [ie] at m1
  rcases le_total ε (dy n) with h | h
  · exfalso; have := mul_le_mul_right h (le_of_lt (p2_pos n)); grind
  · rcases em (dy n = ε) with e | e
    · exfalso; rw [e] at hp; grind
    · exact ⟨h, e⟩


end MeasureTheory

end Minilib
