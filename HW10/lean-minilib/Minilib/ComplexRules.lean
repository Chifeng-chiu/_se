/-
# Minilib.ComplexRules

**複導數的運算法則**。**本層零公理**（用到完備性：平方根），依賴 `ComplexDeriv`、`PolyCalculus`。

- `of_bound`：只要誤差 `≤ K·ε·|w − z|`（`K > 0` 固定）就是複可微——省去每次把 `ε` 拆開。
- `cderiv_lip`：可微點附近 `|f(w) − f(z)| ≤ (|f'| + 1)|w − z|`。
- **和**：`(f + g)' = f' + g'`；**積**：`(fg)' = f'g + fg'`；**合成**：`(f ∘ g)' = f'(g z)·g'`。
- **`hasCDerivAt_eval`**：多項式處處複可微（全純），導數是形式導數。
-/

import Minilib.ComplexDeriv
import Minilib.PolyCalculus

set_option autoImplicit false

namespace Minilib

namespace Complex

open LinearOrderedField Ring CommRing Real

theorem hasCDerivAt_congr {f : Complex → Complex} {z d d' : Complex} (h : HasCDerivAt f z d) (e : d = d') :
    HasCDerivAt f z d' := e ▸ h

/-- 誤差界帶常數 `K` 的版本。 -/
theorem of_bound {f : Complex → Complex} {z d : Complex} {K : Real} (hK : 0 < K)
    (h : ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ w, abs (w - z) < δ → abs (f w - f z - d * (w - z)) ≤ K * ε * abs (w - z)) :
    HasCDerivAt f z d := fun ε hε => by
  obtain ⟨δ, hδ, hb⟩ := h (ε * Field.inv K) (mul_pos hε (inv_pos hK))
  refine ⟨δ, hδ, fun w hw => ?_⟩
  have e : K * (ε * Field.inv K) = ε := by
    rw [show K * (ε * Field.inv K) = ε * (K * Field.inv K) by grind, Field.mul_inv_cancel K (fun e => hK.2 e.symm),
      mul_one]
  have := hb w hw; rw [e] at this; exact this

/-- 可微點附近的 Lipschitz 估計。 -/
theorem cderiv_lip {f : Complex → Complex} {z d : Complex} (h : HasCDerivAt f z d) :
    ∃ δ, 0 < δ ∧ ∀ w, abs (w - z) < δ → abs (f w - f z) ≤ (abs d + 1) * abs (w - z) := by
  obtain ⟨δ, hδ, hb⟩ := h 1 zero_lt_one
  refine ⟨δ, hδ, fun w hw => ?_⟩
  have h1 := hb w hw
  have t := abs_add (f w - f z - d * (w - z)) (d * (w - z))
  rw [show f w - f z - d * (w - z) + d * (w - z) = f w - f z by grind, abs_mul] at t
  grind

theorem abs_add3 (a b c : Complex) : abs (a + b + c) ≤ abs a + abs b + abs c := by
  have := abs_add (a + b) c; have := abs_add a b; grind

/-- **和的法則**。 -/
theorem hasCDerivAt_add {f g : Complex → Complex} {z df dg : Complex}
    (hf : HasCDerivAt f z df) (hg : HasCDerivAt g z dg) :
    HasCDerivAt (fun w => f w + g w) z (df + dg) := of_bound (K := 1 + 1) (by grind) fun ε hε => by
  obtain ⟨δ1, h1, b1⟩ := hf ε hε
  obtain ⟨δ2, h2, b2⟩ := hg ε hε
  refine ⟨LinearOrderedField.min δ1 δ2, lt_min h1 h2, fun w hw => ?_⟩
  have := b1 w (lt_of_lt_of_le hw (min_le_left _ _))
  have := b2 w (lt_of_lt_of_le hw (min_le_right _ _))
  have t := abs_add (f w - f z - df * (w - z)) (g w - g z - dg * (w - z))
  rw [show f w - f z - df * (w - z) + (g w - g z - dg * (w - z))
    = f w + g w - (f z + g z) - (df + dg) * (w - z) by grind] at t
  grind

/-- 積的法則的收尾估計（純實數不等式）。 -/
theorem mul_rule_lin {e1 e2 a b gz fz hh ε P Q : Real} (hh0 : 0 ≤ hh) (hhε : hh < ε)
    (hb0 : 0 ≤ b) (hgz : 0 ≤ gz) (hfz : 0 ≤ fz) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (b1 : e1 ≤ ε * hh) (b2 : e2 ≤ ε * hh) (la : a ≤ P * hh) (lb : b ≤ Q * hh) :
    e1 * gz + fz * e2 + a * b ≤ (gz + fz + P * Q) * ε * hh := by
  have p1 := mul_le_mul_right b1 hgz
  have p2 := mul_le_mul_right b2 hfz
  have p3 := mul_le_mul_right la hb0
  have p4 := mul_le_mul_right lb (mul_nonneg hP hh0)
  have p5 := mul_le_mul_right (le_of_lt hhε) (mul_nonneg (mul_nonneg hP hQ) hh0)
  grind

/-- **積的法則**：`(fg)' = f'·g + f·g'`。 -/
theorem hasCDerivAt_mul {f g : Complex → Complex} {z df dg : Complex}
    (hf : HasCDerivAt f z df) (hg : HasCDerivAt g z dg) :
    HasCDerivAt (fun w => f w * g w) z (df * g z + f z * dg) := by
  have hK : 0 < abs (g z) + abs (f z) + (abs df + 1) * (abs dg + 1) := by
    have := abs_nonneg (g z); have := abs_nonneg (f z); have := abs_nonneg df; have := abs_nonneg dg
    have := mul_nonneg (abs_nonneg df) (abs_nonneg dg); grind
  refine of_bound hK fun ε hε => ?_
  obtain ⟨δ1, h1, b1⟩ := hf ε hε
  obtain ⟨δ2, h2, b2⟩ := hg ε hε
  obtain ⟨δ3, h3, l3⟩ := cderiv_lip hf
  obtain ⟨δ4, h4, l4⟩ := cderiv_lip hg
  refine ⟨LinearOrderedField.min (LinearOrderedField.min δ1 δ2) (LinearOrderedField.min (LinearOrderedField.min δ3 δ4) ε),
    lt_min (lt_min h1 h2) (lt_min (lt_min h3 h4) hε), fun w hw => ?_⟩
  have hw1 := lt_of_lt_of_le hw (le_trans _ _ _ (min_le_left _ _) (min_le_left δ1 δ2))
  have hw2 := lt_of_lt_of_le hw (le_trans _ _ _ (min_le_left _ _) (min_le_right δ1 δ2))
  have hw3 := lt_of_lt_of_le hw (le_trans _ _ _ (min_le_right _ _) (le_trans _ _ _ (min_le_left _ _) (min_le_left δ3 δ4)))
  have hw4 := lt_of_lt_of_le hw (le_trans _ _ _ (min_le_right _ _) (le_trans _ _ _ (min_le_left _ _) (min_le_right δ3 δ4)))
  have hw5 := lt_of_lt_of_le hw (le_trans _ _ _ (min_le_right _ _) (min_le_right _ ε))
  have e : f w * g w - f z * g z - (df * g z + f z * dg) * (w - z)
      = (f w - f z - df * (w - z)) * g z + f z * (g w - g z - dg * (w - z)) + (f w - f z) * (g w - g z) := by grind
  rw [e]
  have t := abs_add3 ((f w - f z - df * (w - z)) * g z) (f z * (g w - g z - dg * (w - z))) ((f w - f z) * (g w - g z))
  rw [abs_mul, abs_mul, abs_mul] at t
  exact le_trans _ _ _ t (mul_rule_lin (abs_nonneg _) hw5 (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
    (by have := abs_nonneg df; grind) (by have := abs_nonneg dg; grind)
    (b1 w hw1) (b2 w hw2) (l3 w hw3) (l4 w hw4))

/-- 常數倍。 -/
theorem hasCDerivAt_const_mul (c : Complex) {f : Complex → Complex} {z df : Complex} (hf : HasCDerivAt f z df) :
    HasCDerivAt (fun w => c * f w) z (c * df) :=
  hasCDerivAt_congr (hasCDerivAt_mul (hasCDerivAt_const c z) hf) (by grind)

/-- 合成法則的收尾估計。 -/
theorem chain_lin {e1 e2 u hh ε P D : Real} (hε : 0 < ε) (hD : 0 ≤ D)
    (b1 : e1 ≤ ε * u) (b2 : e2 ≤ ε * hh) (lu : u ≤ P * hh) :
    e1 + D * e2 ≤ (P + D) * ε * hh := by
  have p1 := mul_le_mul_right lu (le_of_lt hε)
  have p2 := mul_le_mul_right b2 hD
  grind

/-- **合成法則**：`(f ∘ g)'(z) = f'(g z)·g'(z)`。 -/
theorem hasCDerivAt_comp {f g : Complex → Complex} {z df dg : Complex}
    (hf : HasCDerivAt f (g z) df) (hg : HasCDerivAt g z dg) :
    HasCDerivAt (fun w => f (g w)) z (df * dg) := by
  have hP : 0 < abs dg + 1 := by have := abs_nonneg dg; grind
  have hK : 0 < (abs dg + 1) + abs df := by have := abs_nonneg df; grind
  refine of_bound hK fun ε hε => ?_
  obtain ⟨δ1, h1, b1⟩ := hf ε hε
  obtain ⟨δ2, h2, b2⟩ := hg ε hε
  obtain ⟨δ3, h3, l3⟩ := cderiv_lip hg
  have hρ : 0 < δ1 * Field.inv (abs dg + 1) := mul_pos h1 (inv_pos hP)
  refine ⟨LinearOrderedField.min δ2 (LinearOrderedField.min δ3 (δ1 * Field.inv (abs dg + 1))),
    lt_min h2 (lt_min h3 hρ), fun w hw => ?_⟩
  have hw2 := lt_of_lt_of_le hw (min_le_left _ _)
  have hw3 := lt_of_lt_of_le hw (le_trans _ _ _ (min_le_right _ _) (min_le_left _ _))
  have hw4 := lt_of_lt_of_le hw (le_trans _ _ _ (min_le_right _ _) (min_le_right _ _))
  have lu := l3 w hw3
  have hu : abs (g w - g z) < δ1 := by
    have m := mul_lt_mul_left hw4 hP
    have e : (abs dg + 1) * (δ1 * Field.inv (abs dg + 1)) = δ1 := by
      rw [show (abs dg + 1) * (δ1 * Field.inv (abs dg + 1)) = δ1 * ((abs dg + 1) * Field.inv (abs dg + 1)) by grind,
        Field.mul_inv_cancel _ (fun e => hP.2 e.symm), mul_one]
    rw [e] at m
    exact lt_of_le_of_lt lu m
  have e : f (g w) - f (g z) - df * dg * (w - z)
      = (f (g w) - f (g z) - df * (g w - g z)) + df * (g w - g z - dg * (w - z)) := by grind
  rw [e]
  have t := abs_add (f (g w) - f (g z) - df * (g w - g z)) (df * (g w - g z - dg * (w - z)))
  rw [abs_mul] at t
  exact le_trans _ _ _ t (chain_lin hε (abs_nonneg _) (b1 (g w) hu) (b2 w hw2) lu)

/-- **多項式是全純的**：`eval p` 處處複可微，導數是形式導數的值。 -/
theorem hasCDerivAt_eval (p : Poly Complex) (z : Complex) :
    HasCDerivAt (fun w => Poly.eval p w) z (Poly.eval (Poly.derivPoly p) z) := by
  induction p with
  | nil => exact hasCDerivAt_const 0 z
  | cons c p ih =>
    refine hasCDerivAt_congr (hasCDerivAt_add (hasCDerivAt_const c z) (hasCDerivAt_mul (hasCDerivAt_id z) ih)) ?_
    show _ = Poly.eval (Poly.add p ((0 : Complex) :: Poly.derivPoly p)) z
    rw [Poly.eval_add, Poly.eval_cons]; grind

end Complex

end Minilib
