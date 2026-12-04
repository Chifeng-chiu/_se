/-
# Minilib.CPrimitive

**原函數與閉折線上的 Cauchy 定理**。**本層零公理**（用到完備性），依賴 `GoursatVertex`。

`g` 處處連續、除了一點 `e` 之外處處複可微（例如整函數，或 `(f(z) − f(e))/(z − e)`）：

- **`hasCDerivAt_prim`**：`G(z) = ∫_{[e,z]} g` 處處複可微，**`G' = g`**（由例外點版 Goursat：
  `G(w) − G(z) = ∫_{[z,w]} g`，再用 ML 估計）。
- **`cauchy_polygon`**：沿任何閉折線 `∮ g = 0`。
-/

import Minilib.GoursatVertex

set_option autoImplicit false

namespace Minilib

namespace Complex

open LinearOrderedField Ring CommRing Real RealAnalysis Integral FTC

theorem ccont_const (c : Complex) : CCont (fun _ => c) :=
  ccont_of_deriv (f' := fun _ => 0) (fun z => hasCDerivAt_const c z)

/-- 常數的線段積分：`∫_{[a,b]} c dz = c(b − a)`。 -/
theorem segInt_const (c a b : Complex) : segInt (fun _ => c) a b = c * (b - a) := by
  rw [segInt_primitive (F := fun z => c * z) (fun z => hasCDerivAt_congr (hasCDerivAt_const_mul c (hasCDerivAt_id z))
    (by grind : c * 1 = c)) (ccont_const c)]
  grind

/-- `G(w) − G(z) = ∫_{[z,w]} g`。 -/
theorem prim_diff {g g' : Complex → Complex} {e : Complex} (hc : CCont g)
    (hd : ∀ z, z ≠ e → HasCDerivAt g z (g' z)) (z w : Complex) :
    segInt g e w - segInt g e z = segInt g z w := by
  have h := tri_vertex hc hd z w
  unfold tri at h
  rw [segInt_rev hc e w] at h
  grind

/-- **原函數**：`G(z) = ∫_{[e,z]} g` 滿足 `G' = g`。 -/
theorem hasCDerivAt_prim {g g' : Complex → Complex} {e : Complex} (hc : CCont g)
    (hd : ∀ z, z ≠ e → HasCDerivAt g z (g' z)) (z : Complex) :
    HasCDerivAt (fun w => segInt g e w) z (g z) := by
  refine of_bound (K := 1 + 1) (by grind) fun ε hε => ?_
  obtain ⟨δ, hδ, hb⟩ := hc z ε hε
  refine ⟨δ, hδ, fun w hw => ?_⟩
  have hgz : CCont (fun ζ => g ζ + -g z) := ccont_add hc (ccont_const _)
  have e1 : segInt (fun ζ => g ζ + -g z) z w = segInt g z w - g z * (w - z) := by
    rw [segInt_add hc (ccont_const _), segInt_const]; grind
  rw [prim_diff hc hd z w, ← e1]
  have := segInt_ML hgz z w (M := ε) (fun t h0 h1 => by
    have hs : abs (seg z w t - z) ≤ abs (w - z) := by
      rw [show seg z w t - z = ofReal t * (w - z) by unfold seg; grind, abs_mul, abs_ofReal, abs_of_nonneg h0]
      have := mul_le_mul_right h1 (abs_nonneg (w - z)); grind
    exact le_of_lt (by rw [show g (seg z w t) + -g z = g (seg z w t) - g z by grind]
                       exact hb _ (lt_of_le_of_lt hs hw)))
  grind

/-- **閉折線上的 Cauchy 定理**。 -/
theorem cauchy_polygon {g g' : Complex → Complex} {e : Complex} (hc : CCont g)
    (hd : ∀ z, z ≠ e → HasCDerivAt g z (g' z)) (l : List Complex) (a : Complex) (hcl : endpt a l = a) :
    polyInt g (a :: l) = 0 :=
  polyInt_closed (fun z => hasCDerivAt_prim hc hd z) hc l a hcl

/-- 整函數：沿閉折線 `∮ f = 0`。 -/
theorem cauchy_polygon_entire {f f' : Complex → Complex} (hd : ∀ z, HasCDerivAt f z (f' z))
    (l : List Complex) (a : Complex) (hcl : endpt a l = a) : polyInt f (a :: l) = 0 :=
  cauchy_polygon (e := 0) (ccont_of_deriv hd) (fun z _ => hd z) l a hcl

end Complex

end Minilib
