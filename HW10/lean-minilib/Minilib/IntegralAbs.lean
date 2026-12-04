/-
# Minilib.IntegralAbs

**積分的三角不等式** `|∫ₐᵇ f| ≤ ∫ₐᵇ |f|`。**本層零公理**（用到完備性：積分存在），依賴 `IntegralCS`。

- `continuousOn_abs`：`|f|` 連續（`||u| − |v|| ≤ |u − v|`）。
- **`abs_integral_le`**：`−|f| ≤ f ≤ |f|`，積分單調＋線性。
-/

import Minilib.IntegralCS

set_option autoImplicit false

namespace Minilib

namespace Integral

open LinearOrderedField Ring CommRing Field Real RealAnalysis

theorem continuousOn_abs {f : Real → Real} {a b : Real} (hf : ContinuousOn f a b) :
    ContinuousOn (fun x => LinearOrderedField.abs (f x)) a b := fun x h1 h2 ε hε => by
  obtain ⟨δ, hδ, h⟩ := hf x h1 h2 ε hε
  exact ⟨δ, hδ, fun y hy hd => lt_of_le_of_lt (abs_abs_sub_le _ _) (h y hy hd)⟩

/-- **`|∫ₐᵇ f| ≤ ∫ₐᵇ |f|`**。 -/
theorem abs_integral_le {f : Real → Real} {a b : Real} (hab : a ≤ b) (hf : ContinuousOn f a b) :
    LinearOrderedField.abs (integral f a b) ≤ integral (fun x => LinearOrderedField.abs (f x)) a b := by
  have hc := continuousOn_abs hf
  have h1 := integral_mono hab hf hc (fun x _ _ => le_abs_self (f x))
  have h2 := integral_mono hab (continuousOn_const_mul (-1) hc) hf
    (fun x _ _ => by have := neg_le_abs_self (f x); grind)
  rw [integral_const_mul _ hab hc] at h2
  grind [LinearOrderedField.abs]

end Integral

end Minilib
