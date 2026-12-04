/-
# Minilib.Holder

**Hölder 不等式**（有限和）：`aₖ, bₖ > 0`、`p, q > 0`、`1/p + 1/q = 1` ⇒
`Σ aₖbₖ ≤ (Σ aₖᵖ)^{1/p} (Σ bₖ^q)^{1/q}`。**本層零公理**（用到完備性），依賴 `Young`、`JensenN`。

- `rpow_inv_pow`：`(P^{1/p})ᵖ = P`；`inv_rpow`：`(1/α)ᵖ = 1/αᵖ`。
- **`holder`**：`α = P^{1/p}`、`β = Q^{1/q}`；對每項用 Young：
  `(aₖ/α)(bₖ/β) ≤ (1/p)·aₖᵖ/P + (1/q)·bₖ^q/Q`，相加得 `Σ aₖbₖ/(αβ) ≤ 1/p + 1/q = 1`。
-/

import Minilib.Young
import Minilib.JensenN

set_option autoImplicit false

namespace Minilib

namespace Log

open LinearOrderedField Ring CommRing Field Real RealAnalysis Series Exp

theorem rpow_inv_pow {P p : Real} (hP : 0 < P) (hp : 0 < p) : rpow (rpow P (inv p)) p = P := by
  rw [rpow_mul, show inv p * p = 1 from inv_mul_cancel p (fun e => hp.2 e.symm), rpow_one hP]

theorem inv_rpow {α : Real} (hα : 0 < α) (p : Real) : rpow (inv α) p = inv (rpow α p) := by
  have h1 : rpow α p * rpow (inv α) p = 1 := by
    rw [← mul_rpow hα (inv_pos hα), mul_inv_cancel α (fun e => hα.2 e.symm), one_rpow]
  have hpos := rpow_pos α p
  have h2 : rpow α p * inv (rpow α p) = 1 := mul_inv_cancel _ (fun e => hpos.2 e.symm)
  have : rpow (inv α) p = inv (rpow α p) * (rpow α p * rpow (inv α) p) := by
    rw [← mul_assoc, CommRing.mul_comm (inv _), h2, one_mul]
  rw [this, h1, mul_one]

/-- **Hölder 不等式**（有限和）。 -/
theorem holder {a b : Nat → Real} (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k) {p q : Real}
    (hp : 0 < p) (hq : 0 < q) (hpq : inv p + inv q = 1) (n : Nat) :
    partialSum (fun k => a k * b k) (n + 1)
      ≤ rpow (partialSum (fun k => rpow (a k) p) (n + 1)) (inv p)
        * rpow (partialSum (fun k => rpow (b k) q) (n + 1)) (inv q) := by
  generalize hP : partialSum (fun k => rpow (a k) p) (n + 1) = P
  generalize hQ : partialSum (fun k => rpow (b k) q) (n + 1) = Q
  have hP0 : 0 < P := by rw [← hP]; exact partialSum_pos (fun k => rpow_pos _ _) n
  have hQ0 : 0 < Q := by rw [← hQ]; exact partialSum_pos (fun k => rpow_pos _ _) n
  obtain ⟨α, hα⟩ : ∃ α, α = rpow P (inv p) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = rpow Q (inv q) := ⟨_, rfl⟩
  rw [← hα, ← hβ]
  have hα0 : 0 < α := by rw [hα]; exact rpow_pos _ _
  have hβ0 : 0 < β := by rw [hβ]; exact rpow_pos _ _
  have hαp : rpow α p = P := by rw [hα]; exact rpow_inv_pow hP0 hp
  have hβq : rpow β q = Q := by rw [hβ]; exact rpow_inv_pow hQ0 hq
  have iα := inv_pos hα0; have iβ := inv_pos hβ0
  -- 逐項 Young
  have hterm : ∀ k, a k * b k * (inv α * inv β)
      ≤ inv p * (rpow (a k) p * inv P) + inv q * (rpow (b k) q * inv Q) := fun k => by
    have y := young (mul_pos (ha k) iα) (mul_pos (hb k) iβ) hp hq hpq
    rw [mul_rpow (ha k) iα, mul_rpow (hb k) iβ, inv_rpow hα0, inv_rpow hβ0, hαp, hβq] at y
    have e : a k * inv α * (b k * inv β) = a k * b k * (inv α * inv β) := by grind
    rw [e] at y; exact y
  have hs := Exp.partialSum_le hterm (n + 1)
  rw [partialSum_add, partialSum_const_mul, partialSum_const_mul] at hs
  have e1 : partialSum (fun k => rpow (a k) p * inv P) (n + 1) = 1 := by
    have := partialSum_const_mul (inv P) (fun k => rpow (a k) p) (n + 1)
    rw [hP, CommRing.mul_comm (inv P), mul_inv_cancel P (fun e => hP0.2 e.symm)] at this
    rw [← this]; congr 1; funext k; exact CommRing.mul_comm _ _
  have e2 : partialSum (fun k => rpow (b k) q * inv Q) (n + 1) = 1 := by
    have := partialSum_const_mul (inv Q) (fun k => rpow (b k) q) (n + 1)
    rw [hQ, CommRing.mul_comm (inv Q), mul_inv_cancel Q (fun e => hQ0.2 e.symm)] at this
    rw [← this]; congr 1; funext k; exact CommRing.mul_comm _ _
  have e3 : partialSum (fun k => a k * b k * (inv α * inv β)) (n + 1)
      = partialSum (fun k => a k * b k) (n + 1) * (inv α * inv β) := by
    rw [CommRing.mul_comm _ (inv α * inv β), ← partialSum_const_mul]; congr 1; funext k
    exact CommRing.mul_comm _ _
  rw [e1, e2, mul_one, mul_one, hpq, e3] at hs
  -- 乘回 `αβ`
  have hab := mul_pos hα0 hβ0
  have h := mul_le_mul_right hs (le_of_lt hab)
  have ea : inv α * inv β * (α * β) = 1 := by
    rw [show inv α * inv β * (α * β) = (α * inv α) * (β * inv β) by grind,
      mul_inv_cancel α (fun e => hα0.2 e.symm), mul_inv_cancel β (fun e => hβ0.2 e.symm), one_mul]
  rw [mul_assoc, ea, mul_one, one_mul] at h
  exact h

end Log

end Minilib
