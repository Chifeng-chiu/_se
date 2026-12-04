/-
# Examples.Complex

複數與多項式的範例（同時是迴歸測試：編譯通過即所有範例成立）。
-/

import Minilib

set_option autoImplicit false

/-! ## 7. 複數與多項式（`Minilib.Complex`、`Minilib.Polynomial`） -/

namespace Examples.Complex

open Minilib Complex Ring

/-- `i² = −1`。 -/
example : I * I = -1 := I_mul_I

/-- 複數是域：非零元有乘法反元素（`Algebra` 層定理直接可用）。 -/
example (z : Complex) (hz : z ≠ 0) : z * Field.inv z = 1 := Field.mul_inv_cancel z hz

/-- 域定理自動適用：複數無零因子。 -/
example (z w : Complex) (h : z * w = 0) : z = 0 ∨ w = 0 := Field.mul_eq_zero z w h

/-- `z · conj z = |z|²`，且模平方乘法性。 -/
example (z : Complex) : z * conj z = ofReal (normSq z) := mul_conj z
example (z w : Complex) : normSq (z * w) = normSq z * normSq w := normSq_mul z w

/-- 共軛保乘法。 -/
example (z w : Complex) : conj (z * w) = conj z * conj w := conj_mul z w

/-- 多項式 `x² + 1` 以 `i` 為根。 -/
example : Poly.eval ([1, 0, 1] : Poly Complex) I = 0 := by
  simp only [Poly.eval_cons, Poly.eval_nil, mul_zero, add_zero, zero_add, mul_one, I_mul_I,
    add_right_neg]

/-- 因式定理：`x² + 1 = (x − i)·q(x)`。 -/
example (x : Complex) :
    Poly.eval ([1, 0, 1] : Poly Complex) x
      = (x - I) * Poly.eval (Poly.divLin [1, 0, 1] I) x :=
  Poly.factor_of_root (by
    simp only [Poly.eval_cons, Poly.eval_nil, mul_zero, add_zero, zero_add, mul_one, I_mul_I,
      add_right_neg]) x

/-- 求值保乘法：`(p·q)(x) = p(x)·q(x)`。 -/
example (p q : Poly Complex) (x : Complex) :
    Poly.eval (Poly.mul p q) x = Poly.eval p x * Poly.eval q x := Poly.eval_mul p q x

/-- 模長乘法性與三角不等式。 -/
example (z w : Complex) : Complex.abs (z * w) = Complex.abs z * Complex.abs w := abs_mul z w
example (z w : Complex) : Complex.abs (z + w) ≤ Complex.abs z + Complex.abs w := abs_add z w

/-- **複數平方根**：`√z · √z = z`（每個複數都有平方根）。 -/
example (z : Complex) : csqrt z * csqrt z = z := csqrt_mul_self z

/-- **實係數多項式的根成對出現**：`z` 是根 ⇒ `z̄` 也是根。 -/
example (p : List Minilib.Real) (z : Complex) (h : Poly.eval (realPoly p) z = 0) :
    Poly.eval (realPoly p) (conj z) = 0 := conj_root h

/-- 單位複數的倒數是共軛。 -/
example (z : Complex) (h : Complex.abs z = 1) : Field.inv z = conj z := inv_eq_conj h

/-- **每個複係數二次方程都有根**。 -/
example (a b c : Complex) (ha : a ≠ 0) : ∃ x, a * x * x + b * x + c = 0 :=
  quadratic_has_root ha

/-! ### 複數指數（`Minilib.CExp`，v1.11） -/

/-- **Euler 公式** `e^{iy} = cos y + i sin y`；加法公式；`|e^{iy}| = 1`。 -/
example (y : Minilib.Real) : cexp (I * ofReal y) = ofReal (Trig.cos y) + I * ofReal (Trig.sin y) :=
  euler_formula y
example (z w : Complex) : cexp (z + w) = cexp z * cexp w := cexp_add z w
example (y : Minilib.Real) : abs (cexp (I * ofReal y)) = 1 := by rw [cexp_I_mul]; exact abs_cis y

/-- **De Moivre**：`(cos y + i sin y)ⁿ = cos(ny) + i sin(ny)`。 -/
example (y : Minilib.Real) (n : Nat) : npow (cis y) n = cis (Minilib.natCast n * y) := (de_moivre y n).symm

/-- **Euler 恆等式**（v1.17）：`e^{iπ} + 1 = 0`；`π > 0`；`cis` 的週期 `2π`。 -/
example : cexp (I * ofReal Trig.pi) + 1 = 0 := euler_identity'
example : 0 < Trig.pi := Trig.pi_pos
example (x : Minilib.Real) : cis (x + (Trig.pi + Trig.pi)) = cis x := cis_add_two_pi x

/-- **極座標**（v1.18）：每個非零複數都是 `|z| · cis θ`，`0 ≤ θ < 2π`。 -/
example (z : Complex) (hz : z ≠ 0) :
    ∃ θ, 0 ≤ θ ∧ θ < Trig.pi + Trig.pi ∧ z = ofReal (abs z) * cis θ := polar hz

/-- **多項式趨於無窮**（v1.22）：首項非零、次數 `≥ 1` ⇒ `|z|` 夠大時 `|p(z)| ≥ M`。 -/
example (q : Poly Complex) (k : Complex) (hk : k ≠ 0) (hq : q ≠ []) (M : Minilib.Real) :
    ∃ R, 0 ≤ R ∧ ∀ z, R ≤ abs z → M ≤ abs (Poly.eval (q ++ [k]) z) := abs_eval_ge hk hq M

/-- **代數基本定理**（v1.23）：首項係數非零、次數 `≥ 1` 的複係數多項式有根。 -/
example (q : Poly Complex) (k : Complex) (hk : k ≠ 0) (hq : q ≠ []) :
    ∃ z, Poly.eval (q ++ [k]) z = 0 := fta hk hq

/-- **每個複方陣都有特徵值**（v1.29）。 -/
example (n : Nat) (A : Matrix.Mat (n + 1) Complex) :
    ∃ l : Complex, Matrix.det (n + 1) (fun i j => (if i = j then l else 0) - A i j) = 0 :=
  Matrix.exists_eigenvalue A

/-- **單位根**（v1.34）：`cis(2πk/n)ⁿ = 1`。 -/
example (n k : Nat) (hn : 0 < n) :
    npow (cis (Minilib.natCast k * (Trig.pi + Trig.pi) * Field.inv (Minilib.natCast n))) n = 1 :=
  root_of_unity hn k

/-- **`|sin x| ≤ |x|`**（v1.36）。 -/
example (x : Minilib.Real) : LinearOrderedField.abs (Minilib.Trig.sin x) ≤ LinearOrderedField.abs x :=
  Minilib.Trig.abs_sin_le x

/-- **`3 < π < 3.2`**（v1.39）。 -/
example : 3 < Minilib.Trig.pi ∧ 5 * Minilib.Trig.pi < 16 :=
  ⟨Minilib.Trig.three_lt_pi, Minilib.Trig.pi_lt⟩

/-- **`lim_{x→0} sin x / x = 1`**（v1.47）。 -/
example : Minilib.LinearOrderedField.TendsTo (fun x => Minilib.Trig.sin x * Minilib.Field.inv x) 0 1 :=
  Minilib.Trig.tendsTo_sin_div

/-- **Jordan 不等式**（v1.63）。 -/
example (x : Minilib.Real) (h0 : 0 ≤ x) (h1 : x ≤ Minilib.Trig.halfPi) :
    x ≤ Minilib.Trig.halfPi * Minilib.Trig.sin x := Minilib.Trig.jordan h0 h1

/-- **單位根之和為 0**（v1.66）。 -/
example (n : Nat) (hn : 2 ≤ n) :
    Minilib.Binomial.sumRange (fun k => Minilib.npow (Minilib.Complex.omega n) k) n = 0 :=
  Minilib.Complex.sum_roots_of_unity hn

/-- **Cauchy–Riemann 方程**（v1.121）。 -/
example (f : Complex → Complex) (z f' : Complex) (hf : Minilib.Complex.HasCDerivAt f z f') :
    Minilib.LinearOrderedField.HasDerivAt (fun s => (f ⟨s, z.im⟩).re) z.re f'.re ∧
    Minilib.LinearOrderedField.HasDerivAt (fun s => (f ⟨s, z.im⟩).im) z.re f'.im ∧
    Minilib.LinearOrderedField.HasDerivAt (fun s => (f ⟨z.re, s⟩).re) z.im (-f'.im) ∧
    Minilib.LinearOrderedField.HasDerivAt (fun s => (f ⟨z.re, s⟩).im) z.im f'.re :=
  Minilib.Complex.cauchy_riemann hf

/-- **多項式全純**（v1.133）。 -/
example (p : Minilib.Poly Minilib.Complex) (z : Minilib.Complex) :
    Minilib.Complex.HasCDerivAt (fun w => Minilib.Poly.eval p w) z (Minilib.Poly.eval (Minilib.Poly.derivPoly p) z) :=
  Minilib.Complex.hasCDerivAt_eval p z

/-- **`(e^z)' = e^z`**（v1.134）。 -/
example (z : Minilib.Complex) : Minilib.Complex.HasCDerivAt Minilib.Complex.cexp z (Minilib.Complex.cexp z) :=
  Minilib.Complex.hasCDerivAt_cexp z

/-- **有原函數 ⇒ 沿三角形的積分為 0**（v1.136）。 -/
example {F f : Minilib.Complex → Minilib.Complex} (hF : ∀ z, Minilib.Complex.HasCDerivAt F z (f z))
    (hf : Minilib.Complex.CCont f) (a b c : Minilib.Complex) : Minilib.Complex.polyInt f [a, b, c, a] = 0 :=
  Minilib.Complex.triangle_zero hF hf a b c

/-- **三角形的四分**（v1.137）。 -/
example {f : Minilib.Complex → Minilib.Complex} (hf : Minilib.Complex.CCont f) (a b c : Minilib.Complex) :
    Minilib.Complex.tri f a b c = Minilib.Complex.tri f a (Minilib.Complex.mid a b) (Minilib.Complex.mid c a)
      + Minilib.Complex.tri f (Minilib.Complex.mid a b) b (Minilib.Complex.mid b c)
      + Minilib.Complex.tri f (Minilib.Complex.mid c a) (Minilib.Complex.mid b c) c
      + Minilib.Complex.tri f (Minilib.Complex.mid b c) (Minilib.Complex.mid c a) (Minilib.Complex.mid a b) :=
  Minilib.Complex.tri_subdiv hf a b c

/-- **Goursat 定理**（v1.138）。 -/
example {f f' : Minilib.Complex → Minilib.Complex} (hd : ∀ z, Minilib.Complex.HasCDerivAt f z (f' z))
    (T : Minilib.Complex.Tri) : Minilib.Complex.triOf f T = 0 :=
  Minilib.Complex.goursat hd T

/-- **原函數**（v1.139）：`G(z) = ∫_{[e,z]} g` 的導數是 `g`。 -/
example {g g' : Minilib.Complex → Minilib.Complex} {e : Minilib.Complex} (hc : Minilib.Complex.CCont g)
    (hd : ∀ z, z ≠ e → Minilib.Complex.HasCDerivAt g z (g' z)) (z : Minilib.Complex) :
    Minilib.Complex.HasCDerivAt (fun w => Minilib.Complex.segInt g e w) z (g z) :=
  Minilib.Complex.hasCDerivAt_prim hc hd z

/-- **圓心的 Cauchy 積分公式**（v1.140）。 -/
example {f f' : Minilib.Complex → Minilib.Complex} (hd : ∀ z, Minilib.Complex.HasCDerivAt f z (f' z))
    (a : Minilib.Complex) {r : Minilib.Real} (hr : r ≠ 0) :
    Minilib.Complex.circInt (fun z => f z * Minilib.Field.inv (z - a)) a r
      = Minilib.Complex.ofReal (Minilib.Trig.pi + Minilib.Trig.pi) * Minilib.Complex.I * f a :=
  Minilib.Complex.circInt_cauchy_center hd a hr

/-- **Liouville 定理**（v1.141）。 -/
example {f f' : Minilib.Complex → Minilib.Complex} (hd : ∀ z, Minilib.Complex.HasCDerivAt f z (f' z))
    {M : Minilib.Real} (hM : ∀ z, Minilib.Complex.abs (f z) ≤ M) (z w : Minilib.Complex) : f z = f w :=
  Minilib.Complex.liouville hd hM z w

/-- **最大模原理**（v1.142）。 -/
example {f f' : Minilib.Complex → Minilib.Complex} (hd : ∀ z, Minilib.Complex.HasCDerivAt f z (f' z))
    (a : Minilib.Complex) {R : Minilib.Real}
    (hmax : ∀ z, Minilib.Complex.abs (z - a) ≤ R → Minilib.Complex.abs (f z) ≤ Minilib.Complex.abs (f a)) :
    ∀ z, Minilib.Complex.abs (z - a) ≤ R → f z = f a :=
  Minilib.Complex.max_modulus hd a hmax

end Examples.Complex
