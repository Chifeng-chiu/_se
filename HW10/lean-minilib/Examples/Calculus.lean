/-
# Examples.Calculus

微積分（序、實數、極限、導數、實分析、凸函數）的範例（同時是迴歸測試：編譯通過即所有範例成立）。
-/

import Minilib

set_option autoImplicit false

/-! ## 4. 微積分（`Minilib.Calculus`） -/

namespace Examples.Calculus

open Minilib LinearOrderedField Real

/-- 平方非負。 -/
example (a : Real) : 0 ≤ a * a := sq_nonneg a

/-- `0 < 1`。 -/
example : (0 : Real) < 1 := zero_lt_one

/-- 自然數嵌入保持正性：`0 < 2`（`natCast` 讓小字面值可用）。 -/
example : (0 : Real) < 2 := natCast_pos 2 (by decide)

/-- 嵌入保持 ≤ 與單射。 -/
example (m n : Nat) (h : m ≤ n) : natCast m ≤ natCast n := natCast_le_natCast h

example (m n : Nat) (h : natCast m = natCast n) : m = n := natCast_inj h

/-- 完備性公理的用法：單元集 `{1}` 的最小上界存在，且恰好是 `1`
（`Real` 目前僅支援 `0`、`1` 字面值）。 -/
example : ∃ L : Real,
    (∀ x ∈ Set.singleton 1, x ≤ L) ∧ L ≤ 1 ∧ 1 ≤ L := by
  have ⟨L, hmem, hbdd⟩ :=
    completeness (Set.singleton (1 : Real))
      (⟨(1 : Real), rfl⟩ : ∃ x : Real, x ∈ Set.singleton 1)
      (⟨(1 : Real), fun x hx => by rw [hx]; exact le_refl 1⟩ :
        ∃ b : Real, ∀ x ∈ Set.singleton 1, x ≤ b)
  exact ⟨L, hmem, hbdd 1 fun x hx => by rw [hx]; exact le_refl 1, hmem 1 rfl⟩

/-- √2 的存在性（完備性第二次兌現）。 -/
example : ∃ L : Real, Ring.sq L = 2 := sqrt2_exists

/-- 三角不等式 `|a+b| ≤ |a|+|b|`。 -/
example (a b : Real) : abs (a + b) ≤ abs a + abs b := abs_triangle a b

/-- `|x| ≤ y ↔ -y ≤ x ∧ x ≤ y`（ε-δ 樞紐）。 -/
example (x y : Real) : abs x ≤ y ↔ -y ≤ x ∧ x ≤ y := abs_le

/-- `min` 的界與 `lt_min`。 -/
example (a b : Real) : min a b ≤ a ∧ min a b ≤ b := ⟨min_le_left a b, min_le_right a b⟩

example (a b c : Real) (hb : a < b) (hc : a < c) : a < min b c := lt_min hb hc

/-- ε/2 彈藥：`half ε + half ε = ε` 且 `half ε < ε`。 -/
example (ε : Real) : half ε + half ε = ε := half_add ε

example (ε : Real) (h : 0 < ε) : half ε < ε := half_lt_self h

/-- ε-δ 極限：常函數。 -/
example (c a : Real) : TendsTo (fun _ => c) a c := lim_const c a

/-- ε-δ 極限對加法封閉。 -/
example (f g : Real → Real) (a L M : Real)
    (hf : TendsTo f a L) (hg : TendsTo g a M) :
    TendsTo (fun x => f x + g x) a (L + M) := lim_add hf hg

/-- 極限唯一。 -/
example (f : Real → Real) (a L M : Real)
    (hL : TendsTo f a L) (hM : TendsTo f a M) : L = M := lim_unique hL hM

/-- 極限對乘法封閉。 -/
example (f g : Real → Real) (a L M : Real)
    (hf : TendsTo f a L) (hg : TendsTo g a M) :
    TendsTo (fun x => f x * g x) a (L * M) := lim_mul hf hg

/-- 常函數的導數為零。 -/
example (c a : Real) : HasDerivAt (fun _ => c) a 0 := deriv_const c a

/-- 恆等函數的導數為一。 -/
example (a : Real) : HasDerivAt (fun x => x) a 1 := deriv_id a

/-- 導數對加法封閉。 -/
example (f g : Real → Real) (a f' g' : Real)
    (hf : HasDerivAt f a f') (hg : HasDerivAt g a g') :
    HasDerivAt (fun x => f x + g x) a (f' + g') := deriv_add hf hg

/-- 可微 ⇒ 連續。 -/
example (f : Real → Real) (a f' : Real) (hf : HasDerivAt f a f') :
    TendsTo f a (f a) := deriv_continuous hf

/-- 導數乘法法則。 -/
example (f g : Real → Real) (a f' g' : Real)
    (hf : HasDerivAt f a f') (hg : HasDerivAt g a g') :
    HasDerivAt (fun x => f x * g x) a (f' * g a + f a * g') :=
  deriv_mul hf hg

/-- 導數對減法封閉。 -/
example (f g : Real → Real) (a f' g' : Real)
    (hf : HasDerivAt f a f') (hg : HasDerivAt g a g') :
    HasDerivAt (fun x => f x - g x) a (f' - g') := deriv_sub hf hg

/-- 導數常數倍法則。 -/
example (c : Real) (f : Real → Real) (a f' : Real)
    (hf : HasDerivAt f a f') :
    HasDerivAt (fun x => c * f x) a (c * f') := deriv_const_mul c hf

/-- 鏈式法則。 -/
example (f g : Real → Real) (a f' g' : Real)
    (hf : HasDerivAt f a f') (hg : HasDerivAt g (f a) g') :
    HasDerivAt (fun x => g (f x)) a (g' * f') := deriv_comp hf hg

/-- 連續對乘法封閉。 -/
example (f g : Real → Real) (a : Real)
    (hf : ContinuousAt f a) (hg : ContinuousAt g a) :
    ContinuousAt (fun x => f x * g x) a := continuousAt_mul hf hg

/-- 連續的合成。 -/
example (f g : Real → Real) (a : Real)
    (hf : ContinuousAt f a) (hg : ContinuousAt g (f a)) :
    ContinuousAt (fun x => g (f x)) a := continuousAt_comp hf hg

/-- 可微 ⇒ 連續。 -/
example (f : Real → Real) (a f' : Real) (hf : HasDerivAt f a f') :
    ContinuousAt f a := continuousAt_of_deriv hf

/-- 連續函數在閉區間上有上界。 -/
example (f : Real → Real) (a b : Real) (hab : a ≤ b) (hcont : ContinuousOn f a b) :
    ∃ B, ∀ x, a ≤ x → x ≤ b → f x ≤ B :=
  RealAnalysis.continuousOn_bddAbove hab hcont

/-- 極值定理：連續函數在閉區間上取得最大值。 -/
example (f : Real → Real) (a b : Real) (hab : a ≤ b) (hcont : ContinuousOn f a b) :
    ∃ x, a ≤ x ∧ x ≤ b ∧ ∀ y, a ≤ y → y ≤ b → f y ≤ f x :=
  RealAnalysis.EVT hab hcont

/-- 極值定理：連續函數在閉區間上取得最小值。 -/
example (f : Real → Real) (a b : Real) (hab : a ≤ b) (hcont : ContinuousOn f a b) :
    ∃ x, a ≤ x ∧ x ≤ b ∧ ∀ y, a ≤ y → y ≤ b → f x ≤ f y :=
  RealAnalysis.EVT_min hab hcont

/-- 中間值定理。 -/
example (f : Real → Real) (a b c : Real)
    (hab : a ≤ b) (hcont : ContinuousOn f a b)
    (hfa : f a ≤ c) (hfc : c ≤ f b) :
    ∃ x, a ≤ x ∧ x ≤ b ∧ f x = c := RealAnalysis.IVT hab hcont hfa hfc

/-- Rolle 定理。 -/
example (g g' : Real → Real) (a b : Real) (hab : a < b)
    (hcont : ContinuousOn g a b)
    (hdiff : ∀ x, a < x → x < b → HasDerivAt g x (g' x))
    (hend : g a = g b) :
    ∃ c, a < c ∧ c < b ∧ g' c = 0 :=
  RealAnalysis.rolle hab hcont hdiff hend

/-- 均值定理（MVT）。 -/
example (f f' : Real → Real) (a b : Real) (hab : a < b)
    (hcont : ContinuousOn f a b)
    (hdiff : ∀ x, a < x → x < b → HasDerivAt f x (f' x)) :
    ∃ c, a < c ∧ c < b ∧ f' c = (f b - f a) / (b - a) :=
  RealAnalysis.MVT hab hcont hdiff

/-- **Darboux 定理**：導函數具有中間值性質。 -/
example (f f' : Minilib.Real → Minilib.Real) (a b c : Minilib.Real) (hab : a < b)
    (hf : ∀ x, a ≤ x → x ≤ b → HasDerivAt f x (f' x)) (hca : f' a < c) (hcb : c < f' b) :
    ∃ x, a < x ∧ x < b ∧ f' x = c := RealAnalysis.darboux hab hf hca hcb

/-- **一維不動點定理**：連續的 `f : [a, b] → [a, b]` 有不動點。 -/
example (f : Minilib.Real → Minilib.Real) (a b : Minilib.Real) (hab : a ≤ b) (hcont : ContinuousOn f a b)
    (hmap : ∀ x, a ≤ x → x ≤ b → a ≤ f x ∧ f x ≤ b) : ∃ c, a ≤ c ∧ c ≤ b ∧ f c = c :=
  RealAnalysis.fixed_point hab hcont hmap

/-- **Heine–Cantor**：閉區間上連續 ⇒ 均勻連續。 -/
example (f : Minilib.Real → Minilib.Real) (a b : Minilib.Real) (hab : a ≤ b)
    (hcont : ContinuousOn f a b) : RealAnalysis.UniformContinuousOn f a b :=
  RealAnalysis.heine_cantor hab hcont

/-- **導數非負 ⇒ 遞增**；**導數為零 ⇒ 常數**。 -/
example (f f' : Minilib.Real → Minilib.Real) (a b : Minilib.Real) (hcont : ContinuousOn f a b)
    (hdiff : ∀ t, a < t → t < b → HasDerivAt f t (f' t)) (hpos : ∀ t, a < t → t < b → 0 ≤ f' t) :
    ∀ x y, a ≤ x → x ≤ y → y ≤ b → f x ≤ f y :=
  RealAnalysis.monotone_of_deriv_nonneg hcont hdiff hpos

/-- **`(xⁿ)' = n·xⁿ⁻¹`**。 -/
example (n : Nat) (a : Minilib.Real) :
    HasDerivAt (fun x => npow x n) a (natCast n * npow a (n - 1)) := RealAnalysis.deriv_npow n a

/-- **Bernoulli 不等式**；**反向三角不等式**。 -/
example (x : Minilib.Real) (hx : -1 ≤ x) (n : Nat) : 1 + natCast n * x ≤ npow (1 + x) n :=
  Real.bernoulli hx n
example (a b : Minilib.Real) : abs (abs a - abs b) ≤ abs (a - b) := abs_abs_sub_le a b

/-- **L'Hôpital 法則（0/0 型）**。 -/
example (f g f' g' : Minilib.Real → Minilib.Real) (a L δ0 : Minilib.Real) (hδ0 : 0 < δ0)
    (hf : ∀ t, LinearOrderedField.abs (t - a) < δ0 → HasDerivAt f t (f' t))
    (hg : ∀ t, LinearOrderedField.abs (t - a) < δ0 → HasDerivAt g t (g' t))
    (hg' : ∀ t, t ≠ a → LinearOrderedField.abs (t - a) < δ0 → g' t ≠ 0)
    (hfa : f a = 0) (hga : g a = 0) (hlim : TendsTo (fun x => f' x / g' x) a L) :
    TendsTo (fun x => f x / g x) a L :=
  RealAnalysis.lhopital hδ0 hf hg hg' hfa hga hlim

/-- **商的求導法則**：`(f/g)' = (f'g − fg')/g²`。 -/
example (f g : Minilib.Real → Minilib.Real) (a f' g' : Minilib.Real) (hf : HasDerivAt f a f')
    (hg : HasDerivAt g a g') (ha : g a ≠ 0) :
    HasDerivAt (fun x => f x / g x) a ((f' * g a - f a * g') * (Field.inv (g a) * Field.inv (g a))) :=
  deriv_div hf hg ha

/-- **反函數的導數**：`g'(f a) = 1/f'(a)`。 -/
example (f g : Minilib.Real → Minilib.Real) (a f' : Minilib.Real) (hf : HasDerivAt f a f') (hf' : f' ≠ 0)
    (hfg : ∀ y, f (g y) = y) (hga : g (f a) = a) (hgc : ContinuousAt g (f a)) :
    HasDerivAt g (f a) (Field.inv f') := deriv_inverse hf hf' hfg hga hgc

/-- **二階 Taylor 定理**：`2(f(x) − f(a) − f'(a)(x − a)) = f''(ξ)(x − a)²`。 -/
example (f f' f'' : Minilib.Real → Minilib.Real) (a x : Minilib.Real) (hax : a < x)
    (hf : ∀ t, a ≤ t → t ≤ x → HasDerivAt f t (f' t))
    (hf2 : ∀ t, a ≤ t → t ≤ x → HasDerivAt f' t (f'' t)) :
    ∃ ξ, a < ξ ∧ ξ < x ∧ 2 * (f x - f a - f' a * (x - a)) = f'' ξ * ((x - a) * (x - a)) :=
  RealAnalysis.taylor2 hax hf hf2

/-- **二階導數非負 ⇒ 凸**；Jensen 中點形式。 -/
example (f f' f'' : Minilib.Real → Minilib.Real) (a b : Minilib.Real) (hcont : ContinuousOn f a b)
    (hdiff : ∀ t, a < t → t < b → HasDerivAt f t (f' t))
    (hdiff2 : ∀ t, a < t → t < b → HasDerivAt f' t (f'' t))
    (hpos : ∀ t, a < t → t < b → 0 ≤ f'' t) : RealAnalysis.ConvexOn f a b :=
  RealAnalysis.convex_of_deriv2_nonneg hcont hdiff hdiff2 hpos

/-- **夾擠定理**。 -/
example (f g h : Minilib.Real → Minilib.Real) (a L : Minilib.Real)
    (hfg : ∀ x, x ≠ a → f x ≤ g x) (hgh : ∀ x, x ≠ a → g x ≤ h x)
    (hf : TendsTo f a L) (hh : TendsTo h a L) : TendsTo g a L := tendsTo_squeeze hfg hgh hf hh

/-- **`n` 點 Jensen 不等式**（v1.49）。 -/
example (f : Minilib.Real → Minilib.Real) (a b : Minilib.Real) (hf : Minilib.RealAnalysis.ConvexOn f a b)
    (w p : Nat → Minilib.Real) (hw : ∀ k, 0 < w k) (hp : ∀ k, a ≤ p k ∧ p k ≤ b) (n : Nat)
    (h1 : Minilib.Series.partialSum w (n + 1) = 1) :
    f (Minilib.Series.partialSum (fun k => w k * p k) (n + 1))
      ≤ Minilib.Series.partialSum (fun k => w k * f (p k)) (n + 1) :=
  Minilib.RealAnalysis.jensen_n_one hf hw hp n h1

/-- **一致收斂的極限是連續函數**（v1.76）。 -/
example (Fn : Nat → Minilib.Real → Minilib.Real) (f : Minilib.Real → Minilib.Real) (a b : Minilib.Real)
    (hU : UnifConv Fn f) (hc : ∀ n, ContinuousOn (Fn n) a b) : ContinuousOn f a b :=
  continuousOn_of_unif hU hc

/-- **Heine–Borel（開覆蓋版）**（v1.99）。 -/
example (p q : Minilib.Real) (a b : Nat → Minilib.Real) (h : ∀ x, p ≤ x → x ≤ q → ∃ n, a n < x ∧ x < b n) :
    ∃ N, ∀ x, p ≤ x → x ≤ q → ∃ n, n < N ∧ a n < x ∧ x < b n := Minilib.RealAnalysis.finite_subcover h

/-- **實數的反函數定理**（v1.146）。 -/
example {f : Minilib.Real → Minilib.Real} {a b : Minilib.Real} (hab : a < b)
    (hc : Minilib.LinearOrderedField.ContinuousOn f a b) (hmono : ∀ x y, a ≤ x → x < y → y ≤ b → f x < f y) :
    ∃ g : Minilib.Real → Minilib.Real, (∀ y, f a ≤ y → y ≤ f b → a ≤ g y ∧ g y ≤ b ∧ f (g y) = y) ∧
      (∀ x, a ≤ x → x ≤ b → g (f x) = x) ∧ (∀ x, a < x → x < b → Minilib.LinearOrderedField.ContinuousAt g (f x)) ∧
      (∀ x d, a < x → x < b → Minilib.LinearOrderedField.HasDerivAt f x d → d ≠ 0 →
        Minilib.LinearOrderedField.HasDerivAt g (f x) (Minilib.Field.inv d)) :=
  Minilib.RealAnalysis.inverse_function hab hc hmono

end Examples.Calculus
