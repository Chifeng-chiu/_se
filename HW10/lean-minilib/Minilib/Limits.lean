/-
# Minilib.Limits

ε-δ 極限、導數與連續性。**本層零公理**，也**不需要完備性**（完備性只在 `RealAnalysis` 用到）。

- **極限與連續**對任意**帶距離的空間** `X`（`DistSpace X F`，距離取值在有序域 `F`）上的函數
  `X → F` 成立（v0.38 起；之前只支援 `F → F`）。有序域 `F` 本身是距離空間（`dist x y = |x − y|`）。
- **導數**仍是一維的 `F → F`：差商 `(f x − f a)/(x − a)` 只在一維有意義。
- 極限唯一性需要「`a` 不是孤立點」（`NotIsolated`）；在 `F` 上自動成立，所以 `lim_unique` 照舊可用。

內容：`TendsTo`（極限的代數與唯一性、合成）、`HasDerivAt`（和、積、合成＝鏈式法則）、
Fermat 引理、`ContinuousAt`／`ContinuousOn`。
-/

import Minilib.Grind

set_option autoImplicit false

namespace Minilib

/-- **帶距離的空間**：一個取值在線性有序域 `F` 的距離函數。
    極限與連續的定理只用到「`dist x a < δ`」這個形狀，**不需要任何距離公理**
    （對稱、三角不等式都用不到；唯一性另以 `NotIsolated` 處理），
    所以類別只有一個欄位、不帶公理，實例也不會把額外的公理帶進定理。 -/
class DistSpace (X : Type) (F : outParam Type) [LinearOrderedField F] where
  dist : X → X → F

namespace LinearOrderedField

open Ring CommRing Field DistSpace

variable {F : Type} [LinearOrderedField F]

attribute [local instance] Classical.propDecidable

/-! ### 距離空間 -/

/-- 有序域本身是距離空間：`dist x y = |x − y|`。 -/
noncomputable instance instDistSpaceSelf : DistSpace F F where
  dist x y := abs (x - y)

theorem dist_eq_abs (x y : F) : dist x y = abs (x - y) := rfl

variable {X : Type} [DistSpace X F]

/-! ### 極限（第 1 步） -/

/-- ε-δ 極限：`f x → L` 當 `x → a`。 -/
def TendsTo (f : X → F) (a : X) (L : F) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ x, x ≠ a → dist x a < δ → abs (f x - L) < ε

/-- 常函數的極限。 -/
theorem lim_const (c : F) (a : X) : TendsTo (fun _ : X => c) a c := fun ε hε =>
  ⟨1, zero_lt_one, fun _ _ _ => by show abs (c - c) < ε; grind [abs]⟩

/-- 極限對加法封閉（ε/2 與 `min`）。 -/
theorem lim_add {f g : X → F} {a : X} {L M : F}
    (hf : TendsTo f a L) (hg : TendsTo g a M) :
    TendsTo (fun x => f x + g x) a (L + M) := by
  intro ε hε
  obtain ⟨δ1, hδ1, h1⟩ := hf (half ε) (half_pos hε)
  obtain ⟨δ2, hδ2, h2⟩ := hg (half ε) (half_pos hε)
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun x hx hd => ?_⟩
  have := h1 x hx (lt_of_lt_of_le hd (min_le_left _ _))
  have := h2 x hx (lt_of_lt_of_le hd (min_le_right _ _))
  have := half_add ε
  show abs (f x + g x - (L + M)) < ε
  grind [abs]

/-- 極限對取負封閉。 -/
theorem lim_neg {f : X → F} {a : X} {L : F} (hf : TendsTo f a L) :
    TendsTo (fun x => -f x) a (-L) := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hf ε hε
  exact ⟨δ, hδ, fun x hx hd => by have := h x hx hd; show abs (-f x - -L) < ε; grind [abs]⟩

/-- 極限對乘法封閉（局部有界＋兩個 ε/2）。 -/
theorem lim_mul {f g : X → F} {a : X} {L M : F}
    (hf : TendsTo f a L) (hg : TendsTo g a M) :
    TendsTo (fun x => f x * g x) a (L * M) := by
  intro ε hε
  have hKpos : 0 < abs M + 1 := by have := abs_nonneg M; grind
  have hK'pos : 0 < abs L + 1 := by have := abs_nonneg L; grind
  obtain ⟨δ1, hδ1, h1⟩ := hf (half ε / (abs M + 1)) (div_pos (half_pos hε) hKpos)
  obtain ⟨δ2, hδ2, h2⟩ := hg (half ε / (abs L + 1)) (div_pos (half_pos hε) hK'pos)
  obtain ⟨δ0, hδ0, h0⟩ := hg 1 zero_lt_one
  refine ⟨min δ0 (min δ1 δ2), lt_min hδ0 (lt_min hδ1 hδ2), fun x hx hd => ?_⟩
  have hd12 := lt_of_lt_of_le hd (min_le_right _ _)
  have hgM1 := h0 x hx (lt_of_lt_of_le hd (min_le_left _ _))
  have hfx := h1 x hx (lt_of_lt_of_le hd12 (min_le_left _ _))
  have hgx := h2 x hx (lt_of_lt_of_le hd12 (min_le_right _ _))
  -- `|g x| ≤ |M| + 1`（局部有界）
  have hgK : abs (g x) ≤ abs M + 1 := by
    have := abs_triangle (g x - M) M; rw [Ring.sub_add_cancel] at this; grind
  -- `|fg − LM| ≤ |f − L|·|g| + |L|·|g − M|`，兩項各 `< ε/2`
  have htri := abs_triangle ((f x - L) * g x) (L * (g x - M))
  rw [show (f x - L) * g x + L * (g x - M) = f x * g x - L * M by grind, abs_mul, abs_mul] at htri
  have := mul_le_mul_left hgK (abs (f x - L)) (abs_nonneg _)
  have := mul_lt_mul_right hfx hKpos
  have := mul_le_mul_right (show abs L ≤ abs L + 1 by grind) (abs_nonneg (g x - M))
  have := mul_lt_mul_left hgx hK'pos
  have := div_mul_cancel (half ε) (abs M + 1) (Ne.symm hKpos.right)
  have := div_mul_cancel (half ε) (abs L + 1) (Ne.symm hK'pos.right)
  have := half_add ε
  show abs (f x * g x - L * M) < ε
  grind

/-- 恆等函數的極限。 -/
theorem lim_id (a : F) : TendsTo (fun x : F => x) a a := by
  intro ε hε
  exact ⟨ε, hε, fun x _ h => h⟩

/-- 極限對減法封閉。 -/
theorem lim_sub {f g : X → F} {a : X} {L M : F}
    (hf : TendsTo f a L) (hg : TendsTo g a M) :
    TendsTo (fun x => f x - g x) a (L - M) := by
  have h := lim_add hf (lim_neg hg)
  simpa [Ring.sub_eq_add_neg] using h

/-- `x → a` 時 `x - a → 0`。 -/
theorem lim_sub_id (a : F) : TendsTo (fun x => x - a) a 0 := by
  have h := lim_sub (lim_id a) (lim_const a a)
  simpa [Ring.sub_self] using h

/-- 極限合成：若 `h` 在 `b` 的值恰為 `L`，則 `h ∘ f → L`。 -/
theorem tendsTo_comp {f : X → F} {h : F → F} {a : X} {b L : F}
    (hf : TendsTo f a b) (hh : TendsTo h b L) (hval : h b = L) :
    TendsTo (fun x => h (f x)) a L := by
  intro ε hε
  obtain ⟨δ, hδ, h1⟩ := hh ε hε
  obtain ⟨η, hη, h2⟩ := hf δ hδ
  refine ⟨η, hη, fun x hx hxd => ?_⟩
  by_cases heq : f x = b
  · show abs (h (f x) - L) < ε; rw [heq, hval]; grind [abs]
  · exact h1 (f x) heq (h2 x hx hxd)

/-- 極限的函數替換（在 `a` 之外相等）。 -/
theorem tendsTo_congr {f g : X → F} {a : X} {L : F}
    (h : ∀ x, x ≠ a → f x = g x) (hf : TendsTo f a L) :
    TendsTo g a L := by
  intro ε hε
  cases hf ε hε with
  | intro δ hδ =>
    refine ⟨δ, hδ.left, ?_⟩
    intro x hx hd
    have hx' := hδ.right x hx hd
    rwa [h x hx] at hx'

/-- **正極限的最終正性**：若 `f → L > 0`，則在 `a` 附近 `f > 0`。 -/
theorem tendsTo_eventually_pos {f : X → F} {a : X} {L : F}
    (hL : 0 < L) (hf : TendsTo f a L) :
    ∃ δ, 0 < δ ∧ ∀ x, x ≠ a → dist x a < δ → 0 < f x := by
  obtain ⟨δ, hδ, h⟩ := hf (half L) (half_pos hL)
  have := half_add L
  exact ⟨δ, hδ, fun x hx hd => by have := h x hx hd; grind [abs]⟩

/-- `a` 不是孤立點：任意近處都有異於 `a` 的點（極限唯一性需要）。 -/
def NotIsolated (F : Type) [LinearOrderedField F] {X : Type} [DistSpace X F] (a : X) : Prop :=
  ∀ δ : F, 0 < δ → ∃ x, x ≠ a ∧ dist x a < δ

/-- 有序域中沒有孤立點（取 `a + δ/2`）。 -/
theorem notIsolated_self (a : F) : NotIsolated F a := by
  intro δ hδ
  have := half_pos hδ
  have := half_lt_self hδ
  exact ⟨a + half δ, by grind, by show abs (a + half δ - a) < δ; grind [abs]⟩

/-- 只在 `a` 附近相等就能替換函數。 -/
theorem tendsTo_congr_near {f g : X → F} {a : X} {L : F} {δ0 : F} (hδ0 : 0 < δ0)
    (h : ∀ x, x ≠ a → dist x a < δ0 → f x = g x) (hf : TendsTo f a L) : TendsTo g a L := by
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := hf ε hε
  refine ⟨min δ δ0, lt_min hδ hδ0, fun x hx hd => ?_⟩
  rw [← h x hx (lt_of_lt_of_le hd (min_le_right _ _))]
  exact hb x hx (lt_of_lt_of_le hd (min_le_left _ _))

/-- **倒數的極限**：`g → L ≠ 0` ⇒ `1/g → 1/L`。
    在 `a` 附近 `|g| > |L|/2`，於是 `|1/g − 1/L| = |g − L|/(|g||L|) ≤ |g − L|·(|L|/2)⁻¹|L|⁻¹`。 -/
theorem lim_inv {g : X → F} {a : X} {L : F} (hg : TendsTo g a L) (hL : L ≠ 0) :
    TendsTo (fun x => inv (g x)) a (inv L) := by
  intro ε hε
  have hA : 0 < abs L := abs_pos_of_ne hL
  have hH : 0 < half (abs L) := half_pos hA
  obtain ⟨δ1, hδ1, h1⟩ := hg (half (abs L)) hH
  obtain ⟨δ2, hδ2, h2⟩ := hg (ε * abs L * half (abs L)) (mul_pos (mul_pos hε hA) hH)
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun x hx hd => ?_⟩
  have e1 := h1 x hx (lt_of_lt_of_le hd (min_le_left _ _))
  have e2 := h2 x hx (lt_of_lt_of_le hd (min_le_right _ _))
  -- `|g x| > |L|/2`
  have hgx : half (abs L) < abs (g x) := by have := half_add (abs L); grind [abs]
  have hgpos : 0 < abs (g x) := lt_trans hH hgx
  have hgne : g x ≠ 0 := fun h0 => by rw [h0] at hgpos; grind [abs]
  show abs (inv (g x) - inv L) < ε
  rw [inv_sub_inv hgne hL, abs_mul, abs_neg, abs_mul, abs_inv hgne, abs_inv hL]
  have hle : inv (abs (g x)) ≤ inv (half (abs L)) := inv_le_inv hH (le_of_lt hgx)
  have hK : 0 < inv (half (abs L)) * inv (abs L) := mul_pos (inv_pos hH) (inv_pos hA)
  have s1 : abs (g x - L) * (inv (abs (g x)) * inv (abs L))
      ≤ abs (g x - L) * (inv (half (abs L)) * inv (abs L)) :=
    mul_le_mul_left (mul_le_mul_right hle (le_of_lt (inv_pos hA))) _ (abs_nonneg _)
  have s2 : abs (g x - L) * (inv (half (abs L)) * inv (abs L))
      < ε * abs L * half (abs L) * (inv (half (abs L)) * inv (abs L)) :=
    mul_lt_mul_right e2 hK
  have s3 : ε * abs L * half (abs L) * (inv (half (abs L)) * inv (abs L)) = ε := by
    have := Field.mul_inv_cancel _ (Ne.symm hA.right)
    have := Field.mul_inv_cancel _ (Ne.symm hH.right)
    grind
  rw [← s3]
  exact lt_of_le_of_lt s1 s2

/-- 若 `L < M`，則 `f` 不可能同時趨近 `L` 與 `M`（`a` 非孤立點）。 -/
theorem lim_lt_lim_false_of {f : X → F} {a : X} {L M : F} (ha : NotIsolated F a)
    (hLM : L < M) (hL : TendsTo f a L) (hM : TendsTo f a M) : False := by
  have := half_add (M - L)
  obtain ⟨δ1, hδ1, h1⟩ := hL _ (half_pos (sub_pos hLM))
  obtain ⟨δ2, hδ2, h2⟩ := hM _ (half_pos (sub_pos hLM))
  obtain ⟨x, hxne, hxd⟩ := ha (min δ1 δ2) (lt_min hδ1 hδ2)
  have := h1 x hxne (lt_of_lt_of_le hxd (min_le_left δ1 δ2))
  have := h2 x hxne (lt_of_lt_of_le hxd (min_le_right δ1 δ2))
  grind [abs]

/-- 一維版本（有序域上自動非孤立）。 -/
theorem lim_lt_lim_false {f : F → F} {a L M : F}
    (hLM : L < M) (hL : TendsTo f a L) (hM : TendsTo f a M) : False :=
  lim_lt_lim_false_of (notIsolated_self a) hLM hL hM

/-- **極限唯一**（`a` 非孤立點）。 -/
theorem lim_unique_of {f : X → F} {a : X} {L M : F} (ha : NotIsolated F a)
    (hL : TendsTo f a L) (hM : TendsTo f a M) : L = M := by
  refine by_contra fun hne => ?_
  cases le_total L M with
  | inl hle => exact lim_lt_lim_false_of ha ⟨hle, hne⟩ hL hM
  | inr hle => exact lim_lt_lim_false_of ha ⟨hle, Ne.symm hne⟩ hM hL

/-- 極限唯一（一維）。 -/
theorem lim_unique {f : F → F} {a L M : F}
    (hL : TendsTo f a L) (hM : TendsTo f a M) : L = M :=
  lim_unique_of (notIsolated_self a) hL hM

/-- **夾擠定理**：`f ≤ g ≤ h`（在 `a` 之外），`f → L` 且 `h → L` ⇒ `g → L`。 -/
theorem tendsTo_squeeze {f g h : X → F} {a : X} {L : F}
    (hfg : ∀ x, x ≠ a → f x ≤ g x) (hgh : ∀ x, x ≠ a → g x ≤ h x)
    (hf : TendsTo f a L) (hh : TendsTo h a L) : TendsTo g a L := by
  intro ε hε
  obtain ⟨δ1, hδ1, h1⟩ := hf ε hε
  obtain ⟨δ2, hδ2, h2⟩ := hh ε hε
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun x hx hd => ?_⟩
  have hlo := lt_of_abs_sub_lt_lo (h1 x hx (lt_of_lt_of_le hd (min_le_left _ _)))
  have hhi := lt_of_abs_sub_lt_hi (h2 x hx (lt_of_lt_of_le hd (min_le_right _ _)))
  exact abs_sub_lt_of_lt (lt_of_lt_of_le hlo (hfg x hx)) (lt_of_le_of_lt (hgh x hx) hhi)

/-! ### 導數（第 2 步） -/

/-- `f` 在 `a` 的導數為 `f'`（差商的 ε-δ 極限）。 -/
def HasDerivAt (f : F → F) (a f' : F) : Prop :=
  TendsTo (fun x => (f x - f a) / (x - a)) a f'

/-- 導數值可改寫成相等的式子。 -/
theorem deriv_eq_of {f : F → F} {a d d' : F} (h : HasDerivAt f a d) (e : d = d') :
    HasDerivAt f a d' := e ▸ h

/-- 常函數導數為零。 -/
theorem deriv_const (c a : F) : HasDerivAt (fun _ => c) a 0 := by
  unfold HasDerivAt
  apply tendsTo_congr (f := fun _ => (0 : F)) ?_ (lim_const 0 a)
  intro x _
  rw [Ring.sub_self, Field.div_eq_mul_inv, Ring.zero_mul]

/-- 恆等函數導數為一。 -/
theorem deriv_id (a : F) : HasDerivAt (fun x => x) a 1 := by
  unfold HasDerivAt
  apply tendsTo_congr (f := fun _ => (1 : F)) ?_ (lim_const 1 a)
  intro x hx
  exact (Field.div_self (x - a)
    (by intro h; exact hx (Ring.sub_eq_zero h))).symm

/-- 導數對加法封閉。 -/
theorem deriv_add {f g : F → F} {a f' g' : F}
    (hf : HasDerivAt f a f') (hg : HasDerivAt g a g') :
    HasDerivAt (fun x => f x + g x) a (f' + g') := by
  unfold HasDerivAt at *
  apply tendsTo_congr
    (f := fun x => (f x - f a) / (x - a) + (g x - g a) / (x - a)) ?_
    (lim_add hf hg)
  intro x _
  rw [CommRing.add_sub_add, Field.div_add_distrib]

/-- 可微 ⇒ 連續。 -/
theorem deriv_continuous {f : F → F} {a f' : F} (hf : HasDerivAt f a f') :
    TendsTo f a (f a) := by
  have hlin : TendsTo
      (fun x => f a + ((f x - f a) / (x - a)) * (x - a)) a
      (f a + f' * 0) :=
    lim_add (lim_const (f a) a) (lim_mul hf (lim_sub_id a))
  have hval : f a + f' * 0 = f a := by rw [Ring.mul_zero, Ring.add_zero]
  rw [hval] at hlin
  apply tendsTo_congr
    (f := fun x => f a + ((f x - f a) / (x - a)) * (x - a)) ?_ hlin
  intro x hx
  have hxa : x - a ≠ 0 := fun h => hx (Ring.sub_eq_zero h)
  rw [div_mul_cancel (f x - f a) (x - a) hxa]
  rw [Ring.add_comm (f a) (f x - f a), Ring.sub_add_cancel]

/-- 導數的乘法法則。 -/
theorem deriv_mul {f g : F → F} {a f' g' : F}
    (hf : HasDerivAt f a f') (hg : HasDerivAt g a g') :
    HasDerivAt (fun x => f x * g x) a (f' * g a + f a * g') := by
  have h1 : TendsTo (fun x => (f x - f a) / (x - a) * g x) a (f' * g a) :=
    lim_mul hf (deriv_continuous hg)
  have h2 : TendsTo (fun x => f a * ((g x - g a) / (x - a))) a (f a * g') :=
    lim_mul (lim_const (f a) a) hg
  have hsum := lim_add h1 h2
  apply tendsTo_congr
    (f := fun x => (f x - f a) / (x - a) * g x +
      f a * ((g x - g a) / (x - a))) ?_ hsum
  intro x _
  show (f x - f a) / (x - a) * g x + f a * ((g x - g a) / (x - a))
      = (f x * g x - f a * g a) / (x - a)
  have heq : f x * g x - f a * g a =
      (f x - f a) * g x + f a * (g x - g a) := by
    rw [Ring.sub_mul, Ring.mul_sub, Ring.sub_add_sub_cancel]
  rw [heq, Field.div_add_distrib, Field.mul_div_mul, Field.mul_div_assoc]

/-- 導數對取負封閉。 -/
theorem deriv_neg {f : F → F} {a f' : F} (hf : HasDerivAt f a f') :
    HasDerivAt (fun x => -f x) a (-f') := by
  apply tendsTo_congr (f := fun x => -((f x - f a) / (x - a))) ?_
    (lim_neg hf)
  intro x _
  show -((f x - f a) / (x - a)) = (-f x - -f a) / (x - a)
  have heq : -f x - -f a = -(f x - f a) := by
    rw [Ring.neg_sub, Ring.sub_eq_add_neg, Ring.neg_neg]
  rw [heq, Field.div_eq_mul_inv (f x - f a) (x - a),
    Field.div_eq_mul_inv (-(f x - f a)) (x - a), Ring.neg_mul]

/-- 導數對減法封閉。 -/
theorem deriv_sub {f g : F → F} {a f' g' : F}
    (hf : HasDerivAt f a f') (hg : HasDerivAt g a g') :
    HasDerivAt (fun x => f x - g x) a (f' - g') :=
  deriv_add hf (deriv_neg hg)

/-- 常數倍法則。 -/
theorem deriv_const_mul (c : F) {f : F → F} {a f' : F}
    (hf : HasDerivAt f a f') :
    HasDerivAt (fun x => c * f x) a (c * f') := by
  simpa [Ring.zero_mul, Ring.zero_add] using
    (deriv_mul (deriv_const c a) hf)

/-- 鏈式法則：`(g ∘ f)' = g'(f a) · f'(a)`。 -/
theorem deriv_comp {f g : F → F} {a f' g' : F}
    (hf : HasDerivAt f a f') (hg : HasDerivAt g (f a) g') :
    HasDerivAt (fun x => g (f x)) a (g' * f') := by
  let H : F → F := fun y =>
    if y = f a then g' else (g y - g (f a)) / (y - f a)
  have hHval : H (f a) = g' := by
    dsimp [H]
    rw [ite_eq_left (Eq.refl (f a))]
  have hH : TendsTo H (f a) g' := by
    apply tendsTo_congr (f := fun y => (g y - g (f a)) / (y - f a)) ?_ hg
    intro y hy
    dsimp [H]
    rw [ite_eq_right hy]
  have hcomp : TendsTo (fun x => H (f x)) a g' :=
    tendsTo_comp (deriv_continuous hf) hH hHval
  apply tendsTo_congr
    (f := fun x => H (f x) * ((f x - f a) / (x - a))) ?_
    (lim_mul hcomp hf)
  intro x hx
  show H (f x) * ((f x - f a) / (x - a)) =
      (g (f x) - g (f a)) / (x - a)
  cases em (f x = f a) with
  | inl heq =>
    rw [heq]
    dsimp [H]
    rw [ite_eq_left (Eq.refl (f a))]
    have h0 : (f a - f a) / (x - a) = 0 := by
      rw [Ring.sub_self, Field.div_eq_mul_inv, Ring.zero_mul]
    have h1 : (g (f a) - g (f a)) / (x - a) = 0 := by
      rw [Ring.sub_self, Field.div_eq_mul_inv, Ring.zero_mul]
    rw [h0, h1, Ring.mul_zero]
  | inr hne =>
    dsimp [H]
    rw [ite_eq_right hne]
    exact Field.div_mul_div_cancel (g (f x) - g (f a))
      (f x - f a) (x - a) (fun h => hne (Ring.sub_eq_zero h))

/-- **倒數的導數**：`(1/f)' = −f'/f²`（`f(a) ≠ 0`）。 -/
theorem deriv_inv {f : F → F} {a f' : F} (hf : HasDerivAt f a f') (ha : f a ≠ 0) :
    HasDerivAt (fun x => inv (f x)) a (-f' * (inv (f a) * inv (f a))) := by
  have hc : TendsTo f a (f a) := deriv_continuous hf
  -- 差商在 `a` 附近等於 `−[(f x − f a)/(x − a)] · (1/f x)(1/f a)`
  have hq : TendsTo (fun x => -((f x - f a) / (x - a)) * (inv (f x) * inv (f a))) a
      (-f' * (inv (f a) * inv (f a))) :=
    lim_mul (lim_neg hf) (lim_mul (lim_inv hc ha) (lim_const _ a))
  have hA : 0 < abs (f a) := abs_pos_of_ne ha
  obtain ⟨δ0, hδ0, h0⟩ := hc (abs (f a)) hA
  refine tendsTo_congr_near hδ0 (fun x hx hd => ?_) hq
  have hfx : f x ≠ 0 := fun h => by
    have := h0 x hx hd
    rw [h, Ring.sub_eq_add_neg, zero_add, abs_neg] at this
    exact lt_irrefl _ this
  show -((f x - f a) / (x - a)) * (inv (f x) * inv (f a)) = (inv (f x) - inv (f a)) / (x - a)
  rw [inv_sub_inv hfx ha, div_eq_mul_inv, div_eq_mul_inv]
  grind

/-- **商的求導法則**：`(f/g)' = (f'g − fg')/g²`（`g(a) ≠ 0`）。 -/
theorem deriv_div {f g : F → F} {a f' g' : F} (hf : HasDerivAt f a f') (hg : HasDerivAt g a g')
    (ha : g a ≠ 0) :
    HasDerivAt (fun x => f x / g x) a ((f' * g a - f a * g') * (inv (g a) * inv (g a))) := by
  refine deriv_eq_of (deriv_mul hf (deriv_inv hg ha)) ?_
  have e : (f' * g a - f a * g') * (inv (g a) * inv (g a))
      = f' * (g a * inv (g a)) * inv (g a) + f a * (-g' * (inv (g a) * inv (g a))) := by grind
  rw [e, Field.mul_inv_cancel _ ha, mul_one]

/-- **Fermat 引理**：內點取得局部極大且可微，則導數為零。 -/
theorem fermat {f : F → F} {c f' : F}
    (hmax : ∃ δ, 0 < δ ∧ ∀ y, abs (y - c) < δ → f y ≤ f c)
    (hf : HasDerivAt f c f') : f' = 0 := by
  refine by_contra fun hne => ?_
  obtain ⟨δ2, hδ2, hmax⟩ := hmax
  -- 差商在 `c` 附近與 `f'` 同號（取 `ε = |f'|`）；在與 `f'` 同側的 `x = c ± δ/2` 處得 `f x > f c`
  obtain ⟨δ1, hδ1, h1⟩ := hf (abs f') (abs_pos_of_ne hne)
  have hδ : 0 < min δ1 δ2 := lt_min hδ1 hδ2
  have := half_pos hδ
  have := half_lt_self hδ
  have := min_le_left δ1 δ2
  have := min_le_right δ1 δ2
  have key : ∀ x, abs (x - c) < min δ1 δ2 → 0 < (f x - f c) / (x - c) * (x - c) → False :=
    fun x hx hpos => by
      have hxc : x - c ≠ 0 := fun h => by rw [h, Ring.mul_zero] at hpos; exact lt_irrefl _ hpos
      rw [div_mul_cancel _ _ hxc] at hpos
      have := hmax x (by grind); grind
  cases le_total f' 0 with
  | inl hneg =>
    have hq : abs ((f (c - half (min δ1 δ2)) - f c) / (c - half (min δ1 δ2) - c) - f') < abs f' :=
      h1 _ (by grind) (by show abs (c - half (min δ1 δ2) - c) < δ1; grind [abs])
    exact key (c - half (min δ1 δ2)) (by grind [abs]) (mul_pos_of_neg (by grind [abs]) (by grind))
  | inr hpos =>
    have hq : abs ((f (c + half (min δ1 δ2)) - f c) / (c + half (min δ1 δ2) - c) - f') < abs f' :=
      h1 _ (by grind) (by show abs (c + half (min δ1 δ2) - c) < δ1; grind [abs])
    exact key (c + half (min δ1 δ2)) (by grind [abs]) (mul_pos (by grind [abs]) (by grind))

/-- 全域上界在內點成為局部上界。 -/
theorem local_max_of_global {f : F → F} {a b c M : F}
    (hac : a < c) (hcb : c < b)
    (hM : ∀ y, a ≤ y → y ≤ b → f y ≤ M) (hcM : f c = M) :
    ∃ δ, 0 < δ ∧ ∀ y, abs (y - c) < δ → f y ≤ f c := by
  refine ⟨min (c - a) (b - c), lt_min (sub_pos hac) (sub_pos hcb), fun y hy => ?_⟩
  have := min_le_left (c - a) (b - c)
  have := min_le_right (c - a) (b - c)
  rw [hcM]; exact hM y (by grind [abs]) (by grind [abs])

/-! ### 連續性（第 5 步） -/

/-- 函數在 `a` 連續。 -/
def ContinuousAt (f : X → F) (a : X) : Prop :=
  TendsTo f a (f a)

/-- 函數在閉區間 `[a, b]` 上連續。 -/
def ContinuousOn (f : F → F) (a b : F) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ContinuousAt f x

/-- 常函數連續。 -/
theorem continuousAt_const (c : F) (a : X) : ContinuousAt (fun _ : X => c) a :=
  lim_const c a

/-- 恆等函數連續。 -/
theorem continuousAt_id (a : F) : ContinuousAt (fun x : F => x) a :=
  lim_id a

/-- 連續對加法封閉。 -/
theorem continuousAt_add {f g : X → F} {a : X}
    (hf : ContinuousAt f a) (hg : ContinuousAt g a) :
    ContinuousAt (fun x => f x + g x) a :=
  lim_add hf hg

/-- 連續對取負封閉。 -/
theorem continuousAt_neg {f : X → F} {a : X} (hf : ContinuousAt f a) :
    ContinuousAt (fun x => -f x) a :=
  lim_neg hf

/-- 連續對減法封閉。 -/
theorem continuousAt_sub {f g : X → F} {a : X}
    (hf : ContinuousAt f a) (hg : ContinuousAt g a) :
    ContinuousAt (fun x => f x - g x) a :=
  lim_sub hf hg

/-- 連續對乘法封閉。 -/
theorem continuousAt_mul {f g : X → F} {a : X}
    (hf : ContinuousAt f a) (hg : ContinuousAt g a) :
    ContinuousAt (fun x => f x * g x) a :=
  lim_mul hf hg

/-- 連續的常數倍。 -/
theorem continuousAt_const_mul (c : F) {f : X → F} {a : X}
    (hf : ContinuousAt f a) :
    ContinuousAt (fun x => c * f x) a :=
  lim_mul (lim_const c a) hf

/-- 連續的合成。 -/
theorem continuousAt_comp {f : X → F} {g : F → F} {a : X}
    (hf : ContinuousAt f a) (hg : ContinuousAt g (f a)) :
    ContinuousAt (fun x => g (f x)) a :=
  tendsTo_comp hf hg rfl

/-- 連續點的局部上界。 -/
theorem continuousAt_local_bound {f : X → F} {x : X}
    (hx : ContinuousAt f x) :
    ∃ δ, 0 < δ ∧ ∃ M, ∀ y, dist y x < δ → f y ≤ M := by
  obtain ⟨δ, hδ, h⟩ := hx 1 zero_lt_one
  refine ⟨δ, hδ, abs (f x) + 1, fun y hy => ?_⟩
  by_cases hyx : y = x
  · rw [hyx]; grind [abs]
  · have := h y hyx hy; grind [abs]

/-- **局部正間隙**：若 `f x < M` 且 `f` 在 `x` 連續，則在 `x` 附近
    `f` 被某個嚴格小於 `M` 的常數 `C` 控制。 -/
theorem continuousAt_gap {f : X → F} {x : X} {M : F}
    (hx : ContinuousAt f x) (hxM : f x < M) :
    ∃ δ, 0 < δ ∧ ∃ C, C < M ∧ ∀ y, dist y x < δ → f y ≤ C := by
  have hpos : 0 < M - f x := sub_pos hxM
  obtain ⟨δ, hδ, h⟩ := hx (half (M - f x)) (half_pos hpos)
  have := half_pos hpos
  have := half_lt_self hpos
  refine ⟨δ, hδ, f x + half (M - f x), by grind, fun y hy => ?_⟩
  by_cases hyx : y = x
  · rw [hyx]; grind
  · have := h y hyx hy; grind [abs]

/-- 可微 ⇒ 連續。 -/
theorem continuousAt_of_deriv {f : F → F} {a f' : F}
    (hf : HasDerivAt f a f') : ContinuousAt f a :=
  deriv_continuous hf

/-- **反函數的導數**（局部版）：在 `f a` 附近 `f(g y) = y`、`g(f a) = a`、`g` 在 `f a` 連續、
    `f'(a) ≠ 0` ⇒ `g'(f a) = 1/f'(a)`。
    差商 `(g y − a)/(y − f a)` 等於 `f` 的差商在 `g y` 處的倒數；由 `f(g y) = y` 可知
    `y ≠ f a ⇒ g y ≠ a`，所以不必另設單射。只在 `f a` 附近成立即可（例如 `log` 只定義在正數上）。 -/
theorem deriv_inverse_local {f g : F → F} {a f' r : F} (hf : HasDerivAt f a f') (hf' : f' ≠ 0)
    (hr : 0 < r) (hfg : ∀ y, abs (y - f a) < r → f (g y) = y) (hga : g (f a) = a)
    (hgc : ContinuousAt g (f a)) : HasDerivAt g (f a) (inv f') := by
  have hne : ∀ y, y ≠ f a → abs (y - f a) < r → g y ≠ a :=
    fun y hy hyr h => hy (by rw [← hfg y hyr, h])
  -- `f` 的差商在 `g y` 處取值，當 `y → f a` 時趨近 `f'`
  have hcomp : TendsTo (fun y => (f (g y) - f a) / (g y - a)) (f a) f' := by
    intro ε hε
    obtain ⟨δ, hδ, hb⟩ := hf ε hε
    obtain ⟨η, hη, hc⟩ := hgc δ hδ
    refine ⟨min η r, lt_min hη hr, fun y hy hd => ?_⟩
    have h1 : abs (g y - a) < δ := by
      have := hc y hy (lt_of_lt_of_le hd (min_le_left _ _)); rwa [hga] at this
    exact hb (g y) (hne y hy (lt_of_lt_of_le hd (min_le_right _ _))) h1
  refine tendsTo_congr_near hr (fun y hy hyr => ?_) (lim_inv hcomp hf')
  have hd1 : g y - a ≠ 0 := fun h => hne y hy hyr (sub_eq_zero h)
  have hd2 : f (g y) - f a ≠ 0 := fun h => hy (by rw [← hfg y hyr]; exact sub_eq_zero h)
  show inv ((f (g y) - f a) / (g y - a)) = (g y - g (f a)) / (y - f a)
  rw [hga, ← div_eq_inv_div hd1 hd2, hfg y hyr]

/-- **反函數的導數**：`g` 是 `f` 的右反函數（`f(g y) = y`）、`g(f a) = a`、`g` 在 `f a` 連續、
    `f'(a) ≠ 0` ⇒ `g'(f a) = 1/f'(a)`。 -/
theorem deriv_inverse {f g : F → F} {a f' : F} (hf : HasDerivAt f a f') (hf' : f' ≠ 0)
    (hfg : ∀ y, f (g y) = y) (hga : g (f a) = a) (hgc : ContinuousAt g (f a)) :
    HasDerivAt g (f a) (inv f') :=
  deriv_inverse_local hf hf' zero_lt_one (fun y _ => hfg y) hga hgc

end LinearOrderedField

end Minilib
