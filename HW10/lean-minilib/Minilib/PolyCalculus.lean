/-
# Minilib.PolyCalculus

多項式與微積分接軌。**本層零公理**。

- **連續**：每個多項式函數處處連續（`continuousAt_eval`）。
- **可微**：形式導數 `derivPoly`，且 `HasDerivAt (eval p) a (eval (derivPoly p) a)`。
- **無窮遠行為**：首項係數為正時，`x → +∞` 時最終大於某正數；
  `x → −∞` 時依次數奇偶最終為正或為負（`pos_atTop`、`atBot_parity`）。
- **奇次實多項式必有實根**（`odd_degree_root`）：上述行為＋中間值定理。

多項式以「`q ++ [k]`」寫出首項係數 `k`，避免另外定義正規化的次數；
此時次數為 `q.length`。
-/

import Minilib.Polynomial
import Minilib.RealAnalysis

set_option autoImplicit false

namespace Minilib

namespace Poly

open Ring CommRing Field LinearOrderedField

variable {F : Type} [LinearOrderedField F]

/-! ## 連續與導數 -/

/-- **多項式處處連續**。 -/
theorem continuousAt_eval (p : Poly F) (a : F) : ContinuousAt (fun x => eval p x) a := by
  induction p with
  | nil => exact continuousAt_const 0 a
  | cons c p ih =>
    show ContinuousAt (fun x => c + x * eval p x) a
    exact continuousAt_add (continuousAt_const c a) (continuousAt_mul (continuousAt_id a) ih)

/-- 形式導數：`(c + x·q)' = q + x·q'`。 -/
def derivPoly {R : Type} [CommRing R] : Poly R → Poly R
  | [] => []
  | _ :: p => add p ((0 : R) :: derivPoly p)

/-- **多項式可微**，導數就是形式導數的值。 -/
theorem deriv_eval (p : Poly F) (a : F) :
    HasDerivAt (fun x => eval p x) a (eval (derivPoly p) a) := by
  induction p with
  | nil => exact deriv_const 0 a
  | cons c p ih =>
    have h := deriv_add (deriv_const c a) (deriv_mul (deriv_id a) ih)
    have he : 0 + (1 * eval p a + a * eval (derivPoly p) a) = eval (derivPoly (c :: p)) a := by
      show _ = eval (add p ((0 : F) :: derivPoly p)) a
      rw [eval_add, eval_cons]; grind
    rw [he] at h
    exact h

/-! ## 無窮遠行為 -/

/-- 除以正數再乘回：`x ≤ B/m ⇒ x·m ≤ B`（`m > 0`）。 -/
theorem mul_le_of_le_div {x B m : F} (hm : 0 < m) (h : x ≤ B / m) : x * m ≤ B := by
  have h1 := mul_le_mul_right h (le_of_lt hm)
  rwa [div_mul_cancel B m (Ne.symm hm.right)] at h1

/-- `B/m ≤ x ⇒ B ≤ x·m`（`m > 0`）。 -/
theorem le_mul_of_div_le {x B m : F} (hm : 0 < m) (h : B / m ≤ x) : B ≤ x * m := by
  have h1 := mul_le_mul_right h (le_of_lt hm)
  rwa [div_mul_cancel B m (Ne.symm hm.right)] at h1

/-- 乘以非正數反序：`x ≤ 0, a ≤ b ⇒ x·b ≤ x·a`。 -/
theorem mul_le_mul_of_nonpos {x a b : F} (hx : x ≤ 0) (h : a ≤ b) : x * b ≤ x * a := by
  have h1 := mul_le_mul_left h (-x) (neg_nonneg hx)
  rw [neg_mul, neg_mul] at h1
  have h2 := neg_le_neg h1
  rwa [neg_neg, neg_neg] at h2

/-- `x → +∞` 時最終 `≥` 某正數。 -/
def PosAtTop (f : F → F) : Prop := ∃ m, 0 < m ∧ ∃ M, ∀ x, M ≤ x → m ≤ f x

/-- `x → −∞` 時最終 `≥` 某正數。 -/
def PosAtBot (f : F → F) : Prop := ∃ m, 0 < m ∧ ∃ M, ∀ x, x ≤ M → m ≤ f x

/-- `x → −∞` 時最終 `≤` 某負數。 -/
def NegAtBot (f : F → F) : Prop := ∃ m, 0 < m ∧ ∃ M, ∀ x, x ≤ M → f x ≤ -m

/-- 正常數兩端都為正。 -/
theorem const_pos {k : F} (hk : 0 < k) :
    PosAtTop (fun x => eval [k] x) ∧ PosAtBot (fun x => eval [k] x) := by
  have he : ∀ x : F, eval [k] x = k := fun x => by
    simp only [eval_cons, eval_nil, mul_zero, add_zero]
  exact ⟨⟨k, hk, 0, fun x _ => by show k ≤ eval [k] x; rw [he]; exact le_refl k⟩,
    ⟨k, hk, 0, fun x _ => by show k ≤ eval [k] x; rw [he]; exact le_refl k⟩⟩

/-- Horner 一步保持 `+∞` 端為正：`g` 最終為正 ⇒ `c + x·g` 最終 `≥ 1`。 -/
theorem step_atTop {g : F → F} (c : F) (hg : PosAtTop g) :
    PosAtTop (fun x => c + x * g x) := by
  obtain ⟨m, hm, M, hM⟩ := hg
  refine ⟨1, zero_lt_one, max (max M 0) ((1 - c) / m), fun x hx => ?_⟩
  have hxM : M ≤ x := le_trans _ _ _ (le_trans _ _ _ (le_max_left M 0) (le_max_left _ _)) hx
  have hx0 : 0 ≤ x := le_trans _ _ _ (le_trans _ _ _ (le_max_right M 0) (le_max_left _ _)) hx
  have h1 : x * m ≤ x * g x := mul_le_mul_left (hM x hxM) x hx0
  have h2 : 1 - c ≤ x * m := le_mul_of_div_le hm (le_trans _ _ _ (le_max_right _ _) hx)
  have h3 := add_le_add_left (le_trans _ _ _ h2 h1) c
  rwa [add_comm c (1 - c), Ring.sub_add_cancel] at h3

/-- Horner 一步在 `−∞` 端翻號：`g` 最終為正 ⇒ `c + x·g` 最終 `≤ −1`。 -/
theorem step_pos_atBot {g : F → F} (c : F) (hg : PosAtBot g) :
    NegAtBot (fun x => c + x * g x) := by
  obtain ⟨m, hm, M, hM⟩ := hg
  refine ⟨1, zero_lt_one, min (min M 0) ((-1 - c) / m), fun x hx => ?_⟩
  have hxM : x ≤ M := le_trans _ _ _ hx (le_trans _ _ _ (min_le_left _ _) (min_le_left M 0))
  have hx0 : x ≤ 0 := le_trans _ _ _ hx (le_trans _ _ _ (min_le_left _ _) (min_le_right M 0))
  have h1 : x * g x ≤ x * m := mul_le_mul_of_nonpos hx0 (hM x hxM)
  have h2 : x * m ≤ -1 - c := mul_le_of_le_div hm (le_trans _ _ _ hx (min_le_right _ _))
  have h3 := add_le_add_left (le_trans _ _ _ h1 h2) c
  have he : c + (-1 - c) = -1 := by grind
  rwa [he] at h3

/-- Horner 一步在 `−∞` 端翻號：`g` 最終為負 ⇒ `c + x·g` 最終 `≥ 1`。 -/
theorem step_neg_atBot {g : F → F} (c : F) (hg : NegAtBot g) :
    PosAtBot (fun x => c + x * g x) := by
  obtain ⟨m, hm, M, hM⟩ := hg
  refine ⟨1, zero_lt_one, min (min M 0) ((c - 1) / m), fun x hx => ?_⟩
  have hxM : x ≤ M := le_trans _ _ _ hx (le_trans _ _ _ (min_le_left _ _) (min_le_left M 0))
  have hx0 : x ≤ 0 := le_trans _ _ _ hx (le_trans _ _ _ (min_le_left _ _) (min_le_right M 0))
  have h1 : x * -m ≤ x * g x := mul_le_mul_of_nonpos hx0 (hM x hxM)
  have h2 : x * m ≤ c - 1 := mul_le_of_le_div hm (le_trans _ _ _ hx (min_le_right _ _))
  have h3 : 1 - c ≤ x * -m := by
    have h := neg_le_neg h2
    have e1 : -(c - 1) = 1 - c := by grind
    rwa [e1, ← mul_neg] at h
  have h4 := add_le_add_left (le_trans _ _ _ h3 h1) c
  rwa [add_comm c (1 - c), Ring.sub_add_cancel] at h4

/-- **首項係數為正 ⇒ `x → +∞` 時最終為正**。 -/
theorem pos_atTop (q : List F) {k : F} (hk : 0 < k) :
    PosAtTop (fun x => eval (q ++ [k]) x) := by
  induction q with
  | nil => exact (const_pos hk).left
  | cons c q ih => exact step_atTop c ih

/-- **`x → −∞` 時的符號由次數奇偶決定**（首項係數為正）。 -/
theorem atBot_parity (q : List F) {k : F} (hk : 0 < k) :
    (q.length % 2 = 0 → PosAtBot (fun x => eval (q ++ [k]) x)) ∧
    (q.length % 2 = 1 → NegAtBot (fun x => eval (q ++ [k]) x)) := by
  induction q with
  | nil => exact ⟨fun _ => (const_pos hk).right, fun h => by simp at h⟩
  | cons c q ih =>
    refine ⟨fun h => step_neg_atBot c (ih.right ?_), fun h => step_pos_atBot c (ih.left ?_)⟩
    · simp only [List.length_cons] at h; omega
    · simp only [List.length_cons] at h; omega

/-- `smul` 保持「首項」形式。 -/
theorem smul_append {R : Type} [CommRing R] (a : R) (q : List R) (k : R) :
    smul a (q ++ [k]) = smul a q ++ [a * k] := by
  induction q with
  | nil => rfl
  | cons c q ih => show a * c :: smul a (q ++ [k]) = _; rw [ih]; rfl

theorem length_smul {R : Type} [CommRing R] (a : R) (q : List R) :
    (smul a q).length = q.length := by
  induction q with
  | nil => rfl
  | cons c q ih => show (smul a q).length + 1 = _; rw [ih]; rfl

end Poly

namespace RealAnalysis

open Ring CommRing Field LinearOrderedField Poly

/-- 首項係數為正的奇次實多項式有實根。 -/
theorem odd_degree_root_pos (q : List Real) {k : Real} (hk : 0 < k)
    (hodd : q.length % 2 = 1) : ∃ x, eval (q ++ [k]) x = 0 := by
  obtain ⟨_, hm1, M1, hM1⟩ := (atBot_parity q hk).right hodd
  obtain ⟨_, hm2, M2, hM2⟩ := pos_atTop q hk
  obtain ⟨x, _, _, hx⟩ := IVT (f := fun x => eval (q ++ [k]) x) (a := min M1 M2) (b := M2)
    (min_le_right M1 M2) (fun x _ _ => continuousAt_eval _ x)
    (le_trans _ _ _ (hM1 _ (min_le_left M1 M2)) (neg_nonpos (le_of_lt hm1)))
    (le_trans _ _ _ (le_of_lt hm2) (hM2 M2 (le_refl M2)))
  exact ⟨x, hx⟩

/-- **奇次實多項式必有實根**：`p = q ++ [k]`、`k ≠ 0`、次數 `q.length` 為奇數。 -/
theorem odd_degree_root (q : List Real) {k : Real} (hk : k ≠ 0)
    (hodd : q.length % 2 = 1) : ∃ x, eval (q ++ [k]) x = 0 := by
  cases le_total 0 k with
  | inl h => exact odd_degree_root_pos q ⟨h, Ne.symm hk⟩ hodd
  | inr h =>
    have hk' : 0 < -1 * k := by
      rw [neg_mul, one_mul]; exact neg_pos_of_neg ⟨h, hk⟩
    obtain ⟨x, hx⟩ := odd_degree_root_pos (smul (-1) q) hk'
      (by rw [length_smul]; exact hodd)
    refine ⟨x, ?_⟩
    rw [← smul_append, eval_smul, neg_mul, one_mul] at hx
    rw [← neg_neg (eval (q ++ [k]) x), hx, neg_zero]

end RealAnalysis

end Minilib
