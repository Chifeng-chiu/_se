/-
# Minilib.Polynomial

交換環 `R` 上的多項式，以**係數串列**（低次在前）表示：
`[a₀, a₁, …, aₙ] ↦ a₀ + a₁x + … + aₙxⁿ`。**本層零公理**，只依賴 `Algebra`。

- 運算：`add`、`smul`（純量乘）、`mul`，以及求值 `eval`（Horner 形式）。
- **求值是環同態**：`eval_add`、`eval_smul`、`eval_mul`。
- **因式定理**：`p(x) = (x − a)·q(x) + p(a)`，`q = divLin p a`（綜合除法），
  且 `q` 的長度少一（次數降一）。
- **根的個數**（域上）：首項係數非零的 `n` 次多項式至多 `n` 個相異根（`card_roots_le`）。

刻意簡化（相對 Mathlib `Polynomial`）：不做正規化（尾端可有 0），
所以「相等」以**函數相等**（`∀ x, eval p x = eval q x`）陳述；
`natDegree` 只是形式次數（長度 − 1），是真次數的上界。
需要真次數時，把多項式寫成 `q ++ [k]`（`k ≠ 0`），次數就是 `q.length`。
-/

import Minilib.Grind

set_option autoImplicit false

namespace Minilib

/-- 多項式：係數串列，低次在前。 -/
abbrev Poly (R : Type) := List R

namespace Poly

open Ring CommRing

variable {R : Type} [CommRing R]

/-- 求值（Horner）：`eval (a :: p) x = a + x · eval p x`。 -/
def eval : Poly R → R → R
  | [], _ => 0
  | a :: p, x => a + x * eval p x

@[simp] theorem eval_nil (x : R) : eval ([] : Poly R) x = 0 := rfl
@[simp] theorem eval_cons (a : R) (p : List R) (x : R) :
    eval (a :: p : Poly R) x = a + x * eval p x := rfl

/-- 常數多項式。 -/
def C (a : R) : Poly R := [a]

/-- 不定元 `X`。 -/
def X : Poly R := [0, 1]

/-- 形式次數（長度 − 1；不做尾端 0 正規化，故為真次數的上界）。 -/
def natDegree (p : Poly R) : Nat := List.length (α := R) p - 1

theorem eval_C (a x : R) : eval (C a) x = a := by
  simp only [C, eval_cons, eval_nil, mul_zero, add_zero]

theorem eval_X (x : R) : eval (X : Poly R) x = x := by
  simp only [X, eval_cons, eval_nil, mul_zero, add_zero, mul_one, zero_add]

/-! ## 加法、純量乘、乘法 -/

/-- 逐項相加（短的補 0）。 -/
def add : Poly R → Poly R → Poly R
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: add p q

/-- 純量乘。 -/
def smul (c : R) : Poly R → Poly R
  | [] => []
  | a :: p => (c * a) :: smul c p

/-- 乘法：`(a + x·p) · q = a·q + x·(p·q)`。 -/
def mul : Poly R → Poly R → Poly R
  | [], _ => []
  | a :: p, q => add (smul a q) ((0 : R) :: mul p q)

theorem eval_add (p q : Poly R) (x : R) : eval (add p q) x = eval p x + eval q x := by
  induction p generalizing q with
  | nil => simp only [add, eval_nil, zero_add]
  | cons a p ih =>
    cases q with
    | nil => simp only [add, eval_nil, add_zero]
    | cons b q =>
      show eval ((a + b) :: add p q) x = _
      simp only [eval_cons, ih]; grind

theorem eval_smul (c : R) (p : Poly R) (x : R) : eval (smul c p) x = c * eval p x := by
  induction p with
  | nil => simp only [smul, eval_nil, mul_zero]
  | cons a p ih =>
    show eval (c * a :: smul c p) x = _
    simp only [eval_cons, ih]; grind

/-- **求值保乘法**：`(p·q)(x) = p(x)·q(x)`。 -/
theorem eval_mul (p q : Poly R) (x : R) : eval (mul p q) x = eval p x * eval q x := by
  induction p with
  | nil => simp only [mul, eval_nil, zero_mul]
  | cons a p ih =>
    show eval (add (smul a q) ((0 : R) :: mul p q)) x = _
    simp only [eval_add, eval_smul, eval_cons, ih]; grind

/-! ## 因式定理 -/

/-- 綜合除法：`p` 除以 `x − a` 的商。 -/
def divLin : Poly R → R → Poly R
  | [], _ => []
  | [_], _ => []
  | _ :: b :: p, a => eval (b :: p : Poly R) a :: divLin (b :: p) a

/-- 商的長度少一：次數降一。 -/
theorem length_divLin (p : Poly R) (a : R) :
    List.length (α := R) (divLin p a) = List.length (α := R) p - 1 := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    cases p with
    | nil => rfl
    | cons b p =>
      show List.length (α := R) (divLin (b :: p) a) + 1 = _
      rw [ih]; simp

/-- **因式定理（餘式形式）**：`p(x) = (x − a)·q(x) + p(a)`。 -/
theorem eval_eq_divLin (p : Poly R) (a x : R) :
    eval p x = (x - a) * eval (divLin p a) x + eval p a := by
  induction p with
  | nil => simp only [eval_nil, divLin, mul_zero, add_zero]
  | cons c p ih =>
    cases p with
    | nil => simp only [divLin, eval_cons, eval_nil, mul_zero, add_zero, zero_add]
    | cons b p =>
      show eval (c :: b :: p : Poly R) x
        = (x - a) * eval (eval (b :: p : Poly R) a :: divLin (b :: p) a) x
          + eval (c :: b :: p : Poly R) a
      generalize hq : divLin (b :: p) a = q at ih
      generalize hr : eval (b :: p : Poly R) a = r at ih
      rw [eval_cons c (b :: p) x, ih, eval_cons, eval_cons c (b :: p) a, hr]
      grind

/-- **因式定理**：`p(a) = 0` 則 `x − a` 整除 `p`。 -/
theorem factor_of_root {p : Poly R} {a : R} (h : eval p a = 0) :
    ∀ x, eval p x = (x - a) * eval (divLin p a) x := by
  intro x
  rw [eval_eq_divLin p a x, h, add_zero]

/-! ## 根的個數（域上） -/

/-- 綜合除法保留首項係數：`divLin (q ++ [k]) a = q' ++ [k]`，且 `q'` 短一項。 -/
theorem divLin_append (q : List R) (k a : R) (hq : q ≠ []) :
    ∃ q' k', divLin (q ++ [k]) a = q' ++ [k'] ∧ k' = k ∧ q'.length + 1 = q.length := by
  induction q with
  | nil => exact absurd rfl hq
  | cons c q ih =>
    cases q with
    | nil =>
      refine ⟨[], eval [k] a, rfl, ?_, rfl⟩
      simp only [eval_cons, eval_nil, mul_zero, add_zero]
    | cons d q =>
      obtain ⟨q', k', h, hk, hl⟩ := ih (List.cons_ne_nil d q)
      refine ⟨eval (d :: q ++ [k]) a :: q', k', ?_, hk, ?_⟩
      · show eval (d :: q ++ [k]) a :: divLin (d :: q ++ [k]) a = _
        rw [h]; rfl
      · simp only [List.length_cons] at hl ⊢; omega

/-- **根的個數**：域上 `p = q ++ [k]`（`k ≠ 0`，次數 `n = q.length`）
    的相異根至多 `n` 個。用因式定理逐一除去 `x − r`。 -/
theorem card_roots_le {F : Type} [Field F] (n : Nat) :
    ∀ (q : List F) (k : F), q.length = n → k ≠ 0 →
    ∀ rs : List F, rs.Nodup → (∀ r ∈ rs, eval (q ++ [k]) r = 0) → rs.length ≤ n := by
  induction n with
  | zero =>
    intro q k hq hk rs _ hroot
    cases rs with
    | nil => exact Nat.le_refl 0
    | cons r _ =>
      have hq0 : q = [] := List.eq_nil_of_length_eq_zero hq
      have h := hroot r (List.mem_cons_self ..)
      rw [hq0] at h
      simp only [List.nil_append, eval_cons, eval_nil, mul_zero, add_zero] at h
      exact absurd h hk
  | succ n ih =>
    intro q k hq hk rs hnd hroot
    cases rs with
    | nil => exact Nat.zero_le _
    | cons r rs =>
      have hqne : q ≠ [] := fun h => by rw [h] at hq; simp at hq
      obtain ⟨q', k', hd, hk', hl⟩ := divLin_append q k r hqne
      have hfac := factor_of_root (hroot r (List.mem_cons_self ..))
      rw [hd] at hfac
      have hnd' := List.nodup_cons.mp hnd
      have hrs : ∀ r' ∈ rs, eval (q' ++ [k']) r' = 0 := by
        intro r' hr'
        have h0 := hroot r' (List.mem_cons_of_mem r hr')
        rw [hfac r'] at h0
        cases Field.mul_eq_zero _ _ h0 with
        | inl h => exact absurd (by rw [← sub_eq_zero h]; exact hr') hnd'.left
        | inr h => exact h
      have := ih q' k' (by rw [hq] at hl; omega) (by rw [hk']; exact hk) rs hnd'.right hrs
      simp only [List.length_cons]; omega

end Poly

end Minilib
