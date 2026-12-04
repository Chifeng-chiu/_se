/-
# Minilib.LebesgueAdd

**Lebesgue 積分 (3)：加法性** `∫(f + g) = ∫ f + ∫ g`。**本層零公理**（用到完備性），依賴 `MCT`、`LayerCount`。

取集合族 `A = ({f > (k+1)2⁻ⁿ})_{k<4ⁿ} ++ ({g > (k+1)2⁻ⁿ})_{k<4ⁿ}`，計數函數 `N = c_f + c_g`。

- **上界**：`{N > j} ⊆ {f + g > (j+1)2⁻ⁿ}`，由分層計數恆等式得 `Lₙ f + Lₙ g ≤ Lₙ₊₁(f + g)`。
- **下界**：在 `f, g ≤ 2ⁿ` 處 `f + g ≤ (N + 2)2⁻ⁿ`，得
  `Lₙ(f + g) ≤ 2⁻ⁿμ(Ω) + Lₙ f + Lₙ g + 2ⁿ(μ{f > 2ⁿ} + μ{g > 2ⁿ})`；尾項由 `2ⁿμ{f > 2ⁿ} ≤ 2(Lₙ f − Lₙ₋₁ f) → 0` 控制。
- **`hasLInt_add`**：`∫ f = I`、`∫ g = J` ⇒ `∫ (f + g) = I + J`。
-/

import Minilib.MCT
import Minilib.LayerCount

set_option autoImplicit false

namespace Minilib

namespace MeasureTheory

open Set LinearOrderedField Ring CommRing Field Real Series RealAnalysis

attribute [local instance] Classical.propDecidable

variable {α : Type} {M : SigmaAlgebra α} (m : FiniteMeasure M)

/-! ## 層級計數 -/

/-- `#{k < K : (k + 1)t < v}`。 -/
noncomputable def lev (v t : Real) : Nat → Nat
  | 0 => 0
  | K + 1 => lev v t K + (if natCast (K + 1) * t < v then 1 else 0)

theorem lev_le (v t : Real) : ∀ K, lev v t K ≤ K
  | 0 => Nat.le_refl 0
  | K + 1 => by show lev v t K + _ ≤ K + 1; have := lev_le v t K; split <;> omega

theorem natCast_lt_of {a b : Nat} (h : (natCast a : Real) < natCast b) : a < b := by
  rcases Nat.lt_or_ge a b with h' | h'
  · exact h'
  · exact absurd (natCast_le_natCast h') (fun h2 => by grind)

/-- 層級計數的兩個性質（`t > 0`）。 -/
theorem lev_spec {v t : Real} (ht : 0 < t) : ∀ K,
    (1 ≤ lev v t K → natCast (lev v t K) * t < v) ∧ (lev v t K < K → v ≤ (natCast (lev v t K) + 1) * t)
  | 0 => ⟨fun h => absurd h (by show ¬ 1 ≤ 0; omega), fun h => absurd h (by show ¬ 0 < 0; omega)⟩
  | K + 1 => by
    obtain ⟨p1, p2⟩ := lev_spec ht K
    by_cases h : natCast (K + 1) * t < v
    · have hK : lev v t K = K := by
        rcases Nat.lt_or_ge (lev v t K) K with h' | h'
        · exfalso
          have := p2 h'
          have := natCast_le_natCast (show lev v t K + 1 ≤ K + 1 by omega)
          have := mul_le_mul_right this (le_of_lt ht)
          rw [natCast_add] at this; show False
          have : (natCast (lev v t K) + 1) * t ≤ natCast (K + 1) * t := by
            rw [show (natCast (lev v t K) + 1 : Real) = natCast (lev v t K) + natCast 1 from by
              rw [show (natCast 1 : Real) = 1 from by show natCast 0 + 1 = (1 : Real); rw [show natCast 0 = (0 : Real) from rfl]; grind]]
            rw [← natCast_add]; exact mul_le_mul_right (natCast_le_natCast (by omega)) (le_of_lt ht)
          grind
        · have := lev_le v t K; omega
      have e : lev v t (K + 1) = K + 1 := by show lev v t K + _ = K + 1; rw [ite_eq_left h, hK]
      rw [e]; exact ⟨fun _ => h, fun h' => absurd h' (by omega)⟩
    · have e : lev v t (K + 1) = lev v t K := by show lev v t K + _ = _; rw [ite_eq_right h]; rfl
      rw [e]
      refine ⟨p1, fun h' => ?_⟩
      rcases Nat.lt_or_ge (lev v t K) K with h2 | h2
      · exact p2 h2
      · have hK : lev v t K = K := by have := lev_le v t K; omega
        rw [hK]; have := le_of_not_lt h
        rw [show (natCast (K + 1) : Real) = natCast K + 1 from rfl] at this; exact this

/-- 計數函數就是層級計數。 -/
theorem cnt_above (f : α → Real) (t : Real) (x : α) :
    ∀ K, cnt (fun k => above f (natCast (k + 1) * t)) K x = lev (f x) t K
  | 0 => rfl
  | K + 1 => by
    show cnt _ K x + (if x ∈ above f (natCast (K + 1) * t) then 1 else 0) = lev (f x) t K + _
    rw [cnt_above f t x K]; rfl

theorem cnt_add_len (A : Nat → Set α) (a : Nat) (x : α) :
    ∀ b, cnt A (a + b) x = cnt A a x + cnt (fun k => A (a + k)) b x
  | 0 => rfl
  | b + 1 => by
    show cnt A (a + b) x + (if x ∈ A (a + b) then 1 else 0)
      = cnt A a x + (cnt (fun k => A (a + k)) b x + (if x ∈ A (a + b) then 1 else 0))
    rw [cnt_add_len A a x b]; omega

/-! ## 數值輔助 -/

theorem natCast_one' : (natCast 1 : Real) = 1 := by show natCast 0 + 1 = (1 : Real); rw [show natCast 0 = (0 : Real) from rfl]; grind

theorem natCast_four_pow (n : Nat) : (natCast (4 ^ n) : Real) = p2 n * p2 n := by
  rw [show 4 ^ n = 2 ^ n * 2 ^ n by rw [← Nat.mul_pow], natCast_mul, natCast_pow2]

theorem four_dy (n : Nat) : (natCast (4 ^ n) : Real) * dy n = p2 n := by
  rw [natCast_four_pow, show p2 n * p2 n * dy n = p2 n * (dy n * p2 n) by grind, dy_p2, mul_one]

theorem partialSum_cmul (c : Real) (u : Nat → Real) : ∀ N, partialSum (fun k => c * u k) N = c * partialSum u N
  | 0 => by show (0 : Real) = c * 0; grind
  | N + 1 => by show partialSum (fun k => c * u k) N + c * u N = c * (partialSum u N + u N); rw [partialSum_cmul c u N]; grind

theorem partialSum_le_on {u v : Nat → Real} : ∀ {n : Nat}, (∀ k, k < n → u k ≤ v k) → partialSum u n ≤ partialSum v n
  | 0, _ => le_refl _
  | n + 1, h => by
    show partialSum u n + u n ≤ partialSum v n + v n
    have := partialSum_le_on (n := n) (fun k hk => h k (by omega)); have := h n (by omega); grind

/-- **Markov 型**：`2ⁿ·μ{f > 2ⁿ} ≤ Lₙ f`。 -/
theorem markov_L {f : α → Real} (hf : Measurable M f) (n : Nat) :
    p2 n * m.μ (above f (natCast (4 ^ n) * dy n)) ≤ L m n f := by
  unfold L
  have h : ∀ k, k < 4 ^ n → dy n * m.μ (above f (natCast (4 ^ n) * dy n))
      ≤ dy n * m.μ (above f (natCast (k + 1) * dy n)) := fun k hk =>
    mul_le_mul_left (m.mono (hf _) (hf _) (above_anti f (mul_le_mul_right (natCast_le_natCast (by omega))
      (le_of_lt (dy_pos n))))) _ (le_of_lt (dy_pos n))
  have := partialSum_le_on h
  rw [partialSum_const] at this
  rw [← four_dy n]; grind

/-- 一層拆成兩個半層。 -/
theorem pair_le {h : α → Real} (hh : Measurable M h) (n k : Nat) :
    dy n * m.μ (above h (natCast (k + 1) * dy n))
      ≤ dy (n + 1) * m.μ (above h (natCast (k + k + 1) * dy (n + 1)))
        + dy (n + 1) * m.μ (above h (natCast (k + k + 1 + 1) * dy (n + 1))) := by
  have hd := dy_succ n
  have hpos := dy_pos (n + 1)
  have e1 : natCast (k + k + 1 + 1) * dy (n + 1) = natCast (k + 1) * dy n := by
    rw [hd, show k + k + 1 + 1 = (k + 1) + (k + 1) by omega, natCast_add]; grind
  have e2 : natCast (k + k + 1) * dy (n + 1) ≤ natCast (k + 1) * dy n := by
    rw [← e1, show (natCast (k + k + 1 + 1) : Real) = natCast (k + k + 1) + 1 from rfl]
    generalize (natCast (k + k + 1) : Real) = c; grind
  have hμ : m.μ (above h (natCast (k + 1) * dy n)) ≤ m.μ (above h (natCast (k + k + 1) * dy (n + 1))) :=
    m.mono (hh _) (hh _) (above_anti h e2)
  rw [e1]
  generalize m.μ (above h (natCast (k + 1) * dy n)) = A at hμ ⊢
  generalize m.μ (above h (natCast (k + k + 1) * dy (n + 1))) = B at hμ ⊢
  have h1 : dy n * A = dy (n + 1) * A + dy (n + 1) * A := by rw [hd]; grind
  have := mul_le_mul_right hμ (le_of_lt hpos)
  grind

/-- `2⁻ⁿ Σ_{k<2·4ⁿ} μ{h > (k+1)2⁻ⁿ} ≤ Lₙ₊₁ h`。 -/
theorem L_double {h : α → Real} (hh : Measurable M h) (n : Nat) :
    partialSum (fun k => dy n * m.μ (above h (natCast (k + 1) * dy n))) (4 ^ n + 4 ^ n) ≤ L m (n + 1) h := by
  unfold L
  rw [show 4 ^ (n + 1) = (4 ^ n + 4 ^ n) + (4 ^ n + 4 ^ n) by rw [Nat.pow_succ]; omega,
    partialSum_pairs (fun k => dy (n + 1) * m.μ (above h (natCast (k + 1) * dy (n + 1)))) (4 ^ n + 4 ^ n)]
  exact partialSum_le (fun k => pair_le m hh n k) _

/-- **尾項**：`2ⁿ⁺¹ μ{h > 2ⁿ⁺¹} ≤ 2(Lₙ₊₁ h − Lₙ h)`。 -/
theorem L_tail {h : α → Real} (hh : Measurable M h) (n : Nat) :
    p2 (n + 1) * m.μ (above h (natCast (4 ^ (n + 1)) * dy (n + 1))) ≤ (1 + 1) * (L m (n + 1) h - L m n h) := by
  have hpos := dy_pos (n + 1)
  have hsplit : L m (n + 1) h = partialSum (fun k => dy (n + 1) * m.μ (above h (natCast (k + 1) * dy (n + 1)))) (4 ^ n + 4 ^ n)
      + partialSum (fun k => dy (n + 1) * m.μ (above h (natCast (4 ^ n + 4 ^ n + k + 1) * dy (n + 1)))) (4 ^ n + 4 ^ n) := by
    unfold L; rw [show 4 ^ (n + 1) = (4 ^ n + 4 ^ n) + (4 ^ n + 4 ^ n) by rw [Nat.pow_succ]; omega, partialSum_add_len]
  have hpairs : L m n h ≤ partialSum (fun k => dy (n + 1) * m.μ (above h (natCast (k + 1) * dy (n + 1)))) (4 ^ n + 4 ^ n) := by
    unfold L; rw [partialSum_pairs]; exact partialSum_le (fun k => pair_le m hh n k) _
  have hrest : partialSum (fun _ => dy (n + 1) * m.μ (above h (natCast (4 ^ (n + 1)) * dy (n + 1)))) (4 ^ n + 4 ^ n)
      ≤ partialSum (fun k => dy (n + 1) * m.μ (above h (natCast (4 ^ n + 4 ^ n + k + 1) * dy (n + 1)))) (4 ^ n + 4 ^ n) :=
    partialSum_le_on (fun k hk => mul_le_mul_left (m.mono (hh _) (hh _) (above_anti h (mul_le_mul_right
      (natCast_le_natCast (by rw [Nat.pow_succ]; omega)) (le_of_lt hpos)))) _ (le_of_lt hpos))
  rw [partialSum_const] at hrest
  have e : (natCast (4 ^ n + 4 ^ n) : Real) * dy (n + 1) * (1 + 1) = p2 (n + 1) := by
    have h4 : (natCast (4 ^ (n + 1)) : Real) = natCast (4 ^ n + 4 ^ n) + natCast (4 ^ n + 4 ^ n) := by
      rw [← natCast_add]; congr 1; rw [Nat.pow_succ]; omega
    rw [← four_dy (n + 1), h4]; grind
  have hμ := m.nonneg _ (hh (natCast (4 ^ (n + 1)) * dy (n + 1)))
  rw [← e]
  generalize m.μ (above h (natCast (4 ^ (n + 1)) * dy (n + 1))) = B at hrest hμ ⊢
  grind

/-! ## 加法性 -/

/-- 集合族 `({f > (k+1)2⁻ⁿ})_{k<4ⁿ} ++ ({g > (k+1)2⁻ⁿ})_{k<4ⁿ}`。 -/
def famA (f g : α → Real) (n : Nat) (k : Nat) : Set α :=
  if k < 4 ^ n then above f (natCast (k + 1) * dy n) else above g (natCast (k - 4 ^ n + 1) * dy n)

theorem cnt_congr' {A B : Nat → Set α} (x : α) : ∀ {K : Nat}, (∀ k, k < K → A k = B k) → cnt A K x = cnt B K x
  | 0, _ => rfl
  | K + 1, h => by
    show cnt A K x + _ = cnt B K x + _
    rw [cnt_congr' x (fun k hk => h k (by omega)), h K (by omega)]

theorem famA_meas {f g : α → Real} (hf : Measurable M f) (hg : Measurable M g) (n k : Nat) : M.meas (famA f g n k) := by
  unfold famA; split
  · exact hf _
  · exact hg _

theorem famA_cnt (f g : α → Real) (n : Nat) (x : α) :
    cnt (famA f g n) (4 ^ n + 4 ^ n) x = lev (f x) (dy n) (4 ^ n) + lev (g x) (dy n) (4 ^ n) := by
  rw [cnt_add_len, cnt_congr' (B := fun k => above f (natCast (k + 1) * dy n)) x (fun k hk => by
      unfold famA; rw [if_pos hk]),
    cnt_congr' (A := fun k => famA f g n (4 ^ n + k)) (B := fun k => above g (natCast (k + 1) * dy n)) x (fun k _ => by
      unfold famA; rw [if_neg (by omega), show 4 ^ n + k - 4 ^ n = k by omega]),
    cnt_above, cnt_above]

theorem famA_sum (f g : α → Real) (n : Nat) :
    partialSum (fun k => m.μ (famA f g n k)) (4 ^ n + 4 ^ n)
      = partialSum (fun k => m.μ (above f (natCast (k + 1) * dy n))) (4 ^ n)
        + partialSum (fun k => m.μ (above g (natCast (k + 1) * dy n))) (4 ^ n) := by
  rw [partialSum_add_len, sumC (u := fun k => m.μ (famA f g n k)) (v := fun k => m.μ (above f (natCast (k + 1) * dy n)))
      (fun k hk => by unfold famA; rw [if_pos hk]),
    sumC (u := fun k => m.μ (famA f g n (4 ^ n + k))) (v := fun k => m.μ (above g (natCast (k + 1) * dy n))) (fun k _ => by
      show m.μ (famA f g n (4 ^ n + k)) = _
      unfold famA; rw [if_neg (by omega), show 4 ^ n + k - 4 ^ n = k by omega])]

theorem L_eq (n : Nat) (f : α → Real) :
    L m n f = dy n * partialSum (fun k => m.μ (above f (natCast (k + 1) * dy n))) (4 ^ n) :=
  partialSum_cmul _ _ _

/-- `v ≥ 0` ⇒ `lev·t ≤ v`，且 `lev ≥ 1` 時嚴格。 -/
theorem lev_lower {v t : Real} (ht : 0 < t) (hv : 0 ≤ v) (K : Nat) : natCast (lev v t K) * t ≤ v := by
  rcases Nat.lt_or_ge (lev v t K) 1 with h | h
  · rw [show lev v t K = 0 by omega, show (natCast 0 : Real) = 0 from rfl, zero_mul]; exact hv
  · exact le_of_lt ((lev_spec ht K).1 h)

/-- **上界**：`Lₙ f + Lₙ g ≤ Lₙ₊₁(f + g)`。 -/
theorem add_upper {f g : α → Real} (hf : Measurable M f) (hg : Measurable M g)
    (hfg : Measurable M (fun x => f x + g x)) (h0f : ∀ x, 0 ≤ f x) (h0g : ∀ x, 0 ≤ g x) (n : Nat) :
    L m n f + L m n g ≤ L m (n + 1) (fun x => f x + g x) := by
  have hdy := dy_pos n
  have e0 : L m n f + L m n g = dy n * partialSum (fun k => m.μ (famA f g n k)) (4 ^ n + 4 ^ n) := by
    rw [L_eq, L_eq, famA_sum]; grind
  rw [e0, layer_count m (famA_meas hf hg n)]
  refine le_trans _ _ _ ?_ (L_double m hfg n)
  rw [← partialSum_cmul]
  refine partialSum_le (fun j => mul_le_mul_left (m.mono (gtS_meas (famA_meas hf hg n) _ _) (hfg _) (fun x hx => ?_)) _
    (le_of_lt hdy)) _
  have hx' : j < cnt (famA f g n) (4 ^ n + 4 ^ n) x := hx
  rw [famA_cnt] at hx'
  show natCast (j + 1) * dy n < f x + g x
  have l1 := lev_lower hdy (h0f x) (4 ^ n)
  have l2 := lev_lower hdy (h0g x) (4 ^ n)
  have hle := mul_le_mul_right (natCast_le_natCast (show j + 1 ≤ lev (f x) (dy n) (4 ^ n) + lev (g x) (dy n) (4 ^ n) by omega))
    (le_of_lt hdy)
  rw [natCast_add (lev (f x) (dy n) (4 ^ n))] at hle
  have s1 : 1 ≤ lev (f x) (dy n) (4 ^ n) ∨ 1 ≤ lev (g x) (dy n) (4 ^ n) := by omega
  generalize hJ : (natCast (j + 1) : Real) = J at hle ⊢
  rcases s1 with h | h
  · have := (lev_spec hdy (4 ^ n) (v := f x)).1 h
    generalize (natCast (lev (f x) (dy n) (4 ^ n)) : Real) = A at *
    generalize (natCast (lev (g x) (dy n) (4 ^ n)) : Real) = B at *
    grind
  · have := (lev_spec hdy (4 ^ n) (v := g x)).1 h
    generalize (natCast (lev (f x) (dy n) (4 ^ n)) : Real) = A at *
    generalize (natCast (lev (g x) (dy n) (4 ^ n)) : Real) = B at *
    grind

theorem lt_of_mul_lt {c d t : Real} (ht : 0 < t) (h : c * t < d * t) : c < d := by
  rcases le_total d c with h' | h'
  · exfalso; have := mul_le_mul_right h' (le_of_lt ht); grind
  · rcases em (c = d) with e | e
    · rw [e] at h; grind
    · exact ⟨h', e⟩

/-- **下界**。 -/
theorem add_lower {f g : α → Real} (hf : Measurable M f) (hg : Measurable M g)
    (hfg : Measurable M (fun x => f x + g x)) (h0f : ∀ x, 0 ≤ f x) (h0g : ∀ x, 0 ≤ g x) (n : Nat) :
    L m n (fun x => f x + g x) ≤ dy n * m.μ univ + (L m n f + L m n g)
      + p2 n * (m.μ (above f (natCast (4 ^ n) * dy n)) + m.μ (above g (natCast (4 ^ n) * dy n))) := by
  have hdy := dy_pos n
  have h1 : 1 ≤ 4 ^ n := Nat.one_le_pow _ _ (by omega)
  obtain ⟨Sf, hSf⟩ : ∃ S, S = above f (natCast (4 ^ n) * dy n) := ⟨_, rfl⟩
  obtain ⟨Sg, hSg⟩ : ∃ S, S = above g (natCast (4 ^ n) * dy n) := ⟨_, rfl⟩
  rw [← hSf, ← hSg]
  have mSf : M.meas Sf := hSf ▸ hf _
  have mSg : M.meas Sg := hSg ▸ hg _
  -- 逐點包含
  have incl : ∀ i, above (fun x => f x + g x) (natCast (1 + i + 1) * dy n)
      ⊆ gtS (famA f g n) (4 ^ n + 4 ^ n) i ∪ (Sf ∪ Sg) := fun i x hx => by
    have hx' : natCast (1 + i + 1) * dy n < f x + g x := hx
    by_cases hS : x ∈ Sf ∪ Sg
    · exact Or.inr hS
    · left
      have nf : ¬ x ∈ Sf := fun h => hS (Or.inl h)
      have ng : ¬ x ∈ Sg := fun h => hS (Or.inr h)
      rw [hSf] at nf; rw [hSg] at ng
      have af : lev (f x) (dy n) (4 ^ n) < 4 ^ n := by
        rcases Nat.lt_or_ge (lev (f x) (dy n) (4 ^ n)) (4 ^ n) with h | h
        · exact h
        · exfalso; have he : lev (f x) (dy n) (4 ^ n) = 4 ^ n := by have := lev_le (f x) (dy n) (4 ^ n); omega
          have := (lev_spec hdy (4 ^ n) (v := f x)).1 (by omega); rw [he] at this; exact nf this
      have ag : lev (g x) (dy n) (4 ^ n) < 4 ^ n := by
        rcases Nat.lt_or_ge (lev (g x) (dy n) (4 ^ n)) (4 ^ n) with h | h
        · exact h
        · exfalso; have he : lev (g x) (dy n) (4 ^ n) = 4 ^ n := by have := lev_le (g x) (dy n) (4 ^ n); omega
          have := (lev_spec hdy (4 ^ n) (v := g x)).1 (by omega); rw [he] at this; exact ng this
      have pf := (lev_spec hdy (4 ^ n) (v := f x)).2 af
      have pg := (lev_spec hdy (4 ^ n) (v := g x)).2 ag
      show i < cnt (famA f g n) (4 ^ n + 4 ^ n) x
      rw [famA_cnt]
      have hr : (natCast (1 + i + 1) : Real) < natCast (lev (f x) (dy n) (4 ^ n) + lev (g x) (dy n) (4 ^ n) + 1 + 1) := by
        refine lt_of_mul_lt hdy ?_
        rw [show (natCast (lev (f x) (dy n) (4 ^ n) + lev (g x) (dy n) (4 ^ n) + 1 + 1) : Real)
          = natCast (lev (f x) (dy n) (4 ^ n)) + natCast (lev (g x) (dy n) (4 ^ n)) + 1 + 1 by
          show natCast (lev (f x) (dy n) (4 ^ n) + lev (g x) (dy n) (4 ^ n)) + 1 + 1 = _; rw [natCast_add]]
        generalize (natCast (lev (f x) (dy n) (4 ^ n)) : Real) = A at pf ⊢
        generalize (natCast (lev (g x) (dy n) (4 ^ n)) : Real) = B at pg ⊢
        generalize (natCast (1 + i + 1) : Real) = J at hx' ⊢
        grind
      have := natCast_lt_of hr; omega
  have pt : ∀ i, dy n * m.μ (above (fun x => f x + g x) (natCast (1 + i + 1) * dy n))
      ≤ dy n * m.μ (gtS (famA f g n) (4 ^ n + 4 ^ n) i) + dy n * (m.μ Sf + m.μ Sg) := fun i => by
    have mg := gtS_meas (famA_meas hf hg n) (4 ^ n + 4 ^ n) i
    have a1 : m.μ (above (fun x => f x + g x) (natCast (1 + i + 1) * dy n))
        ≤ m.μ (gtS (famA f g n) (4 ^ n + 4 ^ n) i ∪ (Sf ∪ Sg)) := m.mono (hfg _) (M.union_meas mg (M.union_meas mSf mSg)) (incl i)
    have a2 := m.union_le mg (M.union_meas mSf mSg)
    have a3 := m.union_le mSf mSg
    have := mul_le_mul_left (le_trans _ _ _ a1 (le_trans _ _ _ a2 (by grind :
      m.μ (gtS (famA f g n) (4 ^ n + 4 ^ n) i) + m.μ (Sf ∪ Sg) ≤ m.μ (gtS (famA f g n) (4 ^ n + 4 ^ n) i) + (m.μ Sf + m.μ Sg))))
      _ (le_of_lt hdy)
    grind
  -- 拆出第 0 項
  have hsum : L m n (fun x => f x + g x)
      = partialSum (fun j => dy n * m.μ (above (fun x => f x + g x) (natCast (j + 1) * dy n))) 1
        + partialSum (fun i => dy n * m.μ (above (fun x => f x + g x) (natCast (1 + i + 1) * dy n))) (4 ^ n - 1) := by
    unfold L; rw [← partialSum_add_len]; congr 1; omega
  have t0 : partialSum (fun j => dy n * m.μ (above (fun x => f x + g x) (natCast (j + 1) * dy n))) 1 ≤ dy n * m.μ univ := by
    show 0 + _ ≤ _
    have h0 : m.μ (above (fun x => f x + g x) (natCast (0 + 1) * dy n)) ≤ m.μ univ := m.le_univ (hfg _)
    have := mul_le_mul_left h0 _ (le_of_lt hdy); grind
  have t1 := partialSum_le pt (4 ^ n - 1)
  rw [partialSum_add, partialSum_const] at t1
  -- `Σ_{i<4ⁿ−1} dy μ(gtS i) ≤ Lₙ f + Lₙ g`
  have t2 : partialSum (fun i => dy n * m.μ (gtS (famA f g n) (4 ^ n + 4 ^ n) i)) (4 ^ n - 1) ≤ L m n f + L m n g := by
    have e0 : L m n f + L m n g = dy n * partialSum (fun k => m.μ (famA f g n k)) (4 ^ n + 4 ^ n) := by
      rw [L_eq, L_eq, famA_sum]; grind
    rw [e0, layer_count m (famA_meas hf hg n), ← partialSum_cmul,
      show 4 ^ n + 4 ^ n = (4 ^ n - 1) + (4 ^ n + 1) by omega, partialSum_add_len]
    have := partialSum_nonneg (u := fun k => dy n * m.μ (gtS (famA f g n) (4 ^ n - 1 + (4 ^ n + 1)) (4 ^ n - 1 + k)))
      (fun k => mul_nonneg (le_of_lt hdy) (m.nonneg _ (gtS_meas (famA_meas hf hg n) _ _))) (4 ^ n + 1)
    rw [show 4 ^ n - 1 + (4 ^ n + 1) = 4 ^ n + 4 ^ n by omega] at this ⊢
    grind
  have t3 : (natCast (4 ^ n - 1) : Real) * (dy n * (m.μ Sf + m.μ Sg)) ≤ p2 n * (m.μ Sf + m.μ Sg) := by
    rw [← four_dy n]
    have := natCast_le_natCast (show 4 ^ n - 1 ≤ 4 ^ n by omega)
    have := mul_le_mul_right this (mul_nonneg (le_of_lt hdy) (show 0 ≤ m.μ Sf + m.μ Sg by
      have := m.nonneg _ mSf; have := m.nonneg _ mSg; grind))
    grind
  rw [hsum]; grind

theorem p2_ge_one : ∀ n, 1 ≤ p2 n
  | 0 => le_refl _
  | n + 1 => by show 1 ≤ (1 + 1) * p2 n; have := p2_ge_one n; grind

theorem dy_le_one (n : Nat) : dy n ≤ 1 := by
  have := dy_p2 n; have := p2_ge_one n; have := dy_pos n
  have := mul_le_mul_left (p2_ge_one n) (dy n) (le_of_lt (dy_pos n)); grind

theorem seq_shift {u : Nat → Real} {L : Real} (h : SeqTendsTo u L) : SeqTendsTo (fun n => u (n + 1)) L := fun ε hε => by
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun n hn => hN (n + 1) (by omega)⟩

theorem lim_le_lim {a b : Nat → Real} {A B : Real} (h : ∀ n, a n ≤ b n) (ha : SeqTendsTo a A) (hb : SeqTendsTo b B) :
    A ≤ B := by
  have := seq_add ha (seq_neg hb)
  have := lim_le_of_le (fun n => show a n + -b n ≤ 0 by have := h n; grind) this
  grind

/-- **Lebesgue 積分的加法性**。 -/
theorem hasLInt_add {f g : α → Real} (hf : Measurable M f) (hg : Measurable M g)
    (hfg : Measurable M (fun x => f x + g x)) (h0f : ∀ x, 0 ≤ f x) (h0g : ∀ x, 0 ≤ g x)
    {I J : Real} (hI : HasLInt m f I) (hJ : HasLInt m g J) : HasLInt m (fun x => f x + g x) (I + J) := by
  have hu := m.nonneg _ M.univ_meas
  have bdd : ∀ n, L m n (fun x => f x + g x) ≤ m.μ univ + (1 + 1) * (I + J) := fun n => by
    have a := add_lower m hf hg hfg h0f h0g n
    have b1 := markov_L m hf n; have b2 := markov_L m hg n
    have c1 := L_le_int m hf hI n; have c2 := L_le_int m hg hJ n
    have d := mul_le_mul_right (dy_le_one n) hu
    grind
  obtain ⟨K, hK, _⟩ := hasLInt_of_bdd m hfg bdd
  have up : I + J ≤ K := lim_le_of_le (fun n => le_trans _ _ _ (add_upper m hf hg hfg h0f h0g n) (L_le_int m hfg hK (n + 1)))
    (seq_add hI hJ)
  have lo : K ≤ I + J := by
    refine lim_le_lim (a := fun n => L m (n + 1) (fun x => f x + g x))
      (b := fun n => dy (n + 1) * m.μ univ + (L m (n + 1) f + L m (n + 1) g)
        + ((1 + 1) * (L m (n + 1) f - L m n f) + (1 + 1) * (L m (n + 1) g - L m n g))) (fun n => ?_) (seq_shift hK) ?_
    · have a := add_lower m hf hg hfg h0f h0g (n + 1)
      have b1 := L_tail m hf n; have b2 := L_tail m hg n
      grind
    · have hdy : SeqTendsTo (fun n => dy (n + 1) * m.μ univ) (0 * m.μ univ) := by
        have := seq_const_mul (m.μ univ) (seq_shift dy_tendsTo)
        intro ε hε; obtain ⟨N, hN⟩ := this ε hε; exact ⟨N, fun n hn => by have := hN n hn; simp only at this ⊢; grind⟩
      have hf1 := seq_shift hI; have hg1 := seq_shift hJ
      have df := seq_const_mul (1 + 1) (seq_add hf1 (seq_neg hI))
      have dg := seq_const_mul (1 + 1) (seq_add hg1 (seq_neg hJ))
      have tot := seq_add (seq_add hdy (seq_add hf1 hg1)) (seq_add df dg)
      intro ε hε; obtain ⟨N, hN⟩ := tot ε hε
      exact ⟨N, fun n hn => by have := hN n hn; simp only at this ⊢; grind⟩
  rw [show I + J = K from LinearOrderedField.le_antisymm _ _ up lo]; exact hK

end MeasureTheory

end Minilib
