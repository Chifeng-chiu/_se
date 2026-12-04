/-
# Minilib.LocalLimit

**局部極限定理**（對數形式）的代數核心與估計。**本層零公理**（用到完備性），依賴 `BinomLog`、`LogTaylor`。

記 `d = k − np`、`u = d/(np)`、`v = d/(nq)`，則 `k = np(1 + u)`、`n − k = nq(1 − v)`，且 `d(u + v) = d²/(npq)`。

- **`llt_alg`**：若 `r₁ = 2(log(1+u) − u) + u²`、`r₂ = 2(log(1−v) + v) + v²` 滿足 `|rᵢ| ≤ 2w·(·)²`，
  `|u|, |v| ≤ w ≤ 1/2`、`du ≤ β`、`dv ≤ γ`，則
  `|(2k+1)(2u − u² + r₁) + (2(n−k)+1)(−2v − v² + r₂) − 2d(u+v)| ≤ (8β + 8γ + 9)·w`。
-/

import Minilib.BinomLog
import Minilib.LogTaylor

set_option autoImplicit false

namespace Minilib

namespace Log

open LinearOrderedField Ring CommRing Field Real RealAnalysis Series Exp Trig

/-- `|a| ≤ c`、`|b| ≤ w` 型的乘積估計（不用絕對值）。 -/
theorem prod_bound {a b c w : Real} (ha0 : 0 ≤ a) (ha : a ≤ c) (hb1 : -w ≤ b) (hb2 : b ≤ w) (hw : 0 ≤ w) :
    -(c * w) ≤ a * b ∧ a * b ≤ c * w := by
  have h1 := mul_le_mul_right hb2 ha0
  have h2 := mul_le_mul_right hb1 ha0
  have h3 := mul_le_mul_right ha hw
  constructor <;> grind

/-- **局部極限定理的代數核心**。 -/
theorem llt_alg {N p q d u v K w β γ r₁ r₂ : Real}
    (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) (hN : 0 < N) (hu : N * p * u = d) (hv : N * q * v = d)
    (hK : K = N * p + d)
    (hw : 0 ≤ w) (hw2 : w + w ≤ 1) (hu1 : -w ≤ u) (hu2 : u ≤ w) (hv1 : -w ≤ v) (hv2 : v ≤ w)
    (hβ : d * u ≤ β) (hγ : d * v ≤ γ)
    (hr1 : -((1 + 1) * w * (u * u)) ≤ r₁ ∧ r₁ ≤ (1 + 1) * w * (u * u))
    (hr2 : -((1 + 1) * w * (v * v)) ≤ r₂ ∧ r₂ ≤ (1 + 1) * w * (v * v)) :
    -((8 * β + 8 * γ + 9) * w) ≤ ((K + K + 1) * ((u + u) - u * u + r₁)
        + ((N - K) + (N - K) + 1) * (-(v + v) - v * v + r₂)) - (1 + 1) * (d * (u + v)) ∧
      ((K + K + 1) * ((u + u) - u * u + r₁)
        + ((N - K) + (N - K) + 1) * (-(v + v) - v * v + r₂)) - (1 + 1) * (d * (u + v)) ≤ (8 * β + 8 * γ + 9) * w := by
  have hdu : d * u = N * p * (u * u) := by rw [← hu]; grind
  have hdv : d * v = N * q * (v * v) := by rw [← hv]; grind
  have hdu0 : 0 ≤ d * u := by rw [hdu]; exact mul_nonneg (le_of_lt (mul_pos hN hp)) (sq_nonneg u)
  have hdv0 : 0 ≤ d * v := by rw [hdv]; exact mul_nonneg (le_of_lt (mul_pos hN hq)) (sq_nonneg v)
  have hNK : N - K = N * q - d := by rw [hK]; have : N = N * (p + q) := by rw [hpq, mul_one]
                                     grind
  -- 展開成誤差項
  have hE : ((K + K + 1) * ((u + u) - u * u + r₁) + ((N - K) + (N - K) + 1) * (-(v + v) - v * v + r₂))
      - (1 + 1) * (d * (u + v))
      = -((1 + 1) * ((d * u) * u)) + (1 + 1) * ((d * v) * v) + ((u + u) - u * u - (v + v) - v * v)
        + (K + K + 1) * r₁ + ((N - K) + (N - K) + 1) * r₂ := by
    have e1 : N * p * u * u = d * u := by rw [hu]
    have e2 : N * q * v * v = d * v := by rw [hv]
    rw [hNK]; rw [hK]; grind
  rw [hE]
  -- 各項的界
  obtain ⟨t1a, t1b⟩ := prod_bound hdu0 hβ hu1 hu2 hw
  obtain ⟨t2a, t2b⟩ := prod_bound hdv0 hγ hv1 hv2 hw
  have sq_le : ∀ x : Real, -w ≤ x → x ≤ w → x * x ≤ w * w := fun x h1 h2 => by
    rcases le_total 0 x with h | h
    · have a := mul_le_mul_right h2 h; have b := mul_le_mul_right h2 hw; grind
    · have a := mul_le_mul_right (show -x ≤ w by grind) (show 0 ≤ -x by grind)
      have b := mul_le_mul_right (show -x ≤ w by grind) hw; grind
  have huu := sq_le u hu1 hu2
  have hvv := sq_le v hv1 hv2
  have hww : w * w + w * w ≤ w := by have := mul_le_mul_right hw2 hw; grind
  have hu0 := sq_nonneg u; have hv0 := sq_nonneg v
  -- `A₁ = 2k + 1 ≥ 0`、`A₁ u² = 2du + 2(du)u + u² ≤ 3β + 1`
  have hK0 : 0 ≤ K + K + 1 := by
    have : 0 ≤ N * p * (1 + u) := mul_nonneg (le_of_lt (mul_pos hN hp)) (by grind)
    have e : K = N * p * (1 + u) := by rw [hK, ← hu]; grind
    grind
  have hNK0 : 0 ≤ (N - K) + (N - K) + 1 := by
    have : 0 ≤ N * q * (1 - v) := mul_nonneg (le_of_lt (mul_pos hN hq)) (by grind)
    have e : N - K = N * q * (1 - v) := by rw [hNK, ← hv]; grind
    grind
  have hA1 : (K + K + 1) * (u * u) = (1 + 1) * (d * u) + (1 + 1) * ((d * u) * u) + u * u := by
    rw [hK]; have := hdu; grind
  have hA2 : ((N - K) + (N - K) + 1) * (v * v) = (1 + 1) * (d * v) - (1 + 1) * ((d * v) * v) + v * v := by
    rw [hNK]; have := hdv; grind
  have hβ0 : 0 ≤ β := le_trans _ _ _ hdu0 hβ
  have hγ0 : 0 ≤ γ := le_trans _ _ _ hdv0 hγ
  have bβ : β * w + β * w ≤ β := by have := mul_le_mul_right hw2 hβ0; grind
  have bγ : γ * w + γ * w ≤ γ := by have := mul_le_mul_right hw2 hγ0; grind
  have hA1b : (K + K + 1) * (u * u) ≤ 3 * β + 1 := by rw [hA1]; grind
  have hA2b : ((N - K) + (N - K) + 1) * (v * v) ≤ 3 * γ + 1 := by rw [hA2]; grind
  -- `|A₁ r₁| ≤ 2w·A₁u²`
  have c1 := mul_le_mul_right hr1.2 hK0
  have c2 := mul_le_mul_right hr1.1 hK0
  have c3 := mul_le_mul_right hr2.2 hNK0
  have c4 := mul_le_mul_right hr2.1 hNK0
  have d1 := mul_le_mul_right hA1b (show 0 ≤ (1 + 1) * w by grind)
  have d2 := mul_le_mul_right hA2b (show 0 ≤ (1 + 1) * w by grind)
  have e1 : (1 + 1) * w * (u * u) * (K + K + 1) = (K + K + 1) * (u * u) * ((1 + 1) * w) := by grind
  have e2 : (1 + 1) * w * (v * v) * ((N - K) + (N - K) + 1) = ((N - K) + (N - K) + 1) * (v * v) * ((1 + 1) * w) := by grind
  have e3 : -((1 + 1) * w * (u * u)) * (K + K + 1) = -((K + K + 1) * (u * u) * ((1 + 1) * w)) := by grind
  have e4 : -((1 + 1) * w * (v * v)) * ((N - K) + (N - K) + 1)
      = -(((N - K) + (N - K) + 1) * (v * v) * ((1 + 1) * w)) := by grind
  rw [e1] at c1; rw [e3] at c2; rw [e2] at c3; rw [e4] at c4
  constructor <;> grind

/-- `r(u) = 2(log(1+u) − u) + u²` 滿足 `|r(u)| ≤ 2w u²`（`|u| ≤ w ≤ 1/2`）。 -/
theorem taylor_r {u w : Real} (hw2 : w + w ≤ 1) (hu1 : -w ≤ u) (hu2 : u ≤ w) :
    -((1 + 1) * w * (u * u)) ≤ (1 + 1) * (log (1 + u) - u) + u * u ∧
      (1 + 1) * (log (1 + u) - u) + u * u ≤ (1 + 1) * w * (u * u) := by
  have hu0 := sq_nonneg u
  rcases le_total 0 u with h | h
  · obtain ⟨a, b⟩ := log_one_add_taylor h
    have c := mul_le_mul_right hu2 hu0
    have e : u * u * u = u * (u * u) := by grind
    constructor <;> grind
  · obtain ⟨a, b⟩ := log_one_sub_taylor (s := -u) (by grind) (by grind)
    rw [show (1 : Real) - -u = 1 + u by grind] at a b
    have c := mul_le_mul_right (show -u ≤ w by grind) hu0
    have e : -u * -u * -u = -u * (u * u) := by grind
    constructor <;> grind

theorem natCast_sub' {n k : Nat} (h : k ≤ n) : natCast (n - k) = natCast n - (natCast k : Real) := by
  have := natCast_add (n - k) k; rw [show n - k + k = n by omega] at this; grind

/-- **`2 log P` 的展開**：`k = np(1+u)`、`n − k = nq(1−v)` 時
`2 log P = Dₙ − D_k − D_{n−k} − log n − log p − log q − (2k+1) log(1+u) − (2(n−k)+1) log(1−v)`。 -/
theorem two_log_binom_expand {n k : Nat} (hk : k ≤ n) {p u v : Real} (hp : 0 < p) (hq : 0 < 1 - p)
    (hn : (0 : Real) < natCast n) (hu : -1 < u) (hv : v < 1)
    (hK : natCast k = natCast n * p * (1 + u)) (hNK : natCast n - natCast k = natCast n * (1 - p) * (1 - v)) :
    (1 + 1) * log (natCast (Binomial.choose n k) * npow p k * npow (1 - p) (n - k))
      = Dm n - Dm k - Dm (n - k) - log (natCast n) - log p - log (1 - p)
        - (natCast k + natCast k + 1) * log (1 + u)
        - ((natCast n - natCast k) + (natCast n - natCast k) + 1) * log (1 - v) := by
  rw [two_log_binom hk hp hq, natCast_sub' hk]
  have hlk : log (natCast k) = log (natCast n) + log p + log (1 + u) := by
    rw [hK, log_mul (mul_pos hn hp) (by grind), log_mul hn hp]
  have hlnk : log (natCast n - natCast k) = log (natCast n) + log (1 - p) + log (1 - v) := by
    rw [hNK, log_mul (mul_pos hn hq) (by grind), log_mul hn hq]
  rw [hlk, hlnk]; grind

/-- 二項機率 `C(n,k) pᵏ (1−p)ⁿ⁻ᵏ`。 -/
noncomputable def binomP (p : Real) (n k : Nat) : Real :=
  natCast (Binomial.choose n k) * npow p k * npow (1 - p) (n - k)

/-- **局部極限定理（逐點版）**：所有條件都明列時，
`|2 log P + log(2π) + log n + log p + log q + d(u+v)| ≤ 3δ + (C/2)·w`（寫成乘 2 的形式）。 -/
theorem llt_pointwise {n k : Nat} (hk : k ≤ n) {p u v w δ β γ L : Real} (hp : 0 < p) (hq : 0 < 1 - p)
    (hn : (0 : Real) < natCast n)
    (hu : natCast n * p * u = natCast k - natCast n * p) (hv : natCast n * (1 - p) * v = natCast k - natCast n * p)
    (hw : 0 ≤ w) (hw2 : w + w ≤ 1) (hu1 : -w ≤ u) (hu2 : u ≤ w) (hv1 : -w ≤ v) (hv2 : v ≤ w)
    (hβ : (natCast k - natCast n * p) * u ≤ β) (hγ : (natCast k - natCast n * p) * v ≤ γ)
    (hD1 : LinearOrderedField.abs (Dm n - L) < δ) (hD2 : LinearOrderedField.abs (Dm k - L) < δ)
    (hD3 : LinearOrderedField.abs (Dm (n - k) - L) < δ) :
    LinearOrderedField.abs ((1 + 1) * ((1 + 1) * log (binomP p n k) + (L + log (natCast n) + log p + log (1 - p))
      + (natCast k - natCast n * p) * (u + v))) ≤ (1 + 1) * (3 * δ) + (8 * β + 8 * γ + 9) * w := by
  have hK : natCast k = natCast n * p * (1 + u) := by grind
  have hNK : natCast n - natCast k = natCast n * (1 - p) * (1 - v) := by grind
  have hexp := two_log_binom_expand hk hp hq hn (by grind) (by grind) hK hNK
  unfold binomP; rw [hexp]
  have r1 := taylor_r hw2 hu1 hu2
  have r2 := taylor_r (u := -v) hw2 (by grind) (by grind)
  rw [show (1 : Real) + -v = 1 - v by grind] at r2
  have hr2 : -((1 + 1) * w * (v * v)) ≤ (1 + 1) * (log (1 - v) + v) + v * v ∧
      (1 + 1) * (log (1 - v) + v) + v * v ≤ (1 + 1) * w * (v * v) := by
    rw [show -v * -v = v * v by grind, show log (1 - v) - -v = log (1 - v) + v by grind] at r2; exact r2
  have hal := llt_alg (N := natCast n) (p := p) (q := 1 - p) (d := natCast k - natCast n * p) (K := natCast k)
    (u := u) (v := v) (w := w) (β := β) (γ := γ) hp hq (by grind) hn hu hv (by grind) hw hw2 hu1 hu2 hv1 hv2 hβ hγ
    r1 hr2
  -- 把 `log(1+u)`、`log(1−v)` 換成 Taylor 形式
  have e1 : (1 + 1) * log (1 + u) = (u + u) - u * u + ((1 + 1) * (log (1 + u) - u) + u * u) := by grind
  have e2 : (1 + 1) * log (1 - v) = -(v + v) - v * v + ((1 + 1) * (log (1 - v) + v) + v * v) := by grind
  generalize (1 + 1) * (log (1 + u) - u) + u * u = R1 at *
  generalize (1 + 1) * (log (1 - v) + v) + v * v = R2 at *
  have key : (1 + 1) * ((Dm n - Dm k - Dm (n - k) - log (natCast n) - log p - log (1 - p)
      - (natCast k + natCast k + 1) * log (1 + u)
      - ((natCast n - natCast k) + (natCast n - natCast k) + 1) * log (1 - v))
      + (L + log (natCast n) + log p + log (1 - p)) + (natCast k - natCast n * p) * (u + v))
      = (1 + 1) * ((Dm n - L) - (Dm k - L) - (Dm (n - k) - L))
        - ((natCast k + natCast k + 1) * ((u + u) - u * u + R1)
          + ((natCast n - natCast k) + (natCast n - natCast k) + 1) * (-(v + v) - v * v + R2)
          - (1 + 1) * ((natCast k - natCast n * p) * (u + v))) := by
    have a : (natCast k + natCast k + 1) * ((1 + 1) * log (1 + u))
        = (natCast k + natCast k + 1) * ((u + u) - u * u + R1) := by rw [e1]
    have b : ((natCast n - natCast k) + (natCast n - natCast k) + 1) * ((1 + 1) * log (1 - v))
        = ((natCast n - natCast k) + (natCast n - natCast k) + 1) * (-(v + v) - v * v + R2) := by rw [e2]
    grind
  rw [key]
  grind [LinearOrderedField.abs]

/-- `x·c = 1` ⇒ `x = 1/c`。 -/
theorem eq_inv_of_mul {x c : Real} (hc : 0 < c) (h : x * c = 1) : x = inv c := by
  have : x = x * (c * inv c) := by rw [mul_inv_cancel c (fun e => hc.2 e.symm), mul_one]
  rw [this, ← mul_assoc, h, one_mul]

/-- 由 `d² ≤ BN` 與 `N ≥ B/(c²w²)` 得 `|u| ≤ w`、`du ≤ B/c`（`u = d/(Nc)`）。 -/
theorem u_bounds {N c d u w B : Real} (hN : 0 < N) (hc : 0 < c) (hw : 0 < w) (hu : N * c * u = d)
    (hd : d * d ≤ B * N) (hT : B * inv (c * c * (w * w)) ≤ N) :
    (-w ≤ u ∧ u ≤ w) ∧ d * u ≤ B * inv c := by
  have hcw : 0 < c * c * (w * w) := mul_pos (mul_pos hc hc) (mul_pos hw hw)
  have h1 : B ≤ N * (c * c * (w * w)) := by
    have := mul_le_mul_right hT (le_of_lt hcw)
    rwa [mul_assoc, CommRing.mul_comm (inv _), mul_inv_cancel _ (fun e => hcw.2 e.symm), mul_one] at this
  have hNc : 0 < N * c := mul_pos hN hc
  have h2 : u * u * ((N * c) * (N * c)) ≤ w * w * ((N * c) * (N * c)) := by
    have e : u * u * ((N * c) * (N * c)) = d * d := by rw [← hu]; grind
    have := mul_le_mul_right h1 (le_of_lt hN)
    rw [e]; grind
  have huu := FTC.le_of_mul_le_mul_pos (mul_pos hNc hNc) h2
  refine ⟨⟨Classical.byContradiction fun h => ?_, Classical.byContradiction fun h => ?_⟩, ?_⟩
  · have hl : u < -w := lt_of_not_ge h
    have := mul_lt_mul_right (show w < -u by grind) hw
    have := mul_le_mul_right (show w ≤ -u by grind) (show 0 ≤ -u by grind); grind
  · have hl : w < u := lt_of_not_ge h
    have := mul_lt_mul_right hl hw
    have := mul_le_mul_right (le_of_lt hl) (show 0 ≤ u by grind); grind
  · -- `du = d²/(Nc) ≤ BN/(Nc) = B/c`
    have iNc : N * c * inv (N * c) = 1 := mul_inv_cancel _ (fun e => hNc.2 e.symm)
    have hinv : N * inv (N * c) = inv c := eq_inv_of_mul hc (by
      rw [← iNc]; grind)
    have e : d * u = d * d * inv (N * c) := by
      have : u = d * inv (N * c) := by
        rw [← hu]
        have : N * c * u * inv (N * c) = u * (N * c * inv (N * c)) := by grind
        rw [this, iNc, mul_one]
      rw [this]; grind
    rw [e]
    have := mul_le_mul_right hd (le_of_lt (inv_pos hNc))
    rw [mul_assoc B, hinv] at this; exact this

/-- `natCast k = Nc(1+u)`、`u ≥ −1/2`、`N ≥ 2m/c` ⇒ `k ≥ m`。 -/
theorem nat_ge_of {k m : Nat} {N c u w : Real} (hc : 0 < c) (hk : natCast k = N * c * (1 + u))
    (hw2 : w + w ≤ 1) (hu : -w ≤ u) (hT : (natCast m + natCast m) * inv c ≤ N) : m ≤ k := by
  refine Classical.byContradiction fun h => ?_
  have h1 := natCast_le_natCast (show k + 1 ≤ m by omega)
  have h2 : natCast m + natCast m ≤ N * c := by
    have := mul_le_mul_right hT (le_of_lt hc)
    rwa [mul_assoc, inv_mul_cancel c (fun e => hc.2 e.symm), mul_one] at this
  have hNc0 : 0 ≤ N * c := le_trans _ _ _ (by have := natCast_nonneg m; grind) h2
  have h3 := mul_le_mul_right (show 1 ≤ (1 + u) + (1 + u) by grind) hNc0
  have : natCast (k + 1) = natCast k + (1 : Real) := rfl
  grind

/-- **局部極限定理**（對數形式、一致）：`(k − np)² ≤ Bn` 的範圍內，`n` 夠大時
`|2 log P(k) + log(2π) + log n + log p + log q + d²/(npq)| ≤ ε`（`d = k − np`，`d²/(npq)` 寫成 `d(u + v)`）。 -/
theorem local_limit {p : Real} (hp : 0 < p) (hq : 0 < 1 - p) {B : Real} (hB : 0 ≤ B) {ε : Real} (hε : 0 < ε) :
    ∃ N0 : Nat, ∀ n k, N0 ≤ n → k ≤ n →
      (natCast k - natCast n * p) * (natCast k - natCast n * p) ≤ B * natCast n →
      LinearOrderedField.abs ((1 + 1) * log (binomP p n k) + (log (pi + pi) + log (natCast n) + log p + log (1 - p))
        + (natCast k - natCast n * p) * ((natCast k - natCast n * p) * inv (natCast n * p)
          + (natCast k - natCast n * p) * inv (natCast n * (1 - p)))) ≤ ε := by
  -- `ε' = min(ε, 1)`
  obtain ⟨e, he0, heε, he1⟩ : ∃ e : Real, 0 < e ∧ e ≤ ε ∧ e ≤ 1 := by
    rcases le_total ε 1 with h | h
    · exact ⟨ε, hε, le_refl ε, h⟩
    · exact ⟨1, zero_lt_one, h, le_refl 1⟩
  obtain ⟨C, hC⟩ : ∃ C, C = 8 * (B * inv p) + 8 * (B * inv (1 - p)) + 9 := ⟨_, rfl⟩
  have hC9 : 9 ≤ C := by
    rw [hC]; have := mul_nonneg hB (le_of_lt (inv_pos hp)); have := mul_nonneg hB (le_of_lt (inv_pos hq)); grind
  have hC0 : 0 < C := lt_of_lt_of_le (by grind) hC9
  obtain ⟨w, hw⟩ : ∃ w, w = e * inv (C + C) := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; exact mul_pos he0 (inv_pos (by grind))
  have hCw : C * w + C * w = e := by
    rw [hw]; have := mul_inv_cancel (C + C) (fun h => (show (0 : Real) < C + C by grind).2 h.symm); grind
  have hw2 : w + w ≤ 1 := by
    have h1 : (w + w) * C ≤ 1 * C := by have := mul_le_mul_right he1 (le_of_lt hC0); grind
    exact FTC.le_of_mul_le_mul_pos hC0 h1
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = e * inv 12 := ⟨_, rfl⟩
  have h12 : (0 : Real) < 12 := natCast_pos 12 (by decide)
  have hδ0 : 0 < δ := by rw [hδ]; exact mul_pos he0 (inv_pos h12)
  have hδe : 12 * δ = e := by rw [hδ]; have := mul_inv_cancel (12 : Real) (fun h => h12.2 h.symm); grind
  obtain ⟨M, hM⟩ := stirling δ hδ0
  have hD : ∀ j, M + 1 ≤ j → LinearOrderedField.abs (Dm j - log (pi + pi)) < δ := fun j hj => by
    have := hM (j - 1) (by omega); rwa [stirD_eq, show j - 1 + 1 = j by omega] at this
  obtain ⟨N0, hN0⟩ := archimedean (natCast (M + 1) + (natCast (M + 1) + natCast (M + 1)) * inv p
    + (natCast (M + 1) + natCast (M + 1)) * inv (1 - p) + B * inv (p * p * (w * w))
    + B * inv ((1 - p) * (1 - p) * (w * w)) + 1)
  refine ⟨N0, fun n k hn hk hd => ?_⟩
  have hNn := natCast_le_natCast hn
  have t1 := natCast_nonneg (M + 1)
  have t2 := mul_nonneg (show (0 : Real) ≤ natCast (M + 1) + natCast (M + 1) by grind) (le_of_lt (inv_pos hp))
  have t3 := mul_nonneg (show (0 : Real) ≤ natCast (M + 1) + natCast (M + 1) by grind) (le_of_lt (inv_pos hq))
  have t4 := mul_nonneg hB (le_of_lt (inv_pos (mul_pos (mul_pos hp hp) (mul_pos hw0 hw0))))
  have t5 := mul_nonneg hB (le_of_lt (inv_pos (mul_pos (mul_pos hq hq) (mul_pos hw0 hw0))))
  have hN : (0 : Real) < natCast n := by grind
  obtain ⟨u, hu⟩ : ∃ u, u = (natCast k - natCast n * p) * inv (natCast n * p) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (natCast k - natCast n * p) * inv (natCast n * (1 - p)) := ⟨_, rfl⟩
  rw [← hu, ← hv]
  have hu' : natCast n * p * u = natCast k - natCast n * p := by
    rw [hu]; have := mul_inv_cancel (natCast n * p) (fun h => (mul_pos hN hp).2 h.symm); grind
  have hv' : natCast n * (1 - p) * v = natCast k - natCast n * p := by
    rw [hv]; have := mul_inv_cancel (natCast n * (1 - p)) (fun h => (mul_pos hN hq).2 h.symm); grind
  have hT4 : B * inv (p * p * (w * w)) ≤ natCast n := by clear hu hv hu' hv' hd; grind
  have hT5 : B * inv ((1 - p) * (1 - p) * (w * w)) ≤ natCast n := by clear hu hv hu' hv' hd; grind
  obtain ⟨⟨hu1, hu2⟩, hβ⟩ := u_bounds hN hp hw0 hu' hd hT4
  have hd' : (natCast k - natCast n * p) * (natCast k - natCast n * p) ≤ B * natCast n := hd
  obtain ⟨⟨hv1, hv2⟩, hγ⟩ := u_bounds hN hq hw0 hv' hd' hT5
  have hT2 : (natCast (M + 1) + natCast (M + 1)) * inv p ≤ natCast n := by
    clear hu hv hu' hv' hβ hγ hd hd' hu1 hu2 hv1 hv2; grind
  have hT3 : (natCast (M + 1) + natCast (M + 1)) * inv (1 - p) ≤ natCast n := by
    clear hu hv hu' hv' hβ hγ hd hd' hu1 hu2 hv1 hv2; grind
  have hk1 : natCast k = natCast n * p * (1 + u) := by
    have e : natCast n * p * (1 + u) = natCast n * p + natCast n * p * u := by grind
    rw [e, hu']; grind
  have hkM : M + 1 ≤ k := nat_ge_of hp (u := u) hk1 hw2 hu1 hT2
  have hnk : M + 1 ≤ n - k := by
    refine nat_ge_of hq (N := natCast n) (u := -v) (w := w) ?_ hw2 (by grind) hT3
    rw [natCast_sub' hk]
    have e : natCast n * (1 - p) * (1 + -v) = natCast n * (1 - p) - natCast n * (1 - p) * v := by grind
    rw [e, hv']; grind
  have hnM : M + 1 ≤ n := by omega
  have main := llt_pointwise hk hp hq hN hu' hv' (le_of_lt hw0) hw2 hu1 hu2 hv1 hv2 hβ hγ
    (hD n hnM) (hD k hkM) (hD (n - k) hnk)
  rw [← hC] at main
  have habs : ∀ x : Real, LinearOrderedField.abs ((1 + 1) * x) = (1 + 1) * LinearOrderedField.abs x := fun x => by
    rw [LinearOrderedField.abs_mul, abs_of_nonneg (by grind : (0 : Real) ≤ 1 + 1)]
  rw [habs] at main
  grind

end Log

end Minilib
