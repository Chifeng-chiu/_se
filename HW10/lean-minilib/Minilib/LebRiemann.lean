/-
# Minilib.LebRiemann

**Lebesgue 積分 = Riemann 積分**（`[0, 1]` 上的連續函數）。**本層零公理**（用到完備性），
依賴 `LIntStep`、`LebesgueMeasure`。

設 `f ≥ 0` 在 `[0, 1]` 上連續，`res f = f·1_{(0,1]}`。

- `meas_res`：`{res f > c} = ⋃ {(k2⁻ⁿ, (k+1)2⁻ⁿ] : f > c 於閉區間上}`，所以 `res f` 可測。
- 以 `2ⁿ` 個二進位區間 `Iₖ = (k2⁻ⁿ, (k+1)2⁻ⁿ]` 作階梯函數 `s⁻ ≤ res f ≤ s⁺`（一致連續），兩邊的
  Lebesgue 積分與 Riemann 積分都夾在 `Σ f(k2⁻ⁿ)2⁻ⁿ ± ε` 之間。
- **`lebesgue_eq_riemann`**：`∫ res f dλ = ∫₀¹ f(x) dx`。
-/

import Minilib.LIntStep
import Minilib.LebesgueMeasure
import Minilib.Integral
import Minilib.IntegralTest

set_option autoImplicit false

namespace Minilib

namespace MeasureTheory

open Set LinearOrderedField Ring CommRing Field Real Series RealAnalysis Integral

attribute [local instance] Classical.propDecidable

/-- `f·1_{(0,1]}`。 -/
noncomputable def res (f : Real → Real) (x : Real) : Real := if 0 < x ∧ x ≤ 1 then f x else 0

/-- 二進位區間 `(k2⁻ⁿ, (k+1)2⁻ⁿ]`。 -/
noncomputable def dI (n k : Nat) : Set Real := Ioc (natCast k * dy n) (natCast (k + 1) * dy n)

theorem dI_meas (n k : Nat) : lebOuterMeasure.caraSigma.meas (dI n k) := isCara_Ioc _ _

theorem dy_succ_eq (n k : Nat) : natCast (k + 1) * dy n = natCast k * dy n + dy n := by
  rw [show (natCast (k + 1) : Real) = natCast k + 1 from rfl]; grind

theorem pow2_dy (n : Nat) : (natCast (2 ^ n) : Real) * dy n = 1 := by rw [natCast_pow2, CommRing.mul_comm]; exact dy_p2 n

/-- `(0, 1]` 中的點落在某個 `Iⱼ`（`j < 2ⁿ`）。 -/
theorem dI_cover (n : Nat) {x : Real} (h0 : 0 < x) (h1 : x ≤ 1) : ∃ j, j < 2 ^ n ∧ x ∈ dI n j := by
  have hex : ∃ j, x ≤ natCast (j + 1) * dy n := ⟨2 ^ n, by
    have := natCast_le_natCast (show 2 ^ n ≤ 2 ^ n + 1 by omega)
    have := mul_le_mul_right this (le_of_lt (dy_pos n)); rw [pow2_dy] at this; grind⟩
  obtain ⟨j0, hj0⟩ := hex
  obtain ⟨j, hj, hmin⟩ := least_nat (P := fun j => x ≤ natCast (j + 1) * dy n) j0 hj0
  have hlow : natCast j * dy n < x := by
    rcases Nat.lt_or_ge j 1 with h | h
    · rw [show j = 0 by omega, show (natCast 0 : Real) = 0 from rfl, zero_mul]; exact h0
    · have := hmin (j - 1) (by omega); rw [show j - 1 + 1 = j by omega] at this; exact lt_of_not_ge this
  refine ⟨j, ?_, hlow, hj⟩
  rcases Nat.lt_or_ge j (2 ^ n) with h | h
  · exact h
  · exfalso
    have := mul_le_mul_right (natCast_le_natCast h) (le_of_lt (dy_pos n)); rw [pow2_dy] at this; grind

theorem dI_disj {n j k : Nat} {x : Real} (hj : x ∈ dI n j) (hk : x ∈ dI n k) : j = k := by
  obtain ⟨a1, a2⟩ := hj; obtain ⟨b1, b2⟩ := hk
  rcases Nat.lt_trichotomy j k with h | h | h
  · exfalso; have := mul_le_mul_right (natCast_le_natCast (show j + 1 ≤ k by omega)) (le_of_lt (dy_pos n)); grind
  · exact h
  · exfalso; have := mul_le_mul_right (natCast_le_natCast (show k + 1 ≤ j by omega)) (le_of_lt (dy_pos n)); grind

theorem dI_sub {n k : Nat} (hk : k < 2 ^ n) {x : Real} (hx : x ∈ dI n k) : 0 < x ∧ x ≤ 1 := by
  obtain ⟨a1, a2⟩ := hx
  have := mul_nonneg (natCast_nonneg k) (le_of_lt (dy_pos n))
  have := mul_le_mul_right (natCast_le_natCast (show k + 1 ≤ 2 ^ n by omega)) (le_of_lt (dy_pos n)); rw [pow2_dy] at this
  exact ⟨by grind, by grind⟩

/-- 有限和中只有一項非零。 -/
theorem partialSum_single {u : Nat → Real} {j : Nat} (hz : ∀ k, k ≠ j → u k = 0) : ∀ N, j < N → partialSum u N = u j
  | 0, h => absurd h (by omega)
  | N + 1, h => by
    show partialSum u N + u N = u j
    rcases Nat.lt_or_ge j N with h' | h'
    · rw [partialSum_single hz N h', hz N (by omega)]; grind
    · have hj : j = N := by omega
      subst hj
      have : partialSum u j = 0 := by
        have : ∀ M, M ≤ j → partialSum u M = 0 := fun M => by
          induction M with
          | zero => intro _; rfl
          | succ M ih => intro hM; show partialSum u M + u M = 0; rw [ih (by omega), hz M (by omega)]; grind
        exact this j (Nat.le_refl j)
      rw [this]; grind

theorem partialSum_zero_of {u : Nat → Real} (hz : ∀ k, u k = 0) : ∀ N, partialSum u N = 0
  | 0 => rfl
  | N + 1 => by show partialSum u N + u N = 0; rw [partialSum_zero_of hz N, hz N]; grind

theorem partialSum_zero_on {u : Nat → Real} : ∀ {N : Nat}, (∀ k, k < N → u k = 0) → partialSum u N = 0
  | 0, _ => rfl
  | N + 1, hz => by show partialSum u N + u N = 0; rw [partialSum_zero_on (fun k hk => hz k (by omega)), hz N (by omega)]; grind

theorem partialSum_ge_term {u : Nat → Real} (h0 : ∀ k, 0 ≤ u k) {j : Nat} : ∀ N, j < N → u j ≤ partialSum u N
  | 0, h => absurd h (by omega)
  | N + 1, h => by
    show u j ≤ partialSum u N + u N
    rcases Nat.lt_or_ge j N with h' | h'
    · have := partialSum_ge_term h0 N h'; have := h0 N; grind
    · rw [show j = N by omega]; have := partialSum_nonneg h0 N; grind

/-- **`res f` 可測**。 -/
theorem meas_res {f : Real → Real} (hf : ContinuousOn f 0 1) (h0 : ∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ f x) :
    Measurable lebOuterMeasure.caraSigma (res f) := fun c => by
  by_cases hc : c < 0
  · have e : (fun x => c < res f x) = univ := Set.ext fun x => ⟨fun _ => mem_univ x, fun _ => by
      show c < res f x; unfold res; split
      · rename_i h; have := h0 x (le_of_lt h.1) h.2; grind
      · exact hc⟩
    rw [e]; exact lebOuterMeasure.caraSigma.univ_meas
  · have e : (fun x => c < res f x) = iUnion (fun n => iUnion (fun k =>
        if (k < 2 ^ n ∧ ∀ y, natCast k * dy n ≤ y → y ≤ natCast (k + 1) * dy n → c < f y) then dI n k else ∅)) := by
      apply Set.ext; intro x; constructor
      · intro hx
        have hx' : c < res f x := hx
        unfold res at hx'
        by_cases hin : 0 < x ∧ x ≤ 1
        · rw [ite_eq_left hin] at hx'
          obtain ⟨δ, hδ, hcont⟩ := hf x (le_of_lt hin.1) hin.2 (f x - c) (by grind)
          obtain ⟨N, hN⟩ := dy_tendsTo δ hδ
          have hdy := hN N (Nat.le_refl N)
          rw [show dy N - 0 = dy N by grind, abs_of_nonneg (le_of_lt (dy_pos N))] at hdy
          obtain ⟨j, hj, hxj⟩ := dI_cover N hin.1 hin.2
          refine ⟨N, j, ?_⟩
          have cond : j < 2 ^ N ∧ ∀ y, natCast j * dy N ≤ y → y ≤ natCast (j + 1) * dy N → c < f y := ⟨hj, fun y h1 h2 => by
            obtain ⟨a1, a2⟩ := hxj
            have hs := dy_succ_eq N j
            by_cases hyx : y = x
            · rw [hyx]; exact hx'
            · have := hcont y hyx (by rw [dist_eq_abs]; grind [LinearOrderedField.abs])
              grind [LinearOrderedField.abs]⟩
          show x ∈ (if _ then _ else _); rw [ite_eq_left cond]; exact hxj
        · rw [ite_eq_right hin] at hx'; exact absurd hx' hc
      · rintro ⟨n, k, hk⟩
        by_cases cond : k < 2 ^ n ∧ ∀ y, natCast k * dy n ≤ y → y ≤ natCast (k + 1) * dy n → c < f y
        · have hk' : x ∈ dI n k := by
            have : x ∈ (if (k < 2 ^ n ∧ ∀ y, natCast k * dy n ≤ y → y ≤ natCast (k + 1) * dy n → c < f y) then dI n k else ∅) := hk
            rw [ite_eq_left cond] at this; exact this
          have hin := dI_sub cond.1 hk'
          show c < res f x; unfold res; rw [ite_eq_left hin]
          exact cond.2 x (le_of_lt hk'.1) hk'.2
        · have : x ∈ (if (k < 2 ^ n ∧ ∀ y, natCast k * dy n ≤ y → y ≤ natCast (k + 1) * dy n → c < f y) then dI n k else ∅) := hk
          rw [ite_eq_right cond] at this; exact absurd this (not_mem_empty x)
    rw [e]
    refine lebOuterMeasure.caraSigma.iUnion_meas _ (fun n => lebOuterMeasure.caraSigma.iUnion_meas _ (fun k => ?_))
    split
    · exact dI_meas n k
    · exact lebOuterMeasure.caraSigma.empty_meas

/-- Riemann 積分沿二進位區間分解。 -/
theorem riemann_split {f : Real → Real} (hf : ContinuousOn f 0 1) (n : Nat) : ∀ K, K ≤ 2 ^ n →
    integral f 0 (natCast K * dy n) = partialSum (fun k => integral f (natCast k * dy n) (natCast (k + 1) * dy n)) K
  | 0, _ => by
    show integral f 0 (natCast 0 * dy n) = 0
    rw [show (natCast 0 : Real) * dy n = 0 by rw [show (natCast 0 : Real) = 0 from rfl, zero_mul]]
    exact integral_self f 0 (fun x h1 h2 => hf x h1 (by grind))
  | K + 1, hK => by
    have hle := mul_le_mul_right (natCast_le_natCast hK) (le_of_lt (dy_pos n)); rw [pow2_dy] at hle
    have h0 := mul_nonneg (natCast_nonneg K) (le_of_lt (dy_pos n))
    have hs := dy_succ_eq n K
    show _ = partialSum _ K + integral f (natCast K * dy n) (natCast (K + 1) * dy n)
    rw [← riemann_split hf n K (by omega)]
    have := dy_pos n
    exact integral_add_interval h0 (by grind) (fun x h1 h2 => hf x h1 (by grind))

theorem lebesgue_dI {n k : Nat} (hk : k < 2 ^ n) : lebesgue.μ (dI n k) = dy n := by
  have p1 : 0 ≤ natCast k * dy n := mul_nonneg (natCast_nonneg k) (le_of_lt (dy_pos n))
  have p2 := mul_le_mul_right (natCast_le_natCast (show k + 1 ≤ 2 ^ n by omega)) (le_of_lt (dy_pos n))
  rw [pow2_dy] at p2
  have hs := dy_succ_eq n k
  have hd := dy_pos n
  have p3 : natCast k * dy n ≤ natCast (k + 1) * dy n := by rw [hs]; exact le_of_lt (by grind)
  unfold dI; rw [lebesgue_Ioc p1 p3 p2, hs]; grind

theorem sum_dy (n : Nat) (u : Nat → Real) (e : Real) :
    partialSum (fun k => (u k + e) * dy n) (2 ^ n) = partialSum (fun k => u k * dy n) (2 ^ n) + e := by
  rw [show (fun k => (u k + e) * dy n) = fun k => u k * dy n + e * dy n from funext fun k => by grind, partialSum_add,
    partialSum_const, show (natCast (2 ^ n) : Real) * (e * dy n) = e * (natCast (2 ^ n) * dy n) by grind, pow2_dy, mul_one]

/-- 下、上階梯係數。 -/
noncomputable def cl (f : Real → Real) (n : Nat) (ε : Real) (k : Nat) : Real := LinearOrderedField.max (f (natCast k * dy n) - ε) 0
noncomputable def cu (f : Real → Real) (n : Nat) (ε : Real) (k : Nat) : Real := LinearOrderedField.max (f (natCast k * dy n) + ε) 0

/-- 左端點 Riemann 和。 -/
noncomputable def lsum (f : Real → Real) (n : Nat) : Real := partialSum (fun k => f (natCast k * dy n) * dy n) (2 ^ n)

theorem cl_nonneg (f : Real → Real) (n : Nat) (ε : Real) (k : Nat) : 0 ≤ cl f n ε k := le_max_right _ _

theorem cu_nonneg (f : Real → Real) (n : Nat) (ε : Real) (k : Nat) : 0 ≤ cu f n ε k := le_max_right _ _

/-- 刻度內的端點。 -/
theorem grid_pt {n k : Nat} (hk : k < 2 ^ n) : 0 ≤ natCast k * dy n ∧ natCast (k + 1) * dy n ≤ 1 := by
  have := mul_le_mul_right (natCast_le_natCast (show k + 1 ≤ 2 ^ n by omega)) (le_of_lt (dy_pos n))
  rw [pow2_dy] at this; exact ⟨mul_nonneg (natCast_nonneg k) (le_of_lt (dy_pos n)), this⟩

/-- 「每個小區間上變動 `< ε`」。 -/
def Near (f : Real → Real) (n : Nat) (ε : Real) : Prop :=
  ∀ k, k < 2 ^ n → ∀ y, natCast k * dy n ≤ y → y ≤ natCast (k + 1) * dy n → abs (f y - f (natCast k * dy n)) < ε

theorem exists_near {f : Real → Real} (hf : ContinuousOn f 0 1) {ε : Real} (hε : 0 < ε) : ∃ n, Near f n ε := by
  obtain ⟨δ, hδ, hu⟩ := heine_cantor (le_of_lt zero_lt_one) hf ε hε
  obtain ⟨n, hn⟩ := dy_tendsTo δ hδ
  have hdy := hn n (Nat.le_refl n)
  rw [show dy n - 0 = dy n by grind, abs_of_nonneg (le_of_lt (dy_pos n))] at hdy
  refine ⟨n, fun k hk y h1 h2 => ?_⟩
  obtain ⟨p1, p2⟩ := grid_pt hk
  have hs := dy_succ_eq n k
  exact hu y (natCast k * dy n) (by grind) (by grind) p1 (by grind) (by grind [LinearOrderedField.abs])

theorem lower_pt {f : Real → Real} (h0 : ∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ f x) {n : Nat} {ε : Real} (hN : Near f n ε)
    (x : Real) : stepF (dI n) (cl f n ε) (2 ^ n) x ≤ res f x := by
  by_cases hin : 0 < x ∧ x ≤ 1
  · obtain ⟨j, hj, hxj⟩ := dI_cover n hin.1 hin.2
    unfold stepF
    rw [partialSum_single (j := j) (fun k hk => by unfold indC; rw [ite_eq_right (fun h => hk (dI_disj h hxj))]) _ hj]
    unfold indC res cl; rw [ite_eq_left hxj, ite_eq_left hin]
    have := hN j hj x (le_of_lt hxj.1) hxj.2
    have := h0 x (le_of_lt hin.1) hin.2
    grind [LinearOrderedField.max, LinearOrderedField.abs]
  · unfold stepF
    rw [partialSum_zero_on (fun k hk => by unfold indC; rw [ite_eq_right (fun h => hin (dI_sub hk h))])]
    unfold res; rw [ite_eq_right hin]; exact LinearOrderedField.le_refl _

theorem upper_pt {f : Real → Real} {n : Nat} {ε : Real} (hN : Near f n ε) (x : Real) :
    res f x ≤ stepF (dI n) (cu f n ε) (2 ^ n) x := by
  by_cases hin : 0 < x ∧ x ≤ 1
  · obtain ⟨j, hj, hxj⟩ := dI_cover n hin.1 hin.2
    have t := partialSum_ge_term (u := fun k => indC (dI n k) (cu f n ε k) x)
      (fun k => indC_nonneg (cu_nonneg f n ε k) x) (2 ^ n) hj
    unfold stepF
    refine le_trans _ _ _ ?_ t
    show res f x ≤ indC (dI n j) (cu f n ε j) x
    unfold indC res cu; rw [ite_eq_left hxj, ite_eq_left hin]
    have := hN j hj x (le_of_lt hxj.1) hxj.2
    grind [LinearOrderedField.max, LinearOrderedField.abs]
  · unfold res; rw [ite_eq_right hin]
    exact stepF_nonneg (cu_nonneg f n ε) (2 ^ n) x

theorem lower_sum (f : Real → Real) (n : Nat) (ε : Real) :
    lsum f n - ε ≤ partialSum (fun k => cl f n ε k * lebesgue.μ (dI n k)) (2 ^ n) := by
  rw [sumC (v := fun k => cl f n ε k * dy n) (fun k hk => by rw [lebesgue_dI hk])]
  have := partialSum_le_on (u := fun k => (f (natCast k * dy n) + -ε) * dy n) (v := fun k => cl f n ε k * dy n)
    (n := 2 ^ n) (fun k _ => mul_le_mul_right (by unfold cl; grind [LinearOrderedField.max]) (le_of_lt (dy_pos n)))
  rw [sum_dy] at this; unfold lsum; grind

theorem upper_sum {f : Real → Real} (h0 : ∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ f x) (n : Nat) {ε : Real} (hε : 0 < ε) :
    partialSum (fun k => cu f n ε k * lebesgue.μ (dI n k)) (2 ^ n) = lsum f n + ε := by
  rw [sumC (v := fun k => (f (natCast k * dy n) + ε) * dy n) (fun k hk => by
    rw [lebesgue_dI hk]
    have := h0 _ (grid_pt hk).1 (le_trans _ _ _ (by have := dy_succ_eq n k; have := dy_pos n; grind) (grid_pt hk).2)
    unfold cu; grind [LinearOrderedField.max]), sum_dy]; rfl

theorem riemann_bounds {f : Real → Real} (hf : ContinuousOn f 0 1) {n : Nat} {ε : Real} (hN : Near f n ε) :
    lsum f n - ε ≤ integral f 0 1 ∧ integral f 0 1 ≤ lsum f n + ε := by
  have hR := riemann_split hf n (2 ^ n) (Nat.le_refl _)
  rw [pow2_dy] at hR; rw [hR]
  constructor
  · have := partialSum_le_on (u := fun k => (f (natCast k * dy n) + -ε) * dy n)
      (v := fun k => integral f (natCast k * dy n) (natCast (k + 1) * dy n)) (n := 2 ^ n) (fun k hk => by
        obtain ⟨p1, p2⟩ := grid_pt hk
        have hs := dy_succ_eq n k; have := dy_pos n
        have i := integral_mono (a := natCast k * dy n) (b := natCast (k + 1) * dy n) (f := fun _ => f (natCast k * dy n) + -ε) (by grind) (fun x _ _ => continuousAt_const _ x)
          (fun x h1 h2 => hf x (by grind) (by grind)) (fun y h1 h2 => by have := hN k hk y h1 h2; grind [LinearOrderedField.abs])
        rw [integral_const] at i; grind)
    rw [sum_dy] at this; unfold lsum; grind
  · have := partialSum_le_on (u := fun k => integral f (natCast k * dy n) (natCast (k + 1) * dy n))
      (v := fun k => (f (natCast k * dy n) + ε) * dy n) (n := 2 ^ n) (fun k hk => by
        obtain ⟨p1, p2⟩ := grid_pt hk
        have hs := dy_succ_eq n k; have := dy_pos n
        have i := integral_mono (a := natCast k * dy n) (b := natCast (k + 1) * dy n) (g := fun _ => f (natCast k * dy n) + ε) (by grind) (fun x h1 h2 => hf x (by grind) (by grind))
          (fun x _ _ => continuousAt_const _ x) (fun y h1 h2 => by have := hN k hk y h1 h2; grind [LinearOrderedField.abs])
        rw [integral_const] at i; grind)
    rw [sum_dy] at this; unfold lsum; grind

/-- **Lebesgue 積分 = Riemann 積分**。 -/
theorem lebesgue_eq_riemann {f : Real → Real} (hf : ContinuousOn f 0 1) (h0 : ∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ f x) :
    HasLInt lebesgue (res f) (integral f 0 1) := by
  have hm := meas_res hf h0
  obtain ⟨n1, hn1⟩ := exists_near hf (ε := 1) zero_lt_one
  obtain ⟨J, hJ, _⟩ := hasLInt_dom lebesgue hm (meas_stepF (dI_meas n1) (cu f n1 1) _) (upper_pt hn1)
    (hasLInt_step lebesgue (dI_meas n1) (cu_nonneg f n1 1) _)
  have key : J - integral f 0 1 = 0 := eq_zero_of_abs_le (K := 1 + 1) (by grind) fun ε hε => by
    obtain ⟨n, hN⟩ := exists_near hf hε
    have a1 := hasLInt_mono lebesgue (meas_stepF (dI_meas n) (cl f n ε) _) hm (lower_pt h0 hN)
      (hasLInt_step lebesgue (dI_meas n) (cl_nonneg f n ε) _) hJ
    have a2 := hasLInt_mono lebesgue hm (meas_stepF (dI_meas n) (cu f n ε) _) (upper_pt hN) hJ
      (hasLInt_step lebesgue (dI_meas n) (cu_nonneg f n ε) _)
    have b1 := lower_sum f n ε
    have b2 := upper_sum h0 n hε
    obtain ⟨r1, r2⟩ := riemann_bounds hf hN
    generalize integral f 0 1 = R at r1 r2 ⊢
    generalize lsum f n = S at b1 b2 r1 r2
    generalize partialSum (fun k => cl f n ε k * lebesgue.μ (dI n k)) (2 ^ n) = A at a1 b1
    generalize partialSum (fun k => cu f n ε k * lebesgue.μ (dI n k)) (2 ^ n) = B at a2 b2
    grind [LinearOrderedField.abs]
  rw [show integral f 0 1 = J by grind]; exact hJ

end MeasureTheory

end Minilib
