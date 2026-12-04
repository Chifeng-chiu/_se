/-
# Minilib.OpenMapping

**開映射定理**（定量形式）。**本層零公理**（用到完備性），依賴 `UniformBound`、`BanachSeries`。

`V`、`W` 完備，`T : V → W` 有界線性且滿射 ⇒ 存在 `K` 使每個 `w` 都有原像 `v`（`Tv = w`）且 `‖v‖ ≤ K‖w‖`。
（等價於「`T` 把開集映成開集」；推論：有界線性雙射的逆也有界——有界逆定理。）

證明：
1. `Aₙ = {w : w 可被 T(B̄(0,n)) 任意逼近}` 是閉集且覆蓋 `W`；Baire ⇒ 某 `A_N` 含球 `B(c, r)`。
2. 平移、伸縮：每個 `y` 都能以 `‖v‖ ≤ K₀‖y‖` 的 `Tv` 任意逼近（`K₀ = 4N/r`）。
3. 逐次逼近：`y₀ = w`、`yₖ₊₁ = yₖ − Tvₖ`、`‖yₖ‖ ≤ ‖w‖/2ᵏ`；`Σ vₖ` 絕對收斂（`W`→`V` 完備），極限 `v` 滿足
   `Tv = w`、`‖v‖ ≤ 2K₀‖w‖`。
-/

import Minilib.UniformBound
import Minilib.BanachSeries

set_option autoImplicit false

namespace Minilib

namespace Functional

open LinearOrderedField Ring CommRing Field Real RealAnalysis Series NormedVS

attribute [local instance] Classical.propDecidable

variable {V W : Type} [NormedVS V] [NormedVS W]

/-- `w` 可被 `T(B̄(0, n))` 任意逼近。 -/
def Approx (T : V → W) (n : Real) (w : W) : Prop := ∀ ε, 0 < ε → ∃ v, norm v ≤ n ∧ norm (sub (T v) w) < ε

theorem half_pos' {ε : Real} (hε : 0 < ε) : 0 < ε * inv (1 + 1) := mul_pos hε (inv_pos (by grind))

theorem half_add' (ε : Real) : ε * inv (1 + 1) + ε * inv (1 + 1) = ε := by
  have := mul_inv_cancel (1 + 1 : Real) (fun e => (show (0 : Real) < 1 + 1 by grind).2 e.symm)
  rw [show ε * inv (1 + 1) + ε * inv (1 + 1) = ε * ((1 + 1) * inv (1 + 1)) by grind, this, mul_one]

theorem sub_sub_sub' (a b c : W) : sub (sub a c) (sub b c) = sub a b := by
  unfold sub; rw [neg_add', neg_neg']
  rw [NormedVS.add_assoc, NormedVS.add_comm (neg c) (add (neg b) c), NormedVS.add_assoc,
    NormedVS.add_neg, NormedVS.add_zero]

theorem approx_closed (T : V → W) (n : Real) : SeqClosed (Approx T n) := fun u L hu hL ε hε => by
  obtain ⟨N, hN⟩ := hL _ (half_pos' hε)
  obtain ⟨v, hv, hv2⟩ := hu N _ (half_pos' hε)
  refine ⟨v, hv, ?_⟩
  have t := norm_sub_le (T v) (u N) L
  have := hN N (Nat.le_refl N); have := half_add' ε
  grind

theorem norm_sub_zero' (w : W) : norm (sub w zero) = norm w := by
  have := sub_add_cancel' w (zero : W); rw [NormedVS.add_zero] at this; rw [this]

theorem lin_zero {T : V → W} {C : Real} (hT : BoundedLinear T C) : T zero = zero := by
  have := hT.map_smul 0 zero; rw [smul_zero_eq, smul_zero_eq] at this; exact this

instance addAssoc' : Std.Associative (NormedVS.add : W → W → W) := ⟨NormedVS.add_assoc⟩
instance addComm' : Std.Commutative (NormedVS.add : W → W → W) := ⟨NormedVS.add_comm⟩

theorem sub4 (a b d c : W) : sub (sub a b) (sub d c) = sub (sub a d) (sub b c) := by
  unfold sub; rw [neg_add', neg_neg', neg_add', neg_neg']; ac_rfl

theorem norm_sub_le' (x z : W) : norm (sub x z) ≤ norm x + norm z := by
  have := norm_add x (neg z); rw [norm_neg] at this; exact this

/-- 平移：`B(c, r) ⊆ A_N` ⇒ `B(0, r) ⊆ A_{2N}`。 -/
theorem approx_center {T : V → W} {C : Real} (hT : BoundedLinear T C) {N r : Real} {c : W}
    (hball : ∀ v, norm (sub v c) < r → Approx T N v) (hr : 0 < r) : ∀ y, norm y < r → Approx T (N + N) y := by
  intro y hy ε hε
  obtain ⟨v1, h1, e1⟩ := hball (add c y) (by rw [add_sub_cancel'']; exact hy) _ (half_pos' hε)
  obtain ⟨v2, h2, e2⟩ := hball c (by rw [sub_self', norm_zero'']; exact hr) _ (half_pos' hε)
  refine ⟨sub v1 v2, by have := norm_sub_le' v1 v2; grind, ?_⟩
  rw [hT.map_sub, show y = sub (add c y) c from (add_sub_cancel'' c y).symm, sub4]
  have := norm_sub_le' (sub (T v1) (add c y)) (sub (T v2) c); have := half_add' ε
  grind

theorem smul_sub'' (c : Real) (u v : W) : smul c (sub u v) = sub (smul c u) (smul c v) := (smul_sub' c u v).symm

/-- 伸縮：每個 `y` 都能以 `‖v‖ ≤ K‖y‖` 的 `Tv` 任意逼近。 -/
theorem approx_all {T : V → W} {C : Real} (hT : BoundedLinear T C) {M r : Real} (hM : 0 ≤ M) (hr : 0 < r)
    (hb : ∀ y, norm y < r → Approx T M y) :
    ∀ y ε, 0 < ε → ∃ v, norm v ≤ M * ((1 + 1) * inv r) * norm y ∧ norm (sub (T v) y) < ε := by
  intro y ε hε
  rcases em (norm y = 0) with z | z
  · have hy : y = zero := norm_eq_zero y z
    refine ⟨zero, by rw [norm_zero'']; have := norm_nonneg y; rw [z, mul_zero]; exact LinearOrderedField.le_refl _, ?_⟩
    rw [lin_zero hT, hy, sub_self', norm_zero'']; exact hε
  have hny : 0 < norm y := ⟨norm_nonneg y, fun e => z e.symm⟩
  have h2y : 0 < (1 + 1) * norm y := by grind
  obtain ⟨s, hs, hsd⟩ : ∃ s, 0 < s ∧ s = r * inv ((1 + 1) * norm y) := ⟨_, mul_pos hr (inv_pos h2y), rfl⟩
  have i2y := mul_inv_cancel _ (fun e => h2y.2 e.symm)
  have hsy : s * norm y + s * norm y = r := by
    rw [hsd, show r * inv ((1 + 1) * norm y) * norm y + r * inv ((1 + 1) * norm y) * norm y
      = r * ((1 + 1) * norm y * inv ((1 + 1) * norm y)) by grind, i2y, mul_one]
  have hys : norm (smul s y) < r := by rw [norm_smul, abs_of_nonneg (le_of_lt hs)]; have := mul_pos hs hny; grind
  obtain ⟨v', hv', hv'e⟩ := hb (smul s y) hys (s * ε) (mul_pos hs hε)
  have is := mul_inv_cancel s (fun e => hs.2 e.symm)
  have is' : inv s * s = 1 := by rw [CommRing.mul_comm]; exact is
  refine ⟨smul (inv s) v', ?_, ?_⟩
  · rw [norm_smul, abs_of_nonneg (le_of_lt (inv_pos hs))]
    have m := mul_le_mul_left hv' (inv s) (le_of_lt (inv_pos hs))
    -- `inv s = 2‖y‖/r`
    have ir := mul_inv_cancel r (fun e => hr.2 e.symm)
    have hinv : inv s = (1 + 1) * norm y * inv r := by
      have : s * ((1 + 1) * norm y * inv r) = 1 := by
        rw [hsd, show r * inv ((1 + 1) * norm y) * ((1 + 1) * norm y * inv r)
          = (r * inv r) * ((1 + 1) * norm y * inv ((1 + 1) * norm y)) by grind, ir, i2y, mul_one]
      calc inv s = inv s * (s * ((1 + 1) * norm y * inv r)) := by rw [this, mul_one]
        _ = (inv s * s) * ((1 + 1) * norm y * inv r) := by grind
        _ = _ := by rw [is', one_mul]
    rw [hinv] at m ⊢; grind
  · rw [hT.map_smul, show y = smul (inv s) (smul s y) by rw [← NormedVS.mul_smul, is', one_smul], ← smul_sub'',
      norm_smul, abs_of_nonneg (le_of_lt (inv_pos hs))]
    have := mul_lt_mul_left hv'e (inv_pos hs)
    rw [show inv s * (s * ε) = (inv s * s) * ε by grind, is', one_mul] at this
    exact this

theorem partialSum_le_on' {u v : Nat → Real} (h : ∀ k, u k ≤ v k) : ∀ n, partialSum u n ≤ partialSum v n
  | 0 => LinearOrderedField.le_refl _
  | n + 1 => by show partialSum u n + u n ≤ partialSum v n + v n; have := partialSum_le_on' h n; have := h n; grind

theorem partialSum_cmul' (c : Real) (u : Nat → Real) : ∀ N, partialSum (fun k => c * u k) N = c * partialSum u N
  | 0 => by show (0 : Real) = c * 0; grind
  | N + 1 => by show partialSum (fun k => c * u k) N + c * u N = c * (partialSum u N + u N); rw [partialSum_cmul' c u N]; grind

theorem pow2R_pos (k : Nat) : 0 < pow2R k := by have := pow2R_ge k; have := natCast_nonneg k; grind

theorem inv_pow2R_succ (n : Nat) : inv (pow2R (n + 1)) + inv (pow2R (n + 1)) = inv (pow2R n) := by
  have h1 := mul_inv_cancel (pow2R n) (fun e => (pow2R_pos n).2 e.symm)
  have h2 := mul_inv_cancel (pow2R (n + 1)) (fun e => (pow2R_pos (n + 1)).2 e.symm)
  have e : pow2R (n + 1) = (1 + 1) * pow2R n := rfl
  rw [e] at h2 ⊢
  calc inv ((1 + 1) * pow2R n) + inv ((1 + 1) * pow2R n)
      = (inv ((1 + 1) * pow2R n) + inv ((1 + 1) * pow2R n)) * (pow2R n * inv (pow2R n)) := by rw [h1, mul_one]
    _ = ((1 + 1) * pow2R n * inv ((1 + 1) * pow2R n)) * inv (pow2R n) := by grind
    _ = _ := by rw [h2, one_mul]

theorem geom_inv2 : ∀ n, partialSum (fun k => inv (pow2R k)) n + (1 + 1) * inv (pow2R n) = 1 + 1
  | 0 => by show (0 : Real) + (1 + 1) * inv 1 = 1 + 1; rw [show inv (1 : Real) = 1 from by
      have := mul_inv_cancel (1 : Real) (fun e => (show (0 : Real) < 1 by grind).2 e.symm); grind]; grind
  | n + 1 => by
    show partialSum (fun k => inv (pow2R k)) n + inv (pow2R n) + (1 + 1) * inv (pow2R (n + 1)) = 1 + 1
    have := geom_inv2 n; have := inv_pow2R_succ n; grind

theorem norm_vsum_le (u : Nat → V) : ∀ n, norm (vsum u n) ≤ partialSum (fun k => norm (u k)) n
  | 0 => by show norm (zero : V) ≤ 0; rw [norm_zero'']; exact LinearOrderedField.le_refl _
  | n + 1 => by
    show norm (add (vsum u n) (u n)) ≤ partialSum (fun k => norm (u k)) n + norm (u n)
    have := norm_add (vsum u n) (u n); have := norm_vsum_le u n; grind

theorem add_sub_assoc' (w y t : W) : add (sub w y) t = sub w (sub y t) := by
  unfold sub; rw [neg_add', neg_neg']; ac_rfl

theorem sub_sub_self' (w y : W) : sub (sub w y) w = neg y := by
  unfold sub
  rw [NormedVS.add_assoc, NormedVS.add_comm (neg y) (neg w), ← NormedVS.add_assoc, NormedVS.add_neg,
    NormedVS.add_comm, NormedVS.add_zero]

/-- **開映射定理**（定量形式）。 -/
theorem open_mapping (hV : Complete V) (hW : Complete W) {T : V → W} {C : Real} (hT : BoundedLinear T C)
    (hsurj : ∀ w, ∃ v, T v = w) : ∃ K, ∀ w, ∃ v, T v = w ∧ norm v ≤ K * norm w := by
  obtain ⟨N, c, r, hr, hball⟩ := baire hW (F := fun n w => Approx T (natCast n) w) (fun n => approx_closed T _)
    (fun w => by
      obtain ⟨v, hv⟩ := hsurj w
      obtain ⟨n, hn⟩ := archimedean (norm v)
      exact ⟨n, fun ε hε => ⟨v, le_of_lt hn, by rw [hv, sub_self', norm_zero'']; exact hε⟩⟩)
  have hM : 0 ≤ (natCast N : Real) + natCast N := by have := natCast_nonneg N; grind
  have A := approx_all hT hM hr (approx_center hT hball hr)
  obtain ⟨K0, hK0⟩ : ∃ K0, K0 = ((natCast N : Real) + natCast N) * ((1 + 1) * inv r) := ⟨_, rfl⟩
  have hK0p : 0 ≤ K0 := by rw [hK0]; exact mul_nonneg hM (le_of_lt (mul_pos (by grind) (inv_pos hr)))
  rw [← hK0] at A
  refine ⟨K0 * (1 + 1), fun w => ?_⟩
  rcases em (norm w = 0) with z | z
  · refine ⟨zero, by rw [lin_zero hT, norm_eq_zero w z], by rw [norm_zero'', z, mul_zero]; exact LinearOrderedField.le_refl _⟩
  have hnw : 0 < norm w := ⟨norm_nonneg w, fun e => z e.symm⟩
  have heps : ∀ k, 0 < norm w * inv (pow2R (k + 1)) := fun k => mul_pos hnw (inv_pos (pow2R_pos _))
  -- 逐次逼近
  let ch : W → Nat → V := fun y k => Classical.choose (A y _ (heps k))
  have chs : ∀ y k, norm (ch y k) ≤ K0 * norm y ∧ norm (sub (T (ch y k)) y) < norm w * inv (pow2R (k + 1)) :=
    fun y k => Classical.choose_spec (A y _ (heps k))
  let ys : Nat → W := fun k => Nat.rec w (fun k y => sub y (T (ch y k))) k
  have ys0 : ys 0 = w := rfl
  have ysS : ∀ k, ys (k + 1) = sub (ys k) (T (ch (ys k) k)) := fun k => rfl
  let vk : Nat → V := fun k => ch (ys k) k
  have hys : ∀ k, norm (ys k) ≤ norm w * inv (pow2R k) := by
    intro k; induction k with
    | zero => rw [ys0]; show norm w ≤ norm w * inv 1
              rw [show inv (1 : Real) = 1 from by
                have := mul_inv_cancel (1 : Real) (fun e => (show (0 : Real) < 1 by grind).2 e.symm); grind, mul_one]
              exact LinearOrderedField.le_refl _
    | succ k _ => rw [ysS, norm_sub_comm]; exact le_of_lt (chs (ys k) k).2
  have hvk : ∀ k, norm (vk k) ≤ K0 * norm w * inv (pow2R k) := fun k => by
    have a := (chs (ys k) k).1; have b := mul_le_mul_left (hys k) K0 hK0p; grind
  -- `Σ ‖vₖ‖ ≤ 2K₀‖w‖`
  have hbd : ∀ n, partialSum (fun k => norm (vk k)) n ≤ K0 * norm w * (1 + 1) := fun n => by
    have h1 := partialSum_le_on' (fun k => hvk k) n
    rw [show (fun k => K0 * norm w * inv (pow2R k)) = fun k => (K0 * norm w) * inv (pow2R k) from rfl,
      partialSum_cmul' (K0 * norm w)] at h1
    have h2 := geom_inv2 n
    have h3 := mul_le_mul_left (show partialSum (fun k => inv (pow2R k)) n ≤ 1 + 1 by
      have := mul_nonneg (show (0 : Real) ≤ 1 + 1 by grind) (le_of_lt (inv_pos (pow2R_pos n))); grind) (K0 * norm w)
      (mul_nonneg hK0p (le_of_lt hnw))
    grind
  obtain ⟨S, hS, _⟩ := hasSum_of_nonneg_bdd (fun k => norm_nonneg (vk k)) ⟨_, hbd⟩
  obtain ⟨L, hL⟩ := abs_convergent hV hS
  -- `T(Σ vₖ) = w − yₙ`
  have hTv : ∀ n, T (vsum vk n) = sub w (ys n) := by
    intro n; induction n with
    | zero => show T zero = sub w w; rw [lin_zero hT, sub_self']
    | succ n ih => show T (add (vsum vk n) (vk n)) = sub w (ys (n + 1)); rw [hT.map_add, ih, ysS, add_sub_assoc']
  have hTL : Tendsto (fun n => T (vsum vk n)) (T L) := fun ε hε => by
    have hc : 0 < LinearOrderedField.abs C + 1 := by have := LinearOrderedField.abs_nonneg C; grind
    obtain ⟨N1, hN1⟩ := hL (ε * inv (LinearOrderedField.abs C + 1)) (mul_pos hε (inv_pos hc))
    refine ⟨N1, fun n hn => ?_⟩
    have h1 := hT.lipschitz (vsum vk n) L
    have h2 := hN1 n hn
    have ic := mul_inv_cancel _ (fun e => hc.2 e.symm)
    have m := mul_lt_mul_left h2 hc
    rw [show (LinearOrderedField.abs C + 1) * (ε * inv (LinearOrderedField.abs C + 1))
      = ε * ((LinearOrderedField.abs C + 1) * inv (LinearOrderedField.abs C + 1)) by grind, ic, mul_one] at m
    have := mul_le_mul_right (le_abs_self C) (norm_nonneg (sub (vsum vk n) L))
    have := norm_nonneg (sub (vsum vk n) L)
    grind
  have hW' : Tendsto (fun n => T (vsum vk n)) w := fun ε hε => by
    obtain ⟨K, hK⟩ := inv_succ_small (show 0 < ε * inv (norm w) from mul_pos hε (inv_pos hnw))
    refine ⟨K, fun n hn => ?_⟩
    show norm (sub (T (vsum vk n)) w) < ε
    rw [hTv, sub_sub_self', norm_neg]
    have h1 := hys n
    have h2 := hK n hn
    have h3 := pow2R_ge n
    -- `inv 2ⁿ ≤ inv (n + 1)`
    have h4 : inv (pow2R n) ≤ inv (natCast n + 1) := by
      have hp := pow2R_pos n; have hq : (0 : Real) < natCast n + 1 := by have := natCast_nonneg n; grind
      have i1 := mul_inv_cancel _ (fun e => hp.2 e.symm); have i2 := mul_inv_cancel _ (fun e => hq.2 e.symm)
      have := mul_le_mul_right h3 (mul_nonneg (le_of_lt (inv_pos hp)) (le_of_lt (inv_pos hq)))
      have e1 : (natCast n + 1) * (inv (pow2R n) * inv (natCast n + 1)) = inv (pow2R n) := by
        rw [show (natCast n + 1) * (inv (pow2R n) * inv (natCast n + 1)) = inv (pow2R n) * ((natCast n + 1) * inv (natCast n + 1)) by grind,
          i2, mul_one]
      have e2 : pow2R n * (inv (pow2R n) * inv (natCast n + 1)) = inv (natCast n + 1) := by
        rw [show pow2R n * (inv (pow2R n) * inv (natCast n + 1)) = (pow2R n * inv (pow2R n)) * inv (natCast n + 1) by grind,
          i1, one_mul]
      grind
    have m := mul_le_mul_left h4 (norm w) (norm_nonneg w)
    have m2 := mul_lt_mul_left h2 hnw
    have iw := mul_inv_cancel _ (fun e => hnw.2 e.symm)
    rw [show norm w * (ε * inv (norm w)) = ε * (norm w * inv (norm w)) by grind, iw, mul_one] at m2
    grind
  refine ⟨L, tendsto_unique hTL hW', ?_⟩
  have := norm_le_of_tendsto (x := zero) (a := K0 * norm w * (1 + 1)) hL ⟨0, fun m _ => by
    rw [norm_sub_comm, norm_sub_zero']; exact le_trans _ _ _ (norm_vsum_le vk m) (hbd m)⟩
  rw [norm_sub_comm, norm_sub_zero'] at this
  grind

/-- **有界逆定理**：有界線性雙射的逆有界。 -/
theorem bounded_inverse (hV : Complete V) (hW : Complete W) {T : V → W} {C : Real} (hT : BoundedLinear T C)
    (hsurj : ∀ w, ∃ v, T v = w) (hinj : ∀ u v, T u = T v → u = v) : ∃ K, ∀ v, norm v ≤ K * norm (T v) := by
  obtain ⟨K, hK⟩ := open_mapping hV hW hT hsurj
  refine ⟨K, fun v => ?_⟩
  obtain ⟨v', hv', hb⟩ := hK (T v)
  have e := hinj v' v hv'; rw [e] at hb; exact hb

end Functional

end Minilib
