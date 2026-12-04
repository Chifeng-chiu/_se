/-
# Examples.Topology

度量拓撲的範例（同時是迴歸測試：編譯通過即所有範例成立）。
-/

import Minilib

set_option autoImplicit false

namespace Examples.Topology

open Minilib Topology

/-- 開球是開集；閉區間是閉集。 -/
example (c r : Minilib.Real) : IsOpen (F := Minilib.Real) (fun z : Minilib.Real =>
    LinearOrderedField.abs (z - c) < r) := isOpen_ball c r
example (a b : Minilib.Real) : IsClosed (F := Minilib.Real) (fun x : Minilib.Real => a ≤ x ∧ x ≤ b) :=
  isClosed_Icc a b

/-- **連續 ⇔ 開集的原像是開集**。 -/
example (f : Minilib.Real → Minilib.Real) :
    (∀ x, LinearOrderedField.ContinuousAt f x) ↔
      ∀ V : Set Minilib.Real, IsOpen (F := Minilib.Real) V →
        IsOpen (F := Minilib.Real) (fun x => f x ∈ V) :=
  continuous_iff_isOpen_preimage

/-- **緊集上的最大值定理**：有界閉集上的連續函數取到最大值。 -/
example (S : Set Minilib.Real) (hS : IsClosed (F := Minilib.Real) S) (B : Minilib.Real)
    (hB : ∀ x, x ∈ S → LinearOrderedField.abs x ≤ B) (hne : ∃ x, x ∈ S)
    (f : Minilib.Real → Minilib.Real) (hf : ∀ x, x ∈ S → LinearOrderedField.ContinuousAt f x) :
    ∃ x, x ∈ S ∧ ∀ y, y ∈ S → f y ≤ f x := exists_max hS hB hne hf

/-- **緊緻集的連續像是緊緻**（v1.117）。 -/
example {α β : Type} (T : Minilib.TopSp.TopSpace α) (T' : Minilib.TopSp.TopSpace β) (f : α → β)
    (hf : Minilib.TopSp.Continuous T T' f) (K : Set α) (hK : T.IsCompact K) :
    T'.IsCompact (Minilib.Set.image f K) := Minilib.TopSp.compact_image hf hK

/-- **`ℝ` 是 Banach 空間**（v1.118）。 -/
example : Minilib.Functional.NormedVS.Complete Minilib.Real := Minilib.Functional.real_complete

/-- **內積空間的 Cauchy–Schwarz**（v1.119）。 -/
example {V : Type} [Minilib.Functional.InnerVS V] (u v : V) :
    Minilib.Functional.InnerVS.inner u v * Minilib.Functional.InnerVS.inner u v
      ≤ Minilib.Functional.InnerVS.inner u u * Minilib.Functional.InnerVS.inner v v :=
  Minilib.Functional.InnerVS.cauchy_schwarz u v

/-- **`[a, b]` 是緊緻的**（v1.126）。 -/
example (a b : Minilib.Real) (hab : a ≤ b) :
    (Minilib.TopSp.metricTop Minilib.Real Minilib.Real).IsCompact (fun x => a ≤ x ∧ x ≤ b) :=
  Minilib.TopSp.compact_Icc hab

/-- **`[a, b]` 是連通的**（v1.127）。 -/
example (a b : Minilib.Real) (hab : a ≤ b) :
    Minilib.TopSp.IsConnected (Minilib.TopSp.metricTop Minilib.Real Minilib.Real) (fun x => a ≤ x ∧ x ≤ b) :=
  Minilib.TopSp.connected_Icc hab

/-- **Banach 不動點定理**（v1.128）。 -/
example {V : Type} [Minilib.Functional.NormedVS V] (hC : Minilib.Functional.NormedVS.Complete V) (T : V → V)
    (k : Minilib.Real) (hT : ∀ u v, Minilib.Functional.NormedVS.norm (Minilib.Functional.NormedVS.sub (T u) (T v))
      ≤ k * Minilib.Functional.NormedVS.norm (Minilib.Functional.NormedVS.sub u v)) (hk0 : 0 ≤ k) (hk1 : k < 1) (x0 : V) :
    ∃ x, T x = x ∧ (∀ y, T y = y → y = x) ∧ Minilib.Functional.NormedVS.Tendsto (Minilib.Functional.NormedVS.iter T x0) x :=
  Minilib.Functional.NormedVS.banach_fixed_point hC hT hk0 hk1 x0

/-- **絕對收斂 ⇒ 收斂**（v1.129）。 -/
example {V : Type} [Minilib.Functional.NormedVS V] (hC : Minilib.Functional.NormedVS.Complete V) (u : Nat → V)
    (S : Minilib.Real) (hS : Minilib.Series.HasSum (fun i => Minilib.Functional.NormedVS.norm (u i)) S) :
    ∃ L, Minilib.Functional.NormedVS.Tendsto (Minilib.Functional.NormedVS.vsum u) L :=
  Minilib.Functional.NormedVS.abs_convergent hC hS

/-- **正交分解**（v1.130）。 -/
example {V : Type} [Minilib.Functional.InnerVS V] (e : Nat → V)
    (horth : ∀ i j, Minilib.Functional.InnerVS.inner (e i) (e j) = if i = j then 1 else 0) (u : V) (n j : Nat) (hj : j < n) :
    Minilib.Functional.InnerVS.inner (Minilib.Functional.InnerVS.add u (Minilib.Functional.InnerVS.smul (-1)
      (Minilib.Functional.InnerVS.lsum (fun i => Minilib.Functional.InnerVS.inner u (e i)) e n))) (e j) = 0 :=
  Minilib.Functional.InnerVS.proj_orth e horth u n j hj

/-- **Fourier 係數的 Bessel 不等式**（v1.131）。 -/
example (f : Minilib.FTC.CFun) (n : Nat) :
    Minilib.Series.partialSum (fun k => Minilib.Functional.InnerVS.inner f (Minilib.FTC.trigBasis k)
      * Minilib.Functional.InnerVS.inner f (Minilib.FTC.trigBasis k)) n
      ≤ Minilib.Integral.integral (fun x => f.1 x * f.1 x) 0 (Minilib.Trig.pi + Minilib.Trig.pi) :=
  Minilib.FTC.fourier_bessel f n

/-- **Riemann–Lebesgue 引理**（v1.132）。 -/
example {f f' : Minilib.Real → Minilib.Real} {a b : Minilib.Real} (hab : a ≤ b)
    (hf : ∀ t, Minilib.LinearOrderedField.HasDerivAt f t (f' t)) (hf' : Minilib.LinearOrderedField.ContinuousOn f' a b) {ε : Minilib.Real} (hε : 0 < ε) :
    ∃ L, 0 < L ∧ ∀ lam, L ≤ lam →
      Minilib.LinearOrderedField.abs (Minilib.Integral.integral (fun x => f x * Minilib.Trig.sin (lam * x)) a b) ≤ ε :=
  Minilib.FTC.riemann_lebesgue hab hf hf' hε

/-- **算子範數的三角不等式**（v1.153）。 -/
example {V W : Type} [Minilib.Functional.NormedVS V] [Minilib.Functional.NormedVS W] {S T : V → W}
    (hS : ∃ C, Minilib.Functional.IsBound S C) (hT : ∃ C, Minilib.Functional.IsBound T C)
    (hST : ∃ C, Minilib.Functional.IsBound (fun u => Minilib.Functional.NormedVS.add (S u) (T u)) C) :
    Minilib.Functional.opNorm (fun u => Minilib.Functional.NormedVS.add (S u) (T u)) hST
      ≤ Minilib.Functional.opNorm S hS + Minilib.Functional.opNorm T hT :=
  Minilib.Functional.opNorm_add hS hT hST

/-- **Baire 範疇定理**（v1.154）。 -/
example {V : Type} [Minilib.Functional.NormedVS V] (hC : Minilib.Functional.NormedVS.Complete V) {F : Nat → V → Prop}
    (hF : ∀ n, Minilib.Functional.SeqClosed (F n)) (hcov : ∀ v, ∃ n, F n v) :
    ∃ n, Minilib.Functional.HasBall (F n) :=
  Minilib.Functional.baire hC hF hcov

/-- **一致有界原理**（v1.155）。 -/
example {V W : Type} [Minilib.Functional.NormedVS V] [Minilib.Functional.NormedVS W]
    (hC : Minilib.Functional.NormedVS.Complete V) {ι : Type} {T : ι → V → W} {C : ι → Minilib.Real}
    (hT : ∀ i, Minilib.Functional.NormedVS.BoundedLinear (T i) (C i))
    (hpt : ∀ v, ∃ M, ∀ i, Minilib.Functional.NormedVS.norm (T i v) ≤ M) :
    ∃ K, ∀ i v, Minilib.Functional.NormedVS.norm (T i v) ≤ K * Minilib.Functional.NormedVS.norm v :=
  Minilib.Functional.uniform_boundedness hC hT hpt

/-- **開映射定理**（v1.156）。 -/
example {V W : Type} [Minilib.Functional.NormedVS V] [Minilib.Functional.NormedVS W]
    (hV : Minilib.Functional.NormedVS.Complete V) (hW : Minilib.Functional.NormedVS.Complete W) {T : V → W} {C : Minilib.Real}
    (hT : Minilib.Functional.NormedVS.BoundedLinear T C) (hsurj : ∀ w, ∃ v, T v = w) :
    ∃ K, ∀ w, ∃ v, T v = w ∧ Minilib.Functional.NormedVS.norm v ≤ K * Minilib.Functional.NormedVS.norm w :=
  Minilib.Functional.open_mapping hV hW hT hsurj

/-- **閉凸集的最近點**（v1.157）。 -/
example {V : Type} [Minilib.Functional.HilbertVS V] (hC : Minilib.Functional.NormedVS.Complete V) {K : V → Prop}
    (hne : ∃ y, K y)
    (hmid : ∀ u v, K u → K v → ∃ m, K m ∧ Minilib.Functional.NormedVS.smul (1 + 1) m = Minilib.Functional.NormedVS.add u v)
    (hcl : Minilib.Functional.SeqClosed K) (x : V) :
    ∃ y, K y ∧ ∀ z, K z → Minilib.Functional.NormedVS.norm (Minilib.Functional.NormedVS.sub x y)
      ≤ Minilib.Functional.NormedVS.norm (Minilib.Functional.NormedVS.sub x z) :=
  Minilib.Functional.closest_point hC hne hmid hcl x

/-- **Riesz 表示定理**（v1.158）。 -/
example {V : Type} [Minilib.Functional.HilbertVS V] (hC : Minilib.Functional.NormedVS.Complete V) {f : V → Minilib.Real}
    {C : Minilib.Real} (hadd : ∀ u v, f (Minilib.Functional.NormedVS.add u v) = f u + f v)
    (hsm : ∀ (c : Minilib.Real) u, f (Minilib.Functional.NormedVS.smul c u) = c * f u)
    (hb : ∀ u, Minilib.LinearOrderedField.abs (f u) ≤ C * Minilib.Functional.NormedVS.norm u) :
    ∃ z, ∀ v, f v = Minilib.Functional.HilbertVS.inner v z :=
  Minilib.Functional.riesz hC hadd hsm hb

/-- **Parseval**（v1.159）。 -/
example {V : Type} [Minilib.Functional.HilbertVS V] (e : Nat → V)
    (horth : ∀ i j, Minilib.Functional.HilbertVS.inner (e i) (e j) = if i = j then 1 else 0) (u : V) :
    Minilib.Functional.NormedVS.Tendsto (Minilib.Functional.psumV (fun i => Minilib.Functional.HilbertVS.inner u (e i)) e) u ↔
      Minilib.Series.HasSum (fun i => Minilib.Functional.HilbertVS.inner u (e i) * Minilib.Functional.HilbertVS.inner u (e i))
        (Minilib.Functional.NormedVS.norm u * Minilib.Functional.NormedVS.norm u) :=
  Minilib.Functional.parseval_iff e horth u

/-- **道路連通 ⇒ 連通**（v1.163）。 -/
example {α : Type} {T : Minilib.TopSp.TopSpace α} {K : Minilib.Set α} (hK : Minilib.TopSp.PathConnected T K) :
    Minilib.TopSp.IsConnected T K :=
  Minilib.TopSp.path_connected_connected hK

/-- **序列緊緻 ⇒ 完全有界**（v1.164）。 -/
example {X : Type} [Minilib.TopSp.MetricSp X] {K : Minilib.Set X} (hK : Minilib.TopSp.MetricSp.SeqCompact K) :
    Minilib.TopSp.MetricSp.TotBdd K :=
  Minilib.TopSp.MetricSp.seqCompact_totBdd hK

/-- **Urysohn 引理**（v1.165）。 -/
example {X : Type} [Minilib.TopSp.MetricSp X] {A B : Minilib.Set X} (hA : ∃ a, a ∈ A) (hB : ∃ b, b ∈ B)
    (hAc : Minilib.TopSp.MetricSp.ClosedM A) (hBc : Minilib.TopSp.MetricSp.ClosedM B) (hdisj : ∀ x, x ∈ A → x ∈ B → False) :
    ∃ f : X → Minilib.Real, Minilib.TopSp.MetricSp.ContM f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ (∀ x, x ∈ A → f x = 0) ∧
      (∀ x, x ∈ B → f x = 1) :=
  Minilib.TopSp.MetricSp.urysohn hA hB hAc hBc hdisj

end Examples.Topology
