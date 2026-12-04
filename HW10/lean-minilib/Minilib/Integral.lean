/-
# Minilib.Integral

Riemann 積分（連續函數）。**本層零公理**。

**分割**以「起點 `a` ＋ 遞增的分割點串列 `ps`」表示，終點是 `lastPt a ps`；
**左端點 Riemann 和** `rsum f a ps = Σ f(xᵢ)(xᵢ₊₁ − xᵢ)`。

- **局部估計**（`rsum_local`）：所有分割點的函數值都在 `c ± ε` 內 ⇒ `|S − c·(b − a)| ≤ ε·(b − a)`。
- **加細估計**（`rsum_refine`）：`zs` 含有細分割 `ps`（每段長 `< δ`）的所有點 ⇒
  `|S(zs) − S(ps)| ≤ ε·(b − a)`（`ε`、`δ` 來自一致連續）。證明時在 `zs` 中找到下一個分割點，
  前段用局部估計、後段歸納。
- **兩個細分割的和很接近**（`rsum_close`）：用 core 的 `mergeSort` 取共同加細，誤差 `≤ 2ε·(b − a)`。
- **積分**（v0.93）`integral f a b`：`n + 1` 等分的 Riemann 和的極限；連續時存在（`R_cauchy`，Cauchy 判準），
  且**任何夠細分割的和都趨近積分**（`integral_approx`）。
- 性質：`∫ c = c(b − a)`、**線性**、**單調**、`m(b − a) ≤ ∫ f ≤ M(b − a)`、**對區間可加**（`integral_add_interval`）。
-/

import Minilib.RealAnalysis
import Minilib.Series

set_option autoImplicit false

namespace Minilib

namespace Integral

open LinearOrderedField Ring CommRing Field Real RealAnalysis

/-! ## 分割與 Riemann 和 -/

/-- 左端點 Riemann 和：從 `a` 出發依序走過 `ps`。 -/
noncomputable def rsum (f : Real → Real) : Real → List Real → Real
  | _, [] => 0
  | a, y :: t => f a * (y - a) + rsum f y t

/-- 分割的終點。 -/
def lastPt : Real → List Real → Real
  | a, [] => a
  | _, y :: t => lastPt y t

/-- 每段長度 `< δ`。 -/
def Fine (δ : Real) : Real → List Real → Prop
  | _, [] => True
  | a, y :: t => y - a < δ ∧ Fine δ y t

theorem lastPt_mem : ∀ (a : Real) (ps : List Real), lastPt a ps ∈ a :: ps
  | _, [] => List.mem_cons_self
  | _, y :: t => List.mem_cons_of_mem _ (lastPt_mem y t)

/-- 遞增分割的每一點都 `≤` 終點。 -/
theorem le_lastPt : ∀ (a : Real) (ps : List Real), List.Pairwise (· ≤ ·) (a :: ps) →
    ∀ p, p ∈ a :: ps → p ≤ lastPt a ps
  | a, [], _, p, hp => by
    rw [List.mem_singleton] at hp; rw [hp]; exact le_refl a
  | a, y :: t, h, p, hp => by
    have h' := List.pairwise_cons.mp h
    show p ≤ lastPt y t
    rcases List.mem_cons.mp hp with e | hp'
    · rw [e]; exact le_trans _ _ _ (h'.1 y List.mem_cons_self)
        (le_lastPt y t h'.2 y List.mem_cons_self)
    · exact le_lastPt y t h'.2 p hp'

theorem lastPt_append (a y : Real) (l₁ l₂ : List Real) :
    lastPt a (l₁ ++ y :: l₂) = lastPt y l₂ := by
  induction l₁ generalizing a with
  | nil => rfl
  | cons z l ih => exact ih z

theorem rsum_append (f : Real → Real) (a y : Real) (l₁ l₂ : List Real) :
    rsum f a (l₁ ++ y :: l₂) = rsum f a (l₁ ++ [y]) + rsum f y l₂ := by
  induction l₁ generalizing a with
  | nil => show f a * (y - a) + rsum f y l₂ = f a * (y - a) + 0 + rsum f y l₂; rw [add_zero]
  | cons z l ih =>
    show f a * (z - a) + rsum f z (l ++ y :: l₂) = f a * (z - a) + rsum f z (l ++ [y]) + _
    rw [ih, add_assoc]

/-- **局部估計**：分割點上 `|f − c| ≤ ε` ⇒ `|S − c·(b − a)| ≤ ε·(b − a)`。 -/
theorem rsum_local (f : Real → Real) (c ε : Real) :
    ∀ (a : Real) (ps : List Real), List.Pairwise (· ≤ ·) (a :: ps) →
    (∀ p, p ∈ a :: ps → abs (f p - c) ≤ ε) →
    abs (rsum f a ps - c * (lastPt a ps - a)) ≤ ε * (lastPt a ps - a)
  | a, [], _, _ => by
    show abs (0 - c * (a - a)) ≤ ε * (a - a)
    rw [sub_self, mul_zero, mul_zero, sub_self, abs_of_nonneg (le_refl 0)]; exact le_refl 0
  | a, y :: t, h, hc => by
    have h' := List.pairwise_cons.mp h
    have ih := rsum_local f c ε y t h'.2 (fun p hp => hc p (List.mem_cons_of_mem _ hp))
    have hya : 0 ≤ y - a := sub_nonneg (h'.1 y List.mem_cons_self)
    show abs (f a * (y - a) + rsum f y t - c * (lastPt y t - a)) ≤ ε * (lastPt y t - a)
    have e : f a * (y - a) + rsum f y t - c * (lastPt y t - a)
        = (f a - c) * (y - a) + (rsum f y t - c * (lastPt y t - y)) := by
      grind
    have e2 : ε * (lastPt y t - a) = ε * (y - a) + ε * (lastPt y t - y) := by
      grind
    rw [e, e2]
    refine le_trans _ _ _ (abs_triangle _ _) (add_le_add ?_ ih)
    rw [abs_mul, abs_of_nonneg hya]
    exact mul_le_mul_right (hc a List.mem_cons_self) hya

/-- **加細估計**：`f` 在 `[lo, hi]` 上「距離 `< δ` ⇒ 函數值差 `≤ ε`」，`ps` 每段 `< δ`，
    遞增串列 `zs` 含 `ps` 的所有點、終點相同 ⇒ `|S(zs) − S(ps)| ≤ ε·(b − a)`。 -/
theorem rsum_refine {f : Real → Real} {lo hi ε δ : Real} (hε : 0 ≤ ε)
    (hu : ∀ p q, lo ≤ p → p ≤ hi → lo ≤ q → q ≤ hi → abs (p - q) < δ → abs (f p - f q) ≤ ε) :
    ∀ (ps : List Real) (a : Real) (zs : List Real),
    List.Pairwise (· ≤ ·) (a :: ps) → List.Pairwise (· ≤ ·) (a :: zs) → Fine δ a ps →
    (∀ p, p ∈ ps → p ∈ a :: zs) → lastPt a zs = lastPt a ps →
    (∀ p, p ∈ a :: zs → lo ≤ p ∧ p ≤ hi) →
    abs (rsum f a zs - rsum f a ps) ≤ ε * (lastPt a ps - a)
  | [], a, zs, _, hz, _, _, hlast, _ => by
    -- 終點就是 `a`：`zs` 的點全等於 `a`，Riemann 和為 0
    have hlast' : lastPt a zs = a := hlast
    have hall : ∀ p, p ∈ a :: zs → abs (f p - f a) ≤ ε := fun p hp => by
      have h1 := le_lastPt a zs hz p hp
      rw [hlast'] at h1
      have h2 : a ≤ p := by
        rcases List.mem_cons.mp hp with e | hp'
        · rw [e]; exact le_refl a
        · exact (List.pairwise_cons.mp hz).1 p hp'
      rw [le_antisymm _ _ h1 h2, sub_self, abs_of_nonneg (le_refl 0)]; exact hε
    have h := rsum_local f (f a) ε a zs hz hall
    rw [hlast', sub_self, mul_zero, mul_zero] at h
    show abs (rsum f a zs - 0) ≤ ε * (a - a)
    rw [sub_self a, mul_zero]; exact h
  | x₁ :: rest, a, zs, hps, hz, hfine, hmem, hlast, hbd => by
    have hps' := List.pairwise_cons.mp hps
    have hax : a ≤ x₁ := hps'.1 x₁ List.mem_cons_self
    have hfine' : x₁ - a < δ ∧ Fine δ x₁ rest := hfine
    obtain ⟨pre, post, hsplit⟩ := List.append_of_mem (hmem x₁ List.mem_cons_self)
    have hrestmem : ∀ p, p ∈ rest → p ∈ a :: zs := fun p hp => hmem p (List.mem_cons_of_mem _ hp)
    show abs (rsum f a zs - (f a * (x₁ - a) + rsum f x₁ rest)) ≤ ε * (lastPt x₁ rest - a)
    cases pre with
    | nil =>
      -- `x₁ = a`，`zs = post`
      simp only [List.nil_append, List.cons.injEq] at hsplit
      obtain ⟨hxa, hzs⟩ := hsplit
      subst hzs
      subst hxa
      rw [sub_self, mul_zero, zero_add]
      exact rsum_refine hε hu rest _ zs hps'.2 hz hfine'.2 hrestmem hlast hbd
    | cons a' pre' =>
      simp only [List.cons_append, List.cons.injEq] at hsplit
      obtain ⟨_, hzs⟩ := hsplit
      subst hzs
      have hz' := List.pairwise_cons.mp hz
      have hsplitP := List.pairwise_append.mp hz'.2
      have hpost : List.Pairwise (· ≤ ·) (x₁ :: post) := hsplitP.2.1
      -- 前段 `a :: pre' ++ [x₁]` 的點都在 `[a, x₁]` 內
      have hle1 : ∀ p, p ∈ pre' → p ≤ x₁ := fun p hp => hsplitP.2.2 p hp x₁ List.mem_cons_self
      have hchunkP : List.Pairwise (· ≤ ·) (a :: (pre' ++ [x₁])) := by
        refine List.pairwise_cons.mpr ⟨fun p hp => hz'.1 p (by
          rcases List.mem_append.mp hp with h | h
          · exact List.mem_append_left _ h
          · rw [List.mem_singleton] at h; rw [h]; exact List.mem_append_right _ List.mem_cons_self),
          List.pairwise_append.mpr ⟨hsplitP.1, List.pairwise_singleton _ _, fun p hp q hq => by
            rw [List.mem_singleton] at hq; rw [hq]; exact hle1 p hp⟩⟩
      have hchunk : ∀ p, p ∈ a :: (pre' ++ [x₁]) → abs (f p - f a) ≤ ε := fun p hp => by
        have hpz : p ∈ a :: (pre' ++ x₁ :: post) := by
          rcases List.mem_cons.mp hp with e | hp'
          · rw [e]; exact List.mem_cons_self
          · rcases List.mem_append.mp hp' with h | h
            · exact List.mem_cons_of_mem _ (List.mem_append_left _ h)
            · rw [List.mem_singleton] at h; rw [h]
              exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
        have hap : a ≤ p := by
          rcases List.mem_cons.mp hpz with e | h
          · rw [e]; exact le_refl a
          · exact hz'.1 p h
        have hpx : p ≤ x₁ := by
          rcases List.mem_cons.mp hp with e | hp'
          · rw [e]; exact hax
          · rcases List.mem_append.mp hp' with h | h
            · exact hle1 p h
            · rw [List.mem_singleton] at h; rw [h]; exact le_refl x₁
        refine hu p a (hbd p hpz).1 (hbd p hpz).2 (hbd a List.mem_cons_self).1
          (hbd a List.mem_cons_self).2 ?_
        rw [abs_of_nonneg (sub_nonneg hap)]
        exact lt_of_le_of_lt (add_le_add_right hpx (-a)) hfine'.1
      have hloc := rsum_local f (f a) ε a (pre' ++ [x₁]) hchunkP hchunk
      rw [show lastPt a (pre' ++ [x₁]) = x₁ from lastPt_append a x₁ pre' []] at hloc
      -- 後段歸納
      have hmem2 : ∀ p, p ∈ rest → p ∈ x₁ :: post := fun p hp => by
        have hp1 := hrestmem p hp
        have hxp : x₁ ≤ p := (List.pairwise_cons.mp hps'.2).1 p hp
        rcases List.mem_cons.mp hp1 with e | h
        · rw [e] at hxp ⊢; rw [le_antisymm _ _ hax hxp]; exact List.mem_cons_self
        · rcases List.mem_append.mp h with h | h
          · rw [le_antisymm _ _ (hle1 p h) hxp]; exact List.mem_cons_self
          · exact h
      have hlast2 : lastPt x₁ post = lastPt x₁ rest := by
        have := hlast; rw [lastPt_append] at this; exact this
      have hbd2 : ∀ p, p ∈ x₁ :: post → lo ≤ p ∧ p ≤ hi := fun p hp =>
        hbd p (List.mem_cons_of_mem _ (List.mem_append_right _ hp))
      have ih := rsum_refine hε hu rest x₁ post hps'.2 hpost hfine'.2 hmem2 hlast2 hbd2
      rw [rsum_append]
      have e : rsum f a (pre' ++ [x₁]) + rsum f x₁ post - (f a * (x₁ - a) + rsum f x₁ rest)
          = (rsum f a (pre' ++ [x₁]) - f a * (x₁ - a)) + (rsum f x₁ post - rsum f x₁ rest) := by
        grind
      have e2 : ε * (lastPt x₁ rest - a) = ε * (x₁ - a) + ε * (lastPt x₁ rest - x₁) := by
        grind
      rw [e, e2]
      exact le_trans _ _ _ (abs_triangle _ _) (add_le_add hloc ih)

open scoped Classical in
/-- **兩個細分割的 Riemann 和很接近**：`ps`、`qs` 都是 `[a, b]` 上每段 `< δ` 的分割 ⇒
    `|S(ps) − S(qs)| ≤ 2ε·(b − a)`。共同加細取 `mergeSort (ps ++ qs)`。 -/
theorem rsum_close {f : Real → Real} {a b ε δ : Real} (hε : 0 ≤ ε)
    (hu : ∀ p q, a ≤ p → p ≤ b → a ≤ q → q ≤ b → abs (p - q) < δ → abs (f p - f q) ≤ ε)
    {ps qs : List Real} (hp : List.Pairwise (· ≤ ·) (a :: ps)) (hq : List.Pairwise (· ≤ ·) (a :: qs))
    (hpf : Fine δ a ps) (hqf : Fine δ a qs) (hpl : lastPt a ps = b) (hql : lastPt a qs = b) :
    abs (rsum f a ps - rsum f a qs) ≤ (ε + ε) * (b - a) := by
  let le : Real → Real → Bool := fun x y => decide (x ≤ y)
  let zs := (ps ++ qs).mergeSort le
  have hmemz : ∀ p, p ∈ zs ↔ p ∈ ps ∨ p ∈ qs := fun p => by
    simp only [zs, List.mem_mergeSort, List.mem_append]
  have hge : ∀ p, p ∈ zs → a ≤ p := fun p hp' => by
    rcases (hmemz p).mp hp' with h | h
    · exact (List.pairwise_cons.mp hp).1 p h
    · exact (List.pairwise_cons.mp hq).1 p h
  have hle : ∀ p, p ∈ zs → p ≤ b := fun p hp' => by
    rcases (hmemz p).mp hp' with h | h
    · rw [← hpl]; exact le_lastPt a ps hp p (List.mem_cons_of_mem _ h)
    · rw [← hql]; exact le_lastPt a qs hq p (List.mem_cons_of_mem _ h)
  have hzsort : List.Pairwise (· ≤ ·) zs := by
    have h := List.pairwise_mergeSort (le := le)
      (fun x y z hxy hyz => by
        simp only [le, decide_eq_true_eq] at hxy hyz ⊢; exact le_trans _ _ _ hxy hyz)
      (fun x y => by
        simp only [le, Bool.or_eq_true, decide_eq_true_eq]; exact le_total x y)
      (ps ++ qs)
    exact h.imp (fun hxy => by simpa [le] using hxy)
  have hz : List.Pairwise (· ≤ ·) (a :: zs) := List.pairwise_cons.mpr ⟨hge, hzsort⟩
  have hab : a ≤ b := by rw [← hpl]; exact le_lastPt a ps hp a List.mem_cons_self
  have hbd : ∀ p, p ∈ a :: zs → a ≤ p ∧ p ≤ b := fun p hp' => by
    rcases List.mem_cons.mp hp' with e | h
    · rw [e]; exact ⟨le_refl a, hab⟩
    · exact ⟨hge p h, hle p h⟩
  have hlastz : lastPt a zs = b := by
    refine le_antisymm _ _ (hbd _ (lastPt_mem a zs)).2 (le_lastPt a zs hz b ?_)
    have hb := lastPt_mem a ps
    rw [hpl] at hb
    rcases List.mem_cons.mp hb with e | h
    · rw [e]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ ((hmemz b).mpr (Or.inl h))
  have h1 := rsum_refine hε hu ps a zs hp hz hpf
    (fun p h => List.mem_cons_of_mem _ ((hmemz p).mpr (Or.inl h))) (by rw [hlastz, hpl]) hbd
  have h2 := rsum_refine hε hu qs a zs hq hz hqf
    (fun p h => List.mem_cons_of_mem _ ((hmemz p).mpr (Or.inr h))) (by rw [hlastz, hql]) hbd
  rw [hpl] at h1
  rw [hql] at h2
  have e : rsum f a ps - rsum f a qs
      = (rsum f a zs - rsum f a qs) + -(rsum f a zs - rsum f a ps) := by
    grind
  rw [e, right_distrib]
  refine le_trans _ _ _ (abs_triangle _ _) ?_
  rw [abs_neg, add_comm (ε * (b - a))]
  exact add_le_add h2 h1

/-! ## Riemann 和的代數性質 -/

theorem rsum_add (f g : Real → Real) : ∀ (a : Real) (ps : List Real),
    rsum (fun x => f x + g x) a ps = rsum f a ps + rsum g a ps
  | _, [] => by show (0 : Real) = 0 + 0; rw [add_zero]
  | a, y :: t => by
    show (f a + g a) * (y - a) + rsum (fun x => f x + g x) y t
      = f a * (y - a) + rsum f y t + (g a * (y - a) + rsum g y t)
    rw [rsum_add f g y t]; grind

theorem rsum_const_mul (c : Real) (f : Real → Real) : ∀ (a : Real) (ps : List Real),
    rsum (fun x => c * f x) a ps = c * rsum f a ps
  | _, [] => by show (0 : Real) = c * 0; rw [mul_zero]
  | a, y :: t => by
    show c * f a * (y - a) + rsum (fun x => c * f x) y t = c * (f a * (y - a) + rsum f y t)
    rw [rsum_const_mul c f y t]; grind

/-- 常函數：`Σ c·Δxᵢ = c·(b − a)`。 -/
theorem rsum_const (c : Real) : ∀ (a : Real) (ps : List Real),
    rsum (fun _ => c) a ps = c * (lastPt a ps - a)
  | a, [] => by show (0 : Real) = c * (a - a); rw [sub_self, mul_zero]
  | a, y :: t => by
    show c * (y - a) + rsum (fun _ => c) y t = c * (lastPt y t - a)
    rw [rsum_const c y t]; grind

/-- 分割點上 `f ≤ g` ⇒ `S(f) ≤ S(g)`。 -/
theorem rsum_mono {f g : Real → Real} : ∀ (a : Real) (ps : List Real),
    List.Pairwise (· ≤ ·) (a :: ps) → (∀ p, p ∈ a :: ps → f p ≤ g p) →
    rsum f a ps ≤ rsum g a ps
  | _, [], _, _ => le_refl _
  | a, y :: t, h, hfg => by
    have h' := List.pairwise_cons.mp h
    refine add_le_add (mul_le_mul_right (hfg a List.mem_cons_self)
      (sub_nonneg (h'.1 y List.mem_cons_self))) ?_
    exact rsum_mono y t h'.2 (fun p hp => hfg p (List.mem_cons_of_mem _ hp))

/-- 接起兩個分割：`S([a, b] ++ [b, c]) = S([a, b]) + S([b, c])`。 -/
theorem rsum_concat (f : Real → Real) : ∀ (a : Real) (ps qs : List Real),
    rsum f a (ps ++ qs) = rsum f a ps + rsum f (lastPt a ps) qs
  | _, [], _ => by show _ = 0 + _; rw [zero_add]; rfl
  | a, y :: t, qs => by
    show f a * (y - a) + rsum f y (t ++ qs) = f a * (y - a) + rsum f y t + _
    rw [rsum_concat f y t qs, add_assoc]; rfl

theorem lastPt_concat : ∀ (a : Real) (ps qs : List Real),
    lastPt a (ps ++ qs) = lastPt (lastPt a ps) qs
  | _, [], _ => rfl
  | _, y :: t, qs => lastPt_concat y t qs

theorem pairwise_concat {a : Real} {ps qs : List Real} (hp : List.Pairwise (· ≤ ·) (a :: ps))
    (hq : List.Pairwise (· ≤ ·) (lastPt a ps :: qs)) : List.Pairwise (· ≤ ·) (a :: (ps ++ qs)) := by
  have hle := le_lastPt a ps hp
  have hq' := List.pairwise_cons.mp hq
  have hmid : ∀ p, p ∈ a :: ps → ∀ q, q ∈ qs → p ≤ q := fun p hp' q hq'' =>
    le_trans _ _ _ (hle p hp') (hq'.1 q hq'')
  rw [← List.cons_append]
  exact List.pairwise_append.mpr ⟨hp, hq'.2, hmid⟩

theorem fine_concat {δ : Real} : ∀ (a : Real) (ps qs : List Real),
    Fine δ a ps → Fine δ (lastPt a ps) qs → Fine δ a (ps ++ qs)
  | _, [], _, _, hq => hq
  | _, y :: t, qs, hp, hq => ⟨hp.1, fine_concat y t qs hp.2 hq⟩

/-! ## 等分分割 -/

/-- 等分點 `a + h, a + 2h, …, a + n·h`。 -/
noncomputable def unifPts (a h : Real) : Nat → List Real
  | 0 => []
  | n + 1 => (a + h) :: unifPts (a + h) h n

theorem unif_lastPt (h : Real) : ∀ (a : Real) (n : Nat), lastPt a (unifPts a h n) = a + natCast n * h
  | a, 0 => by show a = a + natCast 0 * h; rw [show natCast 0 = (0 : Real) from rfl, zero_mul, add_zero]
  | a, n + 1 => by
    show lastPt (a + h) (unifPts (a + h) h n) = a + (natCast n + 1) * h
    rw [unif_lastPt h (a + h) n]; grind

theorem unif_ge {h : Real} (hh : 0 ≤ h) : ∀ (a : Real) (n : Nat) (p : Real),
    p ∈ unifPts a h n → a ≤ p
  | _, 0, _, hp => absurd hp List.not_mem_nil
  | a, n + 1, p, hp => by
    have ha : a ≤ a + h := le_add_of_nonneg_right hh
    rcases List.mem_cons.mp hp with e | hp'
    · rw [e]; exact ha
    · exact le_trans _ _ _ ha (unif_ge hh (a + h) n p hp')

theorem unif_sorted {h : Real} (hh : 0 ≤ h) : ∀ (a : Real) (n : Nat),
    List.Pairwise (· ≤ ·) (a :: unifPts a h n)
  | a, 0 => List.pairwise_singleton _ a
  | a, n + 1 => List.pairwise_cons.mpr ⟨fun p hp => unif_ge hh a (n + 1) p hp, unif_sorted hh (a + h) n⟩

theorem unif_fine {h δ : Real} (hhδ : h < δ) : ∀ (a : Real) (n : Nat), Fine δ a (unifPts a h n)
  | _, 0 => trivial
  | a, n + 1 => ⟨by rw [show a + h - a = h by grind]; exact hhδ, unif_fine hhδ (a + h) n⟩

theorem natCast_succ_pos (n : Nat) : (0 : Real) < natCast n + 1 :=
  lt_of_le_of_lt (natCast_nonneg n) (lt_add_one _)

/-- `[a, b]` 的 `n + 1` 等分：步長 `(b − a)/(n + 1)`。 -/
noncomputable def step (a b : Real) (n : Nat) : Real := (b - a) * inv (natCast n + 1)

noncomputable def unif (a b : Real) (n : Nat) : List Real := unifPts a (step a b n) (n + 1)

theorem step_nonneg {a b : Real} (hab : a ≤ b) (n : Nat) : 0 ≤ step a b n :=
  mul_nonneg (sub_nonneg hab) (le_of_lt (inv_pos (natCast_succ_pos n)))

theorem unif_last (a b : Real) (n : Nat) : lastPt a (unif a b n) = b := by
  unfold unif step
  rw [unif_lastPt, show natCast (n + 1) = natCast n + 1 from rfl, CommRing.mul_comm (b - a),
    ← mul_assoc, Field.mul_inv_cancel _ (Ne.symm (natCast_succ_pos n).right), one_mul]
  grind

theorem unif_sorted' {a b : Real} (hab : a ≤ b) (n : Nat) : List.Pairwise (· ≤ ·) (a :: unif a b n) :=
  unif_sorted (step_nonneg hab n) a (n + 1)

/-- 步長趨近於 0：`∀ δ > 0, ∃ N, ∀ n ≥ N, step < δ`。 -/
theorem step_small (a b : Real) {δ : Real} (hδ : 0 < δ) : ∃ N, ∀ n, N ≤ n → abs (step a b n) < δ := by
  obtain ⟨N, hN⟩ := seq_const_mul (b - a) seq_inv_nat δ hδ
  refine ⟨N, fun n hn => ?_⟩
  have := hN n hn
  rwa [mul_zero, sub_zero] at this

/-! ## 積分的定義 -/

/-- 等分 Riemann 和。 -/
noncomputable def R (f : Real → Real) (a b : Real) (n : Nat) : Real := rsum f a (unif a b n)

open scoped Classical in
/-- **Riemann 積分** `∫ₐᵇ f`：等分 Riemann 和的極限（連續時存在，見 `R_tendsTo`）。 -/
noncomputable def integral (f : Real → Real) (a b : Real) : Real :=
  if h : ∃ L, SeqTendsTo (R f a b) L then Classical.choose h else 0

/-- 一致連續 ⇒ 給定 `ε`，有 `δ` 使「每段 `< δ` 的分割」的和兩兩相差 `≤ 2ε(b − a)`。 -/
theorem close_of_cont {f : Real → Real} {a b : Real} (hab : a ≤ b) (hf : ContinuousOn f a b)
    {ε : Real} (hε : 0 < ε) : ∃ δ, 0 < δ ∧ ∀ ps qs : List Real,
    List.Pairwise (· ≤ ·) (a :: ps) → List.Pairwise (· ≤ ·) (a :: qs) →
    Fine δ a ps → Fine δ a qs → lastPt a ps = b → lastPt a qs = b →
    abs (rsum f a ps - rsum f a qs) ≤ (ε + ε) * (b - a) := by
  obtain ⟨δ, hδ, hu⟩ := heine_cantor hab hf ε hε
  exact ⟨δ, hδ, fun ps qs hp hq hpf hqf hpl hql =>
    rsum_close (le_of_lt hε) (fun p q h1 h2 h3 h4 h5 => le_of_lt (hu p q h1 h2 h3 h4 h5))
      hp hq hpf hqf hpl hql⟩

/-- `|x| ≤ ε·K` 對所有 `ε > 0` 成立 ⇒ `x = 0`。 -/
theorem eq_zero_of_abs_le {x K : Real} (hK : 0 ≤ K) (h : ∀ ε, 0 < ε → abs x ≤ ε * K) : x = 0 := by
  refine by_contra fun hx => ?_
  have hpos := abs_pos_of_ne hx
  have hK1 : 0 < K + 1 := lt_of_le_of_lt hK (lt_add_one K)
  have hε : 0 < abs x * inv (K + 1) := mul_pos hpos (inv_pos hK1)
  have h1 := h _ hε
  have h2 : abs x * inv (K + 1) * K < abs x * inv (K + 1) * (K + 1) := mul_lt_mul_left (lt_add_one K) hε
  rw [mul_assoc (abs x) (inv (K + 1)) (K + 1), Field.inv_mul_cancel _ (Ne.symm hK1.right),
    mul_one] at h2
  exact lt_irrefl _ (lt_of_le_of_lt h1 h2)

/-- **連續 ⇒ 等分 Riemann 和收斂**（Cauchy 判準）。 -/
theorem R_cauchy {f : Real → Real} {a b : Real} (hab : a ≤ b) (hf : ContinuousOn f a b) :
    ∃ L, SeqTendsTo (R f a b) L := by
  apply tendsTo_of_cauchy
  intro ε hε
  -- 取 `ε₀` 使 `2ε₀(b − a) < ε`
  have hK : 0 < (b - a + 1) + (b - a + 1) :=
    add_pos (lt_of_le_of_lt (sub_nonneg hab) (lt_add_one _)) (lt_of_le_of_lt (sub_nonneg hab) (lt_add_one _))
  let ε₀ := ε * inv ((b - a + 1) + (b - a + 1))
  have hε₀ : 0 < ε₀ := mul_pos hε (inv_pos hK)
  obtain ⟨δ, hδ, hclose⟩ := close_of_cont hab hf hε₀
  obtain ⟨N, hN⟩ := step_small a b hδ
  refine ⟨N, fun m n hm hn => lt_of_le_of_lt (hclose _ _ (unif_sorted' hab m) (unif_sorted' hab n)
    (unif_fine (lt_of_le_of_lt (le_abs_self _) (hN m hm)) a (m + 1))
    (unif_fine (lt_of_le_of_lt (le_abs_self _) (hN n hn)) a (n + 1))
    (unif_last a b m) (unif_last a b n)) ?_⟩
  -- `(ε₀ + ε₀)(b − a) < ε₀·((b − a + 1) + (b − a + 1)) = ε`
  have e : (ε₀ + ε₀) * (b - a) < ε₀ * ((b - a + 1) + (b - a + 1)) := by
    rw [right_distrib, left_distrib]
    exact add_lt_add_of_lt_of_le (mul_lt_mul_left (lt_add_one _) hε₀)
      (mul_le_mul_left (le_of_lt (lt_add_one _)) ε₀ (le_of_lt hε₀))
  refine lt_of_lt_of_le e (le_of_eq ?_)
  show ε * inv _ * _ = ε
  rw [mul_assoc, Field.inv_mul_cancel _ (Ne.symm hK.right), mul_one]

/-- 連續 ⇒ 等分 Riemann 和收斂到積分。 -/
theorem R_tendsTo {f : Real → Real} {a b : Real} (hab : a ≤ b) (hf : ContinuousOn f a b) :
    SeqTendsTo (R f a b) (integral f a b) := by
  have h := R_cauchy hab hf
  unfold integral
  simp only [h, ↓reduceDIte]
  exact Classical.choose_spec h

/-- 等分 Riemann 和收斂到 `L` ⇒ 積分就是 `L`。 -/
theorem integral_eq_of_tendsTo {f : Real → Real} {a b L : Real} (h : SeqTendsTo (R f a b) L) :
    integral f a b = L := by
  have hex : ∃ L, SeqTendsTo (R f a b) L := ⟨L, h⟩
  unfold integral
  simp only [hex, ↓reduceDIte]
  exact seq_unique (Classical.choose_spec hex) h

/-- 平移 `N` 項：`uₙ → L` ⇒ `uₙ₊N → L`。 -/
theorem seq_shift' (N : Nat) {u : Nat → Real} {L : Real} (hu : SeqTendsTo u L) :
    SeqTendsTo (fun n => u (n + N)) L := fun ε hε => by
  obtain ⟨M, hM⟩ := hu ε hε
  exact ⟨M, fun n hn => hM (n + N) (by omega)⟩

/-- 數列每項 `|uₙ| ≤ K` 且 `uₙ → L` ⇒ `|L| ≤ K`。 -/
theorem abs_le_of_tendsTo {u : Nat → Real} {L K : Real} (hu : SeqTendsTo u L)
    (h : ∀ n, abs (u n) ≤ K) : abs L ≤ K := by
  have hle := Series.lim_le_of_le (fun n => le_trans _ _ _ (le_abs_self _) (h n)) hu
  have hge := Series.lim_le_of_le (fun n => le_trans _ _ _ (neg_le_abs_self _) (h n)) (seq_neg hu)
  refine abs_le.mpr ⟨?_, hle⟩
  have := neg_le_neg hge; rwa [neg_neg] at this

/-- 等分分割的點都在 `[a, b]` 內。 -/
theorem unif_bounds {a b : Real} (hab : a ≤ b) (n : Nat) (p : Real) (hp : p ∈ a :: unif a b n) :
    a ≤ p ∧ p ≤ b := by
  refine ⟨?_, ?_⟩
  · rcases List.mem_cons.mp hp with e | h
    · rw [e]; exact le_refl a
    · exact (List.pairwise_cons.mp (unif_sorted' hab n)).1 p h
  · rw [← unif_last a b n]; exact le_lastPt a _ (unif_sorted' hab n) p hp

/-- **任何夠細的分割，其 Riemann 和都接近積分**。 -/
theorem integral_approx {f : Real → Real} {a b : Real} (hab : a ≤ b) (hf : ContinuousOn f a b)
    {ε : Real} (hε : 0 < ε) : ∃ δ, 0 < δ ∧ ∀ ps : List Real,
    List.Pairwise (· ≤ ·) (a :: ps) → Fine δ a ps → lastPt a ps = b →
    abs (rsum f a ps - integral f a b) ≤ (ε + ε) * (b - a) := by
  obtain ⟨δ, hδ, hclose⟩ := close_of_cont hab hf hε
  obtain ⟨N, hN⟩ := step_small a b hδ
  refine ⟨δ, hδ, fun ps hp hpf hpl => ?_⟩
  have hlim := seq_add (seq_const (rsum f a ps)) (seq_neg (seq_shift' N (R_tendsTo hab hf)))
  refine abs_le_of_tendsTo hlim (fun n => ?_)
  exact hclose ps _ hp (unif_sorted' hab (n + N)) hpf
    (unif_fine (lt_of_le_of_lt (le_abs_self _) (hN (n + N) (Nat.le_add_left N n))) a _) hpl
    (unif_last a b _)

/-! ## 積分的性質 -/

/-- **常數的積分** `∫ₐᵇ c = c·(b − a)`。 -/
theorem integral_const (c a b : Real) : integral (fun _ => c) a b = c * (b - a) := by
  apply integral_eq_of_tendsTo
  have e : R (fun _ => c) a b = fun _ => c * (b - a) := by
    funext n; unfold R; rw [rsum_const, unif_last]
  rw [e]; exact seq_const _

/-- **線性**：`∫ (f + g) = ∫ f + ∫ g`。 -/
theorem integral_add {f g : Real → Real} {a b : Real} (hab : a ≤ b) (hf : ContinuousOn f a b)
    (hg : ContinuousOn g a b) :
    integral (fun x => f x + g x) a b = integral f a b + integral g a b := by
  apply integral_eq_of_tendsTo
  have e : R (fun x => f x + g x) a b = fun n => R f a b n + R g a b n := by
    funext n; exact rsum_add f g a _
  rw [e]; exact seq_add (R_tendsTo hab hf) (R_tendsTo hab hg)

/-- **線性**：`∫ c·f = c·∫ f`。 -/
theorem integral_const_mul (c : Real) {f : Real → Real} {a b : Real} (hab : a ≤ b)
    (hf : ContinuousOn f a b) : integral (fun x => c * f x) a b = c * integral f a b := by
  apply integral_eq_of_tendsTo
  have e : R (fun x => c * f x) a b = fun n => c * R f a b n := by
    funext n; exact rsum_const_mul c f a _
  rw [e]; exact seq_const_mul c (R_tendsTo hab hf)

/-- **單調**：`[a, b]` 上 `f ≤ g` ⇒ `∫ f ≤ ∫ g`。 -/
theorem integral_mono {f g : Real → Real} {a b : Real} (hab : a ≤ b) (hf : ContinuousOn f a b)
    (hg : ContinuousOn g a b) (hfg : ∀ x, a ≤ x → x ≤ b → f x ≤ g x) :
    integral f a b ≤ integral g a b := by
  have hlim := seq_add (R_tendsTo hab hf) (seq_neg (R_tendsTo hab hg))
  have hn : ∀ n, R f a b n + -R g a b n ≤ 0 := fun n => by
    have hm := rsum_mono a _ (unif_sorted' hab n)
      (fun p hp => hfg p (unif_bounds hab n p hp).1 (unif_bounds hab n p hp).2)
    have := add_le_add_right hm (-R g a b n)
    exact le_trans _ _ _ this (le_of_eq (add_right_neg (R g a b n)))
  have h := Series.lim_le_of_le hn hlim
  have := add_le_add_right h (integral g a b)
  rwa [zero_add, add_assoc, add_left_neg, add_zero] at this

/-- 估計：`[a, b]` 上 `m ≤ f ≤ M` ⇒ `m(b − a) ≤ ∫ f ≤ M(b − a)`。 -/
theorem integral_bounds {f : Real → Real} {a b m M : Real} (hab : a ≤ b) (hf : ContinuousOn f a b)
    (hm : ∀ x, a ≤ x → x ≤ b → m ≤ f x) (hM : ∀ x, a ≤ x → x ≤ b → f x ≤ M) :
    m * (b - a) ≤ integral f a b ∧ integral f a b ≤ M * (b - a) := by
  have hc : ∀ c : Real, ContinuousOn (fun _ => c) a b := fun c x _ _ => continuousAt_const c x
  refine ⟨?_, ?_⟩
  · rw [← integral_const m a b]; exact integral_mono hab (hc m) hf hm
  · rw [← integral_const M a b]; exact integral_mono hab hf (hc M) hM

/-- **對區間可加**：`∫ₐᶜ f = ∫ₐᵇ f + ∫ᵦᶜ f`（`a ≤ b ≤ c`）。
    `[a, b]` 與 `[b, c]` 的等分分割接起來是 `[a, c]` 的細分割，用 `integral_approx`。 -/
theorem integral_add_interval {f : Real → Real} {a b c : Real} (hab : a ≤ b) (hbc : b ≤ c)
    (hf : ContinuousOn f a c) : integral f a c = integral f a b + integral f b c := by
  have hac := le_trans _ _ _ hab hbc
  have hf1 : ContinuousOn f a b := fun x h1 h2 => hf x h1 (le_trans _ _ _ h2 hbc)
  have hf2 : ContinuousOn f b c := fun x h1 h2 => hf x (le_trans _ _ _ hab h1) h2
  have hK : 0 ≤ (c - a) + (c - a) := add_nonneg (sub_nonneg hac) (sub_nonneg hac)
  have key := eq_zero_of_abs_le hK (fun ε hε => by
    obtain ⟨δ, hδ, happ⟩ := integral_approx hac hf hε
    obtain ⟨N₁, hN₁⟩ := step_small a b hδ
    obtain ⟨N₂, hN₂⟩ := step_small b c hδ
    have hlim := seq_add (seq_add (seq_shift' (N₁ + N₂) (R_tendsTo hab hf1))
      (seq_shift' (N₁ + N₂) (R_tendsTo hbc hf2))) (seq_neg (seq_const (integral f a c)))
    refine le_trans _ _ _ (abs_le_of_tendsTo hlim (fun n => ?_)) (le_of_eq
      (show (ε + ε) * (c - a) = ε * ((c - a) + (c - a)) by rw [right_distrib, left_distrib]))
    have hp := unif_sorted' hab (n + (N₁ + N₂))
    have hq := unif_sorted' hbc (n + (N₁ + N₂))
    have hla := unif_last a b (n + (N₁ + N₂))
    have h := happ (unif a b (n + (N₁ + N₂)) ++ unif b c (n + (N₁ + N₂)))
      (pairwise_concat hp (by rw [hla]; exact hq))
      (fine_concat a _ _ (unif_fine (lt_of_le_of_lt (le_abs_self _) (hN₁ _ (by omega))) a _)
        (by rw [hla]; exact unif_fine (lt_of_le_of_lt (le_abs_self _) (hN₂ _ (by omega))) b _))
      (by rw [lastPt_concat, hla, unif_last])
    rw [rsum_concat, hla] at h
    exact h)
  have := congrArg (· + integral f a c) key
  rw [zero_add] at this
  rw [← this]; grind

end Integral

end Minilib
