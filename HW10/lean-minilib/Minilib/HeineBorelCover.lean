/-
# Minilib.HeineBorelCover

**Heine–Borel（開覆蓋版）**：`[p, q]` 被可數個開區間 `(aₙ, bₙ)` 覆蓋 ⇒ 前 `N` 個就夠。
**本層零公理**（用到完備性：Bolzano–Weierstrass），依賴 `Sequence`。

反證：若對每個 `N` 都有 `x_N ∈ [p, q]` 不在前 `N` 個區間內，取聚點 `L ∈ [p, q]`；`L ∈ (a_k, b_k)`，
而 `x_n` 對無限多個 `n > k` 靠近 `L`，於是落在 `(a_k, b_k)` 中，矛盾。
-/

import Minilib.Sequence

set_option autoImplicit false

namespace Minilib

namespace RealAnalysis

open LinearOrderedField Ring CommRing Field Real

/-- **Heine–Borel（開覆蓋版）**。 -/
theorem finite_subcover {p q : Real} {a b : Nat → Real}
    (h : ∀ x, p ≤ x → x ≤ q → ∃ n, a n < x ∧ x < b n) :
    ∃ N, ∀ x, p ≤ x → x ≤ q → ∃ n, n < N ∧ a n < x ∧ x < b n := by
  refine Classical.byContradiction fun hno => ?_
  have hx : ∀ N, ∃ x, (p ≤ x ∧ x ≤ q) ∧ ∀ n, n < N → ¬ (a n < x ∧ x < b n) := fun N =>
    Classical.byContradiction fun hN => hno ⟨N, fun x h1 h2 => Classical.byContradiction fun hx' =>
      hN ⟨x, ⟨h1, h2⟩, fun n hn hin => hx' ⟨n, hn, hin⟩⟩⟩
  obtain ⟨u, hu⟩ := Classical.axiomOfChoice hx
  have hB : ∀ n, abs (u n) ≤ abs p + abs q := fun n => by
    have := (hu n).1; grind [LinearOrderedField.abs]
  obtain ⟨L, hL⟩ := bolzano_weierstrass hB
  -- `L ∈ [p, q]`
  have hLp : p ≤ L := Classical.byContradiction fun hc => by
    obtain ⟨n, _, hn⟩ := hL (p - L) (by grind) 0
    have := (hu n).1; grind [LinearOrderedField.abs]
  have hLq : L ≤ q := Classical.byContradiction fun hc => by
    obtain ⟨n, _, hn⟩ := hL (L - q) (by grind) 0
    have := (hu n).1; grind [LinearOrderedField.abs]
  obtain ⟨k, hk1, hk2⟩ := h L hLp hLq
  -- `ε = min(L − aₖ, bₖ − L)`
  obtain ⟨ε, hε, he1, he2⟩ : ∃ ε : Real, 0 < ε ∧ ε ≤ L - a k ∧ ε ≤ b k - L := by
    rcases le_total (L - a k) (b k - L) with h' | h'
    · exact ⟨L - a k, by grind, le_refl _, h'⟩
    · exact ⟨b k - L, by grind, h', le_refl _⟩
  obtain ⟨n, hn, hnL⟩ := hL ε hε (k + 1)
  exact (hu n).2 k (by omega) ⟨by grind [LinearOrderedField.abs], by grind [LinearOrderedField.abs]⟩

end RealAnalysis

end Minilib
