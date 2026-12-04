/-
  第 13 週習題：用 AI 和 minilib 學習 Lean 4 數學證明
  本檔案包含：
  一、命題邏輯證明（對應 Logic.html，共 6 題）
  二、自然數歸納法與基礎代數證明（共 4 題）
  全部皆為 Lean 4 原生語法，無使用任何 sorry。
-/

-- ==========================================
-- 一、命題邏輯證明 (Propositional Logic)
-- ==========================================

-- 1. 三段論 (Syllogism)：若 P → Q 且 Q → R，則 P → R
theorem syllogism (P Q R : Prop) (hpq : P → Q) (hqr : Q → R) : P → R := by
  intro hp        -- 假設 P 成立，命名為 hp
  apply hqr       -- 目標是 R，利用 Q → R 倒推，目標改為證 Q
  apply hpq       -- 目標是 Q，利用 P → Q 倒推，目標改為證 P
  exact hp        -- 目標 P 與已知條件 hp 一致，證明完成

-- 2. 且的交換律 (And Commutativity)：P ∧ Q → Q ∧ P
theorem and_comm_proof (P Q : Prop) : P ∧ Q → Q ∧ P := by
  intro h         -- 假設 h : P ∧ Q
  cases h with    -- 將「且」條件拆開成兩個獨立條件 hp 與 hq
  | intro hp hq =>
    constructor   -- 將目標 Q ∧ P 拆成兩個子目標：先證 Q，再證 P
    · exact hq    -- 證明 Q
    · exact hp    -- 證明 P

-- 3. 或的交換律 (Or Commutativity)：P ∨ Q → Q ∨ P
theorem or_comm_proof (P Q : Prop) : P ∨ Q → Q ∨ P := by
  intro h         -- 假設 h : P ∨ Q
  cases h with    -- 分情況討論：P 成立，或 Q 成立
  | inl hp =>
    exact Or.inr hp  -- 若 P 成立，則 Q ∨ P 的右半邊成立
  | inr hq =>
    exact Or.inl hq  -- 若 Q 成立，則 Q ∨ P 的左半邊成立

-- 4. 逆否命題 (Contrapositive)：(P → Q) → (¬Q → ¬P)
theorem contrapositive (P Q : Prop) : (P → Q) → (¬Q → ¬P) := by
  intro hpq hnq hp   -- 依序引入 P → Q、¬Q（即 Q → False）與 P
  exact hnq (hpq hp) -- 由 P 與 P → Q 推出 Q，再套進 ¬Q 導出矛盾 (False)

-- 5. 雙條件對稱性 (Iff Symmetry)：(P ↔ Q) → (Q ↔ P)
theorem iff_symm_proof (P Q : Prop) : (P ↔ Q) → (Q ↔ P) := by
  intro h         -- 假設 h : P ↔ Q
  constructor     -- 將目標 Q ↔ P 拆成 Q → P 與 P → Q
  · exact h.mpr   -- h.mpr 即為 Q → P
  · exact h.mp    -- h.mp 即為 P → Q

-- 6. 笛摩根定律 (De Morgan's Law)：¬(P ∨ Q) ↔ ¬P ∧ ¬Q
theorem de_morgan_or (P Q : Prop) : ¬(P ∨ Q) ↔ ¬P ∧ ¬Q := by
  constructor
  · -- 正向證明：¬(P ∨ Q) → ¬P ∧ ¬Q
    intro h
    constructor
    · intro hp
      exact h (Or.inl hp) -- 若 P 成立則 P ∨ Q 成立，與 h 矛盾
    · intro hq
      exact h (Or.inr hq) -- 若 Q 成立則 P ∨ Q 成立，與 h 矛盾
  · -- 反向證明：¬P ∧ ¬Q → ¬(P ∨ Q)
    intro ⟨hnp, hnq⟩ hpq  -- 直接解構 ¬P ∧ ¬Q，並假設 P ∨ Q 成立
    cases hpq with
    | inl hp => exact hnp hp -- P 與 ¬P 矛盾
    | inr hq => exact hnq hq -- Q 與 ¬Q 矛盾


-- ==========================================
-- 二、自然數歸納法與代數證明 (Natural Numbers)
-- ==========================================

-- 7. 左加法單位元：0 + n = n
theorem my_zero_add (n : Nat) : 0 + n = n := by
  induction n with
  | zero =>
    rfl -- 基底情況：0 + 0 = 0，定義上相等
  | succ k ih =>
    -- 歸納步驟：假設 ih : 0 + k = k，要證 0 + (k + 1) = k + 1
    rw [Nat.add_succ, ih]

-- 8. 自然數加法結合律：(a + b) + c = a + (b + c)
theorem my_add_assoc (a b c : Nat) : (a + b) + c = a + (b + c) := by
  induction c with
  | zero =>
    rfl -- 基底情況：(a + b) + 0 = a + (b + 0)
  | succ k ih =>
    -- 利用 Nat.add_succ 把 succ 往外提，再套用歸納假設 ih
    rw [Nat.add_succ, Nat.add_succ, Nat.add_succ, ih]

-- 9. 自然數加法交換律：a + b = b + a
theorem my_add_comm (a b : Nat) : a + b = b + a := by
  induction b with
  | zero =>
    -- 基底情況：a + 0 = 0 + a，套用右單位元與前面證好的左單位元
    rw [Nat.add_zero, my_zero_add]
  | succ k ih =>
    -- 歸納步驟：a + (k + 1) = (k + 1) + a
    rw [Nat.add_succ, ih, Nat.succ_add]

-- 10. 零乘以任何數為零：0 * n = 0
theorem my_zero_mul (n : Nat) : 0 * n = 0 := by
  induction n with
  | zero =>
    rfl -- 基底情況：0 * 0 = 0
  | succ k ih =>
    -- 0 * (k + 1) = 0 * k + 0 = 0 + 0 = 0
    rw [Nat.mul_succ, ih, Nat.add_zero]
