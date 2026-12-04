/-
# Examples.Sqrt

平方根、不等式、數論的範例（同時是迴歸測試：編譯通過即所有範例成立）。
-/

import Minilib

set_option autoImplicit false

/-! ## 8. 平方根與距離（`Minilib.Sqrt`） -/

namespace Examples.Sqrt

open Minilib Real

/-- 平方根：`√a · √a = a`，且非負平方根唯一。 -/
example (a : Minilib.Real) (ha : 0 ≤ a) : sqrt a * sqrt a = a := mul_self_sqrt ha
example : sqrt 2 * sqrt 2 = 2 := mul_self_sqrt_two

/-- `√(ab) = √a √b`。 -/
example (a b : Minilib.Real) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    sqrt (a * b) = sqrt a * sqrt b := sqrt_mul ha hb

/-- Cauchy–Schwarz（二維）。 -/
example (a b c d : Minilib.Real) :
    a * c + b * d ≤ sqrt (a * a + b * b) * sqrt (c * c + d * d) := cauchy_schwarz a b c d

/-- 平面距離的三角不等式。 -/
example (p q r : Point) : Point.dist p r ≤ Point.dist p q + Point.dist q r :=
  Point.dist_triangle p q r

/-- **二次方程求根公式**。 -/
example (a b c x : Minilib.Real) (ha : a ≠ 0) (hD : 0 ≤ b * b - 4 * a * c) :
    a * x * x + b * x + c = 0 ↔
      x = (-b + sqrt (b * b - 4 * a * c)) / (2 * a) ∨
      x = (-b - sqrt (b * b - 4 * a * c)) / (2 * a) := quadratic_formula ha hD

/-- **√2 是無理數**；**算幾不等式**。 -/
example (p q : Nat) (hq : q ≠ 0) : natCast p * Field.inv (natCast q) ≠ sqrt 2 :=
  sqrt_two_irrational p q hq
example (a b : Minilib.Real) (ha : 0 ≤ a) (hb : 0 ≤ b) : 2 * sqrt (a * b) ≤ a + b := am_gm ha hb

/-- 算術核心：`p² = 2q²` 沒有正整數解。 -/
example (p q : Nat) (hq : q ≠ 0) : p * p ≠ 2 * q * q := NumberTheory.no_sqrt_two p q hq

/-- **Euclid 引理**；**對每個質數 `p`，√p 是無理數**。 -/
example (p a b : Nat) (hp : NumberTheory.Prime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b :=
  NumberTheory.euclid_lemma hp h
example (p x y : Nat) (hp : NumberTheory.Prime p) (hy : y ≠ 0) :
    natCast x * Field.inv (natCast y) ≠ sqrt (natCast p) := sqrt_prime_irrational hp x y hy

/-- **費馬小定理**：`p ∣ aᵖ − a`；以及 `p ∣ C(p, k)`（`0 < k < p`）。 -/
example (p a : Nat) (hp : NumberTheory.Prime p) : (p : Int) ∣ (a : Int) ^ p - a :=
  NumberTheory.fermat_little hp a
example : (7 : Int) ∣ (3 : Int) ^ 7 - 3 := by decide

/-- **Wilson 定理**：`(p − 1)! ≡ −1 (mod p)`；例：`6! + 1 = 721 = 7 · 103`。 -/
example (p : Nat) (hp : NumberTheory.Prime p) : (NumberTheory.fact (p - 1) + 1) % p = 0 :=
  NumberTheory.wilson hp
example : (NumberTheory.fact 6 + 1) % 7 = 0 := by decide

/-- **Euler 定理**（v1.10）：`gcd(a, n) = 1` ⇒ `a^φ(n) ≡ 1 (mod n)`；例：`φ(10) = 4`、`3⁴ = 81 ≡ 1 (mod 10)`。 -/
example (a n : Nat) (h : Nat.gcd a n = 1) : (n : Int) ∣ (a : Int) ^ NumberTheory.totient n - 1 :=
  NumberTheory.euler h
example : NumberTheory.totient 10 = 4 := by decide

/-- **Fermat 二平方和定理**（v1.25）：`p ≡ 1 (mod 4)` 質數 ⇒ `p = a² + b²`；例：`13 = 2² + 3²`。 -/
example (p : Nat) (hp : NumberTheory.Prime p) (h : p % 4 = 1) : ∃ a b : Nat, a * a + b * b = p :=
  NumberTheory.two_squares hp h
example : 2 * 2 + 3 * 3 = 13 := by decide
example (p : Nat) (hp : NumberTheory.Prime p) : NumberTheory.totient p = p - 1 :=
  NumberTheory.totient_prime hp

/-- **Bézout 恆等式**；**中國剩餘定理**。 -/
example (a b : Nat) : ∃ x y : Int, x * a + y * b = (Nat.gcd a b : Int) := NumberTheory.bezout a b
example (m n : Nat) (h : Nat.gcd m n = 1) (a b : Int) :
    ∃ x : Int, (m : Int) ∣ x - a ∧ (n : Int) ∣ x - b := NumberTheory.crt h a b

/-- **算術基本定理**：質因數分解存在，且在排列意義下唯一。 -/
example (n : Nat) (h : 1 ≤ n) :
    ∃ l : List Nat, (∀ p ∈ l, NumberTheory.Prime p) ∧ NumberTheory.prodL l = n :=
  NumberTheory.exists_prime_factorization n h
example (l₁ l₂ : List Nat) (h₁ : ∀ p ∈ l₁, NumberTheory.Prime p) (h₂ : ∀ p ∈ l₂, NumberTheory.Prime p)
    (h : NumberTheory.prodL l₁ = NumberTheory.prodL l₂) : l₁.Perm l₂ :=
  NumberTheory.prime_factorization_unique h₁ h₂ h

/-- **質數有無限多個**（Euclid）；每個 `n ≥ 2` 都有質因數。 -/
example (n : Nat) : ∃ p, n < p ∧ NumberTheory.Prime p := NumberTheory.exists_prime_gt n
example (n : Nat) (h : 2 ≤ n) : ∃ p, NumberTheory.Prime p ∧ p ∣ n := NumberTheory.exists_prime_dvd n h

/-- **`4k + 1` 型質數有無限多個**（v1.31）。 -/
example (n : Nat) : ∃ p, n < p ∧ NumberTheory.Prime p ∧ p % 4 = 1 :=
  NumberTheory.exists_prime_mod_four_one n

/-- **`4k + 3` 型質數有無限多個**（v1.32）。 -/
example (n : Nat) : ∃ p, n < p ∧ NumberTheory.Prime p ∧ p % 4 = 3 :=
  NumberTheory.exists_prime_mod_four_three n

/-- **`x² ≡ 1 (mod p)` ⇒ `x ≡ ±1`**（v1.42）。 -/
example (p x : Nat) (hp : Minilib.NumberTheory.Prime p) (h : x * x % p = 1) :
    x % p = 1 ∨ x % p = p - 1 := Minilib.NumberTheory.sq_eq_one_mod hp h

/-- **`n` 是質數 ⇔ `n ∣ (n − 1)! + 1`**（v1.43）。 -/
example (n : Nat) (hn : 2 ≤ n) :
    Minilib.NumberTheory.Prime n ↔ (Minilib.NumberTheory.fact (n - 1) + 1) % n = 0 :=
  Minilib.NumberTheory.wilson_iff hn

/-- **Cassini 恆等式**（v1.45）。 -/
example (n : Nat) : (Minilib.NumberTheory.fib n : Int) * Minilib.NumberTheory.fib (n + 2)
    - Minilib.NumberTheory.fib (n + 1) * Minilib.NumberTheory.fib (n + 1) = (-1) ^ (n + 1) :=
  Minilib.NumberTheory.cassini n

/-- **Nicomachus 定理**（v1.48）。 -/
example (n : Nat) : Minilib.NumberTheory.cubeSum n
    = Minilib.NumberTheory.triSum n * Minilib.NumberTheory.triSum n :=
  Minilib.NumberTheory.nicomachus n

/-- **Binet 公式**（v1.64）。 -/
example (n : Nat) : sqrt5 * Minilib.natCast (Minilib.NumberTheory.fib n) = Minilib.npow phi n - Minilib.npow psi n :=
  binet n

/-- **`Fₙ₊₂/Fₙ₊₁ → φ`**（v1.65）。 -/
example : Minilib.LinearOrderedField.SeqTendsTo
    (fun n => Minilib.natCast (Minilib.NumberTheory.fib (n + 2)) * Minilib.Field.inv (Minilib.natCast (Minilib.NumberTheory.fib (n + 1)))) phi :=
  tendsTo_fib_ratio

/-- **Fermat 數兩兩互質**（v1.69）。 -/
example (m n : Nat) (h : m < n) :
    Nat.gcd (Minilib.NumberTheory.fermat m) (Minilib.NumberTheory.fermat n) = 1 :=
  Minilib.NumberTheory.fermat_coprime h

/-- **`gcd(Fₘ, Fₙ) = F_{gcd(m, n)}`**（v1.70）。 -/
example (m n : Nat) : Nat.gcd (Minilib.NumberTheory.fib m) (Minilib.NumberTheory.fib n)
    = Minilib.NumberTheory.fib (Nat.gcd m n) := Minilib.NumberTheory.fib_gcd m n

/-- **有理根定理**（v1.73）。 -/
example (a : Nat → Int) (n : Nat) (p q : Int) (hpq : Int.gcd p q = 1)
    (h : Minilib.NumberTheory.sumZ (fun i => a i * p ^ i * q ^ (n - i)) (n + 1) = 0) :
    p ∣ a 0 ∧ q ∣ a n := Minilib.NumberTheory.rational_root a n hpq h

/-- **`x/y = √n` ⇒ `n` 是完全平方**（v1.78）。 -/
example (n x y : Nat) (hy : y ≠ 0)
    (h : Minilib.natCast x * Minilib.Field.inv (Minilib.natCast y) = sqrt (Minilib.natCast n)) :
    ∃ r, n = r * r := sqrt_irrational hy h

/-- **`2ⁿ − 1` 是質數 ⇒ `n` 是質數**（v1.80）。 -/
example (n : Nat) (hp : Minilib.NumberTheory.Prime (2 ^ n - 1)) : Minilib.NumberTheory.Prime n :=
  Minilib.NumberTheory.prime_of_mersenne hp

/-- **`Σ_{k≤n} Fₖ² = FₙFₙ₊₁`**（v1.81）。 -/
example (n : Nat) : Minilib.Binomial.sumN (fun k => Minilib.NumberTheory.fib k * Minilib.NumberTheory.fib k) (n + 1)
    = Minilib.NumberTheory.fib n * Minilib.NumberTheory.fib (n + 1) := Minilib.NumberTheory.sum_fib_sq n

/-- **Euclid：`2ᵏ(2ᵏ⁺¹ − 1)` 是完全數**（v1.88）。 -/
example (k : Nat) (hq : Minilib.NumberTheory.Prime (2 ^ (k + 1) - 1)) :
    Minilib.NumberTheory.sigma (2 ^ k * (2 ^ (k + 1) - 1)) = 2 * (2 ^ k * (2 ^ (k + 1) - 1)) :=
  Minilib.NumberTheory.euclid_perfect hq

end Examples.Sqrt
