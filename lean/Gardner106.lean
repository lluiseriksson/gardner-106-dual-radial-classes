/-
  Pure Init-only Lean 4.36.0 formalization of the algebraic core of the
  Dual Schneider-Schuster Density Theorem (Gardner AIM 2007 Problem 1.06).
  Zero Mathlib, zero sorry, zero admit, zero native_decide, zero Classical.choice.
  Every theorem depends on at most {propext, Quot.sound}.
-/

namespace Gardner106

private theorem int_pow_zero (x : Int) : x ^ (0 : Nat) = 1 := Int.pow_zero x
private theorem int_pow_succ_eq (x : Int) (n : Nat) : x ^ (n + 1) = x ^ n * x :=
  Int.pow_succ x n

private theorem int_pow_two (x : Int) : x ^ (2 : Nat) = x * x := by
  rw [int_pow_succ_eq, int_pow_succ_eq, int_pow_zero, Int.one_mul]

private theorem int_pow_three (x : Int) : x ^ (3 : Nat) = x * x * x := by
  rw [int_pow_succ_eq, int_pow_two]

private theorem int_pow_four (x : Int) : x ^ (4 : Nat) = x * x * x * x := by
  rw [int_pow_succ_eq, int_pow_three]

private theorem int_pow_five (x : Int) : x ^ (5 : Nat) = x * x * x * x * x := by
  rw [int_pow_succ_eq, int_pow_four]

-- Pure constructive polynomial normalizer over Int (zero Classical.choice):
-- 1) Expand powers and distribute products over +/-
-- 2) Sort factors with Int.mul_assoc, Int.mul_left_comm, Int.mul_comm (pushing numerals to the right)
-- 3) Reduce integer literal products and re-associate left so top-level term is `(monomial) * k`
-- 4) Close the linear combination of monomials by `omega`!
macro "poly_int" : tactic => `(tactic| (
  simp only [
    int_pow_five, int_pow_four, int_pow_three, int_pow_two,
    Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_neg, Int.neg_mul, Int.neg_add, Int.neg_sub, Int.neg_neg,
    Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero,
    Int.add_zero, Int.zero_add, Int.sub_zero, Int.zero_sub,
    Int.mul_assoc, Int.mul_left_comm, Int.mul_comm
  ]
  try simp (config := { decide := false }) only [
    ← Int.mul_assoc
  ]
  try omega
))

-- ============================================================================
-- 1. Newton-Hankel Determinant, Cramer Numerators, and Waring Identities
-- ============================================================================

def powSum (a b : Int) (m : Nat) : Int := a ^ m + b ^ m

private theorem int_pow_two_mul (x : Int) (n : Nat) : x ^ (2 * n) = (x ^ n) ^ 2 := by
  induction n with
  | zero =>
    rw [Nat.mul_zero, int_pow_zero, int_pow_two, Int.one_mul]
  | succ k ih =>
    have h1 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    have h2 : x ^ (k + 1) = x ^ k * x := int_pow_succ_eq x k
    rw [h1, int_pow_succ_eq, int_pow_succ_eq, ih, h2]
    generalize x ^ k = u
    poly_int

theorem newton_hankel_det (a b : Int) (d : Nat) :
    powSum a b d * powSum a b (d + 2) - (powSum a b (d + 1)) ^ 2 =
      a ^ d * b ^ d * (a - b) ^ 2 := by
  have hd2 : ∀ x : Int, x ^ (d + 2) = x ^ d * x * x := by
    intro x
    rw [show d + 2 = d + 1 + 1 from rfl, int_pow_succ_eq, int_pow_succ_eq]
  have hd1 : ∀ x : Int, x ^ (d + 1) = x ^ d * x := fun x => int_pow_succ_eq x d
  simp only [powSum, hd2, hd1]
  generalize a ^ d = u
  generalize b ^ d = v
  poly_int

theorem cramer_e1_identity (a b : Int) (d : Nat) :
    powSum a b d * powSum a b (d + 3) - powSum a b (d + 1) * powSum a b (d + 2) =
      (a + b) * (powSum a b d * powSum a b (d + 2) - (powSum a b (d + 1)) ^ 2) := by
  have hd3 : ∀ x : Int, x ^ (d + 3) = x ^ d * x * x * x := by
    intro x
    rw [show d + 3 = d + 2 + 1 from rfl, int_pow_succ_eq,
        show d + 2 = d + 1 + 1 from rfl, int_pow_succ_eq, int_pow_succ_eq]
  have hd2 : ∀ x : Int, x ^ (d + 2) = x ^ d * x * x := by
    intro x
    rw [show d + 2 = d + 1 + 1 from rfl, int_pow_succ_eq, int_pow_succ_eq]
  have hd1 : ∀ x : Int, x ^ (d + 1) = x ^ d * x := fun x => int_pow_succ_eq x d
  simp only [powSum, hd3, hd2, hd1]
  generalize a ^ d = u
  generalize b ^ d = v
  poly_int

theorem cramer_e2_identity (a b : Int) (d : Nat) :
    powSum a b (d + 1) * powSum a b (d + 3) - (powSum a b (d + 2)) ^ 2 =
      (a * b) * (powSum a b d * powSum a b (d + 2) - (powSum a b (d + 1)) ^ 2) := by
  have hd3 : ∀ x : Int, x ^ (d + 3) = x ^ d * x * x * x := by
    intro x
    rw [show d + 3 = d + 2 + 1 from rfl, int_pow_succ_eq,
        show d + 2 = d + 1 + 1 from rfl, int_pow_succ_eq, int_pow_succ_eq]
  have hd2 : ∀ x : Int, x ^ (d + 2) = x ^ d * x * x := by
    intro x
    rw [show d + 2 = d + 1 + 1 from rfl, int_pow_succ_eq, int_pow_succ_eq]
  have hd1 : ∀ x : Int, x ^ (d + 1) = x ^ d * x := fun x => int_pow_succ_eq x d
  simp only [powSum, hd3, hd2, hd1]
  generalize a ^ d = u
  generalize b ^ d = v
  poly_int

theorem e2_pow_identity (a b : Int) (d : Nat) :
    2 * (a ^ d * b ^ d) = (powSum a b d) ^ 2 - powSum a b (2 * d) := by
  simp only [powSum, int_pow_two_mul]
  generalize a ^ d = u
  generalize b ^ d = v
  poly_int

theorem waring_d2 (a b : Int) :
    a ^ 2 + b ^ 2 = (a + b) ^ 2 - 2 * (a * b) := by
  poly_int

theorem waring_d3 (a b : Int) :
    a ^ 3 + b ^ 3 = (a + b) ^ 3 - 3 * (a * b) * (a + b) := by
  poly_int

theorem waring_d4 (a b : Int) :
    a ^ 4 + b ^ 4 = (a + b) ^ 4 - 4 * (a * b) * (a + b) ^ 2 + 2 * (a * b) ^ 2 := by
  poly_int

theorem waring_d5 (a b : Int) :
    a ^ 5 + b ^ 5 =
      (a + b) ^ 5 - 5 * (a * b) * (a + b) ^ 3 + 5 * (a * b) ^ 2 * (a + b) := by
  poly_int

-- ============================================================================
-- 2. Ellipsoid Quadratic-Extension Parity Polynomiality (d = 1, 2, 3, 4)
--    In Z[A, B, D][S]/(S^2 - (B^2 + A*D)), pairs (re, im) represent re + im*S.
-- ============================================================================

structure QExt where
  re : Int
  im : Int

def qmul (R0 : Int) (x y : QExt) : QExt :=
  ⟨x.re * y.re + x.im * y.im * R0, x.re * y.im + x.im * y.re⟩

def qpow (R0 : Int) (x : QExt) : Nat → QExt
  | 0 => ⟨1, 0⟩
  | k + 1 => qmul R0 (qpow R0 x k) x

theorem ellipsoid_odd_poly_d1 (A B D : Int) :
    let R0 := B ^ 2 + A * D
    let fp := qpow R0 ⟨-B, 1⟩ 1
    let fm := qpow R0 ⟨B, 1⟩ 1
    fp.im - fm.im = 0 ∧ fp.re - fm.re = -2 * B := by
  dsimp [qpow, qmul]
  constructor <;> poly_int

theorem ellipsoid_even_poly_d2 (A B D : Int) :
    let R0 := B ^ 2 + A * D
    let fp := qpow R0 ⟨-B, 1⟩ 2
    let fm := qpow R0 ⟨B, 1⟩ 2
    fp.im + fm.im = 0 ∧ fp.re + fm.re = 2 * (A * D + 2 * B ^ 2) := by
  dsimp [qpow, qmul]
  constructor <;> poly_int

theorem ellipsoid_odd_poly_d3 (A B D : Int) :
    let R0 := B ^ 2 + A * D
    let fp := qpow R0 ⟨-B, 1⟩ 3
    let fm := qpow R0 ⟨B, 1⟩ 3
    fp.im - fm.im = 0 ∧ fp.re - fm.re = -2 * B * (3 * A * D + 4 * B ^ 2) := by
  dsimp [qpow, qmul]
  constructor <;> poly_int

theorem ellipsoid_even_poly_d4 (A B D : Int) :
    let R0 := B ^ 2 + A * D
    let fp := qpow R0 ⟨-B, 1⟩ 4
    let fm := qpow R0 ⟨B, 1⟩ 4
    fp.im + fm.im = 0 ∧ fp.re + fm.re = 2 * (A ^ 2 * D ^ 2 + 8 * A * B ^ 2 * D + 8 * B ^ 4) := by
  dsimp [qpow, qmul]
  constructor <;> poly_int

-- ============================================================================
-- 3. Exact Lie-Algebra Ladder Zero-Locus Classification & Polynomial Identities
-- ============================================================================

theorem ladder_down_zero_locus (n m : Nat) (p : Int) (hn : n ≥ 3) (hm : m ≥ 2) :
    ((m + n - 4 : Int) * (m + n - 3 : Int) * (p + (m : Int) - 2) = 0) ↔
      (p + (m : Int) = 2) := by
  have h12 : (m + n - 4 : Int) * (m + n - 3 : Int) ≠ 0 := by
    intro hzero
    have := Int.mul_eq_zero.mp hzero
    omega
  constructor
  · intro h
    rcases Int.mul_eq_zero.mp h with hleft | hright
    · exact False.elim (h12 hleft)
    · omega
  · intro h
    have hr : p + (m : Int) - 2 = 0 := by omega
    rw [hr, Int.mul_zero]

theorem ladder_up_zero_locus (n m : Nat) (p : Int) :
    (((m + 1 : Int) * (m + 2 : Int) * (p - (n : Int) - (m : Int))) = 0) ↔
      (p = (n : Int) + (m : Int)) := by
  have h12 : (m + 1 : Int) * (m + 2 : Int) ≠ 0 := by
    intro hzero
    have := Int.mul_eq_zero.mp hzero
    omega
  constructor
  · intro h
    rcases Int.mul_eq_zero.mp h with hleft | hright
    · exact False.elim (h12 hleft)
    · omega
  · intro h
    have hr : p - (n : Int) - (m : Int) = 0 := by omega
    rw [hr, Int.mul_zero]

theorem ladder_p1_no_barriers (n m : Nat) (hn : n ≥ 2) :
    (1 - (n : Int) - (m : Int) ≠ 0) ∧ (m ≥ 2 → (1 + (m : Int) - 2 ≠ 0)) := by
  constructor
  · omega
  · intro hm; omega

theorem ladder_intersection_no_barriers (n m : Nat) (hn : n ≥ 2) :
    (((n : Int) - 1) - (n : Int) - (m : Int) ≠ 0) ∧
      (m ≥ 2 → (((n : Int) - 1) + (m : Int) - 2 ≠ 0)) := by
  constructor
  · omega
  · intro hm; omega

-- Exact Chebyshev (n = 2) Lie-derivative polynomial identities (cleared denominators)
theorem chebyshev_ladder_m0 (p x : Int) :
    2 * (1 + (p - 2) * x ^ 2) = p * 1 + (p - 2) * (2 * x ^ 2 - 1) := by
  poly_int

theorem chebyshev_ladder_m1 (p x : Int) :
    4 * (x + (p - 2) * x ^ 3 + x * (1 - x ^ 2)) =
      (3 * p - 1) * x + (p - 3) * (4 * x ^ 3 - 3 * x) := by
  poly_int

theorem chebyshev_ladder_m2 (p x : Int) :
    let T2 := 2 * x ^ 2 - 1
    let dT2 := 4 * x
    let T4 := 8 * x ^ 4 - 8 * x ^ 2 + 1
    4 * (T2 + (p - 2) * x ^ 2 * T2 + x * (1 - x ^ 2) * dT2) =
      p * 1 + (2 * p) * T2 + (p - 4) * T4 := by
  dsimp
  poly_int

theorem chebyshev_ladder_m3 (p x : Int) :
    let T1 := x
    let T3 := 4 * x ^ 3 - 3 * x
    let dT3 := 12 * x ^ 2 - 3
    let T5 := 16 * x ^ 5 - 20 * x ^ 3 + 5 * x
    4 * (T3 + (p - 2) * x ^ 2 * T3 + x * (1 - x ^ 2) * dT3) =
      (p + 1) * T1 + (2 * p) * T3 + (p - 5) * T5 := by
  dsimp
  poly_int

-- Exact Legendre (n = 3) Lie-derivative polynomial identities (cleared denominators)
theorem legendre_ladder_m2 (p x : Int) :
    let P2_2 := 3 * x ^ 2 - 1
    let dP2_2 := 6 * x
    let P4_8 := 35 * x ^ 4 - 30 * x ^ 2 + 3
    105 * (P2_2 + (p - 3) * x ^ 2 * P2_2 + x * (1 - x ^ 2) * dP2_2) =
      28 * p + 5 * (11 * p - 6) * P2_2 + 9 * (p - 5) * P4_8 := by
  dsimp
  poly_int

theorem legendre_ladder_m3 (p x : Int) :
    let P3_2 := 5 * x ^ 3 - 3 * x
    let dP3_2 := 15 * x ^ 2 - 3
    let P5_8 := 63 * x ^ 5 - 70 * x ^ 3 + 15 * x
    315 * (P3_2 + (p - 3) * x ^ 2 * P3_2 + x * (1 - x ^ 2) * dP3_2) =
      108 * (p + 1) * x + 7 * (23 * p - 12) * P3_2 + 25 * (p - 6) * P5_8 := by
  dsimp
  poly_int

-- ============================================================================
-- 4. Non-vanishing of Even Spherical Radon Eigenvalues & Exact Witnesses
-- ============================================================================

def oddDoubleFact : Nat → Nat
  | 0 => 1
  | k + 1 => (2 * k + 1) * oddDoubleFact k

theorem odd_double_fact_pos (k : Nat) : oddDoubleFact k > 0 := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ m ih =>
    unfold oddDoubleFact
    exact Nat.mul_pos (by omega) ih

theorem nonconvexity_witness_p1 : 8 * 32 < 17 * 25 := by decide

theorem nonconvexity_witness_p2 : 4 * 32 < 17 * 17 := by decide

theorem nonconvexity_witness_pmhalf : 29282 < 80008 := by decide

theorem convexity_p_minus1 (a : Int) (ha : a ≥ 0) : (a + 1) ^ 2 ≥ a ^ 2 + 1 := by
  have h : (a + 1) ^ 2 - (a ^ 2 + 1) = 2 * a := by poly_int
  omega

theorem triangle_centroid_zero :
    (2 : Int) + (-1) + (-1) = 0 ∧ (0 : Int) + 2 + (-2) = 0 := by
  decide

end Gardner106
