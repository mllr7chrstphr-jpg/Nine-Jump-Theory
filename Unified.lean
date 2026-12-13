import Mathlib

namespace NineJump.Unified

/-- Reverse division by a near-base factor: multiplication by B-1. -/
theorem near_base_multiply (B n : ℕ) (h : 1 ≤ B) :
    (B - 1) * n + n = B * n := by
  have hb : B - 1 + 1 = B := by omega
  calc
    (B - 1) * n + n = (B - 1 + 1) * n := by ring
    _ = B * n := by rw [hb]

theorem inverse_near_base (B n : ℕ) (h : 1 ≤ B) :
    B * n - n = (B - 1) * n := by
  have he := near_base_multiply B n h
  omega

/-- Reverse a quotient/remainder representation, with uniqueness. -/
theorem reconstruct_division (d q r : ℕ) (hd : 0 < d) (hr : r < d) :
    (d*q+r)/d = q ∧ (d*q+r)%d = r := by
  constructor
  · rw [Nat.mul_comm d q, Nat.mul_add_div hd, Nat.div_eq_of_lt hr, Nat.add_zero]
  · rw [Nat.mul_comm d q, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

/-- Incremental modular verification, expressed over integers to allow signed deltas. -/
theorem residue_delta (n delta d : ℤ) :
    (n + delta) % d = (n % d + delta % d) % d :=
  Int.add_emod n delta d

/-- Incremental parity update in any characteristic-two ring. -/
theorem parity_delta {R : Type*} [CommRing R] [CharP R 2] (p a b : R) :
    p + a + a + b = p + b := by
  have ht : (2 : R) = 0 := CharP.cast_eq_zero R 2
  calc
    p+a+a+b = p + (2:R)*a + b := by ring
    _ = p+b := by rw [ht]; ring

/-- A polynomial and its remainder agree at any root of the divisor.
The hypothesis is the division decomposition, so no field assumptions are needed. -/
theorem polynomial_remainder_eval {R : Type*} [CommRing R]
    (f q g r : Polynomial R) (a : R)
    (h : f = q*g+r) (ha : g.eval a = 0) :
    f.eval a = r.eval a := by
  rw [h, Polynomial.eval_add, Polynomial.eval_mul, ha, mul_zero, zero_add]

/-- Fused polynomial updates are sound by distributivity. -/
theorem polynomial_update {R : Type*} [CommRing R] (a b k w : R) :
    (a+b)*k+w = a*k+b*k+w := by ring

/-- Direct reconstruction from three characteristic-two terms. -/
theorem xor_reconstruction {R : Type*} [CommRing R] [CharP R 2] (a b c : R) :
    (a+b+c)+b+c = a := by
  have ht : (2 : R) = 0 := CharP.cast_eq_zero R 2
  calc
    (a+b+c)+b+c = a+(2:R)*b+(2:R)*c := by ring
    _ = a := by rw [ht]; ring

end NineJump.Unified
