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
  · rw [Nat.mul_add_div hd, Nat.div_eq_of_lt hr, Nat.add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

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

/-- Near-base multiplication of two signed offsets. -/
theorem near_base_pair (B a b : ℤ) :
    (B-a)*(B-b) = B*(B-a-b)+a*b := by ring

/-- Reverse a fold with the quotient retained. -/
theorem unfold_exact (B N : ℕ) (hB : 1 ≤ B) :
    (B-1)*(N/B)+(N/B+N%B) = N := by
  have h := near_base_multiply B (N/B) hB
  have hd := Nat.mod_add_div N B
  omega

/-- Combining unreduced polynomial representatives preserves congruence. -/
theorem combine_representatives {R : Type*} [CommRing R]
    (a b g u v k : R) :
    (a+g*u)*k+(b+g*v) = a*k+b+g*(u*k+v) := by ring

/-- Carryless near-base arithmetic is addition in characteristic two. -/
theorem char_two_near_base {R : Type*} [CommRing R] [CharP R 2]
    (B n : R) : (B+1)*n = B*n+n := by ring

/-- A folding step transports a known quotient into the final quotient. -/
theorem fold_quotient_transport (d h l t r : ℕ)
    (he : h + l = d*t+r) :
    (d+1)*h+l = d*(h+t)+r := by
  calc
    (d+1)*h+l = d*h+(h+l) := by ring
    _ = d*(h+t)+r := by rw [he]; ring

/-- Two base digits require at most two divisor subtractions. -/
theorem fold_two_digit_bound (d h l : ℕ) (hh : h ≤ d) (hl : l ≤ d) :
    h+l ≤ 2*d := by omega

/-- Sparse multiplication expansion, independent of evaluation strategy. -/
theorem sparse_multiply {R : Type*} [CommRing R] (x a b c e : R) :
    x*(a+b+c+e) = x*a+x*b+x*c+x*e := by ring

/-- Offsets may be extracted from ordinary signed operands. -/
theorem extracted_offsets (B x y : ℤ) :
    x*y = B*(x+y-B)+(B-x)*(B-y) := by ring

/-- The incoming remainder plus a radix digit needs at most one subtraction. -/
theorem streaming_fold_bound (d r l : ℕ) (hr : r < d) (hl : l ≤ d) :
    r+l < 2*d := by omega

/-- If the sum crosses the divisor, subtracting once produces a canonical remainder. -/
theorem streaming_fold_correction (d r l : ℕ) (hr : r < d)
    (hl : l ≤ d) (hc : d ≤ r+l) :
    r+l-d < d := by omega

/-- A streaming step extends a valid quotient/remainder decomposition. -/
theorem streaming_step (d n q r l t s : ℕ)
    (hn : n = d*q+r) (hs : r+l = d*t+s) :
    (d+1)*n+l = d*((d+1)*q+r+t)+s := by
  rw [hn]
  calc
    (d+1)*(d*q+r)+l = d*((d+1)*q+r)+(r+l) := by ring
    _ = _ := by rw [hs]; ring

/-- A run of consecutive binary ones is represented by two signed powers. -/
theorem signed_run (R : Type*) [CommRing R] (x a b : R) :
    x*(a-b) = x*a-x*b := by ring

end NineJump.Unified
