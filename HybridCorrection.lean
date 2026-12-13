import Mathlib

namespace NineJump.Hybrid

/-- Algebra underlying the two-error BCH-style decoder.
The nonzero sum is required to recover the product of distinct roots. -/
theorem syndrome_product {F : Type*} [Field F]
    (a b : F) (hthree : (3 : F) = 1) (hs : a+b ≠ 0) :
    ((a+b)^3 - (a^3+b^3))/(a+b) = a*b := by
  apply (div_eq_iff hs).2
  calc
    (a+b)^3 - (a^3+b^3) = (3 : F) * (a*b*(a+b)) := by ring
    _ = a*b*(a+b) := by rw [hthree, one_mul]

/-- Equal sums and products determine an unordered pair of roots. -/
theorem unordered_roots {F : Type*} [Field F]
    (a b c d : F) (hs : a+b=c+d) (hp : a*b=c*d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have h : (a-c)*(a-d)=0 := by
    calc
      (a-c)*(a-d) = a^2-a*(c+d)+c*d := by ring
      _ = 0 := by rw [← hs, ← hp]; ring
  rcases mul_eq_zero.mp h with h | h
  · have e : a=c := sub_eq_zero.mp h
    left
    exact ⟨e, by rw [e] at hs; exact add_left_cancel hs⟩
  · have e : a=d := sub_eq_zero.mp h
    right
    refine ⟨e, ?_⟩
    rw [e, add_comm c d] at hs
    exact add_left_cancel hs

end NineJump.Hybrid
