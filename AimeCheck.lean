import Mathlib

namespace AimeCheck

/-- Evaluation of an affine row: constant plus a finite dot product. -/
def evalRow {n : Nat} (r : Fin (n + 1) → Int) (x : Fin (n + 1) → Int) : Int :=
  ∑ j, r j * x j

/-- A certificate combines premise rows with nonnegative weights and
    a nonnegative constant. The first coordinate represents the constant. -/
theorem certificate_sound {n m : Nat}
    (p : Fin m → Fin (n + 1) → Int)
    (g : Fin (n + 1) → Int)
    (w : Fin m → Int) (slack : Int)
    (x : Fin (n + 1) → Int)
    (hx : x 0 = 1)
    (hw : ∀ i, 0 ≤ w i)
    (hs : 0 ≤ slack)
    (hp : ∀ i, 0 ≤ evalRow (p i) x)
    (hc : ∀ j, g j = (∑ i, w i * p i j) + if j = 0 then slack else 0) :
    0 ≤ evalRow g x := by
  classical
  have h : evalRow g x = (∑ i, w i * evalRow (p i) x) + slack := by
    unfold evalRow
    simp_rw [hc, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    simp [hx]
  rw [h]
  exact add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hp i)) hs

#print axioms certificate_sound

end AimeCheck
