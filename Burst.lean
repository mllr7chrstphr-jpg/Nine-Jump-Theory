import Mathlib

namespace NineJump.Burst

/-- A positive error magnitude supported in a span of b bits cannot
be divisible by an odd modulus P at least 2^b. The position j is arbitrary.
The negative-error case has the same magnitude. -/
theorem burst_detected (P b j d : ℕ)
    (hcop : Nat.Coprime P 2) (hbound : 2^b ≤ P)
    (hd : 0 < d) (hsmall : d < 2^b) :
    ¬ P ∣ 2^j * d := by
  intro h
  have hc : Nat.Coprime P (2^j) := hcop.pow_right j
  have hdiv : P ∣ d := by
    first | exact hc.dvd_of_dvd_mul_left h | exact hc.dvd_of_dvd_mul_right h | exact?
  have := Nat.le_of_dvd hd hdiv
  omega

/-- Concrete checksum products have the required coprimality and capacity. -/
example : Nat.Coprime 17235705 2 ∧ 2^24 ≤ (17235705 : ℕ) := by decide
example : Nat.Coprime 4636404645 2 ∧ 2^32 ≤ (4636404645 : ℕ) := by decide
example : Nat.Coprime 27677263447866275445 2 ∧
    2^64 ≤ (27677263447866275445 : ℕ) := by decide

/-- The magnitude bound cannot be increased beyond the first power of two
strictly exceeding P: a difference of P itself is a collision. -/
theorem tight (P b : ℕ) (hp : 0 < P) (h : P < 2^b) :
    ∃ d : ℕ, 0 < d ∧ d < 2^b ∧ P ∣ d :=
  ⟨P, hp, h, dvd_rfl⟩

end NineJump.Burst
