import Mathlib

namespace NineJump.Localization

/-- Under the one-error model and an injective syndrome map, a
candidate with the observed syndrome must be the actual error. -/
theorem unique_error {E S : Type} (syndrome : E → S)
    (hinj : Function.Injective syndrome) (actual candidate : E)
    (h : syndrome actual = syndrome candidate) :
    actual = candidate := hinj h

/-- Correcting the identified signed numerical error restores the message. -/
theorem restore (original received error : ℤ)
    (h : received = original + error) :
    received - error = original := by omega

/-- A one-bit and a two-bit error can have identical integer difference,
even before any modular reduction. -/
theorem one_two_collision (j : ℕ) :
    (2 : ℤ)^j = -(2 : ℤ)^j + (2 : ℤ)^(j+1) := by
  rw [pow_succ]
  ring

end NineJump.Localization
