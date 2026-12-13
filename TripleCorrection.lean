import Mathlib
namespace NineJump.Triple
/-- The cubic root polynomial annihilates each of its three roots. -/
theorem root_identity {F : Type*} [CommRing F] (a b c : F) :
    a^3 - (a+b+c)*a^2 + (a*b+a*c+b*c)*a - a*b*c = 0 := by ring
/-- Power-sum recurrence underlying a three-error locator polynomial. -/
theorem power_recurrence {F : Type*} [CommRing F] (a b c : F) (n : ℕ) :
    a^(n+3)+b^(n+3)+c^(n+3) =
    (a+b+c)*(a^(n+2)+b^(n+2)+c^(n+2)) -
    (a*b+a*c+b*c)*(a^(n+1)+b^(n+1)+c^(n+1)) +
    a*b*c*(a^n+b^n+c^n) := by
  simp only [pow_succ]
  ring
end NineJump.Triple
