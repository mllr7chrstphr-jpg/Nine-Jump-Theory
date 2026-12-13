import Mathlib
namespace NineJump.TraceSplit
/-- A trace-like linear functional separates two roots if it is nonzero
on their difference after multiplication by a suitable coefficient.
This lemma is conditional; it does not establish trace nondegeneracy. -/
theorem separates {F : Type*} [Field F] (T : F →+ F)
    (a b beta : F) (h : T (beta * (a-b)) ≠ 0) :
    T (beta*a) ≠ T (beta*b) := by
  intro he
  rw [mul_sub, map_sub, he, sub_self] at h
  exact h rfl

/-- A nonzero linear functional and a nonzero root difference admit
a separating field multiplier. -/
theorem exists_separator {F : Type*} [Field F] (T : F →+ F)
    (a b u : F) (hab : a ≠ b) (hu : T u ≠ 0) :
    ∃ beta : F, T (beta*a) ≠ T (beta*b) := by
  have hn : a-b ≠ 0 := sub_ne_zero.mpr hab
  refine ⟨u/(a-b), separates T a b _ ?_⟩
  rw [div_mul_cancel₀ _ hn]
  exact hu
end NineJump.TraceSplit
