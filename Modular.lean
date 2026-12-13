import Mathlib

/-! Modular block accumulation, AI-assisted research proof draft.
Natural-number model only: not a verification of machine instructions. -/
namespace NineJump.Modular

def value (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: as => a + B * value B as

theorem block_sum_mod (B D : ℕ) (h : B % D = 1 % D)
    (xs : List ℕ) : value B xs % D = xs.sum % D := by
  induction xs with
  | nil => simp [value]
  | cons a as ih =>
    simp only [value, List.sum_cons]
    rw [Nat.add_mod a (B * value B as) D,
      Nat.mul_mod B (value B as) D, h, ih]
    simp only [← Nat.mul_mod, one_mul]
    rw [← Nat.add_mod]

example : value 256 [255, 4, 3] % 255 = 7 := by decide

end NineJump.Modular
