import Mathlib
import NineJump
import Generalized

namespace AimeMultiscale

/-- Exact grid representation: scaled value represented by its natural numerator. -/
def scaled (s : ℚ) (n : ℕ) : ℚ := s * n
def scaledFolds (B k n : ℕ) (s : ℚ) : ℚ :=
  scaled s (NineJump.Generalized.folds B k n)

theorem scaled_nested (B n k : ℕ) (s : ℚ) (hB : 2 ≤ B) :
    scaledFolds B k ((B-1)*n) s =
      scaled s ((B-1)*NineJump.ceilDiv n (B^k)) := by
  unfold scaledFolds
  rw [NineJump.Generalized.nested_folds B n k hB]

theorem scaled_reconstruction (B n : ℕ) (s : ℚ) :
    scaled s n =
      (B : ℚ) * scaled s (n / B + n % B) -
      ((B : ℚ)-1) * scaled s (n % B) := by
  have h : (n : ℚ) = (B : ℚ) * (n / B : ℕ) + (n % B : ℕ) := by
    have hn : n = B * (n / B) + n % B := by
      rw [Nat.add_comm]
      exact (Nat.mod_add_div n B).symm
    exact_mod_cast hn
  simp only [scaled, Nat.cast_add]
  rw [h]
  ring

theorem scaled_invariant (B n : ℕ) (s : ℚ) :
    scaled s n - scaled s (n / B + n % B) =
      s * ((B : ℚ)-1) * (n / B : ℕ) := by
  have h := scaled_reconstruction B n s
  simp only [scaled, Nat.cast_add] at *
  ring_nf at h ⊢
  linarith only [h]

theorem reciprocal_scale (s : ℚ) (hs : s ≠ 0) : s * s⁻¹ = 1 := by
  field_simp

theorem residual_refinement (w q r s : ℚ) :
    w * (s*q+r) = s*(w*q)+w*r := by ring

theorem structured_delta (w b c r x bias : ℚ) :
    w*(x+b*c+r)+bias = (w*x+bias)+(w*b)*c+w*r := by ring

theorem affine_composition (a b c d x : ℚ) :
    a*(c*x+d)+b = (a*c)*x+(a*d+b) := by ring

theorem winner_preserved (a b x y e : ℚ)
    (ha : a-e ≤ x) (hb : y ≤ b+e) (hm : b+e < a-e) :
    y < x := by linarith

theorem precision_monotone (p q : ℕ) (h : p ≤ q) :
    (2 : ℕ)^p ≤ 2^q := by
  exact Nat.pow_le_pow_right (by decide) h

end AimeMultiscale
