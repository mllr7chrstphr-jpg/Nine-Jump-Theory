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

namespace AimeMultiscale

/-- Scaling down by a positive factor is the inverse threshold problem. -/
theorem inverse_threshold (s e t : ℚ) (ht : 0 < t) :
    s / t ≤ e ↔ s ≤ e*t := by
  exact div_le_iff₀ ht

theorem reciprocal_threshold (x t : ℚ) (hx : 0 < x) (ht : 0 < t) :
    x⁻¹ ≤ t⁻¹ ↔ t ≤ x := by
  rw [inv_le_inv₀ hx ht]

/-- Composition of scalar affine transformations, expressed as a pair. -/
def compose (a b : ℚ × ℚ) : ℚ × ℚ :=
  (a.1*b.1, a.1*b.2+a.2)
def applyAffine (a : ℚ × ℚ) (x : ℚ) := a.1*x+a.2

theorem compose_eval (a b : ℚ × ℚ) (x : ℚ) :
    applyAffine (compose a b) x = applyAffine a (applyAffine b x) := by
  unfold applyAffine compose
  dsimp
  ring

theorem compose_assoc (a b c : ℚ × ℚ) :
    compose (compose a b) c = compose a (compose b c) := by
  apply Prod.ext <;> simp [compose] <;> ring

theorem batch_delta_step (z x y wx wy : ℚ) (h : z = wx) :
    z + (wy-wx) = wy := by
  rw [h]
  ring

theorem precision_interval (a e x : ℚ) (h₁ : a-e ≤ x)
    (h₂ : x ≤ a+e) : |x-a| ≤ e := by
  rw [abs_le]
  constructor <;> linarith

end AimeMultiscale

namespace AimeMultiscale
open scoped BigOperators

/-- Each row of a finite rational matrix distributes over a structured update. -/
theorem finite_delta {ι : Type*} [Fintype ι]
    (w x b r : ι → ℚ) (c bias : ℚ) :
    (∑ j, w j * (x j + b j * c + r j)) + bias =
      ((∑ j, w j * x j) + bias) +
        (∑ j, w j * b j) * c + (∑ j, w j * r j) := by
  simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, Finset.sum_mul]
  ring

/-- Exact prefix reconstruction for an arbitrary finite sequence of increments. -/
theorem prefix_reconstruct (f : ℕ → ℚ) (n : ℕ) :
    f 0 + ∑ i ∈ Finset.range n, (f (i+1) - f i) = f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    ring

/-- Weighted aggregation of repeated equal scores before normalization. -/
theorem grouped_numerator {ι : Type*} [Fintype ι]
    (p : ℚ) (v : ι → ℚ) :
    (∑ j, p * v j) = p * ∑ j, v j := by
  rw [Finset.mul_sum]

end AimeMultiscale
