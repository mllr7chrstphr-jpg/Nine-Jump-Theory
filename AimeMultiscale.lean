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

namespace AimeMultiscale
open scoped BigOperators

/-- Full finite linear map, with input, output, and pattern indices. -/
theorem matrix_delta {I J P : Type*} [Fintype I] [Fintype P]
    (W : J → I → ℚ) (B : I → P → ℚ) (c : P → ℚ)
    (x r : I → ℚ) (bias : J → ℚ) (j : J) :
    (∑ i, W j i * (x i + (∑ p, B i p * c p) + r i)) + bias j =
      ((∑ i, W j i * x i) + bias j) +
        (∑ p, (∑ i, W j i * B i p) * c p) +
        (∑ i, W j i * r i) := by
  have h : (∑ i, W j i * (∑ p, B i p * c p)) =
      ∑ p, (∑ i, W j i * B i p) * c p := by
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [h]
  ring

/-- Applying a factorized matrix, without materializing its product. -/
theorem factorized_matvec {I H J : Type*} [Fintype I] [Fintype H]
    (U : J → H → ℚ) (V : H → I → ℚ) (x : I → ℚ) (j : J) :
    (∑ i, (∑ h, U j h * V h i) * x i) =
      ∑ h, U j h * (∑ i, V h i * x i) := by
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

/-- Exact fractional scaling can be deferred until after a finite sum. -/
theorem scaled_dot {I : Type*} [Fintype I]
    (w x : I → ℚ) (s : ℚ) :
    (∑ i, w i * (s*x i)) = s * ∑ i, w i * x i := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Saturation: once the divisor covers a positive numerator,
    further positional folds cannot reduce a near-base multiple. -/
theorem saturated_scaled_folds (B n k : ℕ) (s : ℚ)
    (hB : 2 ≤ B) (hn : 0 < n) (hbound : n ≤ B^k) :
    scaledFolds B k ((B-1)*n) s = scaled s (B-1) := by
  rw [scaled_nested B n k s hB]
  have hp : 0 < B^k := pow_pos (by omega) _
  have hu : NineJump.ceilDiv n (B^k) ≤ 1 := by
    apply (NineJump.ceilDiv_le_iff n (B^k) 1 hp).mpr
    simpa using hbound
  have hl : 1 ≤ NineJump.ceilDiv n (B^k) := by
    by_contra h
    have hz : NineJump.ceilDiv n (B^k) ≤ 0 := by omega
    have hx := (NineJump.ceilDiv_le_iff n (B^k) 0 hp).mp hz
    simp at hx
    omega
  have he : NineJump.ceilDiv n (B^k) = 1 := by omega
  rw [he, Nat.mul_one]

end AimeMultiscale

namespace AimeMultiscale

/-- A near-base multiple reaches the saturated grid value exactly when
    the power threshold covers its positive numerator. -/
theorem saturation_iff (B n k : ℕ) (s : ℚ)
    (hB : 2 ≤ B) (hn : 0 < n) (hs : 0 < s) :
    scaledFolds B k ((B-1)*n) s = scaled s (B-1) ↔ n ≤ B^k := by
  constructor
  · intro h
    rw [scaled_nested B n k s hB] at h
    have hp : 0 < B^k := pow_pos (by omega) _
    have he : (B-1)*NineJump.ceilDiv n (B^k) = B-1 := by
      unfold scaled at h
      exact_mod_cast (mul_left_cancel₀ (ne_of_gt hs) h)
    have hb : 0 < B-1 := by omega
    have hc : NineJump.ceilDiv n (B^k) = 1 := by
      apply Nat.eq_of_mul_eq_mul_left hb
      simpa using he
    have hl : NineJump.ceilDiv n (B^k) ≤ 1 := by omega
    have ht := (NineJump.ceilDiv_le_iff n (B^k) 1 hp).mp hl
    simpa using ht
  · intro h
    exact saturated_scaled_folds B n k s hB hn h

/-- A reciprocal power threshold is precisely the corresponding growth threshold. -/
theorem reciprocal_power_threshold (s e b : ℚ) (k : ℕ)
    (hb : 0 < b) :
    s / b^k ≤ e ↔ s ≤ e*b^k := by
  exact div_le_iff₀ (pow_pos hb k)

end AimeMultiscale

namespace AimeMultiscale

/-- Capping nonnegative factors preserves the capped product. -/
theorem capped_mul (t a b : ℕ) :
    min t (min t a * min t b) = min t (a*b) := by
  by_cases ht : t = 0
  · simp [ht]
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  have ht' : 1 ≤ t := by omega
  have ha' : 1 ≤ a := by omega
  have hb' : 1 ≤ b := by omega
  have hmA : 1 ≤ min t a := le_min ht' ha'
  have hmB : 1 ≤ min t b := le_min ht' hb'
  by_cases hta : t ≤ a
  · rw [min_eq_left hta]
    have h1 : t ≤ t * min t b := by
      simpa using Nat.mul_le_mul_left t hmB
    have h2 : t ≤ a*b := by
      calc
        t ≤ a := hta
        _ ≤ a*b := by simpa using Nat.mul_le_mul_left a hb'
    rw [min_eq_left h1, min_eq_left h2]
  · by_cases htb : t ≤ b
    · rw [min_eq_left htb]
      have h1 : t ≤ min t a * t := by
        simpa using Nat.mul_le_mul_right t hmA
      have h2 : t ≤ a*b := by
        calc
          t ≤ b := htb
          _ ≤ a*b := by simpa using Nat.mul_le_mul_right b ha'
      rw [min_eq_left h1, min_eq_left h2]
    · rw [min_eq_right (by omega : a ≤ t), min_eq_right (by omega : b ≤ t)]

/-- Reference recurrence for threshold-capped powers, not the native binary algorithm. -/
def cappedPower (t b : ℕ) : ℕ → ℕ
  | 0 => min t 1
  | k+1 => min t (cappedPower t b k * min t b)

theorem cappedPower_exact (t b k : ℕ) :
    cappedPower t b k = min t (b^k) := by
  induction k with
  | zero => simp [cappedPower]
  | succ k ih =>
    rw [cappedPower, ih, capped_mul, pow_succ]

theorem cappedPower_threshold (t b k : ℕ) :
    cappedPower t b k = t ↔ t ≤ b^k := by
  rw [cappedPower_exact]
  constructor
  · intro h
    have hm := min_le_right t (b^k)
    rw [h] at hm
    exact hm
  · exact min_eq_left

end AimeMultiscale

namespace AimeMultiscale
open scoped BigOperators

/-- Shared work with m consumers: independent cost minus shared cost. -/
theorem shared_cost (m S U H : ℚ) :
    (m*S+U)-(S+U+H) = (m-1)*S-H := by ring

theorem collective_gain (m S P H : ℚ) :
    (S-H-P)-(S-H-m*P) = (m-1)*P := by ring

theorem sharing_profitable (m S H : ℚ) :
    0 < (m-1)*S-H ↔ H < (m-1)*S := by
  constructor <;> intro h <;> linarith

/-- Quotient/remainder aggregation, prior to a corrected ceiling jump. -/
theorem distributed_decomposition {I : Type*} [Fintype I]
    (D : ℕ) (a : I → ℕ) :
    (∑ i, a i) = D*(∑ i, a i / D)+(∑ i, a i % D) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.add_comm]
  exact (Nat.mod_add_div (a i) D).symm

/-- Sharing the inner factor of two linear forms preserves their sum. -/
theorem shared_linear (a b v x : ℚ) :
    a*(v*x)+b*(v*x) = (a+b)*(v*x) := by ring

/-- Linear jump distribution in the scalar case. -/
theorem jump_distrib (a x y : ℚ) (k : ℕ) :
    a^k*(x+y) = a^k*x+a^k*y := by ring

theorem jump_compose (a x : ℚ) (j k : ℕ) :
    a^j*(a^k*x) = a^(j+k)*x := by
  rw [pow_add]
  ring

end AimeMultiscale

namespace AimeMultiscale
open scoped BigOperators

/-- Translation by a whole number of blocks commutes with a ceiling jump. -/
theorem ceil_translate (D q r : ℕ) (hD : 0 < D) :
    NineJump.ceilDiv (q*D+r) D = q+NineJump.ceilDiv r D := by
  have h (m : ℕ) :
      NineJump.ceilDiv (q*D+r) D ≤ m ↔ q+NineJump.ceilDiv r D ≤ m := by
    rw [NineJump.ceilDiv_le_iff _ _ _ hD]
    constructor
    · intro hm
      have hqm : q ≤ m := by
        by_contra hh
        have ht := Nat.mul_lt_mul_of_pos_right (show m < q by omega) hD
        omega
      have he : m = q+(m-q) := by omega
      have hmul : m*D = q*D+(m-q)*D := by
        conv_lhs => rw [he]
        rw [Nat.add_mul]
      have hr : r ≤ (m-q)*D := by omega
      have hc := (NineJump.ceilDiv_le_iff r D (m-q) hD).mpr hr
      omega
    · intro hm
      have hc : NineJump.ceilDiv r D ≤ m-q := by omega
      have hr := (NineJump.ceilDiv_le_iff r D (m-q) hD).mp hc
      have he : m = q+(m-q) := by omega
      have hmul : m*D = q*D+(m-q)*D := by
        conv_lhs => rw [he]
        rw [Nat.add_mul]
      omega
  exact le_antisymm ((h _).mpr (le_refl _)) ((h _).mp (le_refl _))

/-- Exact aggregate ceiling formula for any finite family. -/
theorem distributed_ceiling {I : Type*} [Fintype I]
    (D : ℕ) (a : I → ℕ) (hD : 0 < D) :
    NineJump.ceilDiv (∑ i, a i) D =
      (∑ i, a i / D) + NineJump.ceilDiv (∑ i, a i % D) D := by
  rw [distributed_decomposition D a]
  rw [Nat.mul_comm D, ceil_translate _ _ _ hD]

/-- Corrected merge preserves the represented integer. -/
theorem merge_value (D q r u v : ℕ) :
    D*(q+u+(r+v)/D)+(r+v)%D =
      (D*q+r)+(D*u+v) := by
  have h := Nat.mod_add_div (r+v) D
  simp only [Nat.mul_add]
  omega

/-- Hierarchical factor extraction preserves the exact rational result. -/
theorem nested_factor (a b c d e f g : ℚ) :
    a*b*c+a*b*d+a*e*f+a*e*g = a*(b*(c+d)+e*(f+g)) := by ring

end AimeMultiscale

namespace AimeMultiscale

/-- Signed jump composition in any group. -/
theorem signed_jump_compose {G : Type*} [Group G] (a : G) (j k : ℤ) :
    a^j * a^k = a^(j+k) := by
  rw [zpow_add]

theorem signed_jump_cancel {G : Type*} [Group G] (a : G) (k : ℤ) :
    a^k * a^(-k) = 1 := by
  rw [← zpow_add]
  simp

/-- Both directions of an invertible rational affine relationship. -/
theorem affine_inverse_forward (a b x : ℚ) (ha : a ≠ 0) :
    (a*x+b-b)/a = x := by
  field_simp
  <;> ring

theorem affine_forward_inverse (a b y : ℚ) (ha : a ≠ 0) :
    a*((y-b)/a)+b = y := by
  field_simp
  <;> ring

/-- One retained quotient/remainder supplies the value, fold and difference. -/
theorem shared_positional_relation (B q r s : ℚ) :
    s*(B*q+r)-s*(q+r) = s*(B-1)*q := by ring

/-- Shared forward projection and summed reverse linear contributions. -/
theorem shared_reverse_linear (v u w g h : ℚ) :
    v*u*g+v*w*h = v*(u*g+w*h) := by ring

/-- Inclusion-exclusion for additive dependency costs, in indicator form. -/
theorem shared_dependency_cost (a b : Bool) (c : ℚ) :
    (if a || b then c else 0) =
      (if a then c else 0)+(if b then c else 0)-
      (if a && b then c else 0) := by
  cases a <;> cases b <;> simp

end AimeMultiscale

namespace AimeMultiscale

/-- An overlap is charged once in an additive avoided-work model. -/
theorem overlap_gain (a b overlap h : ℚ) :
    (a+b-overlap)-h = (a-h)+b-overlap := by ring

/-- Identical savings cannot be gained a second time; a new overhead reduces gain. -/
theorem duplicate_saving (w p h₁ h₂ : ℚ) (hh : 0 ≤ h₂) :
    w-p-h₁-h₂ ≤ w-p-h₁ := by linarith

/-- A marginal gain charges only new work and new setup. -/
theorem marginal_gain (w p h dw dp dh : ℚ) :
    ((w+dw)-(p+dp)-(h+dh))-(w-p-h) = dw-dp-dh := by ring

/-- Nonnegative future costs give an optimistic upper bound for pruning. -/
theorem overlap_upper_bound (w p h dw dp dh : ℚ)
    (hp : 0 ≤ dp) (hh : 0 ≤ dh) :
    (w+dw)-(p+dp)-(h+dh) ≤ w+dw-p-h := by linarith

end AimeMultiscale

namespace AimeMultiscale

/-- Additive work contribution of a node that is required at least once. -/
def activeCost (r : ℕ) (c : ℚ) : ℚ := if r = 0 then 0 else c

theorem activeCost_add_ref (r : ℕ) (c : ℚ) :
    activeCost (r+1) c - activeCost r c = (if r = 0 then c else 0) := by
  cases r <;> simp [activeCost]

theorem activeCost_remove_ref (r : ℕ) (c : ℚ) :
    activeCost r c - activeCost (r+1) c = (if r = 0 then -c else 0) := by
  cases r <;> simp [activeCost]

/-- Unchanged inputs to a pure binary operator imply unchanged output. -/
theorem unchanged_binary {A B C : Type*} (f : A → B → C)
    (x x' : A) (y y' : B) (hx : x' = x) (hy : y' = y) :
    f x' y' = f x y := by rw [hx, hy]

/-- Disjoint dependency sets have additive costs; pointwise indicator form. -/
theorem disjoint_dependency_cost (a b : Bool) (c : ℚ)
    (h : (a && b) = false) :
    (if a || b then c else 0) =
      (if a then c else 0)+(if b then c else 0) := by
  cases a <;> cases b <;> simp_all

end AimeMultiscale

namespace AimeMultiscale
open scoped BigOperators

/-- Opposing changes preserve the input of any pure function. -/
theorem cancel_before_eval {A : Type*} (f : ℚ → A) (x d : ℚ) :
    f (x+d-d) = f x := by
  congr 1
  ring

/-- Equal weights allow cancellation before weighted multiplication. -/
theorem paired_delta (w x y d e : ℚ) :
    w*(x+d)+w*(y+e) = (w*x+w*y)+w*(d+e) := by ring

/-- An arbitrary finite zero-sum change leaves the aggregate unchanged. -/
theorem zero_sum_change {I : Type*} [Fintype I]
    (x d : I → ℚ) (h : ∑ i, d i = 0) :
    (∑ i, (x i+d i)) = ∑ i, x i := by
  rw [Finset.sum_add_distrib, h, add_zero]

/-- A record move affects exactly the half-open interval between old and new values. -/
theorem rank_move_up (a b q : ℕ) (h : a ≤ b) :
    ((if b ≤ q then (1 : ℤ) else 0) -
      (if a ≤ q then 1 else 0)) =
      (if a ≤ q ∧ q < b then -1 else 0) := by
  by_cases ha : a ≤ q <;> by_cases hb : b ≤ q <;> simp_all <;> omega

end AimeMultiscale

namespace AimeMultiscale

/-- Equal sufficient representations imply equal downstream results. -/
theorem invariant_factor {A B C : Type*} (phi : A → B) (g : B → C)
    (x y : A) (h : phi x = phi y) :
    g (phi x) = g (phi y) := by rw [h]

/-- Relative coordinates are invariant under common translation. -/
theorem relative_translation (a b c : ℚ) :
    (a+c)-(b+c) = a-b := by ring

/-- Common positive rescaling cancels in a normalized ratio. -/
theorem normalized_scale (a b c : ℚ) (hb : b ≠ 0) (hc : c ≠ 0) :
    (c*a)/(c*b) = a/b := by
  field_simp
  <;> ring

end AimeMultiscale

namespace AimeMultiscale

/-- Equal jump classes remain equal at every coarser divisible scale. -/
theorem jump_equiv_coarsen (x y d e : ℕ) (hd : 0 < d) (he : 0 < e)
    (h : NineJump.ceilDiv x d = NineJump.ceilDiv y d) :
    NineJump.ceilDiv x (d*e) = NineJump.ceilDiv y (d*e) := by
  rw [← NineJump.ceilDiv_nested x d e hd he,
      ← NineJump.ceilDiv_nested y d e hd he, h]

/-- A nonempty positive jump class is exactly a half-open interval. -/
theorem jump_class_interval (n d k : ℕ) (hd : 0 < d) :
    NineJump.ceilDiv n d = k+1 ↔ k*d < n ∧ n ≤ (k+1)*d := by
  have h₁ := NineJump.ceilDiv_le_iff n d k hd
  have h₂ := NineJump.ceilDiv_le_iff n d (k+1) hd
  omega

end AimeMultiscale

namespace AimeMultiscale

/-- Expected cost of an exact reuse probe relative to direct execution. -/
theorem recognition_gain (p c h m : ℚ) :
    c - (p*h+(1-p)*(c+m)) = p*(c-h)-(1-p)*m := by ring

/-- A profitable probe must exceed the break-even probability when denominator is positive. -/
theorem recognition_threshold (p c h m : ℚ) (hd : 0 < c-h+m) :
    0 < p*(c-h)-(1-p)*m ↔ m/(c-h+m) < p := by
  rw [div_lt_iff₀ hd]
  constructor <;> intro h₁ <;> nlinarith

end AimeMultiscale

namespace AimeMultiscale

/-- Difference bounds suffice for a guaranteed positive gain. -/
theorem decision_interval (w c wl wu cl cu : ℚ)
    (hw₁ : wl ≤ w) (hw₂ : w ≤ wu) (hc₁ : cl ≤ c) (hc₂ : c ≤ cu) :
    wl-cu ≤ w-c ∧ w-c ≤ wu-cl := by
  constructor <;> linarith

theorem positive_lower_decision (g lo : ℚ) (h : lo ≤ g) (hp : 0 < lo) :
    0 < g := by linarith

theorem nonpositive_upper_decision (g hi : ℚ) (h : g ≤ hi) (hp : hi ≤ 0) :
    g ≤ 0 := by linarith

/-- If all attainable gross gains are below the next total cost, deeper
    investigation cannot justify a strictly positive net gain. -/
theorem recognition_budget_stop (g hi spent next : ℚ)
    (hg : g ≤ hi) (hs : hi ≤ spent+next) :
    g-spent-next ≤ 0 := by linarith

end AimeMultiscale

namespace AimeMultiscale

/-- Matched factorial cost interaction: individual gains plus interaction equal combined gain. -/
theorem amplification_identity (t00 t10 t01 t11 : ℚ) :
    t00-t11 = (t00-t10)+(t00-t01)+(t10+t01-t00-t11) := by ring

theorem amplification_positive (t00 t10 t01 t11 : ℚ) :
    0 < t10+t01-t00-t11 ↔ (t00-t10)+(t00-t01) < t00-t11 := by
  constructor <;> intro h <;> linarith

/-- Bounds for the matched cost interaction. -/
theorem amplification_bounds (a b c d al au bl bu cl cu dl du : ℚ)
    (ha₁ : al ≤ a) (ha₂ : a ≤ au) (hb₁ : bl ≤ b) (hb₂ : b ≤ bu)
    (hc₁ : cl ≤ c) (hc₂ : c ≤ cu) (hd₁ : dl ≤ d) (hd₂ : d ≤ du) :
    bl+cl-au-du ≤ b+c-a-d ∧ b+c-a-d ≤ bu+cu-al-dl := by
  constructor <;> linarith

/-- Signed-byte multiplication from an unsigned translated input and a shared correction. -/
theorem translated_dot_term (x w : ℤ) :
    (x+128)*w-128*w = x*w := by ring

end AimeMultiscale

namespace AimeMultiscale

/-- Fixed-denominator multiplication, used by the scaled graph executor. -/
theorem scaled_graph_mul (a b d e : ℚ) (hd : d ≠ 0) (he : e ≠ 0) :
    (a/d)*(b/e) = (a*b)/(d*e) := by
  field_simp
  <;> ring

/-- Fixed-denominator addition via a shared multiple. -/
theorem scaled_graph_add (a b d e m : ℚ) (hd : d ≠ 0) (he : e ≠ 0)
    (hm : m ≠ 0) :
    a/d+b/e = (a*(m/d)+b*(m/e))/m := by
  field_simp
  <;> ring

/-- Rebase cached relative scores when the reference key changes. -/
theorem relative_score_rebase (s oldAnchor newAnchor : ℤ) :
    (s-oldAnchor)+(oldAnchor-newAnchor) = s-newAnchor := by ring

/-- Changing one raw score does not affect another relative score when its anchor is fixed. -/
theorem relative_score_local (s anchor delta : ℤ) :
    (s+delta)-anchor = (s-anchor)+delta := by ring

end AimeMultiscale

namespace AimeMultiscale

/-- Reordering independent evaluations and restoring their indices preserves results. -/
theorem reorder_restore {I A B : Type*} (e : I ≃ I) (x : I → A) (f : A → B) (i : I) :
    f (x (e (e.symm i))) = f (x i) := by simp

/-- Opposite weight vectors may share a signed aggregate. -/
theorem signed_factor_group (x y w : ℤ) :
    x*w + y*(-w) = (x-y)*w := by ring

/-- Two signed-byte planes preserve the exact weighted result. -/
theorem byte_plane_dot (lo hi w : ℤ) :
    (lo+256*hi)*w = lo*w+256*(hi*w) := by ring

end AimeMultiscale

namespace AimeMultiscale

/-- Combining two equal-score masses preserves normalized value aggregation.
    Algebraic identity; no claim about floating-point rounding. -/
theorem grouped_normalization_pair (p q v₁ v₂ v₃ : ℚ) :
    (p*v₁+p*v₂+q*v₃)/(p+p+q) =
    (p*(v₁+v₂)+q*v₃)/(2*p+q) := by
  congr 1 <;> ring

/-- A nonzero remainder requires exactly one increment in a positional jump. -/
theorem positional_remainder_ceiling (n d q r : ℕ)
    (hd : 0 < d) (hr : r < d) (hn : n = q*d+r) :
    NineJump.ceilDiv n d = q + (if r = 0 then 0 else 1) := by
  by_cases hz : r = 0
  · subst r
    have h₁ := NineJump.ceilDiv_le_iff n d q hd
    have h₂ := NineJump.ceilDiv_le_iff n d (NineJump.ceilDiv n d) hd
    simp only [if_true, add_zero]
    have hu : NineJump.ceilDiv n d ≤ q := h₁.mpr (by omega)
    have hl : n ≤ NineJump.ceilDiv n d * d := h₂.mp (le_refl _)
    by_contra h
    have ht : NineJump.ceilDiv n d < q := by omega
    have hm := Nat.mul_lt_mul_of_pos_right ht hd
    omega
  · simp only [if_neg hz]
    have h₁ := NineJump.ceilDiv_le_iff n d (q+1) hd
    have h₂ := NineJump.ceilDiv_le_iff n d q hd
    have hu : NineJump.ceilDiv n d ≤ q+1 := h₁.mpr (by rw [Nat.add_mul]; omega)
    have hl : ¬ NineJump.ceilDiv n d ≤ q := by
      intro h
      have hh := h₂.mp h
      omega
    omega

end AimeMultiscale

namespace AimeMultiscale

/-- Subtractive Karatsuba identity, independent of the positional base. -/
theorem subtractive_product (a b c d B : ℤ) :
    (a*B+b)*(c*B+d) =
      (a*c)*B^2 + (a*c+b*d+(a-b)*(d-c))*B+b*d := by ring

/-- A quotient estimate at most one below the true quotient can be corrected
    by comparing its residual against the positive divisor. -/
theorem one_step_quotient_correction (x d q r : ℤ)
    (hd : 0 < d) (hr : 0 ≤ r) (hrd : r < 2*d)
    (hx : x = q*d+r) :
    x = (q+(if d ≤ r then 1 else 0))*d +
        (if d ≤ r then r-d else r) ∧
    0 ≤ (if d ≤ r then r-d else r) ∧
    (if d ≤ r then r-d else r) < d := by
  by_cases h : d ≤ r
  · simp only [if_pos h]
    constructor
    · rw [hx]
      ring
    · constructor <;> linarith
  · simp only [if_neg h, add_zero]
    exact ⟨hx, hr, lt_of_not_ge h⟩

end AimeMultiscale
