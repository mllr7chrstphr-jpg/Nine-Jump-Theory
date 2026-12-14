import Mathlib

namespace NineJump.Unified

/-- Reverse division by a near-base factor: multiplication by B-1. -/
theorem near_base_multiply (B n : ℕ) (h : 1 ≤ B) :
    (B - 1) * n + n = B * n := by
  have hb : B - 1 + 1 = B := by omega
  calc
    (B - 1) * n + n = (B - 1 + 1) * n := by ring
    _ = B * n := by rw [hb]

theorem inverse_near_base (B n : ℕ) (h : 1 ≤ B) :
    B * n - n = (B - 1) * n := by
  have he := near_base_multiply B n h
  omega

/-- Reverse a quotient/remainder representation, with uniqueness. -/
theorem reconstruct_division (d q r : ℕ) (hd : 0 < d) (hr : r < d) :
    (d*q+r)/d = q ∧ (d*q+r)%d = r := by
  constructor
  · rw [Nat.mul_add_div hd, Nat.div_eq_of_lt hr, Nat.add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

/-- Incremental modular verification, expressed over integers to allow signed deltas. -/
theorem residue_delta (n delta d : ℤ) :
    (n + delta) % d = (n % d + delta % d) % d :=
  Int.add_emod n delta d

/-- Incremental parity update in any characteristic-two ring. -/
theorem parity_delta {R : Type*} [CommRing R] [CharP R 2] (p a b : R) :
    p + a + a + b = p + b := by
  have ht : (2 : R) = 0 := CharP.cast_eq_zero R 2
  calc
    p+a+a+b = p + (2:R)*a + b := by ring
    _ = p+b := by rw [ht]; ring

/-- A polynomial and its remainder agree at any root of the divisor.
The hypothesis is the division decomposition, so no field assumptions are needed. -/
theorem polynomial_remainder_eval {R : Type*} [CommRing R]
    (f q g r : Polynomial R) (a : R)
    (h : f = q*g+r) (ha : g.eval a = 0) :
    f.eval a = r.eval a := by
  rw [h, Polynomial.eval_add, Polynomial.eval_mul, ha, mul_zero, zero_add]

/-- Fused polynomial updates are sound by distributivity. -/
theorem polynomial_update {R : Type*} [CommRing R] (a b k w : R) :
    (a+b)*k+w = a*k+b*k+w := by ring

/-- Direct reconstruction from three characteristic-two terms. -/
theorem xor_reconstruction {R : Type*} [CommRing R] [CharP R 2] (a b c : R) :
    (a+b+c)+b+c = a := by
  have ht : (2 : R) = 0 := CharP.cast_eq_zero R 2
  calc
    (a+b+c)+b+c = a+(2:R)*b+(2:R)*c := by ring
    _ = a := by rw [ht]; ring

/-- Near-base multiplication of two signed offsets. -/
theorem near_base_pair (B a b : ℤ) :
    (B-a)*(B-b) = B*(B-a-b)+a*b := by ring

/-- Reverse a fold with the quotient retained. -/
theorem unfold_exact (B N : ℕ) (hB : 1 ≤ B) :
    (B-1)*(N/B)+(N/B+N%B) = N := by
  have h := near_base_multiply B (N/B) hB
  have hd := Nat.mod_add_div N B
  omega

/-- Combining unreduced polynomial representatives preserves congruence. -/
theorem combine_representatives {R : Type*} [CommRing R]
    (a b g u v k : R) :
    (a+g*u)*k+(b+g*v) = a*k+b+g*(u*k+v) := by ring

/-- Carryless near-base arithmetic is addition in characteristic two. -/
theorem char_two_near_base {R : Type*} [CommRing R] [CharP R 2]
    (B n : R) : (B+1)*n = B*n+n := by ring

/-- A folding step transports a known quotient into the final quotient. -/
theorem fold_quotient_transport (d h l t r : ℕ)
    (he : h + l = d*t+r) :
    (d+1)*h+l = d*(h+t)+r := by
  calc
    (d+1)*h+l = d*h+(h+l) := by ring
    _ = d*(h+t)+r := by rw [he]; ring

/-- Two base digits require at most two divisor subtractions. -/
theorem fold_two_digit_bound (d h l : ℕ) (hh : h ≤ d) (hl : l ≤ d) :
    h+l ≤ 2*d := by omega

/-- Sparse multiplication expansion, independent of evaluation strategy. -/
theorem sparse_multiply {R : Type*} [CommRing R] (x a b c e : R) :
    x*(a+b+c+e) = x*a+x*b+x*c+x*e := by ring

/-- Offsets may be extracted from ordinary signed operands. -/
theorem extracted_offsets (B x y : ℤ) :
    x*y = B*(x+y-B)+(B-x)*(B-y) := by ring

/-- The incoming remainder plus a radix digit needs at most one subtraction. -/
theorem streaming_fold_bound (d r l : ℕ) (hr : r < d) (hl : l ≤ d) :
    r+l < 2*d := by omega

/-- If the sum crosses the divisor, subtracting once produces a canonical remainder. -/
theorem streaming_fold_correction (d r l : ℕ) (hr : r < d)
    (hl : l ≤ d) (hc : d ≤ r+l) :
    r+l-d < d := by omega

/-- A streaming step extends a valid quotient/remainder decomposition. -/
theorem streaming_step (d n q r l t s : ℕ)
    (hn : n = d*q+r) (hs : r+l = d*t+s) :
    (d+1)*n+l = d*((d+1)*q+r+t)+s := by
  rw [hn]
  calc
    (d+1)*(d*q+r)+l = d*((d+1)*q+r)+(r+l) := by ring
    _ = _ := by rw [hs]; ring

/-- A run of consecutive binary ones is represented by two signed powers. -/
theorem signed_run (R : Type*) [CommRing R] (x a b : R) :
    x*(a-b) = x*a-x*b := by ring

/-- Signed representatives give the same product modulo a positive modulus. -/
theorem signed_mod_product (d a b : ℤ) :
    ((d-a)*(d-b)) % d = (a*b) % d := by
  have h : (d-a)*(d-b) = d*(d-a-b)+a*b := by ring
  rw [h, Int.add_emod, Int.mul_emod]
  simp

/-- Near-base modular multiplication, without constructing the large product. -/
theorem near_base_mod_product (d a b : ℤ) :
    ((d+1-a)*(d+1-b)) % d = ((1-a)*(1-b)) % d := by
  have h : (d+1-a)*(d+1-b) = d*(d+2-a-b)+(1-a)*(1-b) := by ring
  rw [h, Int.add_emod, Int.mul_emod]
  simp

/-- Pure streaming division state transition: at most one subtraction. -/
def streamStep (d : ℕ) (qr : ℕ × ℕ) (l : ℕ) : ℕ × ℕ :=
  if d ≤ qr.2+l then ((d+1)*qr.1+qr.2+1, qr.2+l-d)
  else ((d+1)*qr.1+qr.2, qr.2+l)

/-- Evaluate a sequence of radix digits in Horner order. -/
def streamValue (d : ℕ) (n : ℕ) (ls : List ℕ) : ℕ :=
  match ls with
  | [] => n
  | l::rest => streamValue d ((d+1)*n+l) rest

def streamDivide (d : ℕ) (qr : ℕ × ℕ) (ls : List ℕ) : ℕ × ℕ :=
  match ls with
  | [] => qr
  | l::rest => streamDivide d (streamStep d qr l) rest

/-- Inductive invariant for the entire list, starting from any valid state. -/
theorem stream_invariant (d : ℕ) (ls : List ℕ) (n q r : ℕ)
    (hn : n = d*q+r) (hr : r < d) (hl : ∀ l ∈ ls, l ≤ d) :
    streamValue d n ls =
      d*(streamDivide d (q,r) ls).1+(streamDivide d (q,r) ls).2 ∧
      (streamDivide d (q,r) ls).2 < d := by
  induction ls generalizing n q r with
  | nil => exact ⟨hn, hr⟩
  | cons l rest ih =>
    have hd : l ≤ d := hl l (by simp)
    have ht : ∀ x ∈ rest, x ≤ d := by
      intro x hx
      exact hl x (by simp [hx])
    simp only [streamValue, streamDivide, streamStep, Prod.fst, Prod.snd]
    split
    · rename_i hc
      have hs : r+l = d*1+(r+l-d) := by omega
      exact ih ((d+1)*n+l) ((d+1)*q+r+1) (r+l-d)
        (streaming_step d n q r l 1 (r+l-d) hn hs)
        (streaming_fold_correction d r l hr hd hc) ht
    · rename_i hc
      have hs : r+l = d*0+(r+l) := by simp
      have he := streaming_step d n q r l 0 (r+l) hn hs
      simp only [add_zero] at he
      exact ih ((d+1)*n+l) ((d+1)*q+r) (r+l) he (by omega) ht

/-- Whole-list quotient and remainder correctness for a positive divisor. -/
theorem stream_correct (d : ℕ) (ls : List ℕ) (hd : 0 < d)
    (hl : ∀ l ∈ ls, l ≤ d) :
    let qr := streamDivide d (0,0) ls
    (streamValue d 0 ls)/d = qr.1 ∧
    (streamValue d 0 ls)%d = qr.2 := by
  dsimp only
  have h := stream_invariant d ls 0 0 0 (by simp) hd hl
  rw [h.1]
  exact reconstruct_division d _ _ hd h.2

/-- Generalized near-base folding preserves the integer residue. -/
theorem pseudo_mersenne_fold (d c h l : ℤ) :
    ((d+c)*h+l) % d = (c*h+l) % d := by
  have he : (d+c)*h+l = d*h+(c*h+l) := by ring
  rw [he, Int.add_emod, Int.mul_emod]
  simp

/-- A nonzero high digit strictly decreases under a fold when c < B. -/
theorem pseudo_fold_decreases (B c h l : ℕ)
    (hc : c < B) (hh : 0 < h) :
    c*h+l < B*h+l := by
  have hm : c*h < B*h := Nat.mul_lt_mul_of_pos_right hc hh
  omega

/-- Once below the base, at most one subtraction is needed if B ≤ 2D. -/
theorem pseudo_final_bound (B d n : ℕ) (hb : B ≤ 2*d)
    (hn : n < B) (hd : d ≤ n) :
    n-d < d := by omega

/-- A fold also transports the removed multiple of the modulus. -/
theorem pseudo_fold_quotient (d c h l q r : ℕ)
    (he : c*h+l = d*q+r) :
    (d+c)*h+l = d*(h+q)+r := by
  calc
    (d+c)*h+l = d*h+(c*h+l) := by ring
    _ = d*(h+q)+r := by rw [he]; ring

/-- Signed offsets above or below the radix preserve the quotient decomposition. -/
theorem signed_fold_step (d c h l q : ℤ) :
    d*q+(d+c)*h+l = d*(q+h)+(c*h+l) := by ring

/-- Signed folding decreases a magnitude bound whenever the high part is nonzero. -/
theorem signed_magnitude_bound (B C H L : ℕ)
    (hc : C < B) (hh : 0 < H) :
    C*H+L < B*H+L := by
  have hm := Nat.mul_lt_mul_of_pos_right hc hh
  omega

/-- A valid signed reduction trace accumulates the removed quotient.
The terminal state may include individual signed modulus corrections. -/
inductive SignedTrace (d : ℤ) : ℤ → ℤ → ℤ → Prop
  | done (p : ℤ) : SignedTrace d p 0 p
  | step (p h next q r : ℤ) (hp : p = d*h+next)
      (rest : SignedTrace d next q r) : SignedTrace d p (h+q) r

theorem signed_trace_invariant (d p q r : ℤ)
    (tr : SignedTrace d p q r) : p = d*q+r := by
  induction tr with
  | done p => ring
  | step p h next q r hp rest ih =>
    calc
      p = d*h+next := hp
      _ = d*(h+q)+r := by rw [ih]; ring

/-- A trace ending in a canonical remainder preserves the original residue. -/
theorem signed_trace_remainder (d p q r : ℤ) (hd : 0 < d)
    (hr : 0 ≤ r) (hlt : r < d) (tr : SignedTrace d p q r) :
    p % d = r := by
  have he := signed_trace_invariant d p q r tr
  rw [he, Int.add_emod, Int.mul_emod]
  simp [Int.emod_eq_of_lt hr hlt]

/-- A signed final value strictly between -2D and 2D can be normalized
by at most two additions or subtractions of D. -/
theorem signed_final_correction (d n : ℤ) (hd : 0 < d)
    (hl : -2*d < n) (hh : n < 2*d) :
    (0 ≤ n ∧ n < d) ∨
    (0 ≤ n+d ∧ n+d < d) ∨
    (0 ≤ n+2*d ∧ n+2*d < d) ∨
    (0 ≤ n-d ∧ n-d < d) := by omega

/-- Signed streaming quotient transport for one incoming radix digit. -/
theorem signed_stream_step (d c n q r l t s : ℤ)
    (hn : n = d*q+r) (hs : c*r+l = d*t+s) :
    (d+c)*n+l = d*((d+c)*q+r+t)+s := by
  rw [hn]
  calc
    (d+c)*(d*q+r)+l = d*((d+c)*q+r)+(c*r+l) := by ring
    _ = _ := by rw [hs]; ring

/-- A coefficient may be split into signed terms before folding. -/
theorem coefficient_split {R : Type*} [CommRing R] (a b h l : R) :
    (a-b)*h+l = a*h-b*h+l := by ring

/-- Two consecutive radix digits can be folded in one operation. -/
theorem two_digit_fold (d c h a b : ℤ) :
    (d+c)*((d+c)*h+a)+b =
      d*((d+2*c)*h+a)+(c*c*h+c*a+b) := by ring

/-- Reference aggregation for an arbitrary finite list of signed offsets. -/
theorem reference_sum (a : ℤ) (xs : List ℤ) :
    (xs.map (fun x => a+x)).sum = (xs.length : ℤ)*a+xs.sum := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [ih]
    ring

/-- Affine block composition underlying repeated-digit modular folding. -/
theorem affine_compose {R : Type*} [CommRing R] (r p q g h a : R) :
    (r*p+a*g)*q+a*h = r*(p*q)+a*(g*q+h) := by ring

/-- Reference decomposition of a weighted sum of two terms. -/
theorem weighted_reference {R : Type*} [CommRing R] (a x y p q : R) :
    p*(a+x)+q*(a+y) = a*(p+q)+p*x+q*y := by ring

/-- A product of powers with a common base is one power of the exponent sum. -/
theorem power_aggregation {R : Type*} [Monoid R] (a : R) (es : List ℕ) :
    (es.map (fun e => a^e)).prod = a^es.sum := by
  induction es with
  | nil => simp
  | cons e rest ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [ih, pow_add]

/-- Unequal factors with known base powers and residual factors can be grouped. -/
theorem power_residual_pair {R : Type*} [CommMonoid R]
    (a u v : R) (m n : ℕ) :
    (a^m*u)*(a^n*v) = a^(m+n)*(u*v) := by
  rw [pow_add]
  ac_rfl

/-- Weighted arithmetic-sequence aggregation over a ring. -/
theorem arithmetic_weight_pair {R : Type*} [CommRing R]
    (a d i j p q : R) :
    p*(a+i*d)+q*(a+j*d) = a*(p+q)+d*(p*i+q*j) := by ring

/-- Extend the affine Horner representation of a sequence by one term. -/
theorem arithmetic_horner_step {R : Type*} [CommRing R]
    (a d i B r g h : R) (he : r = a*g+d*h) :
    B*r+(a+i*d) = a*(B*g+1)+d*(B*h+i) := by
  rw [he]
  ring

/-- Affine descriptors form an associative composition operation. -/
def descriptorJoin {R : Type*} [CommRing R] (a b : R × R) : R × R :=
  (a.1*b.1, a.2*b.1+b.2)

theorem descriptor_assoc {R : Type*} [CommRing R] (a b c : R × R) :
    descriptorJoin (descriptorJoin a b) c =
      descriptorJoin a (descriptorJoin b c) := by
  apply Prod.ext <;> simp [descriptorJoin] <;> ring

theorem descriptor_identity {R : Type*} [CommRing R] (a : R × R) :
    descriptorJoin (1,0) a = a ∧ descriptorJoin a (1,0) = a := by
  constructor <;> apply Prod.ext <;> simp [descriptorJoin]

/-- Evaluating the joined descriptor is equivalent to successive updates. -/
theorem descriptor_eval {R : Type*} [CommRing R] (a b : R × R) (x : R) :
    x*(descriptorJoin a b).1+(descriptorJoin a b).2 =
      (x*a.1+a.2)*b.1+b.2 := by
  simp [descriptorJoin]
  ring

/-- A point edit changes only its weighted contribution. -/
theorem descriptor_edit {R : Type*} [CommRing R] (p w a b q : R) :
    (p+b*w+q)-(p+a*w+q) = (b-a)*w := by ring

/-- Recursive information expression with literal affine transformations. -/
inductive DescriptorTree (R : Type*) where
  | leaf : R × R → DescriptorTree R
  | cat : DescriptorTree R → DescriptorTree R → DescriptorTree R

def treeDescriptor {R : Type*} [CommRing R] : DescriptorTree R → R × R
  | .leaf a => a
  | .cat a b => descriptorJoin (treeDescriptor a) (treeDescriptor b)

def treeApply {R : Type*} [CommRing R] : DescriptorTree R → R → R
  | .leaf a, x => x*a.1+a.2
  | .cat a b, x => treeApply b (treeApply a x)

/-- A cached tree descriptor agrees with recursive application. -/
theorem tree_descriptor_correct {R : Type*} [CommRing R]
    (t : DescriptorTree R) (x : R) :
    x*(treeDescriptor t).1+(treeDescriptor t).2 = treeApply t x := by
  induction t generalizing x with
  | leaf a => rfl
  | cat a b ia ib =>
    simp only [treeDescriptor, treeApply]
    rw [descriptor_eval, ia, ib]

/-- Squaring a descriptor applies its transformation twice. -/
theorem descriptor_square {R : Type*} [CommRing R] (a : R × R) (x : R) :
    x*(descriptorJoin a a).1+(descriptorJoin a a).2 =
      (x*a.1+a.2)*a.1+a.2 :=
  descriptor_eval a a x

/-- Repetition can be regrouped without changing the transformation. -/
theorem descriptor_double_pair {R : Type*} [CommRing R] (a b : R × R) :
    descriptorJoin (descriptorJoin a b) (descriptorJoin a b) =
      descriptorJoin a (descriptorJoin b (descriptorJoin a b)) :=
  descriptor_assoc a b (descriptorJoin a b)

/-- A cached zero-byte transform contributes no residue when applied to zero. -/
theorem zero_descriptor_join {R : Type*} [CommRing R] (p q : R) :
    descriptorJoin (p,0) (q,0) = (p*q,0) := by
  simp [descriptorJoin]

/-- A reusable zero-block factor may be combined with any input descriptor. -/
theorem cached_factor_eval {R : Type*} [CommRing R] (a : R × R) (p : R) :
    descriptorJoin a (p,0) = (a.1*p,a.2*p) := by
  simp [descriptorJoin]

/-- Updating the cached transform on append preserves sequential evaluation. -/
theorem state_append {R : Type*} [CommRing R] (a b : R × R) :
    (descriptorJoin a b).2 = a.2*b.1+b.2 := rfl

/-- Two changes to the same position collapse into one net change. -/
theorem state_edit_chain {R : Type*} [CommRing R] (r w a b c : R) :
    (r+(b-a)*w)+(c-b)*w = r+(c-a)*w := by ring

/-- Disjoint weighted edits commute. -/
theorem state_edits_commute {R : Type*} [CommRing R] (r u v a b c d : R) :
    (r+(b-a)*u)+(d-c)*v = (r+(d-c)*v)+(b-a)*u := by ring

/-- Factor a uniform difference out of any finite list of positional weights. -/
theorem uniform_weighted_change {R : Type*} [CommRing R] (d : R) (ws : List R) :
    (ws.map (fun w => d*w)).sum = d*ws.sum := by
  induction ws with
  | nil => simp
  | cons w rest ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    ring

/-- The net contribution of a range replacement is its difference, shifted by the suffix. -/
theorem range_replacement {R : Type*} [CommRing R]
    (pre old new weight suffix : R) :
    (pre + new*weight + suffix) - (pre + old*weight + suffix) =
      (new-old)*weight := by ring

/-- Geometric weights may be composed across adjacent ranges. -/
theorem range_weights_join {R : Type*} [CommRing R]
    (d g h p : R) :
    d*(g*p+h) = (d*g)*p+d*h := by ring

/-- First and second raw moments under a scalar affine transformation. -/
theorem affine_moment_pair {R : Type*} [CommRing R] (a b x y : R) :
    (a*x+b)^2+(a*y+b)^2 =
      a^2*(x^2+y^2)+2*a*b*(x+y)+2*b^2 := by ring

theorem affine_weighted_update {R : Type*} [CommRing R] (a b x y w v : R) :
    w*(a*x+b)+v*(a*y+b) = a*(w*x+v*y)+b*(w+v) := by ring

theorem affine_compose_update {R : Type*} [CommRing R] (a b c d x : R) :
    c*(a*x+b)+d = (c*a)*x+(c*b+d) := by ring

/-- Distinguish a power of a power from a right-associated exponent tower. -/
theorem nested_power_product {R : Type*} [Monoid R] (a : R) (m n : ℕ) :
    (a^m)^n = a^(m*n) := by rw [pow_mul]

/-- Composed affine maps preserve first moments without materializing the array. -/
theorem affine_sum_compose {R : Type*} [CommRing R] (a b c d s n : R) :
    c*(a*s+b*n)+d*n = (c*a)*s+(c*b+d)*n := by ring

/-- Composed affine maps preserve second raw moments. -/
theorem affine_square_compose {R : Type*} [CommRing R]
    (a b c d s q n : R) :
    c^2*(a^2*q+2*a*b*s+b^2*n)+2*c*d*(a*s+b*n)+d^2*n =
      (c*a)^2*q+2*(c*a)*(c*b+d)*s+(c*b+d)^2*n := by ring

/-- Linear reference semantics for repeating an affine descriptor. -/
def descriptorRepeat {R : Type*} [CommRing R] (a : R × R) : ℕ → R × R
  | 0 => (1,0)
  | n+1 => descriptorJoin (descriptorRepeat a n) a

theorem descriptor_repeat_add {R : Type*} [CommRing R] (a : R × R) (m n : ℕ) :
    descriptorRepeat a (m+n) =
      descriptorJoin (descriptorRepeat a m) (descriptorRepeat a n) := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, descriptorRepeat]
    exact ((descriptor_identity (descriptorRepeat a m)).2).symm
  | succ n ih =>
    rw [Nat.add_succ]
    simp only [descriptorRepeat]
    rw [ih, descriptor_assoc]

/-- Evaluate a binary exponent with least significant bit at the head. -/
def descriptorBits {R : Type*} [CommRing R] (a : R × R) : List Bool → R × R
  | [] => (1,0)
  | b::bs =>
    let t := descriptorBits a bs
    let sq := descriptorJoin t t
    if b then descriptorJoin sq a else sq

/-- The bit list is interpreted least significant bit first. -/
def descriptorBitValue : List Bool → ℕ
  | [] => 0
  | b::bs => 2 * descriptorBitValue bs + (if b then 1 else 0)

theorem descriptor_bits_correct {R : Type*} [CommRing R]
    (a : R × R) (bs : List Bool) :
    descriptorBits a bs = descriptorRepeat a (descriptorBitValue bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have h : descriptorRepeat a (2 * descriptorBitValue bs) =
        descriptorJoin (descriptorRepeat a (descriptorBitValue bs))
          (descriptorRepeat a (descriptorBitValue bs)) := by
      rw [two_mul, descriptor_repeat_add]
    cases b <;> simp only [descriptorBits, descriptorBitValue, Bool.false_eq_true,
      if_false, if_true, Nat.add_zero, ih]
    · exact h.symm
    · rw [descriptorRepeat, h]

/-- Replacing one record updates the second moment by its squared difference. -/
theorem record_square_update {R : Type*} [CommRing R] (s x y : R) :
    (s+x^2)+(y^2-x^2) = s+y^2 := by ring

/-- Two successive replacements collapse to the same net second moment. -/
theorem record_square_chain {R : Type*} [CommRing R] (s x y z : R) :
    (s+(y^2-x^2))+(z^2-y^2) = s+(z^2-x^2) := by ring

/-- Affine summary after replacing a record agrees with direct recomputation. -/
theorem record_affine_square_update {R : Type*} [CommRing R]
    (a b s q n x y : R) :
    a^2*(q+y^2-x^2)+2*a*b*(s+y-x)+b^2*n =
      a^2*q+2*a*b*s+b^2*n+(a*y+b)^2-(a*x+b)^2 := by ring

/-- First moment of the entire transformed list, not merely a pair. -/
theorem affine_list_sum (a b : ℤ) (xs : List ℤ) :
    (xs.map (fun x => a*x+b)).sum =
      a*xs.sum+b*(xs.length : ℤ) := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [ih]
    ring

/-- Second raw moment of the entire transformed list. -/
theorem affine_list_square (a b : ℤ) (xs : List ℤ) :
    (xs.map (fun x => (a*x+b)^2)).sum =
      a^2*(xs.map (fun x => x^2)).sum+
      2*a*b*xs.sum+b^2*(xs.length : ℤ) := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [ih]
    ring

/-- Exact cached summary query for an arbitrary finite integer list. -/
def exactAffineSummary (a b : ℤ) (xs : List ℤ) : ℤ × ℤ :=
  (a*xs.sum+b*(xs.length : ℤ),
   a^2*(xs.map (fun x => x^2)).sum+
      2*a*b*xs.sum+b^2*(xs.length : ℤ))

theorem exact_affine_summary_correct (a b : ℤ) (xs : List ℤ) :
    exactAffineSummary a b xs =
      ((xs.map (fun x => a*x+b)).sum,
       (xs.map (fun x => (a*x+b)^2)).sum) := by
  unfold exactAffineSummary
  rw [affine_list_sum, affine_list_square]

/-- Exact raw moments are additive across disjoint record lists. -/
theorem list_moments_append (xs ys : List ℤ) :
    ((xs ++ ys).sum, ((xs ++ ys).map (fun x => x^2)).sum) =
      (xs.sum + ys.sum, (xs.map (fun x => x^2)).sum +
        (ys.map (fun x => x^2)).sum) := by
  simp [List.sum_append, List.map_append]

/-- Removing one occurrence and inserting its replacement preserves the moment invariant. -/
theorem list_moments_replace (xs : List ℤ) (x y : ℤ) :
    ((x::xs).sum + y-x, ((x::xs).map (fun z => z^2)).sum+y^2-x^2) =
      ((y::xs).sum, ((y::xs).map (fun z => z^2)).sum) := by
  apply Prod.ext <;> simp only [List.sum_cons, List.map_cons] <;> ring

/-- Inductive numerical bound for the native signed 32-bit sum. -/
theorem native_sum_step_bound (i s x : ℤ)
    (hi : 0 ≤ i) (hn : i < 2147483647)
    (hs₁ : -2147483648 * i ≤ s) (hs₂ : s ≤ 2147483647 * i)
    (hx₁ : -2147483648 ≤ x) (hx₂ : x ≤ 2147483647) :
    -2147483648 * (i+1) ≤ s+x ∧
    s+x ≤ 2147483647 * (i+1) ∧
    -9223372036854775808 ≤ s+x ∧ s+x ≤ 9223372036854775807 := by
  omega

/-- A codec copy step reads only already reconstructed bytes and fits the output. -/
theorem codec_copy_step_bound (off filled total m expected : ℕ)
    (h₁ : off+total ≤ expected) (h₂ : 0 < filled)
    (h₃ : filled < total) (h₄ : 0 < m)
    (h₅ : m ≤ filled) (h₆ : filled+m ≤ total) :
    off+m ≤ off+filled ∧ off+filled+m ≤ expected ∧ filled < filled+m := by
  omega

/-- A guarded descriptor length addition fits an unsigned 64-bit word. -/
theorem descriptor_length_bound (a b : ℕ)
    (hb : b ≤ 18446744073709551615)
    (ha : a ≤ 18446744073709551615-b) :
    a+b ≤ 18446744073709551615 := by
  omega

/-- Executable exact affine expression language. -/
inductive KernelExpr where
  | leaf : ℤ → ℤ → KernelExpr
  | seq : KernelExpr → KernelExpr → KernelExpr
  | repeatBits : KernelExpr → List Bool → KernelExpr

def kernelCompile : KernelExpr → ℤ × ℤ
  | .leaf a b => (a,b)
  | .seq u v => descriptorJoin (kernelCompile u) (kernelCompile v)
  | .repeatBits u bs => descriptorBits (kernelCompile u) bs

def kernelReference : KernelExpr → ℤ × ℤ
  | .leaf a b => (a,b)
  | .seq u v => descriptorJoin (kernelReference u) (kernelReference v)
  | .repeatBits u bs => descriptorRepeat (kernelReference u) (descriptorBitValue bs)

theorem kernel_compile_correct (e : KernelExpr) :
    kernelCompile e = kernelReference e := by
  induction e with
  | leaf a b => rfl
  | seq u v hu hv => simp only [kernelCompile, kernelReference, hu, hv]
  | repeatBits u bs hu =>
    simp only [kernelCompile, kernelReference, hu]
    exact descriptor_bits_correct (kernelReference u) bs

def kernelEval (e : KernelExpr) (x : ℤ) : ℤ :=
  x*(kernelCompile e).1+(kernelCompile e).2

theorem kernel_eval_correct (e : KernelExpr) (x : ℤ) :
    kernelEval e x = x*(kernelReference e).1+(kernelReference e).2 := by
  simp only [kernelEval, kernel_compile_correct]

/-- Positional evaluation, defined by direct recursion on bytes. -/
def positionalValue (base : ℤ) : List ℤ → ℤ → ℤ
  | [], acc => acc
  | x::xs, acc => positionalValue base xs (acc*base+x)

/-- Compile a byte list into its exact affine positional descriptor. -/
def positionalCompile (base : ℤ) : List ℤ → ℤ × ℤ
  | [] => (1,0)
  | x::xs => descriptorJoin (base,x) (positionalCompile base xs)

theorem positional_compile_correct (base : ℤ) (xs : List ℤ) (acc : ℤ) :
    acc*(positionalCompile base xs).1+(positionalCompile base xs).2 =
      positionalValue base xs acc := by
  induction xs generalizing acc with
  | nil => simp [positionalCompile, positionalValue]
  | cons x xs ih =>
    simp only [positionalCompile, positionalValue]
    rw [descriptor_eval]
    exact ih (acc*base+x)

/-- Executable incremental summary with count and two raw moments. -/
def momentKernel : List ℤ → ℕ × ℤ × ℤ
  | [] => (0,0,0)
  | x::xs =>
    let (n,s,q) := momentKernel xs
    (n+1,s+x,q+x^2)

theorem moment_kernel_correct (xs : List ℤ) :
    momentKernel xs = (xs.length,xs.sum,(xs.map (fun x => x^2)).sum) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [momentKernel, ih, List.length_cons, List.sum_cons, List.map_cons]
    congr 2 <;> ring

/-- A checked mathematical byte assignment, with half-open bounds. -/
def rangeAssignKernel (xs : List ℤ) (lo hi : ℕ) (v : ℤ) : Option (List ℤ) :=
  if lo ≤ hi ∧ hi ≤ xs.length ∧ 0 ≤ v ∧ v ≤ 255 then
    some (xs.take lo ++ List.replicate (hi-lo) v ++ xs.drop hi)
  else none

theorem range_assign_length (xs ys : List ℤ) (lo hi : ℕ) (v : ℤ)
    (h : rangeAssignKernel xs lo hi v = some ys) :
    ys.length = xs.length := by
  unfold rangeAssignKernel at h
  split at h
  next hc =>
    have he := Option.some.inj h
    rw [← he]
    simp only [List.length_append, List.length_take, List.length_replicate, List.length_drop]
    omega
  next hc => contradiction

/-- A streaming quotient digit computed using a near-radix offset
preserves the division reconstruction invariant. -/
theorem stream_digit_invariant (d c r digit q rem : ℤ)
    (h : r*c+digit = q*d+rem) :
    r*(d+c)+digit = (r+q)*d+rem := by
  calc
    r*(d+c)+digit = r*d+(r*c+digit) := by ring
    _ = r*d+(q*d+rem) := by rw [h]
    _ = (r+q)*d+rem := by ring

/-- Appending a digit preserves the full streaming quotient invariant. -/
theorem stream_accumulate_invariant (d base p q r digit qnext rnext : ℤ)
    (h : p=q*d+r) (hs : r*base+digit=qnext*d+rnext) :
    p*base+digit=(q*base+qnext)*d+rnext := by
  calc
    p*base+digit = (q*d+r)*base+digit := by rw [h]
    _ = q*base*d+(r*base+digit) := by ring
    _ = q*base*d+(qnext*d+rnext) := by rw [hs]
    _ = (q*base+qnext)*d+rnext := by ring

/-- A power divisible by the modulus remains divisible at every larger exponent.
This is the saturation branch of prime-power modular tower evaluation. -/
theorem tower_divisibility_saturation (a m k t : ℕ)
    (h : m ∣ a^k) : m ∣ a^(k+t) := by
  rw [pow_add]
  obtain ⟨q,hq⟩ := h
  exact ⟨q*a^t, by rw [hq]; ring⟩

/-- Repeated uniform blocks can be combined without materializing either block. -/
theorem positional_replicate_append (base v : ℤ) (m n : ℕ) :
    positionalCompile base (List.replicate (m+n) v) =
      descriptorRepeat (base,v) (m+n) := by
  have hh (k : ℕ) : positionalCompile base (List.replicate k v) =
      descriptorRepeat (base,v) k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [List.replicate_succ, positionalCompile, ih]
      have h₁ := descriptor_repeat_add (base,v) 1 k
      have h₂ := descriptor_repeat_add (base,v) k 1
      have he : descriptorRepeat (base,v) 1 = (base,v) := by
        simp [descriptorRepeat, descriptorJoin]
      rw [he] at h₁ h₂
      rw [← h₁, Nat.add_comm]
  exact hh (m+n)

/-- Exact positional compilation distributes over concatenation. -/
theorem positional_compile_append (base : ℤ) (xs ys : List ℤ) :
    positionalCompile base (xs ++ ys) =
      descriptorJoin (positionalCompile base xs) (positionalCompile base ys) := by
  induction xs with
  | nil => simp [positionalCompile, descriptorJoin]
  | cons x xs ih =>
    simp only [List.cons_append, positionalCompile, ih]
    rw [descriptor_assoc]

/-- Replacing an interval changes the positional value by its weighted difference. -/
theorem descriptor_replace_delta (p r old new suffixP suffixR : ℤ) :
    (r*p+new)*suffixP+suffixR -
      ((r*p+old)*suffixP+suffixR) = (new-old)*suffixP := by ring

/-- A compressed sequence of constant runs. -/
def runExpand : List (ℤ × ℕ) → List ℤ
  | [] => []
  | (v,n)::rs => List.replicate n v ++ runExpand rs

def runCompile (base : ℤ) : List (ℤ × ℕ) → ℤ × ℤ
  | [] => (1,0)
  | (v,n)::rs => descriptorJoin (descriptorRepeat (base,v) n) (runCompile base rs)

theorem run_compile_correct (base : ℤ) (rs : List (ℤ × ℕ)) :
    runCompile base rs = positionalCompile base (runExpand rs) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨v,n⟩
    simp only [runCompile, runExpand, positional_compile_append, ih]
    have h := positional_replicate_append base v 0 n
    simp only [Nat.zero_add] at h
    rw [h]

/-- Natural-number specification of the native decoder copy step in copy62.h. -/
def kernelCopyStep (filled total : ℕ) : ℕ :=
  min filled (total-filled)

/-- Under the loop invariant, the actual copy-step formula satisfies the
previously verified codec copy bounds and either doubles or completes the token. -/
theorem kernel_copy_step_correct (offset filled total expected : ℕ)
    (hb : offset+total ≤ expected) (hp : 0 < filled) (ht : filled < total) :
    let step := kernelCopyStep filled total
    0 < step ∧ step ≤ filled ∧ filled+step ≤ total ∧
      offset+step ≤ offset+filled ∧ offset+filled+step ≤ expected ∧
      filled < filled+step ∧
      (filled+step=total ∨ filled+step=2*filled) := by
  dsimp [kernelCopyStep]
  by_cases h : filled ≤ total-filled
  · rw [min_eq_left h]
    omega
  · have h' : total-filled ≤ filled := by omega
    rw [min_eq_right h']
    omega

/-- Division-free token validation is equivalent to the natural-number quotient test. -/
theorem token_product_iff_division (w k o : ℕ) (hk : 0 < k) :
    w*k ≤ o ↔ w ≤ o/k := by
  exact (Nat.le_div_iff_mul_le hk).symm

/-- A validated token preserves both cursor bounds and advances both cursors. -/
theorem token_cursor_induction (i n off expected w k : ℕ)
    (hi : i ≤ n) (ho : off ≤ expected)
    (hw : 0 < w) (hk : 0 < k)
    (hin : w ≤ n-i) (hout : w*k ≤ expected-off) :
    i+w ≤ n ∧ off+w*k ≤ expected ∧ i < i+w ∧ off < off+w*k := by
  have hp := Nat.mul_pos hw hk
  omega

/-- The validated token's periodic reconstruction is preserved by copying
a prefix at a block-aligned destination. -/
theorem periodic_copy_index (w a b : ℕ) :
    (a*w+b) % w = b % w := by
  simp [Nat.add_mod]


/-- Abstract decoded token. Raw little-endian header parsing is a separate refinement. -/
structure DecoderToken where
  bytes : List Nat
  count : Nat

def decoderInputCost : List DecoderToken → Nat
  | [] => 0
  | t::ts => 8 + t.bytes.length + decoderInputCost ts

def decoderOutputCost : List DecoderToken → Nat
  | [] => 0
  | t::ts => t.bytes.length * t.count + decoderOutputCost ts

def decoderWellFormed : List DecoderToken → Prop
  | [] => True
  | t::ts => 0 < t.bytes.length ∧ 0 < t.count ∧ decoderWellFormed ts

/-- Remaining budgets exclude the four-byte stream header. -/
def decoderBudgetValid : List DecoderToken → Nat → Nat → Prop
  | [], i, o => i=0 ∧ o=0
  | t::ts, i, o =>
    0 < t.bytes.length ∧ 0 < t.count ∧
    8 + t.bytes.length ≤ i ∧ t.bytes.length * t.count ≤ o ∧
    decoderBudgetValid ts (i-(8+t.bytes.length)) (o-t.bytes.length*t.count)

/-- Complete abstract validation is equivalent to exact input/output costs
and positivity of every decoded token, without any length bound. -/
theorem decoder_budget_iff (ts : List DecoderToken) (i o : Nat) :
    decoderBudgetValid ts i o ↔
      i=decoderInputCost ts ∧ o=decoderOutputCost ts ∧ decoderWellFormed ts := by
  induction ts generalizing i o with
  | nil => simp [decoderBudgetValid, decoderInputCost, decoderOutputCost, decoderWellFormed]
  | cons t ts ih =>
    simp only [decoderBudgetValid, decoderInputCost, decoderOutputCost, decoderWellFormed, ih]
    constructor
    · rintro ⟨hw,hk,hi,ho,hi',ho',ht⟩
      exact ⟨by omega, by omega, hw,hk,ht⟩
    · rintro ⟨hi,ho,hw,hk,ht⟩
      exact ⟨hw,hk,by omega,by omega,by omega,by omega,ht⟩

def decoderRepeat (xs : List Nat) : Nat → List Nat
  | 0 => []
  | n+1 => xs ++ decoderRepeat xs n

theorem decoder_repeat_length (xs : List Nat) (n : Nat) :
    (decoderRepeat xs n).length = xs.length*n := by
  induction n with
  | zero => simp [decoderRepeat]
  | succ n ih =>
    simp [decoderRepeat, ih, Nat.mul_succ, Nat.add_comm]

def decoderReplay : List DecoderToken → List Nat
  | [] => []
  | t::ts => decoderRepeat t.bytes t.count ++ decoderReplay ts

theorem decoder_replay_length (ts : List DecoderToken) :
    (decoderReplay ts).length = decoderOutputCost ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp [decoderReplay, decoderOutputCost, decoder_repeat_length, ih]

/-- Validation guarantees exact reconstructed length for arbitrary token lists. -/
theorem decoder_validated_length (ts : List DecoderToken) (i o : Nat)
    (h : decoderBudgetValid ts i o) : (decoderReplay ts).length = o := by
  rw [decoder_replay_length]
  exact ((decoder_budget_iff ts i o).mp h).2.1.symm

/-- Every positive-width token costs at least nine encoded bytes and
at least one output byte; this justifies the native early token-count checks. -/
theorem decoder_count_bounds (ts : List DecoderToken) (h : decoderWellFormed ts) :
    9*ts.length ≤ decoderInputCost ts ∧ ts.length ≤ decoderOutputCost ts := by
  induction ts with
  | nil => simp [decoderInputCost, decoderOutputCost]
  | cons t ts ih =>
    rcases h with ⟨hw,hk,ht⟩
    obtain ⟨hi,ho⟩ := ih ht
    have hp := Nat.mul_pos hw hk
    simp only [List.length_cons, decoderInputCost, decoderOutputCost]
    omega

/-- Content-level extension invariant for a block-aligned prefix.
The source byte at b has the same periodic index as the destination byte. -/
theorem decoder_copy_content (payload reconstructed : Nat → Nat) (w a filled step : Nat)
    (ha : filled=a*w) (hs : step ≤ filled)
    (h : ∀ b < filled, reconstructed b = payload (b % w)) :
    ∀ b < step, reconstructed b = payload ((filled+b)%w) := by
  intro b hb
  rw [ha, periodic_copy_index]
  exact h b (lt_of_lt_of_le hb hs)


/-- A native reconstruction step preserves whole-block alignment, even
in its final (possibly nondoubling) iteration. -/
theorem decoder_copy_alignment (w a k filled total : Nat)
    (hf : filled=a*w) (ht : total=k*w) :
    ∃ next : Nat, filled+kernelCopyStep filled total=next*w := by
  unfold kernelCopyStep
  by_cases h : filled ≤ total-filled
  · rw [min_eq_left h]
    refine ⟨a+a, ?_⟩
    rw [hf, Nat.add_mul]
  · have h' : total-filled ≤ filled := by omega
    rw [min_eq_right h']
    by_cases hle : filled ≤ total
    · refine ⟨k, ?_⟩
      omega
    · refine ⟨a, ?_⟩
      omega

/-- A bounded four-byte little-endian header is representable in uint32. -/
theorem decoder_header_bound (a b c d : Nat)
    (ha : a<256) (hb : b<256) (hc : c<256) (hd : d<256) :
    a+256*b+65536*c+16777216*d < 4294967296 := by omega

/-- Payload extraction consumes exactly a checked width and preserves the
unconsumed suffix length. This models the parser's cursor advance. -/
theorem decoder_payload_split (raw : List Nat) (w : Nat) (h : w ≤ raw.length) :
    (raw.take w).length=w ∧ (raw.drop w).length=raw.length-w ∧
    raw.take w ++ raw.drop w=raw := by
  simp [List.length_take, min_eq_left h]

end NineJump.Unified
