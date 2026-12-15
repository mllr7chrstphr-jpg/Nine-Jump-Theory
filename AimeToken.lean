import Mathlib

namespace AimeToken

def limit : Nat := 67108864

/-- Every product of two unsigned 32-bit inputs fits uint64_t,
    even for invalid tokens evaluated by the bitwise conjunction. -/
theorem product_uint64 (w k : Nat) (hw : w < 2^32) (hk : k < 2^32) :
    w*k < 2^64 := by
  have h : w*k ≤ (2^32-1)*(2^32-1) :=
    Nat.mul_le_mul (by omega) (by omega)
  norm_num at h ⊢
  omega

/-- Accepted nonzero token width and count imply positive decoded length. -/
theorem token_positive (w k : Nat) (hw : 0 < w) (hk : 0 < k) :
    0 < w*k ∧ w ≤ w*k := by
  exact ⟨Nat.mul_pos hw hk, by
    calc
      w = w*1 := by simp
      _ ≤ w*k := Nat.mul_le_mul_left w (by omega)⟩

/-- First-pass guard and token checks preserve input/output cursor bounds,
    including strict progress of both cursors. -/
theorem cursor_step (i off n expected w k : Nat)
    (hi : i ≤ n) (ho : off ≤ expected) (hh : 8 ≤ n-i)
    (hw : 0 < w) (hk : 0 < k)
    (hin : w ≤ n-(i+8)) (hout : w*k ≤ expected-off) :
    i+8+w ≤ n ∧ off+w*k ≤ expected ∧
    i < i+8+w ∧ off < off+w*k := by
  have hp := Nat.mul_pos hw hk
  omega

/-- Input cursor arithmetic and accepted output products fit unsigned 32-bit
    size_t under the original decoder's global size caps. -/
theorem accepted_uint32 (i off n expected w k : Nat)
    (hn : n ≤ 4+9*limit) (he : expected ≤ limit)
    (hi : i ≤ n) (ho : off ≤ expected) (hh : 8 ≤ n-i)
    (hw : 0 < w) (hk : 0 < k)
    (hin : w ≤ n-(i+8)) (hout : w*k ≤ expected-off) :
    i+8+w < 2^32 ∧ off+w*k < 2^32 ∧ w*k < 2^32 := by
  obtain ⟨a,b,_,_⟩ := cursor_step i off n expected w k hi ho hh hw hk hin hout
  unfold limit at hn he
  norm_num
  omega

/-- On accepted tokens, the actual fixed-width multiplication has
    the same value as the mathematical product. -/
theorem accepted_product_bits (w k : Nat) (h : w*k < 2^32) :
    (BitVec.ofNat 32 w * BitVec.ofNat 32 k).toNat = w*k := by
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [← Nat.mul_mod]
  exact Nat.mod_eq_of_lt h

#print axioms product_uint64
#print axioms token_positive
#print axioms cursor_step
#print axioms accepted_uint32
#print axioms accepted_product_bits
end AimeToken
