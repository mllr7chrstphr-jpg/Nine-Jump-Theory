import Mathlib

namespace AimeBits

def widen (x : BitVec 8) : BitVec 32 := x.zeroExtend 32

theorem shift8 (b : BitVec 8) :
    widen b <<< 8 = widen b * 256 := by
  unfold widen
  bv_decide

theorem shift16 (c : BitVec 8) :
    widen c <<< 16 = widen c * 65536 := by
  unfold widen
  bv_decide

theorem shift24 (d : BitVec 8) :
    widen d <<< 24 = widen d * 16777216 := by
  unfold widen
  bv_decide

theorem pack_low (a b : BitVec 8) :
    widen a ||| (widen b <<< 8) = widen a + widen b * 256 := by
  unfold widen
  bv_decide

theorem pack_high (c d : BitVec 8) :
    (widen c <<< 16) ||| (widen d <<< 24) =
      widen c * 65536 + widen d * 16777216 := by
  unfold widen
  bv_decide

theorem pack32 (a b c d : BitVec 8) :
    (widen a ||| (widen b <<< 8) ||| (widen c <<< 16) ||| (widen d <<< 24)) =
      widen a + widen b * 256 + widen c * 65536 + widen d * 16777216 := by
  unfold widen
  bv_decide

theorem pack_no_overflow (a b c d : BitVec 8) :
    a.toNat + 256*b.toNat + 65536*c.toNat + 16777216*d.toNat < 2^32 := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  norm_num at ha hb hc hd ⊢
  omega

#print axioms pack32
#print axioms pack_no_overflow

end AimeBits
