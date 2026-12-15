import Mathlib

namespace AimeParser

def readLE (a b c d : UInt8) : Nat :=
  a.toNat + 256*b.toNat + 65536*c.toNat + 16777216*d.toNat

def readWord : List UInt8 → Option (Nat × List UInt8)
  | a::b::c::d::rest => some (readLE a b c d, rest)
  | _ => none

theorem readLE_bound (a b c d : UInt8) : readLE a b c d < 2^32 := by
  have ha := a.toBitVec.isLt
  have hb := b.toBitVec.isLt
  have hc := c.toBitVec.isLt
  have hd := d.toBitVec.isLt
  change a.toNat < 256 at ha
  change b.toNat < 256 at hb
  change c.toNat < 256 at hc
  change d.toNat < 256 at hd
  unfold readLE
  norm_num
  omega

theorem readWord_consumes (xs rest : List UInt8) (v : Nat)
    (h : readWord xs = some (v,rest)) :
    xs.length = rest.length + 4 := by
  cases xs with
  | nil => simp [readWord] at h
  | cons a xs =>
    cases xs with
    | nil => simp [readWord] at h
    | cons b xs =>
      cases xs with
      | nil => simp [readWord] at h
      | cons c xs =>
        cases xs with
        | nil => simp [readWord] at h
        | cons d tail =>
          simp [readWord] at h
          obtain ⟨_, hr⟩ := h
          subst rest
          simp
          omega

def readPayload (w : Nat) (xs : List UInt8) : Option (List UInt8 × List UInt8) :=
  if w ≤ xs.length then some (xs.take w, xs.drop w) else none

theorem payload_exact (w : Nat) (xs p rest : List UInt8)
    (h : readPayload w xs = some (p,rest)) :
    p.length = w ∧ p ++ rest = xs := by
  unfold readPayload at h
  split at h
  · rename_i hw
    simp at h
    obtain ⟨hp,hr⟩ := h
    subst p
    subst rest
    exact ⟨by simp [List.length_take, min_eq_left hw], List.take_append_drop _ _⟩
  · simp at h

#print axioms readLE_bound
#print axioms readWord_consumes
#print axioms payload_exact
end AimeParser
