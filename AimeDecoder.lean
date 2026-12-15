import Mathlib

namespace AimeDecoder

structure Token where
  pattern : List UInt8
  count : Nat

def inputSize (t : Token) : Nat := 8 + t.pattern.length
def outputSize (t : Token) : Nat := t.pattern.length * t.count
def expand (t : Token) : List UInt8 := (List.replicate t.count t.pattern).flatten
def encodedSize (ts : List Token) : Nat := (ts.map inputSize).sum
def decodedSize (ts : List Token) : Nat := (ts.map outputSize).sum
def validToken (t : Token) : Prop := 0 < t.pattern.length ∧ 0 < t.count

/-- Validation consumes precisely the token sizes, with exact final cursors.
    This is an abstract token stream, not a byte-level C parser. -/
def Validates : List Token → Nat → Nat → Prop
  | [], n, e => n = 0 ∧ e = 0
  | t :: ts, n, e =>
      validToken t ∧ inputSize t ≤ n ∧ outputSize t ≤ e ∧
      Validates ts (n-inputSize t) (e-outputSize t)

theorem validate_exact (ts : List Token) (n e : Nat)
    (h : Validates ts n e) :
    n = encodedSize ts ∧ e = decodedSize ts := by
  induction ts generalizing n e with
  | nil =>
    simpa [Validates, encodedSize, decodedSize] using h
  | cons t ts ih =>
    obtain ⟨_, hn, he, tail⟩ := h
    obtain ⟨a,b⟩ := ih (n-inputSize t) (e-outputSize t) tail
    simp [encodedSize, decodedSize]
    change n - inputSize t = (ts.map inputSize).sum at a
    change e - outputSize t = (ts.map outputSize).sum at b
    omega

theorem expand_length (t : Token) : (expand t).length = outputSize t := by
  unfold expand outputSize
  generalize t.count = k
  induction k with
  | zero => simp
  | succ k ih =>
    simp [List.replicate_succ, ih, Nat.mul_succ, Nat.add_comm]

def replay (ts : List Token) : List UInt8 := ts.flatMap expand

theorem replay_length (ts : List Token) : (replay ts).length = decodedSize ts := by
  induction ts with
  | nil => simp [replay, decodedSize]
  | cons t ts ih =>
    simp [replay, decodedSize] at ih ⊢
    rw [expand_length]
    exact congrArg (outputSize t + ·) ih

/-- Transactional abstract decoder: invalid input returns the original
    buffer, while valid input produces the expanded stream. -/
noncomputable def decode (ts : List Token) (n e : Nat) (old : List UInt8) :
    Bool × List UInt8 := by
  classical
  exact if Validates ts n e then (true,replay ts) else (false,old)

theorem invalid_unchanged (ts : List Token) (n e : Nat) (old : List UInt8)
    (h : ¬ Validates ts n e) : decode ts n e old = (false,old) := by
  classical
  simp [decode,h]

theorem valid_complete (ts : List Token) (n e : Nat) (old : List UInt8)
    (h : Validates ts n e) :
    decode ts n e old = (true,replay ts) ∧ (replay ts).length = e := by
  classical
  exact ⟨by simp [decode,h], (replay_length ts).trans (validate_exact ts n e h).2.symm⟩

#print axioms validate_exact
#print axioms expand_length
#print axioms replay_length
#print axioms invalid_unchanged
#print axioms valid_complete
end AimeDecoder
