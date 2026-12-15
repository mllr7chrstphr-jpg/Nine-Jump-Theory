import Mathlib

namespace AimeIR

inductive Expr (n : Nat) where
  | lit : Int → Expr n
  | var : Fin n → Expr n
  | add : Expr n → Expr n → Expr n
  | sub : Expr n → Expr n → Expr n
  | scale : Int → Expr n → Expr n

structure Row (n : Nat) where
  c : Int
  a : Fin n → Int

def eval {n : Nat} (x : Fin n → Int) : Expr n → Int
  | .lit c => c
  | .var j => x j
  | .add l r => eval x l + eval x r
  | .sub l r => eval x l - eval x r
  | .scale k e => k * eval x e

def lower {n : Nat} : Expr n → Row n
  | .lit c => ⟨c, fun _ => 0⟩
  | .var j => ⟨0, fun i => if i = j then 1 else 0⟩
  | .add l r => ⟨(lower l).c + (lower r).c, fun i => (lower l).a i + (lower r).a i⟩
  | .sub l r => ⟨(lower l).c - (lower r).c, fun i => (lower l).a i - (lower r).a i⟩
  | .scale k e => ⟨k * (lower e).c, fun i => k * (lower e).a i⟩

def evalRow {n : Nat} (x : Fin n → Int) (r : Row n) : Int :=
  r.c + ∑ i, r.a i * x i

theorem lower_sound {n : Nat} (x : Fin n → Int) (e : Expr n) :
    evalRow x (lower e) = eval x e := by
  classical
  induction e with
  | lit c => simp [lower, evalRow, eval]
  | var j =>
      simp [lower, evalRow, eval, ite_mul, Finset.sum_ite_eq']
  | add l r hl hr =>
      simp only [lower, evalRow, eval] at *
      simp_rw [add_mul, Finset.sum_add_distrib]
      linarith
  | sub l r hl hr =>
      simp only [lower, evalRow, eval] at *
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      linarith
  | scale k e he =>
      simp only [lower, evalRow, eval] at *
      simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [← mul_add, he]

theorem strict_sound (a b : Int) : (a > b) ↔ 0 ≤ a - b - 1 := by omega

#print axioms lower_sound
#print axioms strict_sound
/-- Equality of canonical rows certifies equivalence under every valuation. -/
theorem rewrite_sound {n : Nat} (a b : Expr n)
    (h : lower a = lower b) (x : Fin n → Int) :
    eval x a = eval x b := by
  rw [← lower_sound x a, ← lower_sound x b, h]

/-- A separately supplied row can serve as a certificate for both expressions. -/
theorem rewrite_certificate_sound {n : Nat} (a b : Expr n) (r : Row n)
    (ha : lower a = r) (hb : lower b = r) (x : Fin n → Int) :
    eval x a = eval x b :=
  rewrite_sound a b (ha.trans hb.symm) x

#print axioms rewrite_sound
#print axioms rewrite_certificate_sound
/-- The same affine certificate remains sound after replacing variables
    by arbitrary integer-valued functions of an external state. -/
theorem opaque_rewrite_sound {n : Nat} {S : Type}
    (a b : Expr n) (r : Row n)
    (ha : lower a = r) (hb : lower b = r)
    (terms : Fin n → S → Int) (state : S) :
    eval (fun i => terms i state) a =
      eval (fun i => terms i state) b :=
  rewrite_certificate_sound a b r ha hb (fun i => terms i state)

/-- Pointwise equality under all states is sufficient to preserve universal
    integer comparison predicates. -/
theorem opaque_forall_sound {n : Nat} {S : Type}
    (a b : Expr n) (h : lower a = lower b)
    (terms : Fin n → S → Int) (rhs : S → Int) :
    (∀ s, eval (fun i => terms i s) a ≥ rhs s) ↔
      (∀ s, eval (fun i => terms i s) b ≥ rhs s) := by
  constructor
  · intro hforall s
    rw [← rewrite_sound a b h (fun i => terms i s)]
    exact hforall s
  · intro hforall s
    rw [rewrite_sound a b h (fun i => terms i s)]
    exact hforall s

#print axioms opaque_rewrite_sound
#print axioms opaque_forall_sound
end AimeIR
