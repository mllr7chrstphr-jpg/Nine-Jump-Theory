import Mathlib

/-! Adaptive positional folding: each step may use a different base.
AI-assisted proof draft. No historical priority claim. -/
namespace NineJump.Adaptive

def fold (B D N : ℕ) := (B-D)*(N/B)+N%B

theorem step (B D N : ℕ) (h : D ≤ B) :
    N = D*(N/B)+fold B D N := by
  have hs : D+(B-D)=B := by omega
  calc
    N = B*(N/B)+N%B := by have := Nat.mod_add_div N B; omega
    _ = (D+(B-D))*(N/B)+N%B := by rw [hs]
    _ = _ := by unfold fold; ring

def trace (D N : ℕ) : List ℕ → ℕ × ℕ
  | [] => (0,N)
  | B :: bs =>
    let t := trace D (fold B D N) bs
    (N/B+t.1,t.2)

theorem trace_invariant (D : ℕ) (bs : List ℕ)
    (h : ∀ B ∈ bs, D ≤ B) (N : ℕ) :
    N = D*(trace D N bs).1+(trace D N bs).2 := by
  induction bs generalizing N with
  | nil => simp [trace]
  | cons B bs ih =>
    have hb : D ≤ B := h B (by simp)
    have ht : ∀ b ∈ bs, D ≤ b := by
      intro b hm
      exact h b (by simp [hm])
    have hs := step B D N hb
    have hr := ih ht (fold B D N)
    simp only [trace]
    rw [Nat.mul_add]
    omega

theorem trace_division (D : ℕ) (bs : List ℕ)
    (hd : 0 < D) (h : ∀ B ∈ bs, D ≤ B) (N : ℕ) :
    N/D = (trace D N bs).1+(trace D N bs).2/D := by
  have hi := trace_invariant D bs h N
  calc
    N/D = ((trace D N bs).2+D*(trace D N bs).1)/D := by
      exact congrArg (fun x : ℕ => x/D) (by omega)
    _ = _ := by rw [Nat.add_mul_div_left _ _ hd]; omega

theorem trace_remainder (D : ℕ) (bs : List ℕ)
    (h : ∀ B ∈ bs, D ≤ B) (N : ℕ) :
    N%D = (trace D N bs).2%D := by
  calc
    N%D = (D*(trace D N bs).1+(trace D N bs).2)%D :=
      congrArg (fun x : ℕ => x%D) (trace_invariant D bs h N)
    _ = _ := Nat.mul_add_mod_self_left _ _ _

example : trace 7 738 [16,10,8] = (103,17) := by decide

end NineJump.Adaptive
