import Mathlib

/-! Weighted positional folding: AI-assisted research draft.
No claim of historical priority. Compiler verification pending. -/
namespace NineJump.Weighted

def fold (B D N : ℕ) : ℕ := (B-D)*(N/B)+N%B

theorem decomposition (B D N : ℕ) (h : D ≤ B) :
    N = D*(N/B)+fold B D N := by
  have hsum : D+(B-D)=B := by omega
  calc
    N = B*(N/B)+N%B := by have := Nat.mod_add_div N B; omega
    _ = (D+(B-D))*(N/B)+N%B := by rw [hsum]
    _ = _ := by unfold fold; ring

theorem quotient (B D N : ℕ) (hd : 0 < D) (h : D ≤ B) :
    N/D = N/B + fold B D N / D := by
  calc
    N/D = (fold B D N + D*(N/B))/D := by
      exact congrArg (fun x : ℕ => x/D) (by
        have := decomposition B D N h
        omega)
    _ = _ := by rw [Nat.add_mul_div_left _ _ hd]; omega

theorem remainder (B D N : ℕ) (h : D ≤ B) :
    N%D = fold B D N % D := by
  calc
    N%D = (D*(N/B)+fold B D N)%D :=
      congrArg (fun x : ℕ => x%D) (decomposition B D N h)
    _ = _ := Nat.mul_add_mod_self_left _ _ _

theorem decreasing (B D N : ℕ) (hd : 0 < D) (h : D < B)
    (hn : B ≤ N) : fold B D N < N := by
  have hb : 0 < B := by omega
  have hq : 1 ≤ N/B := by
    apply (Nat.le_div_iff_mul_le hb).mpr
    simpa using hn
  have hp : 0 < D*(N/B) := Nat.mul_pos hd (by omega)
  have := decomposition B D N (le_of_lt h)
  omega

def divide (B D : ℕ) (hd : 0 < D) (h : D < B) (N : ℕ) : ℕ :=
  if hn : N < B then N/D else N/B+divide B D hd h (fold B D N)
termination_by N
decreasing_by exact decreasing B D N hd h (by omega)

theorem divide_correct (B D : ℕ) (hd : 0 < D) (h : D < B) (N : ℕ) :
    divide B D hd h N = N/D := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    rw [divide]
    split
    · rfl
    · rw [ih (fold B D N) (decreasing B D N hd h (by omega))]
      exact (quotient B D N hd (le_of_lt h)).symm

def folds (B D : ℕ) : ℕ → ℕ → ℕ
  | 0, N => N
  | k+1, N => fold B D (folds B D k N)

theorem remainder_iterated (B D k N : ℕ) (h : D ≤ B) :
    folds B D k N % D = N % D := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [folds, ← remainder B D (folds B D k N) h, ih]

example : divide 10 7 (by decide) (by decide) 738 = 105 := by native_decide
example : fold 10 7 738 = 227 := by decide
-- Counterexample to replacing two weighted ceiling steps by a single ceiling.
example : folds 3 1 2 2 ≠ (2^2*2+8)/9 := by decide

end NineJump.Weighted
