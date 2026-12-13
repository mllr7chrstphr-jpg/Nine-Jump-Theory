import Mathlib

/-!
# The Nine-Jump Staircase
Classroom investigation by Christopher Miller-Gonzalez, motivated by an
exchange with an anonymous sixth-grade student. Formalization drafted with
AI assistance. These are place-value identities, not a claim of priority.
-/
namespace NineJump

def fold (n : ℕ) : ℕ := n / 10 + n % 10
def ceilDiv (n d : ℕ) : ℕ := if n = 0 then 0 else (n - 1) / d + 1
def jump (k n : ℕ) : ℕ := ceilDiv n (10 ^ k)
def folds : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => fold (folds k n)

theorem ceilDiv_le_iff (n d m : ℕ) (hd : 0 < d) :
    ceilDiv n d ≤ m ↔ n ≤ m * d := by
  by_cases hn : n = 0
  · simp [ceilDiv, hn]
  · simp only [ceilDiv, if_neg hn]
    have h : (n - 1) / d + 1 ≤ m ↔ (n - 1) / d < m := by omega
    rw [h, Nat.div_lt_iff_lt_mul hd]
    omega

theorem jump_one (n : ℕ) : jump 1 n = (n + 9) / 10 := by
  simp only [jump, pow_one, ceilDiv]
  split <;> omega

theorem staircase (n : ℕ) : jump 1 (n + 10) = jump 1 n + 1 := by
  rw [jump_one, jump_one]
  omega

theorem fold_nine (n : ℕ) : fold (9 * n) = 9 * jump 1 n := by
  rw [jump_one]
  unfold fold
  omega

theorem block_constant (a r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ 10) :
    fold (9 * (10 * a + r)) = 9 * (a + 1) := by
  rw [fold_nine, jump_one]
  omega

theorem ceilDiv_nested (n a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ceilDiv (ceilDiv n a) b = ceilDiv n (a * b) := by
  have hab : 0 < a * b := Nat.mul_pos ha hb
  have bounds (m : ℕ) : ceilDiv (ceilDiv n a) b ≤ m ↔
      ceilDiv n (a * b) ≤ m := by
    rw [ceilDiv_le_iff _ _ _ hb, ceilDiv_le_iff _ _ _ ha,
      ceilDiv_le_iff _ _ _ hab]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  exact le_antisymm ((bounds _).mpr (le_refl _)) ((bounds _).mp (le_refl _))

theorem nested_jumps (k n : ℕ) : folds k (9 * n) = 9 * jump k n := by
  induction k with
  | zero =>
    simp only [folds, jump, pow_zero]
    have h : ceilDiv n 1 = n := by
      unfold ceilDiv
      split <;> simp_all <;> omega
    rw [h]
  | succ k ih =>
    rw [folds, ih, fold_nine]
    unfold jump
    simp only [pow_succ, pow_zero, one_mul]
    rw [ceilDiv_nested n (10 ^ k) 10 (by positivity) (by decide)]

theorem decimal_prefix (k n : ℕ) :
    jump k n = n / 10 ^ k + (if n % 10 ^ k = 0 then 0 else 1) := by
  let d : ℕ := 10 ^ k
  have hd : 0 < d := by dsimp [d]; positivity
  change ceilDiv n d = n / d + (if n % d = 0 then 0 else 1)
  have hdec := Nat.mod_add_div n d
  have hr := Nat.mod_lt n hd
  by_cases hz : n % d = 0
  · simp only [hz, if_true, Nat.add_zero]
    apply le_antisymm
    · apply (ceilDiv_le_iff _ _ _ hd).mpr
      rw [Nat.mul_comm]
      omega
    · have h := (ceilDiv_le_iff n d (ceilDiv n d) hd).mp (le_refl _)
      by_contra hc
      have hlt : ceilDiv n d < n / d := by omega
      have hh := Nat.mul_lt_mul_of_pos_right hlt hd
      rw [Nat.mul_comm (n / d) d] at hh
      omega
  · simp only [if_neg hz]
    apply le_antisymm
    · apply (ceilDiv_le_iff _ _ _ hd).mpr
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n / d) d]
      omega
    · have h := (ceilDiv_le_iff n d (ceilDiv n d) hd).mp (le_refl _)
      by_contra hc
      have hle : ceilDiv n d ≤ n / d := by omega
      have hh := Nat.mul_le_mul_right d hle
      rw [Nat.mul_comm (n / d) d] at hh
      omega

theorem reaches_nine_iff (k n : ℕ) (hn : 0 < n) :
    folds k (9 * n) = 9 ↔ n ≤ 10 ^ k := by
  rw [nested_jumps]
  have hd : 0 < 10 ^ k := by positivity
  have hpos : 0 < jump k n := by
    unfold jump ceilDiv
    simp [Nat.ne_of_gt hn]
  have h := ceilDiv_le_iff n (10 ^ k) 1 hd
  simp only [Nat.one_mul] at h
  change jump k n ≤ 1 ↔ n ≤ 10 ^ k at h
  omega

theorem first_hit_iff (k n : ℕ) (hn : 0 < n) :
    (folds k (9 * n) = 9 ∧ ∀ j < k, folds j (9 * n) ≠ 9) ↔
    (n ≤ 10 ^ k ∧ ∀ j < k, 10 ^ j < n) := by
  constructor
  · rintro ⟨h, hm⟩
    refine ⟨(reaches_nine_iff k n hn).mp h, ?_⟩
    intro j hj
    exact lt_of_not_ge (fun hle => hm j hj ((reaches_nine_iff j n hn).mpr hle))
  · rintro ⟨h, hm⟩
    refine ⟨(reaches_nine_iff k n hn).mpr h, ?_⟩
    intro j hj he
    exact (not_le_of_gt (hm j hj)) ((reaches_nine_iff j n hn).mp he)

theorem decomposition (n : ℕ) : n = 9 * (n / 10) + fold n := by
  unfold fold
  omega

theorem reconstruct (n : ℕ) : n = (9 * n) / 10 + jump 1 n := by
  rw [jump_one]
  omega

theorem remainder_preserved (n : ℕ) : fold n % 9 = n % 9 := by
  unfold fold
  omega

theorem quotient_recursive (n : ℕ) : n / 9 = n / 10 + fold n / 9 := by
  unfold fold
  omega

theorem fold_decreasing (n : ℕ) (hn : 10 ≤ n) : fold n < n := by
  unfold fold
  omega

def divideNine (n : ℕ) : ℕ :=
  if h : n < 10 then n / 9 else n / 10 + divideNine (fold n)
termination_by n
decreasing_by exact fold_decreasing n (by omega)

theorem divideNine_correct (n : ℕ) : divideNine n = n / 9 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [divideNine]
    split
    · rfl
    · rw [ih (fold n) (fold_decreasing n (by omega))]
      exact (quotient_recursive n).symm

theorem general_base_decomposition (B n : ℕ) (hB : 2 ≤ B) :
    n = (B - 1) * (n / B) + (n / B + n % B) := by
  have h := Nat.mod_add_div n B
  have h' : B - 1 + 1 = B := by omega
  calc
    n = B * (n / B) + n % B := by omega
    _ = (B - 1 + 1) * (n / B) + n % B := by rw [h']
    _ = _ := by ring

example : folds 2 738 = 9 := by decide
example : divideNine 738 = 82 := by native_decide
example : divideNine 742 = 82 ∧ 742 % 9 = 4 := by native_decide
example : jump 1 2347 = 235 ∧ jump 2 2347 = 24 ∧
    jump 3 2347 = 3 ∧ jump 4 2347 = 1 := by decide
example : folds 2 909 = 18 ∧ folds 3 909 = 9 := by decide

end NineJump
