import NineJump

/-! Generalized near-base folding: research draft, AI-assisted.
The existing verified decimal release remains unchanged. -/
namespace NineJump.Generalized

def fold (B N : ℕ) : ℕ := N / B + N % B

def folds (B : ℕ) : ℕ → ℕ → ℕ
  | 0, N => N
  | k + 1, N => fold B (folds B k N)

theorem fold_decomposition (B N : ℕ) (hB : 2 ≤ B) :
    N = (B - 1) * (N / B) + fold B N :=
  NineJump.general_base_decomposition B N hB

/-- The one-step identity in every integer base at least two. -/
theorem fold_multiple (B n : ℕ) (hB : 2 ≤ B) :
    fold B ((B - 1) * n) = (B - 1) * NineJump.ceilDiv n B := by
  have hb : 0 < B := by omega
  have hpred : B - 1 + 1 = B := by omega
  let N := (B - 1) * n
  let q := N / B
  let r := N % B
  have hdiv : N = B * q + r := by
    have h := Nat.mod_add_div N B
    change r + B * q = N at h
    omega
  have hr : r < B := Nat.mod_lt N hb
  have hmul : B * n = N + n := by
    dsimp [N]
    calc
      B * n = (B - 1 + 1) * n := by rw [hpred]
      _ = _ := by ring
  have hqn : q ≤ n := by
    have h : N < (n + 1) * B := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm n B]
      omega
    have h' := (Nat.div_lt_iff_lt_mul hb).mpr h
    change q < n + 1 at h'
    omega
  let j := n - q
  have hn : n = q + j := by dsimp [j]; omega
  have hjmul : B * n = B * q + B * j := by
    calc
      B * n = B * (q + j) := congrArg (fun x : ℕ => B * x) hn
      _ = _ := by ring
  have hj : B * j = n + r := by omega
  let c := NineJump.ceilDiv n B
  have hcj : c ≤ j := by
    apply (NineJump.ceilDiv_le_iff n B j hb).mpr
    rw [Nat.mul_comm]
    omega
  have hnc : n ≤ c * B :=
    (NineJump.ceilDiv_le_iff n B c hb).mp (le_refl _)
  have hjc : j ≤ c := by
    by_contra h
    have hlt : c + 1 ≤ j := by omega
    have hm := Nat.mul_le_mul_right B hlt
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm j B] at hm
    omega
  have heq : j = c := le_antisymm hjc hcj
  have hjpred : B * j = (B - 1) * j + j := by
    calc
      B * j = (B - 1 + 1) * j := by rw [hpred]
      _ = _ := by ring
  change q + r = (B - 1) * c
  rw [← heq]
  omega

/-- The nested ceiling formula for all integer grouping bases. -/
theorem nested_folds (B n k : ℕ) (hB : 2 ≤ B) :
    folds B k ((B - 1) * n) =
      (B - 1) * NineJump.ceilDiv n (B ^ k) := by
  have hb : 0 < B := by omega
  induction k with
  | zero =>
    simp only [folds, pow_zero]
    have h : NineJump.ceilDiv n 1 = n := by
      unfold NineJump.ceilDiv
      split <;> simp_all <;> omega
    rw [h]
  | succ k ih =>
    rw [folds, ih, fold_multiple B _ hB, pow_succ]
    rw [NineJump.ceilDiv_nested n (B ^ k) B (pow_pos hb _) hb]

theorem fold_decreases (B N : ℕ) (hB : 2 ≤ B) (hN : B ≤ N) :
    fold B N < N := by
  have hb : 0 < B := by omega
  have hq : 1 ≤ N / B := by
    apply (Nat.le_div_iff_mul_le hb).mpr
    simpa using hN
  have hd : 1 ≤ B - 1 := by omega
  have hp : 1 ≤ (B - 1) * (N / B) := by
    exact Nat.mul_pos (by omega) (by omega)
  have h := fold_decomposition B N hB
  omega

example : folds 100 1 (99 * 48) = 99 := by decide
example : folds 16 2 (15 * 123) = 15 := by decide
example : fold 10000 (9999 * 12345) = 19998 := by decide

end NineJump.Generalized
