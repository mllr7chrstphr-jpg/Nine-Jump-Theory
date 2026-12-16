import Mathlib
namespace AimeLearning
theorem affine_factor (a b j : ℤ) : (a+j)*b = a*b+j*b := by ring
def affineSum (a b : ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => affineSum a b n + (a+(n:ℤ)+1)*b
theorem affine_aggregate (a b : ℤ) (n : ℕ) :
    2 * affineSum a b n = 2*(n:ℤ)*a*b+b*(n:ℤ)*((n:ℤ)+1) := by
  induction n with
  | zero => simp [affineSum]
  | succ n ih =>
    simp only [affineSum, Nat.cast_succ]
    calc
      2 * (affineSum a b n + (a + (n:ℤ) + 1) * b) =
        2 * affineSum a b n + 2 * ((a + (n:ℤ) + 1) * b) := by ring
      _ = _ := by rw [ih]; ring
theorem periodic_count (x : Nat) (block : List Nat) (n : Nat) :
    (List.flatten (List.replicate n block)).count x = n * block.count x := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, List.count_append, ih, Nat.succ_mul, Nat.add_comm]
theorem interaction (q0 qa qb qab : ℝ) :
    qab-qa-qb+q0 = (qab-q0)-((qa-q0)+(qb-q0)) := by ring
theorem execution_interaction (t0 ta tb tab : ℝ) :
    ta+tb-tab-t0 = (t0-tab)-((t0-ta)+(t0-tb)) := by ring
theorem transfer_positive (before after cost : ℝ) (hc : 0 < cost) :
    0 < (after-before)/cost ↔ before < after := by
  rw [div_pos_iff]; constructor
  · intro h; rcases h with h | h
    · linarith [h.1]
    · linarith [h.2]
  · intro h; exact Or.inl ⟨sub_pos.mpr h,hc⟩
theorem transfer_threshold (before after cost threshold : ℝ) (hc : 0 < cost) :
    threshold ≤ (after-before)/cost ↔ threshold*cost ≤ after-before := by
  exact le_div_iff₀ hc
theorem net_break_even (n delta expense : ℝ) (hd : 0 < delta) :
    0 < n*delta-expense ↔ expense/delta < n := by
  rw [lt_sub_iff_add_lt, div_lt_iff₀ hd]; simp
theorem shared_accounting (independent initial adaptation validation : ℝ) :
    independent-(initial+adaptation+validation) =
      independent-initial-adaptation-validation := by ring
theorem union_accounting (uniqueA shared uniqueB : ℝ) :
    (uniqueA+shared)+(uniqueB+shared)-shared = uniqueA+shared+uniqueB := by ring
theorem cumulative (n t0 t1 l v d s : ℝ) :
    n*t0-(n*t1+l+v+d+s) = n*(t0-t1)-(l+v+d+s) := by ring
theorem amortization (n s0 s1 t0 t1 : ℝ) :
    (s1+n*t1 < s0+n*t0) ↔ s1-s0 < n*(t0-t1) := by
  constructor <;> intro h <;> nlinarith
theorem system_gain (base remaining : ℝ) (hr : 0 < remaining) :
    1 < base/remaining ↔ remaining < base := by
  rw [lt_div_iff₀ hr, one_mul]
theorem conservation {α β : Type} (f : α → β) (x y : α) (h : x = y) :
    f x = f y := congrArg f h
theorem residual_product (a b u v : ℤ) :
    (a+u)*(b+v)=a*b+a*v+b*u+u*v := by ring
theorem effective_measured (before after cost minGain maxCost : ℕ)
    (hgain : before + minGain ≤ after) (hcost : cost ≤ maxCost) :
    minGain ≤ after-before ∧ cost ≤ maxCost := by omega
end AimeLearning
