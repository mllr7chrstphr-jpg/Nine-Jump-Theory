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
  rw [lt_div_iff₀ hc, zero_mul, sub_pos]
theorem transfer_threshold (before after cost threshold : ℝ) (hc : 0 < cost) :
    threshold ≤ (after-before)/cost ↔ threshold*cost ≤ after-before := by
  exact le_div_iff₀ hc
theorem net_break_even (n delta expense : ℝ) (hd : 0 < delta) :
    0 < n*delta-expense ↔ expense/delta < n := by
  rw [div_lt_iff₀ hd]
  constructor <;> intro h <;> linarith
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
theorem transfer_superadditive (q0 qa qb qab : ℝ) :
    0 < qab-qa-qb+q0 ↔ (qa-q0)+(qb-q0) < qab-q0 := by
  constructor <;> intro h <;> linarith
theorem combined_quality (qa qb qab : ℝ) :
    max qa qb < qab ↔ qa < qab ∧ qb < qab := by
  exact max_lt_iff
theorem shared_cost_gain (initial localA localB transferA transferB : ℝ) :
    0 < (localA+localB)-(initial+transferA+transferB) ↔
      initial+transferA+transferB < localA+localB := by
  exact sub_pos
theorem weighted_shared_step (a b : Bool) (w : ℚ) :
    (if a || b then w else 0) =
      (if a then w else 0)+(if b then w else 0)-(if a && b then w else 0) := by
  cases a <;> cases b <;> simp
theorem learning_refresh (p hit : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hh0 : 0 ≤ hit) (hh1 : hit ≤ 1) :
    0 ≤ (3*p+hit)/4 ∧ (3*p+hit)/4 ≤ 1 := by constructor <;> linarith
theorem recognition_gain (p c h m : ℝ) :
    p*(c-h)-(1-p)*m = p*(c-h+m)-m := by ring
theorem weakness_to_value (ga gb interaction : ℝ) (h : -gb < interaction) :
    ga < ga+gb+interaction := by linarith
theorem boundary_product (b u v : ℤ) :
    (b-u)*(b-v)=b*b-b*(u+v)+u*v := by ring
theorem affine_moment (a b x : ℤ) :
    (a*x+b)^2=a^2*x^2+2*a*b*x+b^2 := by ring
theorem normalize_pair (a b c : ℝ) (hb : b ≠ 0) (hc : c ≠ 0) :
    (c*a)/(c*b)=a/b := by field_simp <;> ring
theorem periodic_length (w k : ℕ) (block : List Nat) (h : block.length = w) :
    (List.flatten (List.replicate k block)).length = w*k := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih, h, Nat.mul_succ, Nat.add_comm]
-- Exact certificates over recorded held-out counts, not a theorem of general learning.
theorem recorded_seed3301_id : (23 : ℕ)+480 ≤ 512 := by decide
theorem recorded_seed3302_id : (24 : ℕ)+480 ≤ 512 := by decide
theorem recorded_seed3301_ood : (2 : ℕ)+500 ≤ 512 := by decide
theorem recorded_seed3302_ood : (3 : ℕ)+500 ≤ 512 := by decide
theorem recorded_interaction_id1 : (512 : ℤ)-273-262+23=0 := by decide
theorem recorded_interaction_id2 : (512 : ℤ)-274-262+24=0 := by decide
theorem recorded_interaction_ood1 : (512 : ℤ)-257-257+2=0 := by decide
theorem recorded_interaction_ood2 : (512 : ℤ)-259-256+3=0 := by decide
-- Feedback is measured on a fixed scale and comparable task contract.
theorem feedback_telescopes (q0 q1 q2 : ℝ) :
    (q1-q0)+(q2-q1)=q2-q0 := by ring
theorem feedback_net_gain (q0 q1 q2 cost : ℝ) :
    (q2-q0)-cost > q1-q0 ↔ q2-q1 > cost := by
  constructor <;> intro h <;> linarith
theorem feedback_gate (q0 q1 threshold : ℝ) (h : threshold ≤ q1-q0) :
    q0+threshold ≤ q1 := by linarith
theorem feedback_update_bounded (p x alpha : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (ha : 0 ≤ alpha) (ha' : alpha ≤ 1) :
    0 ≤ (1-alpha)*p+alpha*x ∧ (1-alpha)*p+alpha*x ≤ 1 := by
  have hna : 0 ≤ 1-alpha := by linarith
  constructor
  · exact add_nonneg (mul_nonneg hna hp) (mul_nonneg ha hx)
  · have h1 := mul_le_mul_of_nonneg_left hp' hna
    have h2 := mul_le_mul_of_nonneg_left hx' ha
    linarith
theorem feedback_update_direction (p x alpha : ℝ) (ha : 0 ≤ alpha) (h : p ≤ x) :
    p ≤ (1-alpha)*p+alpha*x := by
  have hm := mul_nonneg ha (sub_nonneg.mpr h)
  nlinarith
theorem feedback_no_regression (old new : ℝ) (h : old ≤ new) :
    0 ≤ new-old := sub_nonneg.mpr h
theorem feedback_transfer_interaction (q0 qa qb qab : ℝ) :
    qab-qa-qb+q0 = (qab-qa)-(qb-q0) := by ring
theorem feedback_cost_amortized (n before after cost : ℝ) :
    n*(before-after)-cost = n*before-(n*after+cost) := by ring
theorem ratio_compare (ga gb ca cb : ℝ) (ha : 0 < ca) (hb : 0 < cb) :
    gb/cb < ga/ca ↔ gb*ca < ga*cb := by
  rw [lt_div_iff₀ ha]
  rw [div_mul_eq_mul_div, div_lt_iff₀ hb]
theorem mean_add (s n x : ℝ) (hn : n ≠ 0) (hn1 : n+1 ≠ 0) :
    (s+x)/(n+1) = s/n+(x-s/n)/(n+1) := by
  field_simp <;> ring
theorem mean_remove (s n x : ℝ) (hn : n ≠ 0) (hm : n-1 ≠ 0) :
    (s-x)/(n-1) = (n*(s/n)-x)/(n-1) := by
  field_simp <;> ring
theorem learn_unlearn (s n x : ℝ) :
    (s+x-x,n+1-1) = (s,n) := by
  congr 1 <;> ring
theorem count_remove_valid (s f : ℕ) (h : 0 < s) :
    (s-1)+f+1 = s+f := by omega
theorem policy_net_gain (fixed adaptive selection learning : ℝ) :
    fixed-(adaptive+selection+learning) > 0 ↔
      adaptive+selection+learning < fixed := by
  exact sub_pos
-- Repeated affine feedback and separation of preparation from execution.
def feedbackIter (a x : ℝ) (p : ℝ) : ℕ → ℝ
  | 0 => p
  | n+1 => a * feedbackIter a x p n + (1-a)*x
theorem feedback_closed (a x p : ℝ) (n : ℕ) :
    feedbackIter a x p n = a^n*p+(1-a^n)*x := by
  induction n with
  | zero => simp [feedbackIter]
  | succ n ih => simp only [feedbackIter, ih, pow_succ]; ring
theorem feedback_inverse (a x p : ℝ) (n : ℕ) (ha : a ≠ 0) :
    (feedbackIter a x p n-(1-a^n)*x)/a^n = p := by
  rw [feedback_closed]
  have hn : a^n ≠ 0 := pow_ne_zero n ha
  field_simp <;> ring
def learningCompose (after before : ℝ × ℝ) : ℝ × ℝ :=
  (after.1*before.1, after.1*before.2+after.2)
def learningEval (d : ℝ × ℝ) (p : ℝ) : ℝ := d.1*p+d.2
theorem learning_compose_eval (a b : ℝ × ℝ) (p : ℝ) :
    learningEval (learningCompose a b) p = learningEval a (learningEval b p) := by
  simp only [learningEval, learningCompose]; ring
theorem learning_compose_assoc (a b c : ℝ × ℝ) :
    learningCompose a (learningCompose b c) = learningCompose (learningCompose a b) c := by
  apply Prod.ext <;> simp only [learningCompose] <;> ring
theorem learning_now (execution cost saving : ℝ) :
    execution+cost-saving < execution ↔ cost < saving := by
  constructor <;> intro h <;> linarith
theorem deferred_cost (n baseline prepared setup deferred : ℝ) :
    n*baseline-(setup+n*prepared+deferred) =
      n*(baseline-prepared)-setup-deferred := by ring
theorem feedback_double (a b : ℝ × ℝ) (p : ℝ) :
    learningEval (learningCompose a a) (learningEval b p) =
      learningEval a (learningEval a (learningEval b p)) := by
  rw [learning_compose_eval]
theorem feedback_inverse_step (a b p : ℝ) (ha : a ≠ 0) :
    (a*p+b-b)/a=p := by field_simp <;> ring
-- Mathematics-first intelligence accounting. All cost variables share a unit.
theorem shared_intelligence_gain (n shared math unique overhead : ℝ) :
    n*(shared+math+unique+overhead)-(shared+n*(math+unique+overhead)) =
      (n-1)*shared := by ring
theorem shared_intelligence_net (n shared math unique overhead maintenance : ℝ) :
    n*(shared+math+unique+overhead)-(shared+n*(math+unique+overhead)+maintenance) =
      (n-1)*shared-maintenance := by ring
theorem prepared_profitable (n saving setup : ℝ) :
    0 < n*saving-setup ↔ setup < n*saving := by exact sub_pos
theorem sample_lower_saving (baseline candidate low high : ℝ)
    (hb : low ≤ baseline) (hc : candidate ≤ high) :
    low-high ≤ baseline-candidate := by linarith
theorem amortized_lower_saving (n baseline candidate low high setup : ℝ)
    (hn : 0 ≤ n) (hb : low ≤ baseline) (hc : candidate ≤ high)
    (h : setup < n*(low-high)) :
    setup < n*(baseline-candidate) := by
  have hs : low-high ≤ baseline-candidate := by linarith
  exact lt_of_lt_of_le h (mul_le_mul_of_nonneg_left hs hn)
-- Matched-contract internal amplification and exact scalar summaries.
theorem internal_gain_chain (external previous current : ℝ)
    (hp : previous ≠ 0) (hc : current ≠ 0) :
    (external/previous)*(previous/current) = external/current := by
  field_simp <;> ring
def affineSquareSum (a b : ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => affineSquareSum a b n + ((a+(n:ℤ)+1)*b)^2
theorem affine_square_aggregate (a b : ℤ) (n : ℕ) :
    6 * affineSquareSum a b n =
      b^2*(6*(n:ℤ)*a^2+6*a*(n:ℤ)*((n:ℤ)+1)+(n:ℤ)*((n:ℤ)+1)*(2*(n:ℤ)+1)) := by
  induction n with
  | zero => simp [affineSquareSum]
  | succ n ih =>
    simp only [affineSquareSum, Nat.cast_succ]
    calc
      6 * (affineSquareSum a b n + ((a+(n:ℤ)+1)*b)^2) =
        6 * affineSquareSum a b n + 6*((a+(n:ℤ)+1)*b)^2 := by ring
      _ = _ := by rw [ih]; ring
theorem affine_16_sum (a b : ℤ) :
    affineSum a b 16 = b*(16*a+136) := by
  have h := affine_aggregate a b 16
  norm_num at h
  nlinarith
theorem affine_16_square (a b : ℤ) :
    affineSquareSum a b 16 = b*b*(16*a*a+272*a+1496) := by
  have h := affine_square_aggregate a b 16
  norm_num at h
  nlinarith
theorem repeated_scalar_sum (f : Nat → Nat) (block : List Nat) (n : Nat) :
    ((List.flatten (List.replicate n block)).map f).sum = n*(block.map f).sum := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, List.map_append, List.sum_append, ih, Nat.succ_mul, Nat.add_comm]
-- Exact shifted comparison over the entire finite input certifies repetition.
theorem finite_period_step {A : Type*} (f : ℕ → A) (w n r k : ℕ)
    (h : ∀ i : ℕ, i+w < n → f (i+w) = f i)
    (hn : r+w*k < n) : f (r+w*k) = f r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc] at hn ⊢
    exact (h (r+w*k) hn).trans (ih (by omega))
theorem grouped_weighted_pair (p v₁ v₂ : ℝ) :
    p*v₁+p*v₂=p*(v₁+v₂) := by ring
-- Automaticity: exact contract binding, reusable cost and evidence composition.
def recalledRoute (stored current : Nat) (winner fallback : Nat) : Nat :=
  if stored = current then winner else fallback
theorem recall_matching (key winner fallback : Nat) :
    recalledRoute key key winner fallback = winner := by simp [recalledRoute]
theorem recall_mismatch (stored current winner fallback : Nat) (h : stored ≠ current) :
    recalledRoute stored current winner fallback = fallback := by simp [recalledRoute, h]
theorem recall_replaces_calibration (n learnCost recallCost execCost : ℝ) :
    n*(learnCost+execCost)-(learnCost+n*(recallCost+execCost)) = (n-1)*learnCost-n*recallCost := by ring
theorem recognition_partition (kept omitted : List Nat) :
    (kept ++ omitted).sum = kept.sum + omitted.sum := by simp
theorem retained_best (a b c : ℝ) :
    min (min a b) c = min a (min b c) := min_assoc a b c
theorem retained_best_nonregression (a b : ℝ) : min a b ≤ a := min_le_left a b
-- Shared mathematical memory: repeated consumers and exact retained counts.
theorem shared_consumer_cost (n preparation query overhead : ℝ) :
    n*(preparation+query)-(preparation+n*query+overhead) =
      (n-1)*preparation-overhead := by ring
theorem shared_consumer_profitable (n preparation overhead : ℝ) :
    0 < (n-1)*preparation-overhead ↔ overhead < (n-1)*preparation := by exact sub_pos
theorem shared_rank_append (a b : List Nat) :
    (a ++ b).sum = a.sum+b.sum := by simp
theorem shared_rank_monotone (a b : List Nat) :
    a.sum ≤ (a ++ b).sum := by simp
theorem shared_projection {A B C : Type*} (f : A → B) (g : A → C) (x : A) :
    (f x,g x).1 = f x ∧ (f x,g x).2 = g x := by simp
-- Native routing and interface accounting (abstract, not C verification).
theorem native_sparse_swap (a b : ℕ) : a*b=b*a := Nat.mul_comm a b
theorem native_partition_product (a b : ℕ) (swap : Bool) :
    (if swap then b*a else a*b)=a*b := by
  cases swap <;> simp [Nat.mul_comm]
theorem native_batch_boundary_savings (n math crossing assembly overhead : ℝ) :
    (math+n*crossing+assembly)-(math+crossing+overhead) =
      (n-1)*crossing+assembly-overhead := by ring
theorem native_int8_accumulator_bound (n : ℕ) (h : n ≤ 65535) :
    n*255*128 ≤ 2147483647 := by omega
theorem native_int8_signed_bound (n : ℕ) (h : n ≤ 65535) :
    n*128*128 ≤ 2147483647 := by omega
-- Abstract native bounded affine descriptor and segmented frame arithmetic.
theorem bounded_affine_compose (a b d c e f : ℕ)
    (hx : a+b ≤ d) (hy : c+e ≤ f) :
    a*c+(a*e+b*f) ≤ d*f := by
  calc
    a*c+(a*e+b*f) = a*(c+e)+b*f := by ring
    _ ≤ a*f+b*f := Nat.add_le_add_right (Nat.mul_le_mul_left a hy) _
    _ = (a+b)*f := by ring
    _ ≤ d*f := Nat.mul_le_mul_right f hx
theorem bounded_frame_partition (w k n : ℕ) (h : w*k = n) :
    w*k ≤ n := le_of_eq h
theorem segmented_frame_size (a b c d : ℕ) :
    (a+b)+(c+d) = (a+c)+(b+d) := by omega
theorem binary_repeated_descriptor (a b p : ℝ) :
    a*(a*p+b)+b = a^2*p+(a+1)*b := by ring
-- a44 radix contraction and bounded coefficient arithmetic.
theorem radix16_split (x : ℕ) : x % 65536 + 65536 * (x / 65536) = x := by omega
theorem radix16_recombine (a b : ℕ) (ha : a < 65536) :
    (a+65536*b)%65536=a ∧ (a+65536*b)/65536=b := by omega
theorem dense16_leaf_bound (a b : ℤ)
    (ha : |a| ≤ 4194240) (hb : |b| ≤ 4194240) :
    |a*b| ≤ 17591649177600 := by
  rw [abs_mul]
  exact (mul_le_mul ha hb (abs_nonneg _) (by norm_num)).trans (by norm_num)
theorem softmax_common_shift (a b : ℝ) :
    Real.exp (a-b) = Real.exp a / Real.exp b := Real.exp_sub a b
-- Terminology-led exploration: exact jump walking/leaps and periodic range creases.
def creaseJumpIndex (n : ℕ) : ℕ := (n-1)/10+1
theorem crease_jump_leap (n k : ℕ) (hn : 1 ≤ n) :
    creaseJumpIndex (n+10*k) = creaseJumpIndex n+k := by
  unfold creaseJumpIndex
  omega
theorem crease_jump_walk (k r : ℕ) (hr : r < 10) :
    creaseJumpIndex (1+10*k+r) = k+1 := by
  unfold creaseJumpIndex
  omega
theorem crease_prefix_leap (q k b r : ℕ) :
    (q+k)*b+r = (q*b+r)+k*b := by ring
theorem crease_range_projection (q₁ q₂ b r₁ r₂ : ℤ) :
    (q₂*b+r₂)-(q₁*b+r₁) = (q₂-q₁)*b+r₂-r₁ := by ring
theorem crease_range_join (a b c : ℤ) :
    (b-a)+(c-b)=c-a := by ring
-- Goal-directed construction: abstract choice, reuse and budget accounting.
theorem shape_min_preserves_incumbent (old candidate : ℕ) :
    min old candidate ≤ old := min_le_left _ _
theorem shape_min_feasible (a b budget : ℕ) (ha : a ≤ budget) (hb : b ≤ budget) :
    min a b ≤ budget := (min_le_left a b).trans ha
theorem shape_prepared_budget (handle primary fallback budget : ℕ)
    (h : handle + max primary fallback ≤ budget) :
    handle + primary ≤ budget ∧ handle + fallback ≤ budget := by
  constructor
  · exact (Nat.add_le_add_left (le_max_left primary fallback) handle).trans h
  · exact (Nat.add_le_add_left (le_max_right primary fallback) handle).trans h
theorem shape_reuse_savings (n setup check execCost : ℝ) :
    n*(check+execCost)-(setup+n*execCost)=n*check-setup := by ring
theorem shape_equivalent_composition {A B C : Type*} (f g : A → B)
    (h : ∀ x, f x = g x) (project : B → C) (x : A) :
    project (f x)=project (g x) := by rw [h x]
-- a48: abstract pleated prefix offsets and cross-region projections.
theorem pleat_region_projection (base q b r : ℤ) :
    (base+q*b+r)-base=q*b+r := by ring
theorem pleat_cross_region (a b p q : ℤ) :
    (b+q)-(a+p)=(b-a)+q-p := by ring
theorem pleat_three_ranges (a b c d : ℤ) :
    (b-a)+(c-b)+(d-c)=d-a := by ring
theorem pleat_partial_block (q p r : ℕ) (h : r < p) (hp : 0 < p) :
    (q*p+r) % p = r := by
  simp [Nat.add_mod, Nat.mod_eq_of_lt h, hp]
end AimeLearning
