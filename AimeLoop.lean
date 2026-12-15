import Mathlib

namespace AimeLoop

variable {S : Type}

inductive Runs (guard : S → Prop) (step : S → S) : S → S → Prop where
  | done (s : S) (h : ¬ guard s) : Runs guard step s s
  | next (s t : S) (h : guard s) (r : Runs guard step (step s) t) :
      Runs guard step s t

theorem loop_total (guard inv : S → Prop) (step : S → S) (rank : S → Nat)
    (preserve : ∀ s, inv s → guard s → inv (step s))
    (decrease : ∀ s, inv s → guard s → rank (step s) < rank s)
    (s : S) (hs : inv s) :
    ∃ t, Runs guard step s t ∧ inv t ∧ ¬ guard t := by
  classical
  have aux : ∀ s : S, inv s → ∃ t, Runs guard step s t ∧ inv t ∧ ¬ guard t := by
    intro u
    refine (measure rank).wf.induction (C := fun v => inv v → ∃ t, Runs guard step v t ∧ inv t ∧ ¬ guard t) u ?_
    intro v ih hv
    by_cases hg : guard v
    · have hlt : (measure rank).rel (step v) v := decrease v hv hg
      obtain ⟨t, hr, hi, hn⟩ := ih (step v) hlt (preserve v hv hg)
      exact ⟨t, Runs.next v t hg hr, hi, hn⟩
    · exact ⟨v, Runs.done v hg, hv, hg⟩
  exact aux s hs

#print axioms loop_total
end AimeLoop
