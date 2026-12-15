import Mathlib

namespace AimeMemory

/-- Every accessed byte of each half-open region is inside capacity;
    no source byte can coincide with a destination byte. -/
theorem copy_regions (src dst len cap : Int)
    (hl : 0 ≤ len) (hs : 0 ≤ src)
    (hsep : src + len ≤ dst) (hd : dst + len ≤ cap) :
    (∀ i : Int, 0 ≤ i → i < len → 0 ≤ src+i ∧ src+i < cap) ∧
    (∀ i : Int, 0 ≤ i → i < len → 0 ≤ dst+i ∧ dst+i < cap) ∧
    (∀ i j : Int, 0 ≤ i → i < len → 0 ≤ j → j < len → src+i ≠ dst+j) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi hb
    constructor <;> omega
  · intro i hi hb
    constructor <;> omega
  · intro i j hi hb hj hc
    omega

/-- If filled is aligned to the pattern period, a source index and
    its corresponding destination index have the same pattern position. -/
theorem periodic_index (w filled j : Nat) (hf : filled % w = 0) :
    (filled+j) % w = j % w := by
  rw [Nat.add_mod, hf, Nat.zero_add, Nat.mod_mod]

/-- Functional extension of a repeated-pattern prefix using a snapshot
    of the initialized source bytes. Outside the new prefix no claim is made. -/
theorem copy_extends_prefix {B : Type} (pattern buf : Nat → B)
    (w filled step : Nat)
    (hf : filled % w = 0)
    (hs : step ≤ filled)
    (old : ∀ i, i < filled → buf i = pattern (i % w)) :
    ∀ i, i < filled+step →
      (if i < filled then buf i else buf (i-filled)) = pattern (i % w) := by
  intro i hi
  by_cases h : i < filled
  · simp [h, old i h]
  · rw [if_neg h]
    have hj : i-filled < filled := by omega
    rw [old (i-filled) hj]
    have he : filled+(i-filled) = i := by omega
    have hp := periodic_index w filled (i-filled) hf
    rw [he] at hp
    rw [hp]

/-- The minimum-step copy preserves alignment when total and filled
    are multiples of the pattern width. -/
theorem copy_step_alignment (w filled total : Nat)
    (h : filled ≤ total) (hf : filled % w = 0)
    (ht : total % w = 0) :
    (filled + min filled (total-filled)) % w = 0 := by
  by_cases hd : filled ≤ total-filled
  · rw [min_eq_left hd, Nat.add_mod, hf]
    simp
  · rw [min_eq_right (by omega : total-filled ≤ filled)]
    have he : filled+(total-filled) = total := by omega
    rw [he, ht]

#print axioms copy_regions
#print axioms periodic_index
#print axioms copy_extends_prefix
#print axioms copy_step_alignment
end AimeMemory
