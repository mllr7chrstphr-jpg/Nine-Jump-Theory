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
/-- A single active iteration has positive length, stays in bounds,
    preserves period alignment and reconstructs every newly initialized byte. -/
theorem active_copy_step {B : Type} (pattern buf : Nat → B)
    (w filled total : Nat)
    (hp : 0 < filled) (ha : filled < total)
    (hf : filled % w = 0) (ht : total % w = 0)
    (old : ∀ i, i < filled → buf i = pattern (i % w)) :
    let step := min filled (total-filled)
    0 < step ∧ step ≤ filled ∧ filled+step ≤ total ∧
    total-(filled+step) < total-filled ∧
    (filled+step) % w = 0 ∧
    (∀ i, i < filled+step →
      (if i < filled then buf i else buf (i-filled)) = pattern (i % w)) := by
  dsimp
  have hs : 0 < min filled (total-filled) := by omega
  have hsf : min filled (total-filled) ≤ filled := min_le_left _ _
  have hsr : min filled (total-filled) ≤ total-filled := min_le_right _ _
  exact ⟨hs, hsf, by omega, by omega,
    copy_step_alignment w filled total (by omega) hf ht,
    copy_extends_prefix pattern buf w filled _ hf hsf old⟩

/-- Complete finite reconstruction in the abstract snapshot-copy model.
    The induction rank is remaining length, and the returned buffer agrees
    with the pattern at every index below total. -/
theorem reconstruct_total {B : Type} (pattern : Nat → B) (w total : Nat)
    (ht : total % w = 0) :
    ∀ (remaining : Nat) (filled : Nat) (buf : Nat → B),
      remaining = total-filled → 0 < filled → filled ≤ total →
      filled % w = 0 →
      (∀ i, i < filled → buf i = pattern (i % w)) →
      ∃ result : Nat → B, ∀ i, i < total → result i = pattern (i % w) := by
  intro remaining
  induction remaining using Nat.strong_induction_on with
  | h r ih =>
    intro filled buf hr hp hb hf old
    by_cases he : filled = total
    · exact ⟨buf, by simpa [he] using old⟩
    · have ha : filled < total := by omega
      obtain ⟨hs, hsf, hbound, hdecrease, halign, hprefix⟩ :=
        active_copy_step pattern buf w filled total hp ha hf ht old
      let next := filled + min filled (total-filled)
      let nextBuf : Nat → B := fun i => if i < filled then buf i else buf (i-filled)
      have hlt : total-next < r := by simpa [next, hr] using hdecrease
      exact ih (total-next) hlt next nextBuf rfl (by dsimp [next]; omega)
        hbound halign hprefix

#print axioms active_copy_step
#print axioms reconstruct_total
/-- Explicit deterministic snapshot-copy execution, including the final state. -/
inductive CopyRun {B : Type} (total : Nat) :
    Nat → (Nat → B) → Nat → (Nat → B) → Prop where
  | done (f : Nat) (buf : Nat → B) (h : f = total) :
      CopyRun total f buf f buf
  | next (f g : Nat) (buf out : Nat → B) (h : f < total)
      (tail : CopyRun total (f + min f (total-f))
        (fun i => if f ≤ i ∧ i < f+min f (total-f)
          then buf (i-f) else buf i) g out) :
      CopyRun total f buf g out

theorem copy_run_total {B : Type} (pattern : Nat → B) (w total : Nat)
    (ht : total % w = 0) :
    ∀ (remaining filled : Nat) (buf : Nat → B),
      remaining = total-filled → 0 < filled → filled ≤ total →
      filled % w = 0 →
      (∀ i, i < filled → buf i = pattern (i % w)) →
      ∃ out, CopyRun total filled buf total out ∧
        ∀ i, i < total → out i = pattern (i % w) := by
  intro remaining
  induction remaining using Nat.strong_induction_on with
  | h r ih =>
    intro filled buf hr hp hb hf old
    by_cases he : filled = total
    · subst filled
      exact ⟨buf, CopyRun.done total buf rfl, old⟩
    · have ha : filled < total := by omega
      obtain ⟨hs, hsf, hbound, hdecrease, halign, hprefix⟩ :=
        active_copy_step pattern buf w filled total hp ha hf ht old
      let next := filled + min filled (total-filled)
      let nextBuf : Nat → B := fun i =>
        if filled ≤ i ∧ i < next then buf (i-filled) else buf i
      have hpref : ∀ i, i < next → nextBuf i = pattern (i % w) := by
        intro i hi
        by_cases h : i < filled
        · have hn : ¬ (filled ≤ i ∧ i < next) := by omega
          simpa [nextBuf, hn] using old i h
        · have hy : filled ≤ i ∧ i < next := ⟨by omega, hi⟩
          simpa [nextBuf, hy, h] using hprefix i hi
      have hlt : total-next < r := by simpa [next, hr] using hdecrease
      obtain ⟨out, run, correct⟩ :=
        ih (total-next) hlt next nextBuf rfl (by dsimp [next]; omega)
          hbound halign hpref
      exact ⟨out, CopyRun.next filled total buf out ha run, correct⟩

/-- For a 64 MiB token, the arithmetic of one active iteration fits
    even a 32-bit unsigned representation. -/
theorem copy_step_uint32 (filled total : Nat)
    (hp : 0 < filled) (ha : filled < total) (ht : total ≤ 67108864) :
    total-filled < 2^32 ∧ min filled (total-filled) < 2^32 ∧
    filled + min filled (total-filled) < 2^32 := by
  have hs := min_le_right filled (total-filled)
  norm_num
  omega

#print axioms copy_run_total
#print axioms copy_step_uint32
end AimeMemory
