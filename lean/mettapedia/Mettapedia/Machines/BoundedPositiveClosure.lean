module

public import Mettapedia.Machines.SemiNaiveInsertSaturation
import Mettapedia.Logic.StableIteration

/-!
# Positive closure observed at round boundaries

Fuel pays for inspecting a round, including the inspection which discovers
that a set is closed. Source occurrences and the order of proofs are not
observations of this operation.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Machines.BoundedPositiveClosure
open Mettapedia.Logic

variable {α : Type} [DecidableEq α] (p : LP.PropProgram α)

def bounded (s : Finset α) : Nat → Finset α × Bool
  | 0 => (s, false)
  | n + 1 =>
    let next := LP.step p s
    if next = s then (s, true) else bounded next n

theorem restart (s : Finset α) (m n : Nat) :
    LP.iterate p (LP.iterate p s m) n = LP.iterate p s (m+n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (LP.step p) ih

theorem approximant (s : Finset α) (n : Nat) :
    (bounded p s n).1 = LP.iterate p s n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have shift := restart p s 1 n
    rw [Nat.add_comm 1 n] at shift
    rw [← shift]
    simp only [LP.iterate] at *
    by_cases h : LP.step p s = s
    · have stable : ∀ k, LP.iterate p s k = s := by
        intro k
        induction k with
        | zero => rfl
        | succ k hk => simpa [LP.iterate, hk] using h
      simp [bounded, h, stable]
    · simp [bounded, h, ih]

theorem delta_agrees (s : Finset α) (n : Nat) :
    (bounded p s n).1 = (RecursiveInsert.SemiNaive.rounds p s n).known := by
  rw [approximant, RecursiveInsert.SemiNaive.rounds_eq_iterate]

theorem completion_sound (s : Finset α) (n : Nat) (done_ : (bounded p s n).2 = true) :
    LP.step p (bounded p s n).1 = (bounded p s n).1 := by
  induction n generalizing s with
  | zero => cases done_
  | succ n ih =>
    by_cases h : LP.step p s = s
    · simp [bounded, h]
    · simpa [bounded, h] using ih (LP.step p s) (by simpa [bounded, h] using done_)

/-- Splitting a budget preserves both the published facts and the completion
observation. Resume only if the first portion did not already finish. -/
theorem split_budget (s : Finset α) (m n : Nat) :
    bounded p s (m + n) =
      let (facts, finished) := bounded p s m
      if finished then (facts, true) else bounded p facts n := by
  induction m generalizing s with
  | zero => simp [bounded]
  | succ m ih =>
    rw [Nat.succ_add]
    by_cases h : LP.step p s = s
    · simp [bounded, h]
    · simpa only [bounded, h, ite_false] using ih (LP.step p s)

/-- A positive budget certifies closure exactly when the facts at entry to
its final possible round were already closed. -/
theorem completion_exact (s : Finset α) (n : Nat) :
    (bounded p s (n + 1)).2 = true ↔
      LP.step p (LP.iterate p s n) = LP.iterate p s n := by
  rw [← approximant p s n, split_budget p s n 1]
  cases run : bounded p s n with
  | mk facts finished =>
    cases finished with
    | false =>
      by_cases h : LP.step p facts = facts <;> simp [bounded, h]
    | true =>
      have closed := completion_sound p s n (by simp [run])
      have h : LP.step p facts = facts := by simpa [run] using closed
      simp [h]

/-- Only the distinct conclusions absent from the current store can be
added in later rounds. The ambient type of facts can be infinite. -/
def remainingHeads (s : Finset α) : Finset α :=
  p.image LP.PropRule.head \ s

/-- Each strict round adds a new conclusion. One more inspection can be
needed to detect completion, even when the last addition closed the set. -/
theorem completes_within_heads (s : Finset α) :
    (bounded p s ((remainingHeads p s).card + 1)).2 = true := by
  rw [completion_exact, LP.iterate_eq_function_iterate]
  refine StableIteration.finset_fixed_above
    (StableIteration.ascends_of_inflationary (LP.step_inflationary p) s)
    s (remainingHeads p s) ?_ ?_
  · intro k
    rw [← LP.iterate_eq_function_iterate]
    exact LP.iterate_mono p s (Nat.zero_le k)
  · intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro x hx
      obtain ⟨present, absent⟩ := Finset.mem_sdiff.mp hx
      rcases Finset.mem_union.mp present with old | new
      · exact ih (Finset.mem_sdiff.mpr ⟨old, absent⟩)
      · obtain ⟨rule, member, _, rfl⟩ := (LP.mem_fired_iff _ _ _).mp new
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem LP.PropRule.head member, absent⟩

open RecursiveInsert.SemiNaive

/-- A resumed machine retains the actual delta as well as the known facts. -/
theorem resume_rounds (s : Finset α) (used more : Nat) :
    (round p)^[more] (rounds p s used) = rounds p s (used + more) := by
  induction more with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, Nat.add_succ, rounds]

/-- At any boundary a finite amount of further work suffices. The last
round has empty delta and its inspection does not change the answer. -/
theorem resumed_delta_bound (s : Finset α) (used : Nat) :
    let current := rounds p s used
    let extra := (remainingHeads p current.known).card
    let later := (round p)^[extra] current
    (round p later).delta = ∅ ∧ (round p later).known = later.known := by
  intro current extra later
  have closed := (completion_exact p current.known extra).mp (completes_within_heads p current.known)
  have again : later.known = LP.iterate p current.known extra := by
    unfold later current
    rw [resume_rounds, rounds_eq_iterate, rounds_eq_iterate, restart]
  rw [← again] at closed
  have invariant : Invariant p later := by
    unfold later current
    rw [resume_rounds]
    exact rounds_invariant ..
  exact ⟨stable_delta_empty _ _ closed, (round_known _ _ invariant).trans closed⟩

/-- Counting only the requested outputs misses intermediate conclusions. -/
theorem hidden_conclusion :
    let chain : LP.PropProgram Nat := {⟨{0}, 1⟩, ⟨{1}, 2⟩}
    (remainingHeads chain {0}).card = 2 ∧
      2 ∉ (bounded chain {0} 1).1 ∧ 2 ∈ (bounded chain {0} 2).1 ∧
      (bounded chain {0} 2).2 = false ∧ (bounded chain {0} 3).2 = true := by
  decide +kernel


/-- Ground justifications whose premises were present in a snapshot. -/
def recorded (known : Finset α) := p.filter (fun r => r.premises ⊆ known)

theorem step_recorded (known s : Finset α) (h : s ⊆ known) :
    LP.step (recorded p known) s = LP.step p s := by
  ext a
  simp only [LP.step, Finset.mem_union, LP.mem_fired_iff, recorded, Finset.mem_filter]
  constructor
  · rintro (ha | ⟨r, hr, hpre, rfl⟩)
    · exact Or.inl ha
    · exact Or.inr ⟨r, hr.1, hpre, rfl⟩
  · rintro (ha | ⟨r, hr, hpre, rfl⟩)
    · exact Or.inl ha
    · exact Or.inr ⟨r, ⟨hr, hpre.trans h⟩, hpre, rfl⟩

theorem snapshot_agreement (q : LP.PropProgram α) (known s : Finset α)
    (within : s ⊆ known) (closed : LP.step p known = known)
    (same : recorded p known = recorded q known) (fuel : Nat) :
    bounded p s fuel = bounded q s fuel := by
  induction fuel generalizing s with
  | zero => rfl
  | succ n ih =>
    have eqStep : LP.step p s = LP.step q s :=
      (step_recorded p known s within).symm.trans (same ▸ step_recorded q known s within)
    have next : LP.step p s ⊆ known := closed ▸ LP.step_monotone p within
    by_cases stable : LP.step p s = s
    · simp [bounded, ← eqStep, stable]
    · simpa [bounded, ← eqStep, stable] using ih (LP.step p s) next

/-- After retraction it suffices to replay old justifications, but the
replay must start from the remaining base, not from the old consequences. -/
theorem retraction [Fintype α] (before after : Finset α) (removed : after ⊆ before) :
    LP.saturate (recorded p (LP.saturate p before)) after = LP.saturate p after := by
  let k := LP.saturate p before
  have same : recorded p k = recorded (recorded p k) k := by ext; simp [recorded]
  have eq := snapshot_agreement p (recorded p k) k after
    (removed.trans (LP.saturate_contains_facts p before)) (LP.saturate_fixed p before) same
    (LP.maxSteps (α := α))
  simpa only [approximant, k, LP.saturate] using (congrArg Prod.fst eq).symm

private def cycle : LP.PropProgram Bool := {⟨{true}, false⟩, ⟨{false}, true⟩}
example : (bounded cycle {true} 1) = ({true,false}, false) := by decide
example : (bounded cycle {true} 2).2 = true := by decide
example : LP.step cycle (bounded cycle {true} 1).1 = (bounded cycle {true} 1).1 ∧
    (bounded cycle {true} 1).2 = false := by decide
example : LP.saturate (recorded cycle {true,false}) ∅ = ∅ := by decide

#print axioms completes_within_heads
#print axioms resume_rounds
#print axioms resumed_delta_bound
#print axioms hidden_conclusion
#print axioms delta_agrees
#print axioms completion_sound
#print axioms split_budget
#print axioms completion_exact
#print axioms snapshot_agreement
#print axioms retraction
end Mettapedia.Machines.BoundedPositiveClosure
