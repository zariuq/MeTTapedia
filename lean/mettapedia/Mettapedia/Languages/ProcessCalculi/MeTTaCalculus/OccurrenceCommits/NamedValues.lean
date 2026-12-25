module

public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.ProgramPaths
public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.ReactiveTransitions
public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.RuleImages

/-!
# Named values and revisions are occurrences

A named value and the revision of a memory need no law of their own.

* **A named value** is an occurrence whose label is the name with the value (`namedValues`). To
  read it is to keep the occurrence. To set it is to take the old occurrence and to make a new one.
  So an answer that has read a value can be used until somebody sets the name
  (`loans_read_iff`). If the name is set back to the same value, this is a new occurrence: by its
  name the old one is lost, by its value the answer is good again (`Controls.set_back`).
* **A revision** is an occurrence that everybody replaces who writes in a region. As long as it is
  there, the region is as it was (`regionOf_eq_of_revision`). So an answer that was found with the
  whole region, and is remembered, can rest on one kept occurrence instead of the region. This is
  more than it needs: a step may replace the revision and change nothing in the region
  (`Controls.revision_is_coarser`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits

open Mettapedia.GSLT.Dynamics.ResumptionAlgebra

universe u v w

variable {O : Type u} [DecidableEq O]

/-! ## Named values -/

section Values

variable {N : Type v} {V : Type w}

/-- A request about a named value. -/
inductive ValueRequest (N : Type v) (V : Type w) where
  | read (name : N)
  | set (name : N) (value : V)

/-- The reply is the occurrence that is the present value, and for a setting also the new one. -/
def ValueReply (O : Type u) : ValueRequest N V → Type u
  | .read _ => O
  | .set _ _ => O × O

/-- Values under names, on a store of occurrences. -/
def namedValues (label : O → N × V) :
    StoreHandler O (N × V) (ValueReply (N := N) (V := V) O) where
  label := label
  allow
    | .read name, o => (label o).1 = name
    | .set name value, e => (label e.1).1 = name ∧ label e.2 = (name, value)
  step
    | .read _, o => .keepOne o
    | .set _ _, e => ⟨{e.1}, ∅, {e.2}, []⟩

/-- **A value that was read can be used until somebody sets the name.** There is one value for each
name, and the others read and set values in the meantime. -/
theorem loans_read_iff {label : O → N × V} {start : Finset O} {o : O}
    {others : Transcript (ValueReply (N := N) (V := V) O)}
    (one : ∀ a ∈ start, ∀ b ∈ start, (label a).1 = (label b).1 → a = b) (present : o ∈ start)
    (allowed : Available (namedValues label).allow others)
    (ran : Executable label start ((namedValues label).steps others))
    (fresh : GloballyFresh start ((namedValues label).steps others)) :
    Enabled label (fireList start ((namedValues label).steps others))
        (((namedValues label).rule [⟨.read (label o).1, o⟩]).loans label) ↔
      ∀ value, ∀ e ∈ others, e.1 ≠ .set (label o).1 value := by
  have loans (store : Finset O) : Enabled label store
      (((namedValues label).rule [⟨.read (label o).1, o⟩]).loans label) ↔ o ∈ store := by
    have rule : (namedValues label).rule [⟨.read (label o).1, o⟩] = .keepOne o :=
      Commit.andThen_idle label (.keepOne o)
    rw [rule, Commit.enabled_loans_iff]
    simp [Commit.keepOne]
  rw [loans]
  induction others generalizing start with
  | nil => exact iff_of_true present (by simp)
  | cons e rest ih =>
    obtain ⟨here, later⟩ := (available_cons ..).mp allowed
    obtain ⟨enabled, after⟩ := executable_cons_iff.mp ran
    obtain ⟨q, r⟩ := e
    cases q with
    | read name =>
      have still : fire start ((namedValues label).step (.read name) r) = start := by
        simp [namedValues, fire, Commit.keepOne]
      have rest_fresh := GloballyFresh.tail fresh
      rw [still] at after rest_fresh
      rw [StoreHandler.steps_cons, fireList_cons, still]
      refine (ih one present later after rest_fresh).trans (forall_congr' fun v => ?_)
      rw [List.forall_mem_cons, and_iff_right]
      exact fun h => by cases h
    | set name value =>
      obtain ⟨named, new⟩ := here
      have old : r.1 ∈ start := enabled.taken_subset (Finset.mem_singleton_self r.1)
      by_cases same : (label o).1 = name
      · obtain rfl : r.1 = o := one _ old _ present (named.trans same.symm)
        refine iff_of_false (fun still => ?_) fun never => ?_
        · exact Finset.disjoint_left.mp (disjoint_takenOf_fireList ran fresh)
            (mem_takenOf.mpr ⟨_, List.mem_cons_self, Finset.mem_singleton_self r.1⟩) still
        · exact never value _ List.mem_cons_self (by rw [same])
      · have other : o ≠ r.1 := fun h => same (h ▸ named)
        have mem_after (a : O) : a ∈ fire start ((namedValues label).step (.set name value) r) ↔
            a ∈ start ∧ a ≠ r.1 ∨ a = r.2 := by
          simp [mem_fire, namedValues]
        have name_new : (label r.2).1 = name := by rw [new]
        rw [StoreHandler.steps_cons, fireList_cons]
        refine (ih (fun a inA b inB together => ?_) ((mem_after o).mpr (.inl ⟨present, other⟩))
          later after (GloballyFresh.tail fresh)).trans (forall_congr' fun v => ?_)
        · rcases (mem_after a).mp inA with ⟨oldA, notA⟩ | rfl <;>
            rcases (mem_after b).mp inB with ⟨oldB, notB⟩ | rfl
          · exact one a oldA b oldB together
          · exact absurd (one a oldA _ old (together.trans (name_new.trans named.symm))) notA
          · exact absurd (one b oldB _ old (together.symm.trans (name_new.trans named.symm))) notB
          · rfl
        · rw [List.forall_mem_cons, and_iff_right]
          exact fun h => same (ValueRequest.set.inj h).1.symm

end Values

/-! ## Revisions -/

/-- **A revision stands for a region.** Every step that writes in the region takes a revision, and
there is never more than one of them. Then the region is unchanged as long as the old revision is
there. -/
theorem regionOf_eq_of_revision {L : Type v} {label : O → L} {region revision : L → Bool}
    {start : Finset O} {run : List (Commit O L)} {old : O} (ran : Executable label start run)
    (fresh : GloballyFresh start run)
    (replaced : ∀ c ∈ run, (∃ o ∈ c.taken ∪ c.made, region (label o) = true) →
      ∃ o ∈ c.taken, revision (label o) = true)
    (one : ∀ first last, run = first ++ last →
      (regionOf label (fireList start first) revision).card ≤ 1)
    (present : old ∈ start) (isRevision : revision (label old) = true)
    (still : old ∈ fireList start run) :
    regionOf label (fireList start run) region = regionOf label start region := by
  induction ran with
  | nil => rfl
  | @cons store c rest enabled after ih =>
    have kept : old ∉ c.taken := fun taken =>
      Finset.disjoint_left.mp (disjoint_takenOf_fireList (.cons enabled after) fresh)
        (mem_takenOf.mpr ⟨c, List.mem_cons_self, taken⟩) still
    have silent : ∀ o ∈ c.taken ∪ c.made, region (label o) = false := by
      intro o writes
      by_contra inside
      obtain ⟨r, taken, h⟩ := replaced c List.mem_cons_self ⟨o, writes, by simpa using inside⟩
      have same := Finset.card_le_one.mp (one [] _ rfl) r
        (mem_regionOf.mpr ⟨enabled.taken_subset taken, h⟩) old (mem_regionOf.mpr ⟨present, isRevision⟩)
      exact kept (same ▸ taken)
    rw [fireList_cons, ih fresh.tail (fun d member => replaced d (List.mem_cons_of_mem _ member))
      (fun first last split => one (c :: first) last (by rw [split]; rfl))
      (mem_fire.mpr (.inl ⟨present, kept⟩)) still]
    exact regionOf_fire_of_no_write silent

/-! ## Controls -/

namespace Controls

open Commit

/-- The occurrences `0`, `1` and `2` are values of the one name: `7`, then `8`, then `7` again. -/
def valueLabel (o : ℕ) : Unit × ℕ := ((), if o = 1 then 8 else 7)

/-- **A value set back is a new occurrence.** The answer has read the value `7` as the occurrence
`0`. By this name it is lost, by its value it is there again. -/
theorem set_back :
    Executable valueLabel {0} ((namedValues valueLabel).steps
        [⟨.set () 8, ((0, 1) : ℕ × ℕ)⟩, ⟨.set () 7, ((1, 2) : ℕ × ℕ)⟩]) ∧
      ¬ Enabled valueLabel {2} (keepOne 0) ∧
      (keepOne 0).MatchesBag valueLabel (bag valueLabel {2}) := by
  refine ⟨by decide, by decide, fun a => ?_, by simp⟩
  rw [keepOne_taken, keepOne_kept, bag_apply, bag_apply, bag_apply, Finset.filter_empty,
    Finset.card_empty, Nat.zero_add, Finset.filter_singleton, Finset.filter_singleton,
    show valueLabel 0 = valueLabel 2 from rfl]
  split_ifs <;> simp

/-- The label `none` marks the revisions `0` and `1` of a memory, `some n` an atom in it. -/
def memoryLabel (o : ℕ) : Option ℕ := if o < 2 then none else some o

/-- Add an atom to the memory. -/
def addAtom : Commit ℕ (Option ℕ) := ⟨{0}, ∅, {1, 5}, []⟩

/-- Replace the revision, and nothing else. -/
def renew : Commit ℕ (Option ℕ) := ⟨{0}, ∅, {1}, []⟩

/-- **The revision is enough, and more than is needed.** When an atom comes, a remembered answer
that rests on the revision `0` is lost, and it should be: the region of the atoms has changed. When
only the revision is replaced it is lost as well, though the region is as it was. -/
theorem revision_is_coarser :
    let atoms : Option ℕ → Bool := Option.isSome
    ¬ Enabled memoryLabel (fire {0} addAtom) (keepOne 0) ∧
      regionOf memoryLabel (fire {0} addAtom) atoms ≠ regionOf memoryLabel {0} atoms ∧
      ¬ Enabled memoryLabel (fire {0} renew) (keepOne 0) ∧
      regionOf memoryLabel (fire {0} renew) atoms = regionOf memoryLabel {0} atoms := by
  decide

end Controls

end Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits
