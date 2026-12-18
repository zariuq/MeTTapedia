module

public import Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTaQuery
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.RegionalEquality
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ResourcePublication

/-!
# Publishing contextual TMeTTa firings across live spaces

An occurrence is a space and a stable slot. Each space has its own sequence
of insertions and retirements. At a fixed knowledge cut, version checks on
the selected spaces and the regions of *all* query patterns suffice to
reuse a contextual firing. Absence and counts therefore depend on a space
even when no occurrence from it was selected.

The catalogue assigns a scoped label to each slot. Retiring a slot keeps
its entry in the catalogue. A newly inserted copy has a different slot.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTa.LivePublication

open Mettapedia.Machines.Cursor.StampedSnapshots
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Contextual ResourcePublication
open Interface.Frames (Frame)
open Query.Versioned (liveIds)

variable {α R : Type}

inductive Edits (before : Store α) : Store α → Prop where
  | start : Edits before before
  | insert {s} : Edits before s → (v : α) → Edits before (add s v)
  | retire {s} : Edits before s → (n : Nat) → Edits before (remove s n)

theorem Edits.clock_le {a b : Store α} (e : Edits a b) : a.clock ≤ b.clock := by
  induction e with
  | start => exact le_rfl
  | insert _ v ih => exact ih.trans (add_clock _ _)
  | retire _ n ih => exact ih.trans (remove_clock _ _)

/-- Equality of revisions reflects the store along its own history.
It cannot compare independently created stores. -/
theorem Edits.unchanged {a b : Store α} (e : Edits a b) (same : a.clock = b.clock) :
    a = b := by
  induction e with
  | start => rfl
  | insert prev v _ =>
    have := prev.clock_le
    simp only [add] at same
    omega
  | @retire s prev n ih =>
    have := prev.clock_le
    have old := remove_clock s n
    have eq := ih (by omega)
    rw [eq] at same ⊢
    cases h : s.row n with
    | none => simp [remove, h]
    | some row =>
      cases d : row.death with
      | some _ => simp [remove, h, d]
      | none => simp [remove, h, d] at same

variable [DecidableEq R] (regions : Finset R)

def present (spaces : R → Store α) : Finset (R × Nat) :=
  regions.biUnion fun r => (liveIds (spaces r)).image (Prod.mk r)

theorem present_iff (spaces : R → Store α) (o : R × Nat) :
    o ∈ present regions spaces ↔ o.1 ∈ regions ∧ o.2 ∈ liveIds (spaces o.1) := by
  rcases o with ⟨r, i⟩
  simp [present]

abbrev Label (S : Signature) (R : Type) (a : Frame S) := R × Contextual.Terms S a

variable {S : Signature} {F : Frame S}

variable (views : RegionalEquality (Interface.Frames.contextual S) R)
    {P : Program (Label S R)} (rule : Rule (Label S R)) (site : P.Occurrences rule)
    (pick : Selection (R × Nat)) (seen : List (Finset (R × Nat)))

abbrev prepare (ambient : Frame S) (r : Rule (Label S R)) (atSite : P.Occurrences r)
    (ports : Selection (R × Nat)) (collected : List (Finset (R × Nat))) :
    RuleSyntax.Firing (R × Nat) (declarations S) P ambient :=
  ⟨r, atSite, r.locals, canonicalOpening S ambient r.locals, ports, collected⟩

omit [DecidableEq R] in
/-- The extension is a coproduct even after an unrelated insertion. -/
theorem fresh (s : State (Label S R) (R × Nat)) :
    (prepare s.frame rule site pick seen).Fresh views.frames s := by
  intro B g h
  refine ⟨copair S (F := s.frame) (N := rule.locals) (B := B) g h, ?_, ?_⟩
  · intro t _
    refine ⟨rfl, ?_⟩
    change (views.conversion t.1 B).r
      (ContextualFamily.instantiateObservation (copair S g h)
        (ContextualFamily.instantiateObservation (weakenNames S s.frame rule.locals) t.2))
      (ContextualFamily.instantiateObservation g t.2)
    rw [copair_weaken]
  · intro t _
    constructor
    · rfl
    · change (views.conversion t.1 B).r
        (ContextualFamily.instantiateObservation (copair S g h)
          (ContextualFamily.instantiateObservation (canonicalOpening S s.frame rule.locals) t.2))
        (ContextualFamily.instantiateObservation h t.2)
      rw [copair_opening]

def writes (pick : Selection (R × Nat)) :=
  destinations Prod.fst (pick.taken ++ pick.made)

def observed (ambient : Frame S) : List R :=
  writes pick ++ destinations Prod.fst pick.read ++
    ((prepare ambient rule site pick seen).queryPatterns views.frames).map Prod.fst

variable (catalogue : (R × Nat) → Contextual.Terms S F) (knowledge : EquationStore (Label S R F))

def state (spaces : R → Store α) : State (Label S R) (R × Nat) :=
  ⟨F, knowledge, present regions spaces, fun o => (o.1, catalogue o)⟩

variable (before now : R → Store α)

theorem stable_selection (history : ∀ r, Edits (before r) (now r))
    (valid : ∀ r ∈ observed views rule site pick seen F, (before r).clock = (now r).clock)
    (o : (R × Nat)) (used : o.1 ∈ (observed views rule site pick seen F)) :
    o ∈ present regions before ↔ o ∈ present regions now := by
  rw [present_iff, present_iff, (history o.1).unchanged (valid _ used)]

theorem admission_iff (history : ∀ r, Edits (before r) (now r))
    (valid : ∀ r ∈ observed views rule site pick seen F, (before r).clock = (now r).clock) :
    (prepare F rule site pick seen).Admits views.frames (state regions catalogue knowledge before) ↔
      (prepare F rule site pick seen).Admits views.frames (state regions catalogue knowledge now) := by
  apply views.admits_iff_of_other_regions (s := state regions catalogue knowledge before)
    (W := present regions now)
    (f := prepare F rule site pick seen) _ _
    (fresh views rule site pick seen (state regions catalogue knowledge before))
    (fresh views rule site pick seen (state regions catalogue knowledge now))
  · intro o touched
    apply stable_selection regions views rule site pick seen before now history valid
    simp only [observed, writes, List.mem_append, mem_destinations]
    rcases touched with h | h | h
    · exact .inl (.inl ⟨o, Or.inl h, rfl⟩)
    · exact .inl (.inr ⟨o, h, rfl⟩)
    · exact .inl (.inl ⟨o, Or.inr h, rfl⟩)
  · intro p hp o changed eq
    apply changed
    apply stable_selection regions views rule site pick seen before now history valid
    exact List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, eq⟩)

/-- New slots are issued in the region of the corresponding output.
No retired slot is ever issued again. -/
def allocates (rule : Rule (Label S R)) (pick : Selection (R × Nat))
    (spaces : R → Store α) : Prop :=
  pick.made.map Prod.fst = rule.body.produce.map Prod.fst ∧
  ∀ o ∈ pick.made, o.1 ∈ regions ∧ (spaces o.1).next ≤ o.2

instance (rule : Rule (Label S R)) (pick : Selection (R × Nat)) (spaces : R → Store α) :
    Decidable (allocates regions rule pick spaces) := by
  unfold allocates
  infer_instance

/-- Atomically splice prepared replacements into the current spaces.
If any destination cannot be prepared or any observation is stale, no
replacement is returned. -/
def commit (ready : R → Bool)
    (_admitted : (prepare F rule site pick seen).Admits views.frames
      (state regions catalogue knowledge before)) : Option (State (Label S R) (R × Nat)) :=
  if (observed views rule site pick seen F).all (fun r => (before r).clock == (now r).clock) &&
      ((writes pick).all ready && decide (allocates regions rule pick now)) then
    let planned := (prepare F rule site pick seen).result views.frames
      (state regions catalogue knowledge before)
    let parts := replacement (T := Unit) Prod.fst pick (present regions before)
    some (planned.withPresent (publish Prod.fst parts (writes pick) (present regions now)))
  else none

/-- Publishing the staged parts gives exactly the live contextual successor.
The result includes the frame extension, surviving labels, fresh labels and tells. -/
theorem commit_iff (history : ∀ r, Edits (before r) (now r))
    (admitted : (prepare F rule site pick seen).Admits views.frames
      (state regions catalogue knowledge before))
    (ready : R → Bool) (out : State (Label S R) (R × Nat)) :
    commit regions views rule site pick seen catalogue knowledge before now ready admitted = some out ↔
      (∀ r ∈ observed views rule site pick seen F, (before r).clock = (now r).clock) ∧
      (∀ r ∈ writes pick, ready r = true) ∧ allocates regions rule pick now ∧
      (prepare F rule site pick seen).Admits views.frames (state regions catalogue knowledge now) ∧
      out = (prepare F rule site pick seen).result views.frames (state regions catalogue knowledge now) := by
  simp only [commit, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq]
  split
  · rename_i h
    have live := (admission_iff regions views rule site pick seen catalogue knowledge before now
      history h.1).mp admitted
    have rows : publish Prod.fst (replacement (T := Unit) Prod.fst pick (present regions before))
        (writes pick) (present regions now) =
        ProcessCalculi.MeTTaCalculus.OccurrenceCommits.fire (present regions now) (pick.commit (T := Unit)) := by
      ext o
      rw [publication_membership Prod.fst _ _ _ (present regions now)
        (fun r _ => replacement_eq_source_slice (T := Unit) Prod.fst r pick (present regions before))]
      by_cases wrote : o.1 ∈ writes pick
      · have kept := stable_selection regions views rule site pick seen before now history h.1 o
          (List.mem_append_left _ (List.mem_append_left _ wrote))
        simp [wrote, ProcessCalculi.MeTTaCalculus.OccurrenceCommits.fire, kept]
      · have away : o ∉ pick.taken ∧ o ∉ pick.made := by
          constructor <;> intro mem <;> apply wrote <;> apply (mem_destinations _ _ _).mpr
          · exact ⟨o, List.mem_append_left _ mem, rfl⟩
          · exact ⟨o, List.mem_append_right _ mem, rfl⟩
        simp [wrote, ProcessCalculi.MeTTaCalculus.OccurrenceCommits.fire, Selection.commit, away]
    rw [rows]
    exact ⟨fun eq => ⟨h.1, h.2.1, h.2.2, live, (Option.some.inj eq).symm⟩,
      fun done => congrArg some done.2.2.2.2.symm⟩
  · rename_i refused
    exact ⟨(fun eq => nomatch eq),
      fun done => False.elim (refused ⟨done.1, done.2.1, done.2.2.1⟩)⟩

section Knowledge

variable (extra : EquationStore (Label S R F))
local notation "op" => prepare F rule site pick seen
local notation "base" => state regions catalogue knowledge before
local notation "refined" => state regions catalogue (knowledge ++ extra) before

/-- At the prepared occurrence selection, learning additional equations
intersects the old solutions with those of the new equations on the caller.
It does not change the meaning of the matched rows. -/
theorem models_refined {B : Frame S}
    (point : ContextualFamily.Assignment (Contextual.extend S F rule.locals).arity B.arity) :
    views.frames.Models point ((op).information views.frames refined) ↔
      views.frames.Models point ((op).information views.frames base) ∧
        views.frames.Models (views.frames.comp point (weakenNames S F rule.locals)) extra := by
  simp only [Firing.information, Interface.Frames.models_append,
    Interface.Frames.models_applyStore, state, Firing.matching, Firing.row]
  constructor
  · rintro ⟨⟨⟨⟨old, more⟩, take⟩, read⟩, tell⟩
    exact ⟨⟨⟨⟨old, take⟩, read⟩, tell⟩, more⟩
  · rintro ⟨⟨⟨⟨old, take⟩, read⟩, tell⟩, more⟩
    exact ⟨⟨⟨⟨old, more⟩, take⟩, read⟩, tell⟩

/-- The selected firing already passed all universal checks. After a
refinement only joint solvability has to be established again. -/
theorem admission_refined (ok : (op).Admits views.frames base) :
    (op).Admits views.frames refined ↔
      views.frames.Solvable ((op).information views.frames refined) := by
  refine ⟨fun h => h.2.2.1, fun joint =>
    ⟨⟨fresh views rule site pick seen refined, ok.1.2⟩, ok.2.1, joint, ?_⟩⟩
  intro B point known
  exact ok.2.2.2 B point ((models_refined regions views rule site pick seen catalogue knowledge
    before extra point).mp known).1

open Classical in
/-- Commit in the knowledge of the current branch. Inconsistent capture
updates abort before any component can be installed. -/
noncomputable def commitRefined (ready : R → Bool) (ok : (op).Admits views.frames base) :
    Option (State (Label S R) (R × Nat)) :=
  if joint : views.frames.Solvable ((op).information views.frames refined) then
    commit regions views rule site pick seen catalogue (knowledge ++ extra) before now ready
      ((admission_refined regions views rule site pick seen catalogue knowledge before extra ok).mpr joint)
  else none

theorem commitRefined_iff (history : ∀ r, Edits (before r) (now r))
    (ok : (op).Admits views.frames base) (ready : R → Bool) (out : State (Label S R) (R × Nat)) :
    commitRefined regions views rule site pick seen catalogue knowledge before now extra ready ok =
        some out ↔
      (∀ r ∈ observed views rule site pick seen F, (before r).clock = (now r).clock) ∧
      (∀ r ∈ writes pick, ready r = true) ∧ allocates regions rule pick now ∧
      (op).Admits views.frames (state regions catalogue (knowledge ++ extra) now) ∧
      out = (op).result views.frames (state regions catalogue (knowledge ++ extra) now) := by
  unfold commitRefined
  split
  · rename_i joint
    exact commit_iff regions views rule site pick seen catalogue (knowledge ++ extra) before now
      history ((admission_refined regions views rule site pick seen catalogue knowledge before
        extra ok).mpr joint) ready out
  · rename_i conflict
    refine ⟨(fun h => nomatch h), fun h => ?_⟩
    have old := (admission_iff regions views rule site pick seen catalogue (knowledge ++ extra)
      before now history h.1).mpr h.2.2.2.1
    exact (conflict old.2.2.1).elim

end Knowledge

/-- Even an equal replacement invalidates the slot observation. -/
theorem equal_replacement (x : α) :
    let first := add empty x
    let second := add (remove first 0) x
    Edits first second ∧ first.clock ≠ second.clock ∧
      0 ∈ liveIds first ∧ 0 ∉ liveIds second ∧ 1 ∈ liveIds second := by
  intro first second
  refine ⟨.insert (.retire .start 0) x, ?_, ?_, ?_, ?_⟩
  all_goals simp [first, second, add, remove, empty, Query.Versioned.mem_liveIds,
    Query.Versioned.mem_liveRows, atTime, visible]

end Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTa.LivePublication
