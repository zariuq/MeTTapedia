module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.LogicOverTheStep.ProgramAdequacy
public import Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Step

/-!
# Exact bag effects of closed-atom rules

A rule takes distinct occurrences, reads from what it does not take, and
tests the original population. Its effect does not depend on the addresses
of the occurrences. Equal atoms are not identified with one another.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.GroundAtomEffects

open MeTTaCalculus.OccurrenceCommits
open LogicOverTheStep.ProgramAdequacy (freshList)

universe u v
variable {T : Type u}

def action (T : Type u) : SubstitutionAction T Unit where
  E := Eq
  equivalence := ⟨Eq.refl, Eq.symm, Eq.trans⟩
  apply := fun _ atom => atom
  identity := ()
  compose := fun _ _ => ()
  apply_identity := fun _ => rfl
  apply_compose := fun _ _ _ => rfl
  preserves := fun _ {_ _} same => same

variable [DecidableEq T]

def holds (atoms : Multiset T) : Check T → Prop
  | .equal a b => a = b
  | .predicate .any a => a ∈ atoms
  | .predicate .none a => a ∉ atoms
  | .count a n => atoms.count a = n

structure Admits (rule : RuleInstance T) (atoms : Multiset T) : Prop where
  takes : (rule.take : Multiset T) ≤ atoms
  reads : ∀ a ∈ rule.read, a ∈ atoms - (rule.take : Multiset T)
  tells : (action T).Models () rule.tell
  checks : ∀ check ∈ rule.checks, holds atoms check

def output (rule : RuleInstance T) (atoms : Multiset T) : Multiset T :=
  atoms - (rule.take : Multiset T) + (rule.produce : Multiset T)

variable {O : Type v} [DecidableEq O] {label : O → T}

omit [DecidableEq T] [DecidableEq O] in
theorem mem_labels (present : Finset O) (atom : T) :
    atom ∈ labels label present ↔ ∃ o ∈ present, label o = atom := by
  simp [labels, Multiset.mem_map]

omit [DecidableEq O] in
theorem holds_labels (present : Finset O) (check : Check T) :
    check.Holds (action T) () label present ↔ holds (labels label present) check := by
  cases check with
  | equal => rfl
  | predicate q atom =>
    cases q with
    | any => exact Iff.trans (by simp [Check.Holds, action, eq_comm]) (mem_labels present atom).symm
    | none => simp [Check.Holds, holds, action, mem_labels, eq_comm]
  | count atom n =>
    classical
    rw [holds, Multiset.count_eq_card_filter_eq]
    simp only [Check.Holds, Check.«matches», labels, Finset.card, Finset.filter,
      Multiset.filter_map, Multiset.card_map, action, Function.comp_def]
    exact Iff.of_eq (congrArg (fun (atoms : Multiset O) => atoms.card = n)
      (@Multiset.filter_congr O _ _ (fun o => Classical.propDecidable (atom = label o))
        (fun o => (inferInstance : DecidableEq T) atom (label o)) present.val (fun _ _ => Iff.rfl)))

omit [DecidableEq T] [DecidableEq O] in
private theorem labels_of_matched {patterns : List T} {chosen : List O}
    (matched : List.Forall₂ (fun a o => a = label o) patterns chosen) :
    chosen.map label = patterns := by
  have same : List.Forall₂ Eq patterns (chosen.map label) :=
    List.forall₂_map_right_iff.mpr matched
  have equal : patterns = chosen.map label := by simpa only [List.forall₂_eq_eq_eq] using same
  exact equal.symm

theorem admits_of_valid {before : Configuration T O} {rule : RuleInstance T}
    {picked : Selection O} (valid : picked.Valid (action T) label rule before) :
    Admits rule (labels label before.present) := by
  obtain ⟨⟨⟩, solved⟩ := valid.consistent
  obtain ⟨_, take, read, tell⟩ := Selection.models_problem _ valid solved
  have taken : picked.taken.map label = rule.take := labels_of_matched take
  have readLabels : picked.read.map label = rule.read := labels_of_matched read
  have takenBag : labels label picked.taken.toFinset = (rule.take : Multiset T) := by
    rw [GuardedMultisetRewriting.labels_toFinset _ valid.take_distinct, taken]
  have remainder := labels_sdiff_of_subset label valid.occurrences.taken_subset
  change labels label (before.present \ picked.taken.toFinset) =
    labels label before.present - labels label picked.taken.toFinset at remainder
  rw [takenBag] at remainder
  refine ⟨?_, ?_, tell, fun check member => (holds_labels _ _).mp (valid.checks _ member () solved)⟩
  · rw [← takenBag]
    exact labels_mono valid.occurrences.taken_subset
  · intro atom wanted
    rw [← readLabels] at wanted
    obtain ⟨o, read, rfl⟩ := List.mem_map.mp wanted
    rw [← remainder]
    have kept : o ∈ picked.read.toFinset := List.mem_toFinset.mpr read
    exact (mem_labels _ _).mpr ⟨o, Finset.mem_sdiff.mpr ⟨valid.occurrences.kept_subset kept,
      fun taken => Finset.disjoint_left.mp valid.occurrences.apart taken kept⟩, rfl⟩

theorem output_of_valid {before : Configuration T O} {rule : RuleInstance T}
    {picked : Selection O} (valid : picked.Valid (action T) label rule before) :
    labels label (picked.result label rule before).present = output rule (labels label before.present) := by
  obtain ⟨⟨⟩, solved⟩ := valid.consistent
  have taken : picked.taken.map label = rule.take :=
    labels_of_matched (Selection.models_problem _ valid solved).2.1
  change labels label (fire before.present picked.commit) = _
  rw [labels_fire valid.occurrences]
  change labels label before.present - labels label picked.taken.toFinset +
    labels label picked.made.toFinset = _
  rw [GuardedMultisetRewriting.labels_toFinset _ valid.take_distinct,
    GuardedMultisetRewriting.labels_toFinset _ valid.output_distinct, taken, valid.outputs]
  rfl

/-- Realize a bag firing in any occurrence realization with fresh labels.
Reads may share one surviving occurrence; the taken list may not. -/
theorem valid_of_admits (label : O → T) (before : Configuration T O) (rule : RuleInstance T)
    (consistent : (action T).Consistent before.equations)
    (fresh : ∀ (used : Finset O) (atom : T), ∃ o, o ∉ used ∧ label o = atom)
    (admitted : Admits rule (labels label before.present)) :
    ∃ picked : Selection O, picked.Valid (action T) label rule before := by
  obtain ⟨taken, distinct, takePresent, takeLabels⟩ :=
    GuardedMultisetRewriting.exists_occurrences label rule.take before.present admitted.takes
  have subset : taken.toFinset ⊆ before.present := fun _ member => takePresent _ (List.mem_toFinset.mp member)
  have remainder := labels_sdiff_of_subset label subset
  rw [GuardedMultisetRewriting.labels_toFinset _ distinct, takeLabels] at remainder
  obtain ⟨reads, present, readLabels⟩ := GuardedMultisetRewriting.exists_list_of_mem label
    (before.present \ taken.toFinset) rule.read (fun atom member => (mem_labels _ _).mp
      (remainder.symm ▸ admitted.reads atom member))
  obtain ⟨made, madeDistinct, madeFresh, madeLabels⟩ := freshList label fresh before.present rule.produce
  let picked : Selection O := ⟨taken, reads, made⟩
  have takeLength : rule.take.length = taken.length := by rw [← takeLabels, List.length_map]
  have readLength : rule.read.length = reads.length := by rw [← readLabels, List.length_map]
  have premise {ps : List T} {os : List O} (same : os.map label = ps) :
      List.Forall₂ (fun a o => a = label o) ps os := by
    apply List.forall₂_map_right_iff.mp
    simpa only [List.forall₂_eq_eq_eq] using same.symm
  obtain ⟨⟨⟩, solved⟩ := consistent
  refine ⟨picked, distinct, madeDistinct, takeLength, readLength, madeLabels, ?_, ?_, ?_⟩
  · refine ⟨subset, ?_, ?_, ?_, by simp [picked, Selection.commit]⟩
    · intro o member
      exact (Finset.mem_sdiff.mp (present o (List.mem_toFinset.mp member))).1
    · apply Finset.disjoint_left.mpr
      intro o removed read
      exact (Finset.mem_sdiff.mp (present o (List.mem_toFinset.mp read))).2 removed
    · exact Finset.disjoint_left.mpr (fun o made old => madeFresh o (List.mem_toFinset.mp made) old)
  · refine ⟨(), ?_⟩
    simp only [Selection.problem, SubstitutionAction.models_append]
    exact ⟨⟨⟨solved, (Selection.models_equations_iff _ _ _ takeLength).mpr (premise takeLabels)⟩,
      (Selection.models_equations_iff _ _ _ readLength).mpr (premise readLabels)⟩, admitted.tells⟩
  · intro check member σ _
    cases σ
    exact (holds_labels _ _).mpr (admitted.checks check member)

theorem step_exists_iff (label : O → T) (before : Configuration T O) (rule : RuleInstance T)
    (consistent : (action T).Consistent before.equations)
    (fresh : ∀ (used : Finset O) (atom : T), ∃ o, o ∉ used ∧ label o = atom)
    (after : Multiset T) :
    (∃ next, Step (action T) label rule before next ∧ labels label next.present = after) ↔
      Admits rule (labels label before.present) ∧ after = output rule (labels label before.present) := by
  constructor
  · rintro ⟨_, ⟨picked, valid, rfl⟩, represented⟩
    exact ⟨admits_of_valid valid, represented.symm.trans (output_of_valid valid)⟩
  · rintro ⟨allowed, rfl⟩
    obtain ⟨picked, valid⟩ := valid_of_admits label before rule consistent fresh allowed
    exact ⟨_, ⟨picked, valid, rfl⟩, output_of_valid valid⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.GroundAtomEffects
