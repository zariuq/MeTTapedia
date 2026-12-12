module

public import Mettapedia.Machines.ErrorBoundaryContracts.SearchDiagnostics

/-!
# Recording diagnostics during ordered source work

The additional observation extends the reached state by a journal of
returned error occurrences. It preserves the source traversal and its
effects. Completing publication can hide an error from the answers, but
does not remove it from a journal that the caller requested.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ErrorBoundaryContracts.SearchDiagnostics

open OrderedProtocol.Completion
open RunContracts.ScopedOutcome (Outcome)
open WitnessEvidence (fault?)

variable {Source World A E : Type}

def record (work : Source → World → List (Outcome A E) → World → Prop)
    (source : Source) (before : World × List E) (rows : List (Outcome A E))
    (after : World × List E) : Prop :=
  work source before.1 rows after.1 ∧ after.2 = before.2 ++ rows.filterMap fault?

theorem traversal_records_visited_errors
    {work : Source → World → List (Outcome A E) → World → Prop}
    {sources : List Source} {before after : World} {rows : List (Outcome A E)}
    (actual : OrderedStateFlatMapRel work sources before rows after) (journal : List E) :
    OrderedStateFlatMapRel (record work) sources (before, journal) rows
      (after, journal ++ rows.filterMap fault?) := by
  induction actual generalizing journal with
  | nil => simp; exact .nil _
  | @cons first rest initial reached final produced later step _ ih =>
    have entered : record work first (initial, journal) produced (reached, journal ++ produced.filterMap fault?) :=
      ⟨step, rfl⟩
    simpa only [List.filterMap_append, List.append_assoc] using
      (OrderedStateFlatMapRel.cons entered (ih (journal ++ produced.filterMap fault?)))

theorem forget_journal {work : Source → World → List (Outcome A E) → World → Prop}
    {sources : List Source} {before after : World × List E} {rows : List (Outcome A E)}
    (recorded : OrderedStateFlatMapRel (record work) sources before rows after) :
    OrderedStateFlatMapRel work sources before.1 rows after.1 := by
  induction recorded with
  | nil => exact .nil _
  | cons first _ ih => exact .cons first.1 ih

/-- Keeping the journal is conservative in both directions. It neither
loses a reached effectful traversal nor permits an extra one. -/
theorem publication_with_journal_iff
    {work : Source → World → List (Outcome A E) → World → Prop} {sources : List Source}
    {before after : World} {published : List (Outcome A E)} (journal : List E) :
    PublishedTraversalRel work (fun value => !value.isValue) sources before published after ↔
      ∃ observed,
        PublishedTraversalRel (record work) (fun value => !value.isValue)
          sources (before, journal) published (after, observed) := by
  constructor
  · intro run
    obtain ⟨raw, actual, chosen⟩ := run.decompose
    exact ⟨journal ++ raw.filterMap fault?, .completed (traversal_records_visited_errors actual journal) chosen⟩
  · rintro ⟨_, recorded⟩
    obtain ⟨_, actual, chosen⟩ := recorded.decompose
    exact .completed (forget_journal actual) chosen

namespace Examples

def work (name before : Nat) (results : List (Outcome Nat String)) (after : Nat) : Prop :=
  results = (if name = 0 then [.raised "seen failure"] else [.value name]) ∧ after = before + 1

theorem only_the_answer_view_discards_the_diagnostic :
    PublishedTraversalRel (record work) (fun item => !item.isValue) [0, 7]
      (0, []) [.value 7] (2, ["seen failure"]) := by
  let raw : List (Outcome Nat String) := [.raised "seen failure", .value 7]
  have first : work 0 0 [.raised "seen failure"] 1 := ⟨rfl, rfl⟩
  have second : work 7 1 [.value 7] 2 := ⟨rfl, rfl⟩
  have executed : OrderedStateFlatMapRel work [0, 7] 0 raw 2 :=
    .cons first (.cons second (.nil 2))
  have selected : SuccessPriorityRel (fun item : Outcome Nat String => !item.isValue) raw [.value 7] :=
    .successes ⟨.value 7, by simp [raw], rfl⟩
  exact .completed (traversal_records_visited_errors executed []) selected

end Examples

end Mettapedia.Machines.ErrorBoundaryContracts.SearchDiagnostics
