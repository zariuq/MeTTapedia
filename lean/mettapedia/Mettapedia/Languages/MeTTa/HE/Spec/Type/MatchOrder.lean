module

public import Mettapedia.Languages.MeTTa.HE.Spec.Type.MatchModels

/-!
# The order of the merge in a type match: a named model choice

Hyperon Experimental's `match_types` (`interpreter.rs`, lines 1084-1093) matches the two types and
merges the incoming frame into each match (`b.merge(&bindings)` for each match `b`), keeping every
result: it applies no loop filter. `TypeMatchRel` merges the match into the frame instead. This is
the model's choice of argument order for HE's merge, and it is a choice of representation only: the
visiting order changes the lists of the record, not its meaning, and HE's observable results are
terms after substitution, not the order inside a record. Like HE, `TypeMatchRel` applies no loop
filter (`Spec.Eval.Completed.Controls.cyclic_type_match` keeps a record with a variable loop).

HE's own order is related to the model's by a bridge, for a frame in HE's form and a record with a
model:

* `heOrder`: every record of `TypeMatchRel` on two types that are not wildcards has a record of HE's
  order (the frame merged into the match) with the same solutions and the same names
  (`BindingSourceAgreement`).
* `of_heOrder`: conversely, every record of HE's order has a record of `TypeMatchRel` with the same
  meaning.

## Controls

* `Controls.frame_merged_into_match` (positive): HE's order at the frame `{x := A}`, matching `$t`
  against `B`, gives `{t := B, x := A}`; `Controls.model_record`: `TypeMatchRel` gives
  `{x := A, t := B}` there.
* `Controls.orders_differ_as_lists` (negative): the two records are different lists with one
  meaning.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.Spec.Type.MatchOrder

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open RuntimeRefinement (TypeBindingSatisfied)
open Spec.Bindings.ScopeObservation (specBindingVars)
open Spec.Bindings.ScopeObservation.ModelTransport
open Spec.Match.Merge (MatchRel MergeRel equalityGroundedSemantic)
open Spec.Match.ModelTheory (specMatch_assignmentsNonVariable)
open Spec.Match.SolutionTheory (HEAssignmentsNonVariable)
open QueryBindingProjection.SourceSupport (merge_support)

/-- **HE's order has a record with the same meaning.** For a frame in HE's form, every record of
`TypeMatchRel` on two types that are not wildcards, with a model, has a record of the frame merged
into the match, as HE's `match_types` builds it, with the same solutions and the same names. -/
theorem heOrder {left right : Atom} {before after : Bindings}
    (leftUndefined : left ≠ Atom.undefinedType) (leftAtom : left ≠ Atom.atomType)
    (rightUndefined : right ≠ Atom.undefinedType) (rightAtom : right ≠ Atom.atomType)
    (matched : TypeMatchRel left right before after) (nonvariable : HEAssignmentsNonVariable before)
    (model : ∃ valuation, TypeBindingSatisfied valuation after) :
    ∃ record heAfter, MatchRel equalityGroundedSemantic left right record ∧
      MergeRel equalityGroundedSemantic record before heAfter ∧
      BindingSourceAgreement heAfter after := by
  obtain ⟨record, matching, merged⟩ :=
    matched.structural_of_nonWildcard leftUndefined leftAtom rightUndefined rightAtom
  obtain ⟨valuation, satisfied⟩ := model
  obtain ⟨swapped, reversed, _, _, same⟩ :=
    Spec.Match.Completeness.exists_swapped_specMerge_of_satisfied merged nonvariable
      (specMatch_assignmentsNonVariable matching)
      ⟨_, (specTypeBindingSatisfied_iff_heBindingSatisfied_translated _ _).mp satisfied⟩
  refine ⟨record, swapped, matching, reversed, ⟨fun v => ?_, fun name => ?_⟩⟩
  · rw [specTypeBindingSatisfied_iff_heBindingSatisfied_translated,
      specTypeBindingSatisfied_iff_heBindingSatisfied_translated]
    exact (same _).symm
  · rw [merge_support reversed name, merge_support merged name]
    tauto

/-- **`TypeMatchRel` has a record with the meaning of HE's order.** -/
theorem of_heOrder {left right : Atom} {before record heAfter : Bindings}
    (leftUndefined : left ≠ Atom.undefinedType) (leftAtom : left ≠ Atom.atomType)
    (rightUndefined : right ≠ Atom.undefinedType) (rightAtom : right ≠ Atom.atomType)
    (matching : MatchRel equalityGroundedSemantic left right record)
    (merged : MergeRel equalityGroundedSemantic record before heAfter)
    (nonvariable : HEAssignmentsNonVariable before)
    (model : ∃ valuation, TypeBindingSatisfied valuation heAfter) :
    ∃ after, TypeMatchRel left right before after ∧ BindingSourceAgreement after heAfter := by
  obtain ⟨valuation, satisfied⟩ := model
  obtain ⟨swapped, reversed, _, _, same⟩ :=
    Spec.Match.Completeness.exists_swapped_specMerge_of_satisfied merged
      (specMatch_assignmentsNonVariable matching) nonvariable
      ⟨_, (specTypeBindingSatisfied_iff_heBindingSatisfied_translated _ _).mp satisfied⟩
  refine ⟨swapped, .structural leftUndefined leftAtom rightUndefined rightAtom matching reversed,
    ⟨fun v => ?_, fun name => ?_⟩⟩
  · rw [specTypeBindingSatisfied_iff_heBindingSatisfied_translated,
      specTypeBindingSatisfied_iff_heBindingSatisfied_translated]
    exact (same _).symm
  · rw [merge_support reversed name, merge_support merged name]
    tauto

namespace Controls

/-- The frame `{x := A}`. -/
def frameXA : Bindings := Bindings.empty.assign "x" (.symbol "A")

/-- The match of `$t` against `B`. -/
def matchTB : Bindings := Bindings.empty.assign "t" (.symbol "B")

/-- HE's record: the frame merged into the match. -/
def heRecord : Bindings := matchTB.assign "x" (.symbol "A")

/-- `TypeMatchRel`'s record: the match merged into the frame. -/
def modelRecord : Bindings := frameXA.assign "t" (.symbol "B")

/-- **Positive control, HE's order**: at the frame `{x := A}`, matching `$t` against `B` and merging
the frame into the match gives `{t := B, x := A}`. -/
theorem frame_merged_into_match :
    MatchRel equalityGroundedSemantic (.var "t") (.symbol "B") matchTB ∧
      MergeRel equalityGroundedSemantic matchTB frameXA heRecord := by
  refine ⟨.varNonVar rfl (Spec.Match.Merge.semanticLoopFree_single_assignment
    (by intro occurs; cases occurs)), ?_⟩
  apply MergeRel.mk (order := [.value "x" (.symbol "A")])
  · decide
  · exact .value (.fresh (by decide)) .nil

/-- `TypeMatchRel` at the same frame gives `{x := A, t := B}`. -/
theorem model_record : TypeMatchRel (.var "t") (.symbol "B") frameXA modelRecord :=
  TypeMatchRel.expected_variable_symbol "t" "B" frameXA (by decide) (by decide) (by decide)

/-- **Negative control: two lists, one meaning.** The two orders give different records, with the
same solutions and the same names. -/
theorem orders_differ_as_lists :
    heRecord ≠ modelRecord ∧ BindingSourceAgreement heRecord modelRecord := by
  refine ⟨by decide, ⟨fun v => ?_, fun name => ?_⟩⟩
  · constructor <;> intro satisfied <;>
      exact ⟨fun key value present => satisfied.1 key value (by
        simp [heRecord, modelRecord, matchTB, frameXA, Bindings.empty, Bindings.assign,
          Bindings.isBound, Bindings.lookup] at present ⊢; tauto),
        fun l r present => by simp [heRecord, modelRecord, matchTB, frameXA, Bindings.empty,
          Bindings.assign] at present⟩
  · simp only [specBindingVars, heRecord, modelRecord, matchTB, frameXA, Bindings.empty,
      Bindings.assign, Bindings.isBound, Bindings.lookup]
    simp
    tauto

end Controls

#print axioms heOrder
#print axioms of_heOrder
#print axioms Controls.frame_merged_into_match
#print axioms Controls.orders_differ_as_lists

end Mettapedia.Languages.MeTTa.HE.Spec.Type.MatchOrder
