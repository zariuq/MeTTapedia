module

public import Mettapedia.Languages.MeTTa.HE.Spec.Match.Completeness

/-!
# HE's merge of a match into the incoming bindings

HE's evaluator merges bindings at two places: the equation query and primitive `unify`. At both it
merges the incoming bindings into the match, then drops every result with a variable loop. HE keeps
bindings as classes of equal variables, each class with at most one value, and a value is never a
bare variable: matching two variables records their equality, and a pair `$x <- $y` is read as
`$x = $y`. The record HE builds depends on the order in which it visits the incoming variables.

`HEMergeRel matched incoming output`: `output` has the meaning and the names of both records together
(`LogicalMergeRel`), and none of its values is a bare variable (`HEAssignmentsNonVariable`). The merge
relation keeps that form (`ModelTheory.specMerge_assignmentsNonVariable`).

## Results

* `HEMergeRel.of_aliasMergeRel`: every output of the merge relation (`MergeRel`, in any visiting
  order), applied to the two records as HE reads them (`aliasConstraints`), is an output when it has
  a model. On records without variable values this is `HEMergeRel.of_mergeRel`.
* `HEMergeRel.exists_iff_common_model`: an output exists exactly when the two records have a common
  model, as for the logical merge (`HEMergeRel.exists_iff_logical`).
* `HEMergeRel.loopFree`: every output passes the loop filter.
* `HEMergeRel.alias_eq`: every output is already in the form HE reads (`aliasConstraints`); the empty
  match merged into a record with a model gives that form of the record (`HEMergeRel.empty_left`).
* `HEMergeRel.congr_inputs`, `HEMergeRel.rename`, `HEMergeRel.comm`: invariance under changes of how
  the inputs are written, under renaming, and under exchange of the two records.

## Controls

* `Controls.cycle_refused` (negative): the record `{t := $t1, t1 := $t, then1 := 1, else1 := 2}` has
  the meaning and the names of the match `{then1 := 1, else1 := 2}` merged into `{t = t1}`, and it is
  a logical merge, but no output of HE's merge.
* `Controls.alias_refused` (negative): `{t := $t1, then1 := 1, else1 := 2, t = t1}` passes the loop
  filter and is still no output.
* `Controls.syntactic_admitted` (positive): `{then1 := 1, else1 := 2, t = t1}` is an output, and it
  is the one record of HE's merge relation on those two records (`Controls.merge_unique`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.Spec.Match.ModelTheory

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Match.SolutionTheory (HEAssignmentsNonVariable)

/-- The two statements that no value is a bare variable agree. -/
theorem assignmentsNonVariable_iff_he (bindings : Bindings) :
    AssignmentsNonVariable bindings ↔ HEAssignmentsNonVariable bindings := by
  constructor
  · intro shape key target stored
    have nonVariable := shape key (.var target) stored
    cases nonVariable
  · intro shape key value stored
    cases value with
    | var target => exact (shape key target stored).elim
    | symbol | grounded | expression => rfl

end Mettapedia.Languages.MeTTa.HE.Spec.Match.ModelTheory

namespace Mettapedia.Languages.MeTTa.HE.Spec.Eval.Steps

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Type.RuntimeRefinement (TypeBindingSatisfied)
open Spec.Type.Presentation.BindingTheory (aliasConstraints aliasConstraints_models
  aliasConstraints_support aliasConstraints_nonvariable aliasConstraints_eq_self)
open Spec.Bindings.ScopeObservation (LogicalMergeRel specBindingVars renameBindings)
open Spec.Match.Merge (MergeRel SemanticLoopFree equalityGroundedSemantic isVariableB)
open Spec.Match.SolutionTheory (HEAssignmentsNonVariable)

/-- **HE's merge of a match into the incoming bindings.** `output` has the meaning and the names of
`matched` and `incoming` together, and none of its values is a bare variable, as in every record
HE keeps. -/
structure HEMergeRel (matched incoming output : Bindings) : Prop where
  logical : LogicalMergeRel matched incoming output
  nonVariable : HEAssignmentsNonVariable output

namespace HEMergeRel

variable {matched incoming output : Bindings}

theorem solutions (merged : HEMergeRel matched incoming output) (valuation : String → Atom) :
    TypeBindingSatisfied valuation output ↔
      TypeBindingSatisfied valuation matched ∧ TypeBindingSatisfied valuation incoming :=
  merged.logical.solutions valuation

theorem support (merged : HEMergeRel matched incoming output) (name : String) :
    name ∈ specBindingVars output ↔ name ∈ specBindingVars matched ∨ name ∈ specBindingVars incoming :=
  merged.logical.support name

theorem model (merged : HEMergeRel matched incoming output) :
    ∃ valuation : String → Atom, TypeBindingSatisfied valuation output :=
  merged.logical.2

theorem common_model (merged : HEMergeRel matched incoming output) :
    ∃ valuation : String → Atom,
      TypeBindingSatisfied valuation matched ∧ TypeBindingSatisfied valuation incoming :=
  merged.logical.common_model

/-- **Every output passes HE's loop filter.** -/
theorem loopFree (merged : HEMergeRel matched incoming output) : SemanticLoopFree output := by
  obtain ⟨valuation, satisfied⟩ := merged.model
  exact Spec.Match.ModelTheory.semanticLoopFree_of_satisfied_nonvariable
    (Spec.Bindings.ScopeObservation.ModelTransport.heBindingSatisfied_of_specTypeBindingSatisfied
      satisfied) ((Spec.Match.ModelTheory.assignmentsNonVariable_iff_he output).mpr merged.nonVariable)

theorem outputs_agree {first second : Bindings} (a : HEMergeRel matched incoming first)
    (b : HEMergeRel matched incoming second) : BindingSourceAgreement first second :=
  a.logical.outputs_agree b.logical

/-- A change in how the inputs are written, keeping their meaning and names, keeps the outputs. -/
theorem congr_inputs {matched' incoming' : Bindings}
    (matchedSame : BindingSourceAgreement matched matched')
    (incomingSame : BindingSourceAgreement incoming incoming') :
    HEMergeRel matched incoming output ↔ HEMergeRel matched' incoming' output := by
  constructor
  · intro merged
    exact ⟨(LogicalMergeRel.congr_inputs matchedSame incomingSame).mp merged.logical,
      merged.nonVariable⟩
  · intro merged
    exact ⟨(LogicalMergeRel.congr_inputs matchedSame incomingSame).mpr merged.logical,
      merged.nonVariable⟩

theorem comm (merged : HEMergeRel matched incoming output) : HEMergeRel incoming matched output :=
  ⟨merged.logical.comm, merged.nonVariable⟩

theorem nonVariable_rename (rename : String → String) {bindings : Bindings}
    (shape : HEAssignmentsNonVariable bindings) :
    HEAssignmentsNonVariable (renameBindings rename bindings) := by
  intro key target stored
  obtain ⟨⟨oldKey, oldValue⟩, old, same⟩ := List.mem_map.mp stored
  simp only [Prod.mk.injEq] at same
  obtain ⟨_, renamed⟩ := same
  cases oldValue with
  | var name => exact shape oldKey name old
  | symbol | grounded | expression =>
      simp [Spec.Type.RuntimeRefinement.renameTypeVars] at renamed

theorem rename (p : Equiv.Perm String) (merged : HEMergeRel matched incoming output) :
    HEMergeRel (renameBindings p matched) (renameBindings p incoming) (renameBindings p output) :=
  ⟨merged.logical.rename p, nonVariable_rename p merged.nonVariable⟩

theorem rename_iff (p : Equiv.Perm String) :
    HEMergeRel (renameBindings p matched) (renameBindings p incoming) (renameBindings p output) ↔
      HEMergeRel matched incoming output := by
  constructor
  · intro derived
    simpa only [Spec.Bindings.ScopeObservation.renameBindings_perm_inverse] using
      derived.rename p.symm
  · exact rename p

/-- HE reads a record through `aliasConstraints`: the same meaning and the same names. -/
theorem alias_agreement (bindings : Bindings) :
    BindingSourceAgreement (aliasConstraints bindings) bindings :=
  ⟨fun valuation => aliasConstraints_models bindings valuation,
    fun name => aliasConstraints_support bindings name⟩

theorem alias_nonVariable (bindings : Bindings) : HEAssignmentsNonVariable (aliasConstraints bindings) :=
  fun key target stored => by
    have shape := aliasConstraints_nonvariable bindings key (.var target) stored
    cases shape

/-- **An output is already in the form HE reads**: `aliasConstraints` leaves it unchanged. -/
theorem alias_eq (merged : HEMergeRel matched incoming output) : aliasConstraints output = output :=
  aliasConstraints_eq_self ((Spec.Match.ModelTheory.assignmentsNonVariable_iff_he output).mpr
    merged.nonVariable)

/-- The empty record merged into the empty record. -/
theorem empty : HEMergeRel Bindings.empty Bindings.empty Bindings.empty := by
  refine ⟨⟨BindingSourceAgreement.refl _, fun name => .var name, ?_⟩,
    fun key target stored => by simp [Bindings.empty] at stored⟩
  simp [TypeBindingSatisfied, Bindings.empty]

/-- **The empty match merged into a record with a model gives the record as HE reads it.** -/
theorem empty_left {incoming : Bindings}
    (model : ∃ valuation : String → Atom, TypeBindingSatisfied valuation incoming) :
    HEMergeRel Bindings.empty incoming (aliasConstraints incoming) := by
  obtain ⟨valuation, satisfied⟩ := model
  refine ⟨⟨(alias_agreement incoming).trans ?_, valuation,
    (aliasConstraints_models incoming valuation).mpr satisfied⟩, alias_nonVariable incoming⟩
  simpa only [Bindings.empty, List.nil_append] using BindingSourceAgreement.refl incoming

/-- **Every output of the merge relation, applied to the two records as HE reads them, is an output**,
when it has a model, in every visiting order. -/
theorem of_aliasMergeRel
    (derived : MergeRel equalityGroundedSemantic (aliasConstraints matched)
      (aliasConstraints incoming) output)
    (model : ∃ valuation : String → Atom, TypeBindingSatisfied valuation output) :
    HEMergeRel matched incoming output :=
  ⟨(LogicalMergeRel.congr_inputs (alias_agreement matched) (alias_agreement incoming)).mp
      (derived.logicalMerge model),
    Spec.Match.ModelTheory.specMerge_assignmentsNonVariable derived (alias_nonVariable matched)
      (alias_nonVariable incoming)⟩

/-- **On records without variable values, every output of the merge relation with a model is an
output.** -/
theorem of_mergeRel (matchedShape : HEAssignmentsNonVariable matched)
    (incomingShape : HEAssignmentsNonVariable incoming)
    (derived : MergeRel equalityGroundedSemantic matched incoming output)
    (model : ∃ valuation : String → Atom, TypeBindingSatisfied valuation output) :
    HEMergeRel matched incoming output :=
  ⟨derived.logicalMerge model,
    Spec.Match.ModelTheory.specMerge_assignmentsNonVariable derived matchedShape incomingShape⟩

/-- **An output exists exactly when the two records have a common model.** -/
theorem exists_iff_common_model (matched incoming : Bindings) :
    (∃ output, HEMergeRel matched incoming output) ↔
      ∃ valuation : String → Atom,
        TypeBindingSatisfied valuation matched ∧ TypeBindingSatisfied valuation incoming := by
  constructor
  · rintro ⟨output, merged⟩
    exact merged.common_model
  · intro common
    obtain ⟨output, derived, logical, _, _⟩ :=
      Spec.Match.Completeness.exists_alias_specMerge_of_common_model common
    exact ⟨output, of_aliasMergeRel derived logical.2⟩

/-- An output exists exactly when a logical merge exists. -/
theorem exists_iff_logical (matched incoming : Bindings) :
    (∃ output, HEMergeRel matched incoming output) ↔ ∃ output, LogicalMergeRel matched incoming output :=
  (exists_iff_common_model matched incoming).trans
    (LogicalMergeRel.exists_iff_common_model matched incoming).symm

/-- On records without variable values, the two records written one after the other are an output
when they have a common model. -/
theorem append_of_common_model (matchedShape : HEAssignmentsNonVariable matched)
    (incomingShape : HEAssignmentsNonVariable incoming)
    (common : ∃ valuation : String → Atom,
      TypeBindingSatisfied valuation matched ∧ TypeBindingSatisfied valuation incoming) :
    HEMergeRel matched incoming
      ⟨matched.assignments ++ incoming.assignments, matched.equalities ++ incoming.equalities⟩ := by
  refine ⟨LogicalMergeRel.append_of_common_model common, fun key target stored => ?_⟩
  rcases List.mem_append.mp stored with inMatched | inIncoming
  · exact matchedShape key target inMatched
  · exact incomingShape key target inIncoming

end HEMergeRel

/-! ## Controls -/

namespace MergeControls

/-- The match `{then1 := 1, else1 := 2}`. -/
def rowMatch : Bindings := ⟨[("then1", .grounded (.int 1)), ("else1", .grounded (.int 2))], []⟩

/-- The incoming record `{t = t1}`. -/
def callFrame : Bindings := Bindings.empty.addEquality "t" "t1"

/-- `{t := $t1, t1 := $t, then1 := 1, else1 := 2}`. -/
def cycleFrame : Bindings :=
  ⟨[("t", .var "t1"), ("t1", .var "t"), ("then1", .grounded (.int 1)),
    ("else1", .grounded (.int 2))], []⟩

/-- `{t := $t1, then1 := 1, else1 := 2, t = t1}`. -/
def aliasFrame : Bindings :=
  ⟨[("t", .var "t1"), ("then1", .grounded (.int 1)), ("else1", .grounded (.int 2))], [("t", "t1")]⟩

/-- `{then1 := 1, else1 := 2, t = t1}`. -/
def syntacticFrame : Bindings :=
  ⟨rowMatch.assignments ++ callFrame.assignments, rowMatch.equalities ++ callFrame.equalities⟩

theorem rowMatch_shape : HEAssignmentsNonVariable rowMatch := by
  intro key target stored
  simp [rowMatch] at stored

theorem callFrame_shape : HEAssignmentsNonVariable callFrame := by
  intro key target stored
  simp [callFrame, Bindings.empty, Bindings.addEquality] at stored

theorem common : ∃ valuation : String → Atom,
    TypeBindingSatisfied valuation rowMatch ∧ TypeBindingSatisfied valuation callFrame := by
  refine ⟨fun name => if name = "then1" then .grounded (.int 1)
    else if name = "else1" then .grounded (.int 2) else .symbol "A", ?_, ?_⟩
  · refine ⟨fun name value member => ?_, fun left right member => by simp [rowMatch] at member⟩
    simp only [rowMatch, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
    rcases member with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [Spec.Type.RuntimeRefinement.applyTypeValuation]
  · refine ⟨fun name value member => by simp [callFrame, Bindings.empty, Bindings.addEquality] at member,
      fun left right member => ?_⟩
    simp only [callFrame, Bindings.empty, Bindings.addEquality, List.nil_append, List.mem_singleton,
      Prod.mk.injEq] at member
    obtain ⟨rfl, rfl⟩ := member
    simp

/-- **Positive control**: the two records written one after the other are an output. -/
theorem syntactic_admitted : HEMergeRel rowMatch callFrame syntacticFrame :=
  HEMergeRel.append_of_common_model rowMatch_shape callFrame_shape common

/-- **Negative control**: the circular record is no output: its values are variables. -/
theorem cycle_refused : ¬ HEMergeRel rowMatch callFrame cycleFrame :=
  fun merged => merged.nonVariable "t" "t1" (by simp [cycleFrame])

/-- **Negative control**: the record with the alias `t := $t1` passes the loop filter and is still no
output. -/
theorem alias_refused : SemanticLoopFree aliasFrame ∧ ¬ HEMergeRel rowMatch callFrame aliasFrame := by
  refine ⟨?_, fun merged => merged.nonVariable "t" "t1" (by simp [aliasFrame])⟩
  rw [← Spec.Match.Merge.hasLoop_eq_false_iff_semanticLoopFree]
  decide

/-- **The merge relation on those two records has one output, the two records written one after
the other**: HE's merge of `{t = t1}` into the match only records the equality. -/
theorem merge_unique {output : Bindings}
    (derived : MergeRel equalityGroundedSemantic rowMatch callFrame output) :
    output = syntacticFrame := by
  obtain ⟨order, folded⟩ := derived
  have constraintsCall : Spec.Match.Merge.constraints callFrame =
      [Spec.Match.Merge.Constraint.equality "t" "t1"] := by
    decide
  rw [constraintsCall] at order
  obtain rfl := List.perm_singleton.mp order
  cases folded with
  | equality added rest =>
      cases rest
      cases added with
      | consistent _ _ => rfl
      | reconcile values notAgree _ _ =>
          have empty : (rowMatch.addEquality "t" "t1").classValues "t" = [] := by decide
          rw [empty] at values
          exact (List.cons_ne_nil _ _ values.eq_nil).elim

end MergeControls

#print axioms Spec.Match.ModelTheory.assignmentsNonVariable_iff_he
#print axioms HEMergeRel.of_aliasMergeRel
#print axioms HEMergeRel.of_mergeRel
#print axioms HEMergeRel.exists_iff_common_model
#print axioms HEMergeRel.exists_iff_logical
#print axioms HEMergeRel.loopFree
#print axioms HEMergeRel.congr_inputs
#print axioms HEMergeRel.rename_iff
#print axioms HEMergeRel.alias_eq
#print axioms HEMergeRel.empty_left
#print axioms MergeControls.syntactic_admitted
#print axioms MergeControls.cycle_refused
#print axioms MergeControls.alias_refused
#print axioms MergeControls.merge_unique

end Mettapedia.Languages.MeTTa.HE.Spec.Eval.Steps
