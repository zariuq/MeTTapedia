module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeReadQueryMemoRefinement
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.NativeTypeRecursiveControls
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEApplicabilityReadTransport
public import Mettapedia.Machines.ReadOnlyQueryExpansion

/-!
# Primitive read footprints of scoped inference

The existing resolved query is expanded at its actual fresh-name supply.
Nested inference calls are not primitive cache keys: their annotation,
classification and closure requests contribute to the ordered footprint.
An unavailable closure remains unfinished, not an empty type family.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.ScopedInferenceExpansion

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery
open Mettapedia.Machines.ReadOnlyQueryExpansion
open Mettapedia.Machines.VersionedValidation
open Mettapedia.GSLT.Contracts.ReadWindowCuts (Cut)
open NativeTypeCallGraph NativeTypeSourcePorts
open RetainedTypePayloads (ExternalView)
open TypeReadSupply (Supply)
open HEApplicabilityReadTransport (InferenceProgram freshInference validatedInference)
open Spec.Eval Spec.Eval.Completed

abbrev Operations := NativeTypeViews.Ops Atom TypeScopeMatcher.State Atom
abbrev Key := Supply × Primitive
abbrev Answer := Option Reply × Supply

def read (source : Source) (external : ExternalView) : Key → Answer :=
  fun (supply, key) => NativeTypeScopedReads.primitive source external supply key

def complete (result : Option (Except Unit Reply) × Supply) : Answer :=
  let answer := NativeTypeRecursiveDriver.completed result.1
  (answer, NativeTypeScopedReads.retain result.2 answer)

def expand (ops : Operations) : Nat → Call → Supply → Program Key Answer Answer
  | 0, _, supply => .pure (none, supply)
  | depth + 1, call, supply =>
      let service : Supply → Question → Program Key Answer Answer := fun current =>
        fun | .inl key => .read (current, key) .pure
            | .inr child => expand ops depth child current
      map complete (expandState service (body ops call) supply)

theorem expansion_runs (ops : Operations) (source : Source) (external : ExternalView) (depth : Nat) :
    ∀ call supply,
    (run (read source external) (expand ops depth call supply)).answer =
      NativeTypeScopedReads.evaluate ops source external depth call supply := by
  induction depth with
  | zero => intro call supply; rfl
  | succ depth ih =>
    intro call supply
    let service : Supply → Question → Program Key Answer Answer := fun current =>
      fun | .inl key => .read (current, key) .pure
          | .inr child => expand ops depth child current
    have sameService : stateReplies (read source external) service =
        (fun (current : Supply) (question : Question) => match question with
          | .inl key => NativeTypeScopedReads.primitive source external current key
          | .inr child => NativeTypeScopedReads.evaluate ops source external depth child current) := by
      funext current question
      cases question with
      | inl key => rfl
      | inr child => exact ih child current
    change (run (read source external) (map complete (expandState service (body ops call) supply))).answer = _
    rw [run_map, state_expansion_answer, sameService]
    rfl

def listReply : Option Reply → Option (List HEOrderedApplicability.Inferred)
  | some (.types types) => some (types.map .type)
  | _ => none

noncomputable def inquiry (ops : Operations) (scope : List String) : InferenceProgram Key Answer :=
  fun frame subject expected =>
    let supply : Supply := ⟨Spec.Eval.invocationTypeScope scope [] subject expected frame, 0⟩
    let call : Call := .infer true subject
    map (listReply ∘ Prod.fst) (expand ops (TypeReadQueryMemoRefinement.completionDepth call) call supply)

noncomputable def resolvedLookup (ops : Operations) (source : Source) (external : ExternalView)
    (scope : List String) : HEOrderedApplicability.Lookup :=
  fun frame subject expected types =>
    let supply : Supply := ⟨invocationTypeScope scope [] subject expected frame, 0⟩
    let call : Call := .infer true subject
    listReply (NativeTypeScopedReads.evaluate ops source external
      (TypeReadQueryMemoRefinement.completionDepth call) call supply).1 = some types

/-- The fresh query is the existing scoped evaluator with the same input,
including the initial protected names. The adapter has no result for an
unfinished read. -/
theorem fresh_inquiry_is_resolved_inference (ops : Operations) (source : Source) (external : ExternalView)
    (scope : List String) (frame : Bindings) (subject expected : Atom) (types : List HEOrderedApplicability.Inferred) :
    freshInference (inquiry ops scope) (read source external) frame subject expected types ↔
      resolvedLookup ops source external scope frame subject expected types := by
  simp only [freshInference, inquiry, run_map, Function.comp_def, expansion_runs, resolvedLookup]

/-- The entire resolved query, including its advanced supply, replays when
the primitive stamp is valid. This does not treat historical child replies
as primitive evidence. The operations are fixed throughout the history. -/
theorem validated_expansion_replays {steps : Nat} {Class : Type} [DecidableEq Class]
    (ops : Operations) (sources : Cut steps → Source) (external : Cut steps → ExternalView)
    (classify : Key → Class) (version : Cut steps → Class → Nat) {earlier later : Cut steps}
    (discipline : IsVersioning (fun time => read (sources time) (external time)) classify version)
    (ordered : earlier ≤ later) (depth : Nat) (call : Call) (supply : Supply)
    (valid : StampAgrees version later
      (takeStamp classify version earlier (run (read (sources earlier) (external earlier)) (expand ops depth call supply)).reads)) :
    NativeTypeScopedReads.evaluate ops (sources later) (external later) depth call supply =
      NativeTypeScopedReads.evaluate ops (sources earlier) (external earlier) depth call supply := by
  rw [← expansion_runs, ← expansion_runs]
  exact congrArg Observation.answer (reuse_sound discipline ordered (expand ops depth call supply) valid)

/-- A call whose resolved inference replies were obtained from valid
primitive stamps runs with exactly the same reports under fresh resolution.
This changes only the static service; body evaluation uses the same world. -/
theorem validated_resolved_reports {Context World Class : Type} [DecidableEq Class] {steps : Nat}
    (policy : Policy) (ops : Operations) (sources : Cut steps → Source) (external : Cut steps → ExternalView)
    (classify : Key → Class) (version : Cut steps → Class → Nat) {earlier later : Cut steps}
    (discipline : IsVersioning (fun time => read (sources time) (external time)) classify version)
    (ordered : earlier ≤ later) (env : WorldEnvironment Context World) (label : Context)
    (site : CallSite) (value : Entry.Value) (before after : World) (reports : List Result)
    (ran : HEOrderedApplicability.WorldRun (fun scope _ => HEOrderedApplicability.singletonReadings policy
      (validatedInference (inquiry ops scope) (fun time => read (sources time) (external time))
        classify version earlier later)) env label site value before reports after) :
    HEOrderedApplicability.WorldRun (fun scope _ => HEOrderedApplicability.singletonReadings policy
      (resolvedLookup ops (sources later) (external later) scope)) env label site value before reports after := by
  refine HEApplicabilityReadTransport.moveWorldRun env label site value before after reports
    (HEApplicabilityReadTransport.Supports.uniform ?_) ran
  intro bindings subject expected types witnessed
  exact (fresh_inquiry_is_resolved_inference ops (sources later) (external later) site.typeScope
    bindings subject expected types).mp
    (HEApplicabilityReadTransport.validated_inference_sound (inquiry ops site.typeScope) _
      classify version discipline ordered witnessed)

namespace Examples

open NativeTypeRecursiveControls (source world ops)

def noSubtype : Source :=
  { source with rows := source.rows.filter (· != Atom.expression [Atom.symbol ":<", Atom.symbol "A", Atom.symbol "B"]) }

def probe : Call := .infer true (Atom.symbol "a")
def initial : Supply := ⟨["caller"], 0⟩

theorem unchanged_annotation_does_not_validate_resolved_type :
    let before := run (read noSubtype world) (expand ops 2 probe initial)
    let after := run (read source world) (expand ops 2 probe initial)
    read noSubtype world (initial, .annotations (Atom.symbol "a")) = read source world (initial, .annotations (Atom.symbol "a")) ∧
      before.reads.map (Prod.snd ∘ Prod.fst) = [.annotations (Atom.symbol "a"), .closure [Atom.symbol "A"]] ∧
      before.answer.1 = some (.types [Atom.symbol "A"]) ∧ after.answer.1 = some (.types [Atom.symbol "A", Atom.symbol "B"]) := by
  cbv

theorem an_unfinished_type_query_does_not_supply_empty_types :
    let unfinished := run (read {source with subtypeBudget := 0} world) (expand ops 2 probe initial)
    unfinished.reads.map (Prod.snd ∘ Prod.fst) = [.annotations (Atom.symbol "a"), .closure [Atom.symbol "A"]] ∧
      listReply unfinished.answer.1 = none := by
  cbv

theorem a_nested_operator_contributes_its_primitive_reads :
    let call := Call.operatorRows (Atom.expression [Atom.symbol "make-op"])
    let observed := run (read source world) (expand ops 5 call initial)
    observed.answer.1 = some (.types [.expression [.symbol "->", Atom.atomType, .symbol "R"]]) ∧
      Primitive.annotations (Atom.symbol "make-op") ∈ observed.reads.map (Prod.snd ∘ Prod.fst) := by
  decide +kernel

end Examples

#print axioms expansion_runs
#print axioms fresh_inquiry_is_resolved_inference
#print axioms validated_expansion_replays
#print axioms validated_resolved_reports
#print axioms Examples.unchanged_annotation_does_not_validate_resolved_type
#print axioms Examples.an_unfinished_type_query_does_not_supply_empty_types
#print axioms Examples.a_nested_operator_contributes_its_primitive_reads

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.ScopedInferenceExpansion
