module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEIfSourceSelection
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HETypeContinuationScope
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEOrderedApplicability

/-!
# The conditional's range demand

The declaration's private range is first refined during applicability.
The emitted continuation retains that name and uses the reached frame:
it does not substitute the instance into the written demand before entry.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPolymorphicIfDemand

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Spec.Eval Spec.Eval.Completed Spec.Type Spec.Type.Presentation Spec.Type.Presentation.Exact
open Spec.Type.RuntimeRefinement Spec.Bindings.ScopeObservation
open HEIfSourceSelection (call signature)
open HETypeContinuationScope (continuation expose functionRegion kept returnDemand)
open HEOrderedApplicability

private theorem bool_is_not_an_argument_kind {subject kind : Atom} (observed : MetaTypeRel subject kind) :
    ¬ArgumentKindCut (.symbol "Bool") kind := by
  cases observed <;> exact ArgumentKindCut.not_of_ne (by decide) (by decide)

/-- One selected declaration, with an inferred Boolean condition and two
held branches, supplies both the raw return demand and its closed readout.
Only the condition needs an inferred-type query during applicability. -/
theorem selected_retains_range
    (space : Space) (policy : Policy) (before : Frame) (live : List Atom) (scope : List String)
    (condition yes no expected : Atom) (name : String)
    (functionCallback returnCallback : GroundedValue) (reduced result : String) (spaceValue : Atom)
    (declared : getAtomTypes space (.symbol "if") = [(signature "t").functionType])
    (conditionUnknown : getAtomTypes space condition = [Atom.undefinedType])
    (closed : TypeSubst.typeVars expected = []) (notUndefined : expected ≠ Atom.undefinedType)
    (notAtom : expected ≠ Atom.atomType)
    (fresh : name ∉ invocationTypeScope (invocationTypeScope scope live (call condition yes no) expected before.bindings)
      [] (.symbol "if") Atom.undefinedType before.bindings)
    (notReduced : name ≠ reduced) (notResult : name ≠ result)
    (notSpace : name ∉ TypeSubst.typeVars spaceValue) :
    let expression := call condition yes no
    let names := invocationTypeScope scope live expression expected before.bindings
    ∃ after : Frame,
      Plan (singletonReadings policy (successfulLookup (scopedLookup names space))) expression
        (.symbol "if") expected before [.invoke (signature name) after] ∧
      expose (kept scope (functionRegion functionCallback expression (signature name).functionType expected spaceValue)
        (continuation returnCallback reduced result (signature name).returnType spaceValue))
        after (Entry.Value.ofAtom (returnDemand (signature name).returnType)) = .var name ∧
      ∀ readingPolicy, (after.read readingPolicy (.var name)).erase = expected := by
  let expression := call condition yes no
  let names := invocationTypeScope scope live expression expected before.bindings
  let reads := singletonReadings policy (successfulLookup (scopedLookup names space))
  have bindingFresh : name ∉ specBindingVars before.bindings := by
    intro present
    exact fresh (by simp [invocationTypeScope, present])
  obtain ⟨after, _, renewed, read⟩ :=
    HEFreshRangeFrame.declared_range_frame policy before name expected closed notUndefined notAtom bindingFresh
  have conditionRead : reads.infer before.bindings condition (.symbol "Bool") [.type Atom.undefinedType] :=
    ⟨_, HEIfSourceSelection.unknown_lookup space names before condition _ conditionUnknown, rfl⟩
  have accepted : TypeCheckRel policy (.symbol "Bool") before Atom.undefinedType (.inr before) :=
    .accepted (.unchanged (before.preserved_type_match policy (.undefinedRight _ _)))
  have cond : Operand reads expression condition (.symbol "Bool") 1 before [.inr before] :=
    .checked (fun _ => bool_is_not_an_argument_kind) conditionRead
      (.typeAccepted (frames := []) ⟨_, accepted, rfl⟩ .nil)
  have held (branch : Atom) (position : Nat) : Operand reads expression branch Atom.atomType position before [.inr before] := by
    cases branch with
    | symbol name => exact .kept (.symbol name) (.atom _)
    | var name => exact .kept (.variable name) (.atom _)
    | grounded value => exact .kept (.grounded value) (.atom _)
    | expression children => exact .kept (.expression children) (.atom _)
  have returns : reads.compare (.var name) expected before [after] := ⟨_, TypeCheckRel.accepted renewed, rfl⟩
  have checked : Application reads expression expected (signature name) before [.inr after] :=
    .check rfl rfl (.argument cond (.reached (.argument (held yes 2)
      (.reached (.argument (held no 3) (.reached (.returnAccepted (frames := []) returns) .nil)) .nil)) .nil))
  have operatorRead : reads.infer before.bindings (.symbol "if") Atom.undefinedType [.type (signature name).functionType] :=
    ⟨_, HEIfSourceSelection.signature_lookup space names before _ name declared fresh, rfl⟩
  refine ⟨after, Plan.selected operatorRead (.selected checked rfl), ?_, read⟩
  have outer : name ∉ scope := by
    intro present
    exact fresh (by simp [invocationTypeScope, present])
  have occurs : name ∈ TypeSubst.typeVars (signature name).functionType := by
    simp [signature, CompletedDelivery.arrowType, TypeSubst.typeVars, TypeSubst.typeVarsList, Atom.atomType]
  have retained := (HETypeContinuationScope.type_name_kept_iff_range scope functionCallback returnCallback
    expression (signature name).functionType expected (.var name) spaceValue reduced result name
    outer occurs notReduced notResult notSpace).2 (by simp [TypeSubst.typeVars])
  have raw : returnDemand (signature name).returnType = .var name := by
    simp [returnDemand, signature, Atom.expressionType]
  rw [raw]
  simpa only [Entry.Value.ofAtom, signature, expression] using
    HETypeContinuationScope.expose_kept _ after name retained

#print axioms selected_retains_range

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPolymorphicIfDemand
