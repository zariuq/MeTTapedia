module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HESameInvocationDemand

/-!
# The applicability law for closed demands and fixed wildcard ranges

`Atom` and `%Undefined%` have two separate roles in HE. At the return
type check they match without refining the frame. At evaluation entry
`Atom` can hold the entire expression. The laws below transport the
former check, and still require the latter entry to be justified.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEFixedRangeDemand

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval Spec.Eval.Completed Spec.Eval.Steps Spec.Type Spec.Type.Presentation
open HEWorldCallBoundary HESameInvocationDemand
open HEWorldCallModes (Enters)
open HECallOffers (tupleAllowed tupleAllowed_iff)

variable {Context World : Type}

def WildcardRange (range : Atom) : Prop := range = Atom.undefinedType ∨ range = Atom.atomType

theorem WildcardRange.retain {range : Atom} (wildcard : WildcardRange range) (demand : Atom)
    (policy : Policy) (frame : Frame) : TypeCheckRel policy demand frame range (.inr frame) := by
  apply TypeCheckRel.accepted
  apply Frame.TypeRenewRel.unchanged
  apply Frame.preserved_type_match
  rcases wildcard with rfl | rfl
  · exact .undefinedRight _ _
  · exact .atomRight _ _

private theorem frame_eq_of_contents {before after : Frame}
    (bindings : after.bindings = before.bindings) (environment : after.environment = before.environment) :
    after = before := by
  cases before
  cases after
  cases bindings
  cases environment
  rfl

private theorem symbol_unification_keeps_environment {policy : Entry.RebuildPolicy}
    {value : Entry.Value} {before after : Entry.Value.Environment} {name : String}
    (nonvar : ∀ variableName, value.erase ≠ .var variableName)
    (unified : Entry.Value.AppliedUnifyRel policy before value (.symbol name) after) : after = before := by
  cases unified with
  | identical => rfl
  | bindLeft =>
    rename_i localName _
    exact (nonvar localName (by simp [Entry.Value.erase])).elim

private theorem closed_symbol_renew {policy : Policy} {demand : Atom} {name : String}
    {before after : Frame} (closed : TypeSubst.typeVars demand = [])
    (sameBindings : after.bindings = before.bindings)
    (unified : Entry.Value.UnifyRel policy.rebuilding before.environment (Entry.Value.ofAtom demand)
      (.symbol name) after.environment) : after = before := by
  apply frame_eq_of_contents sameBindings
  have read : before.read policy (Entry.Value.ofAtom demand) = Entry.Value.ofAtom demand := by
    apply Frame.read_variable_free
    intro variableName present
    have occurs := (atomOccurs_iff_mem_typeVars _ _).mp present
    simp [Entry.Value.erase_ofAtom, closed] at occurs
  cases unified with
  | ordinary run =>
    have right : Entry.Value.substitute policy.rebuilding (Entry.Value.resolve before.environment)
        (.symbol name) = .symbol name := by simp [Entry.Value.substitute]
    rw [right] at run
    change Entry.Value.AppliedUnifyRel policy.rebuilding before.environment
      (before.read policy (Entry.Value.ofAtom demand)) (.symbol name) after.environment at run
    rw [read] at run
    apply symbol_unification_keeps_environment _ run
    intro variableName same
    rw [Entry.Value.erase_ofAtom] at same
    simp [same, TypeSubst.typeVars] at closed

/-- A wildcard range has exactly the original activation at a closed
demand; even the contextual unification constructor cannot replace it. -/
theorem WildcardRange.check_exact {range demand : Atom} {policy : Policy} {frame : Frame}
    {check : Sum Atom Frame} (wildcard : WildcardRange range) (closed : TypeSubst.typeVars demand = [])
    (checked : TypeCheckRel policy demand frame range check) : check = .inr frame := by
  cases checked with
  | rejected absent =>
    have admitted : TypeMatchRel demand range frame.bindings frame.bindings := by
      rcases wildcard with rfl | rfl
      · exact .undefinedRight _ _
      · exact .atomRight _ _
    exact (absent _ (frame.preserved_type_match policy admitted)).elim
  | accepted renewed =>
    cases renewed with
    | unchanged => rfl
    | unified matched changed =>
      have same := matched.source.wildcard_output (Or.inr (Or.inr wildcard))
      rcases wildcard with rfl | rfl
      · exact congrArg Sum.inr (closed_symbol_renew (policy := policy) (name := "%Undefined%") closed same
          (by simpa [Atom.undefinedType, Entry.Value.ofAtom] using changed))
      · exact congrArg Sum.inr (closed_symbol_renew (policy := policy) (name := "Atom") closed same
          (by simpa [Atom.atomType, Entry.Value.ofAtom] using changed))

theorem return_checks_exact {policy : Policy} {demand range : Atom}
    (wildcard : WildcardRange range) (closed : TypeSubst.typeVars demand = [])
    {frames : List Frame} {checks : List (Sum Atom Frame)}
    (checked : List.Forall₂ (fun frame check => TypeCheckRel policy demand frame range check) frames checks) :
    checks = frames.map Sum.inr := by
  induction checked with
  | nil => rfl
  | cons head _ tail => simp only [List.map_cons, wildcard.check_exact closed head, tail]

theorem return_checks_exist (policy : Policy) (demand range : Atom) (wildcard : WildcardRange range)
    (frames : List Frame) :
    List.Forall₂ (fun frame check => TypeCheckRel policy demand frame range check) frames (frames.map Sum.inr) := by
  induction frames with
  | nil => exact .nil
  | cons first _ tail => exact .cons (wildcard.retain demand policy first) tail

private theorem failures_of_checks (frames : List Frame) : checkedFailures (frames.map Sum.inr) = [] := by
  simp [checkedFailures, List.filterMap_map]

theorem admission_demand_move {checkOperand : ArgumentAdmission} {space : Space} {lookup : TypeLookupRel}
    {policy : Policy} {expression first later : Atom} {signature : SelectedTypePolicy} {frame : Frame}
    {frames : List Frame} {errors : List Atom} (wildcard : WildcardRange signature.returnType)
    (closed : TypeSubst.typeVars first = [])
    (source : AdmissionApplicationRel checkOperand space lookup policy expression first signature frame frames errors) :
    AdmissionApplicationRel checkOperand space lookup policy expression later signature frame frames errors := by
  cases source with
  | wrongArity shape mismatch => exact .wrongArity shape mismatch
  | checked shape arguments returned =>
    obtain rfl := return_checks_exact wildcard closed returned
    simpa only [failures_of_checks, List.map_nil, List.append_nil] using
      AdmissionApplicationRel.checked shape arguments (return_checks_exist policy later _ wildcard _)

private theorem empty_admission_scan {checkOperand : ArgumentAdmission} {space : Space} {lookup : TypeLookupRel}
    {policy : Policy} {expression demand : Atom} {caller : Frame} {seen : InvocationSelection}
    (source : AdmissionScanRel checkOperand space lookup policy expression demand caller [] seen) :
    seen = .exhausted [] false := by
  cases source
  rfl

theorem singleton_selected_application {checkOperand : ArgumentAdmission} {space : Space} {lookup : TypeLookupRel}
    {policy : Policy} {expression demand : Atom} {caller : Frame} {signature : SelectedTypePolicy} {frames : List Frame}
    (scanned : AdmissionScanRel checkOperand space lookup policy expression demand caller
      [signature.functionType] (.selected signature frames)) :
    ∃ errors, AdmissionApplicationRel checkOperand space lookup policy expression demand signature caller frames errors ∧
      frames ≠ [] := by
  generalize candidates : [signature.functionType] = types at scanned
  generalize choice : InvocationSelection.selected signature frames = selected at scanned
  cases scanned with
  | nil => cases candidates
  | nonFunction noArrow _ =>
    have same := (List.cons.inj candidates).1
    exact (noArrow ⟨signature.argumentTypes, signature.returnType, same ▸ signature.isFunction⟩).elim
  | selected application present =>
    cases choice
    exact ⟨_, application, present⟩
  | rejected _ remaining =>
    have tailEmpty := (List.cons.inj candidates).2.symm
    rw [tailEmpty] at remaining
    rw [empty_admission_scan remaining] at choice
    cases choice

private theorem same_arrow_range {left right : SelectedTypePolicy}
    (same : left.functionType = right.functionType) : left.returnType = right.returnType :=
  (FunctionTypeRel.unique left.isFunction (same.symm ▸ right.isFunction)).2

theorem singleton_scan_demand_move {checkOperand : ArgumentAdmission} {space : Space} {lookup : TypeLookupRel}
    {policy : Policy} {expression first later : Atom} {caller : Frame} {signature : SelectedTypePolicy}
    {chosen : InvocationSelection} (wildcard : WildcardRange signature.returnType) (closed : TypeSubst.typeVars first = [])
    (scanned : AdmissionScanRel checkOperand space lookup policy expression first caller [signature.functionType] chosen) :
    AdmissionScanRel checkOperand space lookup policy expression later caller [signature.functionType] chosen := by
  generalize input : [signature.functionType] = types at scanned
  cases scanned with
  | nil => cases input
  | nonFunction rejected _ => exact (rejected
      ⟨signature.argumentTypes, signature.returnType, (List.cons.inj input).1 ▸ signature.isFunction⟩).elim
  | @selected picked remaining frames errors app nonempty =>
    have range := same_arrow_range (List.cons.inj input).1
    exact .selected (admission_demand_move (range ▸ wildcard) closed app) nonempty
  | @rejected picked remaining errors outcome app right =>
    have range := same_arrow_range (List.cons.inj input).1
    have noRemaining := (List.cons.inj input).2.symm
    rw [noRemaining] at right
    obtain rfl := empty_admission_scan right
    rw [noRemaining]
    exact .rejected (admission_demand_move (range ▸ wildcard) closed app) .nil

theorem type_scope_closed (site : CallSite) (later : Atom)
    (firstClosed : TypeSubst.typeVars site.expected = []) (laterClosed : TypeSubst.typeVars later = []) :
    ({ site with expected := later } : CallSite).typeScope = site.typeScope := by
  simp [CallSite.typeScope, CallSite.expression, invocationTypeScope, TypeSubst.typeVarsList_append,
    TypeSubst.typeVarsList, firstClosed, laterClosed]

theorem captured_singleton_demand_move (env : WorldEnvironment Context World) (label : Context) (world : World)
    (policy : Policy) (site : CallSite) (later : Atom) (signature : SelectedTypePolicy) (chosen : InvocationSelection)
    (wildcard : WildcardRange signature.returnType)
    (firstClosed : TypeSubst.typeVars site.expected = []) (laterClosed : TypeSubst.typeVars later = [])
    (source : CapturedPlan env label world policy site [signature.functionType] chosen) :
    CapturedPlan env label world policy { site with expected := later } [signature.functionType] chosen := by
  have scope := type_scope_closed site later firstClosed laterClosed
  cases used : env.arguments with
  | historical =>
    simp only [CapturedPlan, used] at source ⊢
    rw [scope]
    exact ⟨source.1, AdmissionScanRel.queried_iff.mp
      (singleton_scan_demand_move wildcard firstClosed (AdmissionScanRel.queried_iff.mpr source.2))⟩
  | role own =>
    simp only [CapturedPlan, used] at source ⊢
    rw [scope]
    exact ⟨source.1, singleton_scan_demand_move wildcard firstClosed source.2⟩

theorem sole_arrow_no_tuple (signature : SelectedTypePolicy) : tupleAllowed [signature.functionType] = false := by
  cases offered : tupleAllowed [signature.functionType] with
  | false => rfl
  | true =>
    obtain ⟨type, member, no⟩ := (tupleAllowed_iff _).mp offered
    obtain rfl := List.mem_singleton.mp member
    exact (no ⟨signature.argumentTypes, signature.returnType, signature.isFunction⟩).elim

open Mettapedia.Machines.OrderedProtocol.Completion
open HECallOffers (withTuple)

theorem sole_arrow_offers_no_tuple (caller : Frame) (signature : SelectedTypePolicy) (chosen : InvocationSelection) :
    (CallOffer.tuple : CallOffer Frame) ∉ offers caller [signature.functionType] chosen := by
  cases chosen with
  | selected reached frames => cases frames <;> simp [offers]
  | exhausted => simp [offers, withTuple, sole_arrow_no_tuple, List.mem_map]

private theorem step_demand_move (env : WorldEnvironment Context World) (label : Context) (policy : Policy)
    (site : CallSite) (demand : Atom) (namesAgree : SameProtectedNames site demand)
    (offer : CallOffer Frame) (noTuple : offer ≠ .tuple) {before after : World} {seen : List Result}
    (source : ReadStep env label policy site none offer before seen after) :
    ReadStep env label policy { site with expected := demand } none offer before seen after := by
  cases offer with
  | tuple => exact (noTuple rfl).elim
  | invoke signature frame =>
    obtain ⟨raw, ran, observed⟩ := source
    exact ⟨raw, invocations_demand_move namesAgree ran, observed⟩
  | diagnostic error frame => exact source

theorem non_tuple_completion_demand_move (env : WorldEnvironment Context World) (label : Context) (policy : Policy)
    (site : CallSite) (demand : Atom) (namesAgree : SameProtectedNames site demand) {before after : World}
    {offered : List (CallOffer Frame)} {reports : List Result} (noTuple : (CallOffer.tuple : CallOffer Frame) ∉ offered)
    (source : Completion env label policy site offered before reports after) :
    Completion env label policy { site with expected := demand } offered before reports after := by
  obtain ⟨selected, published, rfl⟩ := source
  obtain ⟨raw, traversal, priority⟩ := published.decompose
  have lifted : OrderedStateFlatMapRel (ReadStep env label policy {site with expected := demand}) offered before raw after := by
    clear published priority
    induction traversal with
    | nil => exact .nil _
    | @cons offer remaining initial middle final firstRows remainingRows first _ later =>
      have own : offer ≠ .tuple := fun same => noTuple (List.mem_cons.mpr (Or.inl same.symm))
      exact .cons (step_demand_move env label policy site demand namesAgree _ own first)
        (later (fun member => noTuple (List.mem_cons_of_mem _ member)))
  exact ⟨selected, .completed lifted priority, rfl⟩

/-- At a sole fixed-range declaration, every completed run (including an
exhausted applicability scan) transports to another closed demand that
enters the same expression. A complete operator read supplies the sole
declaration; no hypothesis supplies a selected frame or result equality. -/
theorem complete_fixed_range (env : WorldEnvironment Context World) (label : Context) (policy : Policy)
    (site : CallSite) (value : Entry.Value) (later : Atom) (before after : World) (reports : List Result)
    (signature : SelectedTypePolicy) (wildcard : WildcardRange signature.returnType)
    (firstClosed : TypeSubst.typeVars site.expected = []) (laterClosed : TypeSubst.typeVars later = [])
    (operatorAnswer : ∀ types, env.lookup site.typeScope (env.view before label) site.caller.bindings
      site.operator.erase Atom.undefinedType types → types = [signature.functionType])
    (entry : Enters policy site.caller value later .interpret)
    (source : ExpressionRun env label policy site value before reports after) :
    ExpressionRun env label policy {site with expected := later} value before reports after := by
  obtain ⟨_, shape, candidates, chosen, captured, run⟩ := source
  obtain rfl := operatorAnswer candidates captured.1
  refine ⟨entry, shape, [signature.functionType], chosen, ?_, ?_⟩
  · exact captured_singleton_demand_move env label before policy site later signature chosen
      wildcard firstClosed laterClosed captured
  · exact non_tuple_completion_demand_move env label policy site later
      (same_names_of_closed_demands site later firstClosed laterClosed) (sole_arrow_offers_no_tuple site.caller signature chosen) run

/-- The source's sole arrow, exact applicability frame and return
continuation all survive the change of closed demand. The new expression
entry must still be an interpretation, not delivery or casting. -/
theorem fixed_range_reuses_typed_call (env : WorldEnvironment Context World) (label : Context) (policy : Policy)
    (site : CallSite) (value : Entry.Value) (later : Atom) (before after : World) (reports : List Result)
    (signature : SelectedTypePolicy) (frame : Frame) (remaining : List Frame)
    (wildcard : WildcardRange signature.returnType)
    (firstClosed : TypeSubst.typeVars site.expected = []) (laterClosed : TypeSubst.typeVars later = [])
    (selected : CapturedPlan env label before policy site [signature.functionType] (.selected signature (frame :: remaining)))
    (entry : Enters policy site.caller value later .interpret)
    (shape : ∃ readiness, site.caller.read policy value = .expression readiness (site.operator :: site.arguments))
    (completed : Completion env label policy site [.invoke signature frame] before reports after) :
    ExpressionRun env label policy { site with expected := later } value before reports after :=
  new_entry_reuses_selected_completion env label policy site value later before after reports signature frame remaining
    [signature.functionType] (same_names_of_closed_demands site later firstClosed laterClosed) entry shape
    (captured_singleton_demand_move env label before policy site later signature _ wildcard firstClosed laterClosed selected)
    completed

#print axioms WildcardRange.check_exact
#print axioms return_checks_exact
#print axioms singleton_selected_application
#print axioms captured_singleton_demand_move
#print axioms fixed_range_reuses_typed_call
#print axioms complete_fixed_range

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEFixedRangeDemand
