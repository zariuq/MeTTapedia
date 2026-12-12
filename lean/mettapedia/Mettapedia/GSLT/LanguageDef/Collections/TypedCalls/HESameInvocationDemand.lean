module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEWorldCallBoundary

/-!
# Demand after overload selection

An ordinary typed invocation gets its return demand from its chosen arrow.
Its caller's expected type also protects names while the operator is read.
Changing the caller demand therefore transports the invocation when those
protected names agree. This does not license bypassing entry, changing the
selected arrow or frame, or using the law on the independent tuple branch.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HESameInvocationDemand

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval Spec.Eval.Completed Spec.Type.Presentation
open Mettapedia.Machines.OrderedProtocol.Completion
open HEWorldCallBoundary
open HEWorldCallModes (Enters)

variable {Context World : Type}

def SameProtectedNames (site : CallSite) (demand : Atom) : Prop :=
  expectedApplicationScope site.expression site.expected = expectedApplicationScope site.expression demand

theorem same_names_of_closed_demands (site : CallSite) (demand : Atom)
    (before : TypeSubst.typeVars site.expected = []) (after : TypeSubst.typeVars demand = []) :
    SameProtectedNames site demand := by
  simp [SameProtectedNames, expectedApplicationScope, before, after]

theorem function_demand_move {env : WorldEnvironment Context World} {label : Context}
    {before after : World} {policy : Policy} {live : List Atom} {scope : List String}
    {oldDemand newDemand : Atom} {signature : SelectedTypePolicy} {operator : Entry.Value}
    {arguments : List Entry.Value} {frame : Frame} {results : List Result}
    (namesAgree : expectedApplicationScope (.expression ((operator :: arguments).map Entry.Value.erase)) oldDemand =
      expectedApplicationScope (.expression ((operator :: arguments).map Entry.Value.erase)) newDemand)
    (run : Stateful.FunctionRel env label before live scope oldDemand signature operator arguments frame results after
      (policy := policy)) :
    Stateful.FunctionRel env label before live scope newDemand signature operator arguments frame results after
      (policy := policy) := by
  cases run with
  | evaluated arity head branches =>
    exact .evaluated arity (namesAgree ▸ head) branches

theorem invocations_demand_move {env : WorldEnvironment Context World} {label : Context}
    {before after : World} {policy : Policy} {live : List Atom} {scope : List String}
    {oldDemand newDemand : Atom} {signature : SelectedTypePolicy} {operator : Entry.Value}
    {arguments : List Entry.Value} {frames : List Frame} {results : List Result}
    (namesAgree : expectedApplicationScope (.expression ((operator :: arguments).map Entry.Value.erase)) oldDemand =
      expectedApplicationScope (.expression ((operator :: arguments).map Entry.Value.erase)) newDemand)
    (run : Stateful.InvocationsRel env label before live scope oldDemand signature operator arguments frames results after
      (policy := policy)) :
    Stateful.InvocationsRel env label before live scope newDemand signature operator arguments frames results after
      (policy := policy) := by
  induction frames generalizing before after results with
  | nil => cases run; exact .nil
  | cons first later ih =>
    cases run with
    | cons function called remaining =>
      exact .cons (function_demand_move namesAgree function) called (ih remaining)

/-- Once entry has selected the same marked invocation, the complete typed
branch can be reused at a different demand without repeating its work. -/
theorem same_function_completion (env : WorldEnvironment Context World) (label : Context) (policy : Policy)
    (site : CallSite) (demand : Atom) (signature : SelectedTypePolicy) (frame : Frame)
    (before after : World) (reports : List Result) (namesAgree : SameProtectedNames site demand) :
    Completion env label policy site [.invoke signature frame] before reports after ↔
      Completion env label policy { site with expected := demand } [.invoke signature frame] before reports after := by
  rw [completion_single_iff, completion_single_iff]
  constructor
  · rintro ⟨raw, selected, works, priority, rfl⟩
    exact ⟨raw, selected, invocations_demand_move namesAgree works, priority, rfl⟩
  · rintro ⟨raw, selected, works, priority, rfl⟩
    exact ⟨raw, selected, invocations_demand_move namesAgree.symm works, priority, rfl⟩

/-- The full entry certificates at the new demand are essential. A ready
source derivation can only be reused when the new scan has the same chosen
activation. A committed invocation does not open a tuple fallback. -/
theorem new_entry_reuses_selected_completion (env : WorldEnvironment Context World) (label : Context)
    (policy : Policy) (site : CallSite) (value : Entry.Value) (demand : Atom) (before after : World)
    (reports : List Result) (signature : SelectedTypePolicy) (frame : Frame) (later : List Frame)
    (candidates : List Atom) (namesAgree : SameProtectedNames site demand)
    (entry : Enters policy site.caller value demand .interpret)
    (shape : ∃ readiness, site.caller.read policy value = .expression readiness (site.operator :: site.arguments))
    (captured : CapturedPlan env label before policy { site with expected := demand } candidates
      (.selected signature (frame :: later)))
    (completed : Completion env label policy site [.invoke signature frame] before reports after) :
    ExpressionRun env label policy { site with expected := demand } value before reports after := by
  refine ⟨entry, shape, candidates, _, captured, ?_⟩
  rw [offers_selected]
  exact (same_function_completion env label policy site demand signature frame before after reports namesAgree).mp completed

namespace Examples

def site : CallSite := ⟨[], [], .symbol "meter", [], Atom.undefinedType, Frame.empty⟩

theorem a_closed_demand_does_not_add_any_protected_names : SameProtectedNames site (.symbol "Number") :=
  same_names_of_closed_demands site _ rfl rfl

theorem a_free_expected_variable_does_add_a_protected_name : ¬SameProtectedNames site (.var "caller-range") := by
  simp [SameProtectedNames, expectedApplicationScope, CallSite.expression, site, TypeSubst.typeVars,
    TypeSubst.typeVarsList, Entry.Value.erase, Atom.undefinedType, List.eraseDups_cons]

end Examples

#print axioms function_demand_move
#print axioms invocations_demand_move
#print axioms same_function_completion
#print axioms new_entry_reuses_selected_completion
#print axioms Examples.a_free_expected_variable_does_add_a_protected_name

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HESameInvocationDemand
