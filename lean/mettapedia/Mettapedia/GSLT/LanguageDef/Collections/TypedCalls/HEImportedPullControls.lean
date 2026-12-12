module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullSymbolComparison
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullFiniteAgreement
import all Init.Data.Repr
import Std.Data.String.ToNat
import all Init.Data.String.Basic

@[expose] public section

/-!
# Controls for the pulled call protocol

The examples use the imported subtype rules and a checked comparison
instance. One type stream has a depth limit beyond the winning type.
Another has a structurally growing suffix and no semantic limit. The same
snapshot is used for the eager negative control and the pull planner.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedPullControls

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery
open Spec.Eval Spec.Eval.Completed
open Spec.Type.Presentation (TypeSubst)
open HEImportedSymbolTypes (Key Value)
open HEPullApplicability (PlanResult)
open HEImportedPullApplicability
open TypeReadSupply (Supply)

def f : Atom := .symbol "f"
def x : Atom := .symbol "x"
def a : Atom := .symbol "A"
def b : Atom := .symbol "B"
def c : Atom := .symbol "C"
def output : Atom := .symbol "Output"
def upper (lower higher : Atom) : Atom := .expression [.symbol ":<", lower, higher]
def box (type_ : Atom) : Atom := .expression [.symbol "Box", type_]

def signature (formal : Atom) : SelectedTypePolicy :=
  ⟨.expression [.symbol "->", formal, output], [formal], output, rfl⟩

def localSpace (arrow : SelectedTypePolicy) : Space :=
  Space.ofList [.expression [.symbol ":", f, arrow.functionType], .expression [.symbol ":", x, a]]

def snapshot (formal : Atom) (limit : Nat) (types : List Atom) : HEImportedSymbolTypes.Snapshot :=
  ⟨⟨⟨localSpace (signature formal), [7]⟩, fun _ => Space.ofList types⟩, limit⟩

def site : CallSite where
  live := []
  scope := ["outside"]
  operator := .ofAtom f
  arguments := [.ofAtom x]
  expected := Atom.undefinedType
  caller := Frame.empty

def thread : Supply := ⟨["already-allocated"], 4⟩

def source : TypeSource TypeSubst where
  external := fun kind key => .grounded (.custom kind key)
  freshName := "upper"
  comparisons := .structural (· == ·)
  probes := 3
  matcher := HEInferenceFamilies.Matcher.ofTotal [] (fun substitution actual formal =>
    if actual = formal then [substitution] else []) TypeSubst.apply

def plan (fuel : Nat) : Program Key Value (PlanResult × Supply) :=
  HEPullApplicability.plan Policy.ready site (ports source site HEPullSymbolComparison.comparison) fuel thread

def subtypeVisits {Answer : Type} (observation : Observation Key Value Answer) : Nat :=
  observation.reads.countP fun entry => entry.1 == .localSubtypeDeclarations

def addLocal (before : HEImportedSymbolTypes.Snapshot) (atom : Atom) : HEImportedSymbolTypes.Snapshot :=
  let view := before.visible
  let localSpace := Space.ofList (view.node.main.atoms ++ [atom])
  {before with visible := {view with node := {view.node with main := localSpace}}}

theorem checked_witness_does_not_probe_the_later_limit :
    let visible := snapshot b 1 [upper a b, upper b c]
    let pulled := run visible.read (plan 20)
    let eager := run visible.read (HEImportedSymbolTypes.family source.external source.freshName
      source.comparisons.ancestor source.probes x thread .operator)
    pulled.answer.1 = .decided [.invoke (signature b) Frame.empty] ∧
      subtypeVisits pulled = 2 ∧
      eager.answer = some [HESubtypeDemands.depthFailure x 1] ∧ subtypeVisits eager = 2 := by
  cbv
  simp

def growingSuffix : List Atom :=
  [upper a (box a), upper (box (.var "element")) (box (box (.var "element")))]

theorem a_witness_precedes_the_growing_suffix_without_a_semantic_limit :
    let visible := snapshot a 0 growingSuffix
    let pulled := run visible.read (plan 20)
    let eager := run visible.read (HEImportedSymbolTypes.family source.external source.freshName
      source.comparisons.ancestor source.probes x thread .iterator)
    pulled.answer.1 = .decided [.invoke (signature a) Frame.empty] ∧
      subtypeVisits pulled = 1 ∧ eager.answer = none ∧ subtypeVisits eager = 3 := by
  cbv
  simp

theorem an_undecided_search_does_not_offer_the_tuple :
    let mixed := snapshot b 0 growingSuffix
    let visible := addLocal mixed (.expression [.symbol ":", f, .symbol "TupleHead"])
    (run visible.read (plan 3)).answer.1 = .paused := by
  cbv

theorem exhausted_search_prefers_the_limit_diagnostic :
    let visible := snapshot c 1 [upper a b, upper b c]
    (run visible.read (plan 30)).answer.1 =
      .decided [.diagnostic (HESubtypeDemands.depthError x 1) Frame.empty] := by
  cbv

theorem equal_failed_type_occurrences_are_not_merged :
    let base := snapshot c 1 []
    let visible := addLocal base (.expression [.symbol ":", x, a])
    let failure := mkError site.expression (.badArgType 1 c a)
    (run visible.read (plan 30)).answer.1 =
      .decided [.diagnostic failure Frame.empty, .diagnostic failure Frame.empty] := by
  cbv

namespace Buffered

open HEOrderedApplicability
open HEPullFiniteAgreement (Target Families)

def visible := snapshot b 1 [upper a b, upper b c]

def family (mode : HESubtypeDemands.FamilyDemand) (bindings : Bindings) (subject formal : Atom) :
    Option (List Inferred) :=
  (run visible.read (HEImportedSymbolTypes.inquiry source.external source.freshName source.comparisons.ancestor source.probes
    site.typeScope mode bindings subject formal)).answer

def ports : HEPullApplicability.Ports (List Inferred) (List Frame) Unit Unit where
  operators := fun thread before subject =>
    .pure (family .operator before.bindings subject Atom.undefinedType, thread)
  beginTypes := fun thread before subject formal =>
    .pure (family .iterator before.bindings subject formal, thread)
  pullType := HEPullApplicability.pullList
  beginMatches := fun thread before left right =>
    .pure (HEPullSymbolComparison.closedFamily before left right, thread)
  pullMatch := HEPullApplicability.pullList

def target : Target (List Inferred) (List Frame) Unit Unit := ⟨Policy.ready, site, ports, fun _ => ()⟩

def reads : Readings target.policy where
  operator := fun bindings subject formal result => family .operator bindings subject formal = some result
  infer := fun bindings subject formal result => family .iterator bindings subject formal = some result
  compare := fun left right before frames => HEPullSymbolComparison.closedFamily before left right = some frames
  negative := by
    intro left right before checked
    obtain ⟨answer, typed, same⟩ := HEPullSymbolComparison.checked_family target.policy before left right [] checked
    cases typed with
    | rejected absent => exact absent
    | accepted _ => simp [checkedFrames] at same
  positive := by
    intro left right before frames checked after present
    obtain ⟨answer, typed, rfl⟩ := HEPullSymbolComparison.checked_family target.policy before left right frames checked
    cases typed with
    | rejected _ => simp [checkedFrames] at present
    | accepted useFrame =>
      obtain rfl := List.mem_singleton.mp (show after ∈ [_] from present)
      exact useFrame

def finite : Families target reads where
  types found expected := found = expected
  frames found expected := found = expected
  operator thread read := ⟨thread, congrArg (·, thread) read⟩
  beginTypes thread read := ⟨_, thread, congrArg (·, thread) read, rfl⟩
  endTypes thread empty := by subst_vars; exact ⟨thread, rfl⟩
  nextType thread seen := by subst_vars; exact ⟨_, thread, rfl, rfl⟩
  beginMatches thread read := ⟨_, thread, congrArg (·, thread) read, rfl⟩
  endMatches thread empty := by subst_vars; exact ⟨thread, rfl⟩
  nextMatch thread seen := by subst_vars; exact ⟨_, thread, rfl, rfl⟩

def issue : Atom := HESubtypeDemands.depthError x 1
def mismatch : Diagnostic := argumentFailure Policy.ready site.expression b a 1 Frame.empty

theorem batched_commitment_is_certified :
    Plan reads site.expression site.operator.erase site.expected site.caller [.invoke (signature b) Frame.empty] := by
  have arrowRead : reads.operator site.caller.bindings site.operator.erase Atom.undefinedType
      [.type (signature b).functionType] := by cbv
  have argumentRead : reads.infer Frame.empty.bindings x b
      [.type a, .type b, HESubtypeDemands.depthFailure x 1] := by cbv
  have rejectA : reads.compare b a Frame.empty [] := by cbv
  have acceptB : reads.compare b b Frame.empty [Frame.empty] := by cbv
  have acceptRange : reads.compare output Atom.undefinedType Frame.empty [Frame.empty] := by cbv
  have noKeep : ∀ kind, MetaTypeRel x kind → ¬Spec.Type.ArgumentKindCut b kind := by
    intro kind shaped
    rw [← metaTypeRel_iff.mp shaped]
    exact Spec.Type.ArgumentKindCut.not_of_ne (by decide) (by decide)
  have entered : Operand reads site.expression x b 1 Frame.empty
      [.inl mismatch, .inr Frame.empty, .inl (issue, Frame.empty)] :=
    .checked noKeep argumentRead (.typeRejected rejectA (.typeAccepted (first := Frame.empty) (frames := [])
      acceptB (.inferredFailure .nil)))
  have last : Arguments reads site.expression site.expected output 2 [] Frame.empty [.inr Frame.empty] :=
    .returnAccepted (first := Frame.empty) (frames := []) acceptRange
  have ready : Application reads site.expression site.expected (signature b) site.caller
      [.inl mismatch, .inr Frame.empty, .inl (issue, Frame.empty)] :=
    .check (operator := f) (arguments := [x]) (by simp [CallSite.expression, site]) rfl
      (.argument entered (.failure (.reached last (.failure .nil))))
  exact .selected arrowRead (.selected ready rfl)

theorem finite_agreement_is_inhabited (offered : List (CallOffer Frame)) :
    Plan reads site.expression site.operator.erase site.expected site.caller offered ↔
      ∃ fuel final, (run target.store (HEPullApplicability.plan target.policy site ports fuel thread)).answer =
        (.decided offered, final) :=
  HEPullFiniteAgreement.batched_plan_iff_pull finite thread ⟨_, batched_commitment_is_certified⟩ offered

end Buffered

#print axioms checked_witness_does_not_probe_the_later_limit
#print axioms a_witness_precedes_the_growing_suffix_without_a_semantic_limit
#print axioms an_undecided_search_does_not_offer_the_tuple
#print axioms exhausted_search_prefers_the_limit_diagnostic
#print axioms equal_failed_type_occurrences_are_not_merged
#print axioms Buffered.finite_agreement_is_inhabited

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedPullControls

end
