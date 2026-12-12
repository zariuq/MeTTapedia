module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEInferenceFamilies
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedSymbolTypes

import all Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEInferenceFamilies
import all Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedSymbolTypes

@[expose] public section

/-!
# Recursive type inference in the imported module view

Every recursive annotation and supertype request reads the same scoped
declarations used by symbolic inference. The mutable subtype depth is
read where closure is demanded. An operator always gets a complete
family; only a symbolic operand gets the symbolic iterator profile.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedRecursiveTypes

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery
open Mettapedia.Machines.ReadOnlyQueryExpansion (substitute)
open Mettapedia.Machines.VersionedValidation
open Mettapedia.GSLT.Contracts.ReadWindowCuts (Cut)
open HEImportedSymbolTypes (Key Value annotated instantiate subtypeAsk)
open RetainedTypePayloads (ExternalView)
open TypeReadSupply (Supply fresh)
open Spec.Eval (invocationTypeScope)
open Spec.Eval.Completed (Policy Result WorldEnvironment CallSite)

def close (external : ExternalView) (freshName : String) (comparison : SubtypeClosureRounds.Comparisons) (probes : Nat)
    (supply : Supply) (subject : Atom) (seeds : List Atom) : Program Key Value HEInferenceFamilies.Answer :=
  if seeds.isEmpty then .pure (some [], supply) else
    .read .searchDepth fun setting =>
      substitute (subtypeAsk external freshName)
        (map (fun result => (HESubtypeDemands.internalFamily subject .operator result, result.cursor.supply))
          (ScopedSubtypeSearch.drive comparison setting.asDepth (fun _ => (none : Option Unit)) probes
            (ScopedSubtypeSearch.start seeds supply)))

def sourceReads (external : ExternalView) (freshName : String) (comparison : SubtypeClosureRounds.Comparisons) (probes : Nat) :
    HEInferenceFamilies.SourceReads Key Value where
  declared := fun supply subject =>
    map (fun written => let seeds := instantiate supply subject written; (some seeds.1,seeds.2))
      (annotated subject)
  intrinsic := fun supply grounded =>
    let type_ := getGroundedType grounded
    if type_ == Atom.undefinedType then .pure (none, supply) else
      let renamed := fresh supply type_
      .pure (some renamed.1, renamed.2)
  close := close external freshName comparison probes

def inquiry {Presentation : Type} (matcher : HEInferenceFamilies.Matcher Presentation)
    (external : ExternalView) (freshName : String) (alpha : Atom → Atom → Bool) (probes : Nat)
    (names : List String) (demand : HESubtypeDemands.FamilyDemand) :
    HEApplicabilityReadTransport.InferenceProgram Key Value :=
  fun bindings subject expected =>
    match demand, subject with
    | .iterator, .symbol _ =>
      HEImportedSymbolTypes.inquiry external freshName alpha probes names .iterator bindings subject expected
    | _, _ =>
      HEInferenceFamilies.publicQuery (sourceReads external freshName (.structural alpha) probes) matcher
        (HEInferenceFamilies.syntaxHeight subject)
        ⟨invocationTypeScope names [] subject expected bindings, 0⟩ subject

def readings {Presentation : Type} (matcher : HEInferenceFamilies.Matcher Presentation)
    (external : ExternalView) (freshName : String) (alpha : Atom → Atom → Bool) (probes : Nat)
    (policy : Policy) (snapshot : HEImportedSymbolTypes.Snapshot) (names : List String) :
    HEOrderedApplicability.Readings policy :=
  HEOrderedApplicability.separateReadings policy
    (HEApplicabilityReadTransport.freshInference (inquiry matcher external freshName alpha probes names .operator)
      snapshot.read)
    (HEApplicabilityReadTransport.freshInference (inquiry matcher external freshName alpha probes names .iterator)
      snapshot.read)

theorem validated_recursive_read {Presentation Class : Type} [DecidableEq Class] {steps : Nat}
    (matcher : HEInferenceFamilies.Matcher Presentation)
    (external : ExternalView) (freshName : String) (alpha : Atom → Atom → Bool) (probes : Nat)
    (names : List String) (demand : HESubtypeDemands.FamilyDemand) (bindings : Bindings) (subject expected : Atom)
    (snapshots : Cut steps → HEImportedSymbolTypes.Snapshot) (classify : Key → Class)
    (version : Cut steps → Class → Nat) {earlier later : Cut steps}
    (discipline : IsVersioning (fun time => (snapshots time).read) classify version) (ordered : earlier ≤ later)
    (valid : StampAgrees version later (takeStamp classify version earlier (run (snapshots earlier).read
      (inquiry matcher external freshName alpha probes names demand bindings subject expected)).reads)) :
    run (snapshots later).read (inquiry matcher external freshName alpha probes names demand bindings subject expected) =
      run (snapshots earlier).read (inquiry matcher external freshName alpha probes names demand bindings subject expected) :=
  reuse_sound discipline ordered _ valid

theorem validated_recursive_reports {Presentation Context World Class : Type} [DecidableEq Class] {steps : Nat}
    (matcher : HEInferenceFamilies.Matcher Presentation) (external : ExternalView) (freshName : String)
    (alpha : Atom → Atom → Bool) (probes : Nat) (policy : Policy)
    (snapshots : Cut steps → HEImportedSymbolTypes.Snapshot) (classify : Key → Class)
    (version : Cut steps → Class → Nat) {earlier later : Cut steps}
    (discipline : IsVersioning (fun time => (snapshots time).read) classify version) (ordered : earlier ≤ later)
    (env : WorldEnvironment Context World) (label : Context) (site : CallSite)
    (value : Spec.Eval.Entry.Value) (before after : World) (reports : List Result)
    (ran : HEOrderedApplicability.WorldRun (fun scope _ => HEOrderedApplicability.separateReadings policy
      (HEApplicabilityReadTransport.validatedInference (inquiry matcher external freshName alpha probes scope .operator)
        (fun time => (snapshots time).read) classify version earlier later)
      (HEApplicabilityReadTransport.validatedInference (inquiry matcher external freshName alpha probes scope .iterator)
        (fun time => (snapshots time).read) classify version earlier later)) env label site value before reports after) :
    HEOrderedApplicability.WorldRun
      (fun scope _ => readings matcher external freshName alpha probes policy (snapshots later) scope)
      env label site value before reports after :=
  HEApplicabilityReadTransport.reuse_separate_reports
    (fun scope => inquiry matcher external freshName alpha probes scope .operator)
    (fun scope => inquiry matcher external freshName alpha probes scope .iterator)
    (fun time => (snapshots time).read) classify version discipline ordered env label site value before after reports ran

namespace Examples

open HEInferenceFamilies (Matcher)
open HESubtypeDemands.Examples (a b c x subtype world)
open Spec.Type.Presentation (TypeSubst ReducedTypePresentationMatchRel ReducedTypeLeafShape)

def middle : Atom := .symbol "Middle"
def final : Atom := .symbol "Final"
def tupleHead : Atom := .symbol "OperatorData"
def inner : Atom := .expression [.symbol "inner", x]
def outer : Atom := .expression [.symbol "outer", inner]

def assignment (head type_ : Atom) : Atom := .expression [.symbol ":", head, type_]
def arrow (formal result : Atom) : Atom := .expression [.symbol "->", formal, result]

/-- Closed symbolic comparisons in these probes require literal equality;
the general source interface supplies its own ordered reduced matcher. -/
def scalar : Matcher TypeSubst := Matcher.ofTotal [] (fun before actual expected => if actual == expected then [before] else [])
  TypeSubst.apply

theorem scalar_symbol_comparison_exact (before after : TypeSubst) (actual formal : String)
    (source : Atom.symbol actual ≠ Atom.undefinedType) (target : Atom.symbol formal ≠ Atom.undefinedType) :
    (∃ word, scalar.reduced before (.symbol actual) (.symbol formal) = some word ∧ after ∈ word) ↔
      ReducedTypePresentationMatchRel before (.symbol actual) (.symbol formal) after := by
  constructor
  · intro found
    by_cases equal : actual = formal
    · subst formal
      have unchanged : after = before := by simpa [scalar, Matcher.ofTotal] using found
      subst after
      exact .ordinary source target (by simp [ReducedTypeLeafShape]) rfl rfl (.identical _ _)
    · simp [scalar, Matcher.ofTotal, equal] at found
  · intro seen
    obtain ⟨left, right, readLeft, readRight, checked⟩ :=
      seen.ordinary_of_nonUndefined source target (by simp [ReducedTypeLeafShape])
    have fixedLeft : left = Atom.symbol actual := by simpa only [TypeSubst.apply] using readLeft.symm
    have fixedRight : right = Atom.symbol formal := by simpa only [TypeSubst.apply] using readRight.symm
    rw [fixedLeft, fixedRight] at checked
    cases checked
    simp [scalar, Matcher.ofTotal]

def snapshot (imported : List Atom) (limit : Nat) (outerFormal : Atom) : HEImportedSymbolTypes.Snapshot :=
  ⟨⟨⟨Space.ofList [assignment (.symbol "inner") (arrow b middle), assignment (.symbol "inner") tupleHead,
    assignment (.symbol "outer") (arrow outerFormal final), assignment x a], [7]⟩,
    fun _ => Space.ofList imported⟩, limit⟩

def inquire (subject : Atom) :=
  inquiry scalar world "upper" (· == ·) 4 [] .operator Bindings.empty subject Atom.undefinedType

theorem gathers_tuple_and_application_types_before_dispatch :
    let reached := snapshot [subtype a b] 2 middle
    (run reached.read (inquire inner)).answer =
      some [.type (.expression [tupleHead, a]), .type (.expression [tupleHead, b]), .type middle] := by
  cbv

set_option maxHeartbeats 800000 in
theorem nested_application_stamp_observes_added_subtype :
    let before := snapshot [] 2 middle
    let later := snapshot [subtype a b] 2 middle
    let observed := run before.read (inquire outer)
    observed.answer =
      some [.failure (arrow middle final) (mkError outer (.badArgType 1 middle (.expression [tupleHead, a])))] ∧
      (run later.read (inquire outer)).answer = some [.type final] ∧
      checkReads later.read observed.reads = false := by
  cbv

theorem nested_type_limit_survives_an_outer_holding_formal :
    let limited := snapshot [subtype a b, subtype b c] 1 Atom.atomType
    let reached := run limited.read (inquire outer)
    reached.answer = some [HESubtypeDemands.depthFailure x 1, HESubtypeDemands.depthFailure x 1] := by
  cbv

end Examples

#print axioms validated_recursive_read
#print axioms validated_recursive_reports
#print axioms Examples.scalar_symbol_comparison_exact
#print axioms Examples.gathers_tuple_and_application_types_before_dispatch
#print axioms Examples.nested_application_stamp_observes_added_subtype
#print axioms Examples.nested_type_limit_survives_an_outer_holding_formal

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedRecursiveTypes

end
