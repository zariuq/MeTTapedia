module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEWorldCallBoundary

/-!
# The mixed call: commitment and exhaustion

One mixed lookup commits an invocation which then fails and changes the
world. Another has wrong arity and allows tuple fallback. The two cases
differ before any argument or body is evaluated.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEWorldCallBoundaryExamples

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval Spec.Eval.Completed Spec.Type Spec.Type.Presentation
open Mettapedia.Machines.OrderedProtocol.Completion
open HECallOffers (tupleAllowed)
open HEWorldCallModes (Enters cast_exact)
open HEWorldCallBoundary

def signature : SelectedTypePolicy := ⟨.expression [.symbol "->", Atom.atomType], [], Atom.atomType, rfl⟩
def candidates : List Atom := [signature.functionType, .symbol "Data"]
def tooMany : SelectedTypePolicy :=
  ⟨.expression [.symbol "->", Atom.atomType, Atom.atomType], [Atom.atomType], Atom.atomType, rfl⟩
def fallbackCandidates : List Atom := [tooMany.functionType, .symbol "Data"]

def view (world : Nat) : Space :=
  let declarations := if world = 0 then candidates else if world = 2 then fallbackCandidates else []
  ⟨declarations.map fun type => .expression [.symbol ":", .symbol "meter", type]⟩
def application : Entry.Value := .expression .active [.symbol "meter"]
def site : CallSite := ⟨[], [], .symbol "meter", [], Atom.undefinedType, Frame.empty⟩

def environment : WorldEnvironment Unit Nat where
  view := fun world _ => view world
  services := {
    contextPayload := fun _ => .int 0
    nativeCall := fun _ _ _ _ _ _ _ _ => False
    groundedCall := fun _ before input outcome after =>
      input = application ∧ after = before + 1 ∧
        outcome = if before = 0 then .runtimeError "first alternative" else .noReduce }
  dispatch := {
    executable := fun atom => atom = .symbol "meter"
    outcome := fun _ _ _ => False }
  lookup := rawLookup
  arguments := kindArgumentService

theorem declarations_at_entry : StorageTypesRel (view 0) (.symbol "meter") candidates := by
  exact .symbolKnown (.hit (.hit .nil)) (by simp [candidates])

theorem declarations_removed : StorageTypesRel (view 1) (.symbol "meter") [Atom.undefinedType] := by
  exact .symbolUndefined .nil

theorem failing_arrow_and_tuple : StorageTypesRel (view 2) (.symbol "meter") fallbackCandidates := by
  exact .symbolKnown (.hit (.hit .nil)) (by simp [fallbackCandidates])

theorem selected_at_entry : CapturedPlan environment () 0 Policy.ready site candidates (.selected signature [Frame.empty]) := by
  refine ⟨?_, ?_⟩
  · simpa [environment, rawLookup, rawTypeLookupRel, site, Entry.Value.erase] using declarations_at_entry
  have checked : TypeCheckRel Policy.ready Atom.undefinedType Frame.empty Atom.atomType (.inr Frame.empty) :=
    .accepted (.unchanged (Frame.empty.preserved_type_match _ (.undefinedLeft _ _)))
  have admitted : AdmissionApplicationRel KindArgumentAdmissionRel (view 0) (rawTypeLookupRel (view 0))
      Policy.ready (.expression [.symbol "meter"]) Atom.undefinedType signature Frame.empty [Frame.empty] [] := by
    exact .checked (returnChecks := [.inr Frame.empty]) (errors := []) rfl .nil (.cons checked .nil)
  simpa [environment, kindArgumentService, rawLookup, CallSite.expression, site, candidates, Entry.Value.erase] using
    AdmissionScanRel.selected (candidates := [.symbol "Data"]) admitted (by simp)

theorem a_rescan_would_lose_the_selected_function :
    ¬∃ types, CapturedPlan environment () 1 Policy.ready site types (.selected signature [Frame.empty]) := by
  rintro ⟨types, plan⟩
  have occurred := plan.selected_origin
  have read : StorageTypesRel (view 1) (.symbol "meter") types := by
    simpa [environment, rawLookup, rawTypeLookupRel, site, Entry.Value.erase] using plan.1
  have same := read.unique declarations_removed
  rw [same] at occurred
  exact (by decide : signature.functionType ∉ [Atom.undefinedType]) occurred

private theorem head_cast (world : Nat) (live : List Atom) (scope : List String) (expected actual : Atom)
    (later : List Atom) (typed : StorageTypesRel (view world) (.symbol "meter") (actual :: later))
    (notAtom : expected ≠ Atom.atomType) (notSymbol : expected ≠ Atom.symbolType)
    (matched : TypeMatchRel expected actual Bindings.empty Bindings.empty) :
    Stateful.AtomRel environment () world live scope (.symbol "meter") expected Frame.empty
      [(.symbol "meter", Frame.empty)] world (policy := Policy.ready) := by
  have entry : Enters Policy.ready Frame.empty (.symbol "meter") expected .cast := by
    have classified : Entry.Rel .reuse .active (.symbol "meter") expected .cast :=
      .cast (by simp [IsEmptyOrErrorRel, IsErrorRel, Atom.empty]) (.symbol "meter")
        (by
          rintro (atom | symbol | impossible)
          · exact notAtom atom
          · exact notSymbol symbol
          · exact (by decide : Atom.symbolType ≠ Atom.variableType) impossible)
        (Or.inl ⟨"meter", rfl⟩) (by intro unit; cases unit)
    simpa [Enters, Policy.ready, Entry.Value.erase, Entry.Value.status] using classified
  refine (cast_exact entry).mpr ⟨rfl, [(.symbol "meter", Bindings.empty)], ?_, ?_⟩
  · simp only [Frame.read_empty, Entry.Value.erase]
    exact .success (earlierTypes := []) (laterTypes := later) typed rfl (by simp)
      (Frame.empty.preserved_type_match _ matched)
  · simp only [Frame.read_empty]
    exact .cons ⟨by simp [rawResult, Entry.Value.erase, Frame.empty], .same _, by simp [Entry.Value.erase]⟩ .nil

def firstError : Result :=
  (Entry.Value.ofAtom (Atom.error application.erase (.symbol "first alternative")), Frame.empty)

private theorem first_call (demand : Atom) : Stateful.CallRel environment () 0 [] [] application demand
    Frame.empty [firstError] 1 (policy := Policy.ready) := by
  apply Stateful.CallRel.groundedDone (operator := .symbol "meter") (arguments := [])
    (outcome := .runtimeError "first alternative")
  · simp [application, Entry.Value.erase]
  · rfl
  · simp [application, Entry.Value.erase, IsErrorRel]
  · simp [environment, WorldServices.groundedAt]
  · exact .runtimeError "first alternative"

private theorem entered : Enters Policy.ready Frame.empty application Atom.undefinedType .interpret := by
  have action : Entry.Rel .reuse .active (.expression [.symbol "meter"]) Atom.undefinedType .interpret :=
    .expression (by simp [IsEmptyOrErrorRel, IsErrorRel, Atom.empty]) (by decide) (Or.inr rfl)
  simpa [Enters, Policy.ready, application, Entry.Value.erase, Entry.Value.status] using action

private theorem shape : ∃ readiness, Frame.empty.read Policy.ready application =
    .expression readiness (site.operator :: site.arguments) := ⟨.active, by simp [site, application]⟩

private theorem firstArrowMatches : TypeMatchRel signature.functionType signature.functionType
    Frame.empty.bindings Frame.empty.bindings := by
  open Spec.Match Spec.Match.Merge in
  have emptyMerge : MergeRel equalityGroundedSemantic Bindings.empty Bindings.empty Bindings.empty :=
    .mk (by simp [constraints, Bindings.empty]) .nil
  apply TypeMatchRel.structural (matched := Bindings.empty) (by decide) (by decide) (by decide) (by decide)
  · exact .expression (.cons (.symSym "->" semanticLoopFree_empty) emptyMerge
      (.cons (.symSym "Atom" semanticLoopFree_empty) emptyMerge .nil)) semanticLoopFree_empty
  · exact emptyMerge

theorem committed_body_runs_at_the_entry_world : Work environment () Policy.ready site
    (.invoke signature Frame.empty) 0 [firstError] 1 := by
  have readHead : Stateful.AtomRel environment () 0 [signature.functionType, Atom.atomType]
      (expectedApplicationScope site.expression site.expected) (.symbol "meter") signature.functionType Frame.empty
      [(.symbol "meter", Frame.empty)] 0 (policy := Policy.ready) :=
    head_cast 0 _ _ _ signature.functionType [.symbol "Data"] declarations_at_entry (by decide) (by decide)
      firstArrowMatches
  have branches : Stateful.FunctionBranchesRel environment () 0 [Atom.atomType] [] []
      [(.symbol "meter", Frame.empty)] [(application, Frame.empty)] 0 (policy := Policy.ready) := by
    simpa [application, functionAssemble] using Stateful.FunctionBranchesRel.continuing
      (head := (Entry.Value.symbol "meter", Frame.empty)) (by simp [IsEmptyOrErrorRel, IsErrorRel, Atom.empty, Entry.Value.erase])
      Stateful.ArgumentsRel.nil Stateful.FunctionBranchesRel.nil
  have functionRun : Stateful.FunctionRel environment () 0 [invocationReturnType signature] []
      site.expected signature site.operator site.arguments Frame.empty [(application, Frame.empty)] 0 (policy := Policy.ready) := by
    apply Stateful.FunctionRel.evaluated rfl
    · simpa [site, CallSite.expression, invocationReturnType, signature, Atom.atomType, Atom.expressionType] using readHead
    · simpa [site, invocationReturnType, signature, Atom.atomType, Atom.expressionType] using branches
  have calls : Stateful.CallsRel environment () 0 [] [] (invocationReturnType signature)
      [(application, Frame.empty)] [firstError] 1 (policy := Policy.ready) := by
    simpa [invocationReturnType, signature, Atom.atomType, Atom.expressionType] using
      Stateful.CallsRel.cons (first_call Atom.atomType) Stateful.CallsRel.nil
  simpa [Work, site] using Stateful.InvocationsRel.cons functionRun calls Stateful.InvocationsRel.nil

theorem a_body_error_does_not_reopen_tuple_fallback :
    tupleAllowed candidates = true ∧
      (CallOffer.tuple : CallOffer Frame) ∉ offers Frame.empty candidates (.selected signature [Frame.empty]) ∧
      ExpressionRun environment () Policy.ready site application 0
        [publishResult Policy.ready site.expression (readResult Policy.ready firstError)] 1 := by
  refine ⟨by decide +kernel, by simp [offers], entered, shape, candidates, _, selected_at_entry, ?_⟩
  rw [offers_selected]
  apply (completion_single_iff environment () Policy.ready site _ 0 1 _).mpr
  refine ⟨[firstError], [readResult Policy.ready firstError], committed_body_runs_at_the_entry_world, ?_, rfl⟩
  exact .allErrors (by simp [readResult, firstError, Atom.error, isErrorAtom])

def arityError : Atom := mkError site.expression .incorrectNumberOfArguments

theorem exhausted_at_entry :
    CapturedPlan environment () 2 Policy.ready site fallbackCandidates (.exhausted [arityError] true) := by
  refine ⟨?_, ?_⟩
  · simpa [environment, rawLookup, rawTypeLookupRel, site, Entry.Value.erase] using failing_arrow_and_tuple
  have wrong : AdmissionApplicationRel KindArgumentAdmissionRel (view 2) (rawTypeLookupRel (view 2))
      Policy.ready site.expression site.expected tooMany Frame.empty [] [arityError] :=
    .wrongArity (operator := .symbol "meter") (arguments := [])
      (by simp [site, CallSite.expression, Entry.Value.erase]) (by decide)
  have notArrow : ¬∃ domains returned, FunctionTypeRel (.symbol "Data") domains returned :=
    (FirstSuccessRecursiveStrategy.readPolicy_none_iff _).mp rfl
  change AdmissionScanRel KindArgumentAdmissionRel (view 2) (rawTypeLookupRel (view 2)) Policy.ready
    site.expression site.expected Frame.empty fallbackCandidates (.exhausted [arityError] true)
  exact .rejected wrong (.nonFunction notArrow .nil)

theorem tuple_fallback_runs_and_its_success_hides_the_arity_error :
    ExpressionRun environment () Policy.ready site application 2
      [publishResult Policy.ready site.expression (application, Frame.empty)] 3 := by
  refine ⟨entered, shape, fallbackCandidates, _, exhausted_at_entry, ?_⟩
  have order :
      offers Frame.empty fallbackCandidates (.exhausted [arityError] true) =
        .tuple :: ([(arityError, Frame.empty)] : List (Atom × Frame)).map
          (fun (error, frame) => .diagnostic error frame) := rfl
  change Completion environment () Policy.ready site (offers Frame.empty fallbackCandidates (.exhausted [arityError] true)) 2 _ 3
  rw [order]
  apply (tuple_before_diagnostics environment () Policy.ready site _ 2 3 _).mpr
  refine ⟨[(application, Frame.empty)], [(application, Frame.empty)], ?_, ?_, rfl⟩
  · refine ⟨[(application, Frame.empty)], 2, ?_, ?_⟩
    · have readHead := head_cast 2 [Atom.undefinedType] [] Atom.undefinedType tooMany.functionType
        [.symbol "Data"] failing_arrow_and_tuple (by decide) (by decide) (.undefinedLeft _ _)
      simpa [site, Completed.tupleSingleton, application, Entry.Value.erase, isEmptyOrError, isEmptyAtom, isErrorAtom, Atom.empty] using
        Stateful.TupleRel.singleton readHead
    · have called : Stateful.CallRel environment () 2 [] [] application Atom.undefinedType Frame.empty
          [(application, Frame.empty)] 3 (policy := Policy.ready) := by
        apply Stateful.CallRel.groundedDone (operator := .symbol "meter") (arguments := []) (outcome := .noReduce)
        · simp [application, Entry.Value.erase]
        · rfl
        · simp [application, Entry.Value.erase, IsErrorRel]
        · simp [environment, WorldServices.groundedAt]
        · exact .noReduce
      simpa [site] using Stateful.CallsRel.cons (head := (application, Frame.empty)) called Stateful.CallsRel.nil
  · let batch := [(application, Frame.empty)].map (readResult Policy.ready) ++
      diagnosticReports Policy.ready [(arityError, Frame.empty)]
    have ok : isErrorAtom application.erase = false := by simp [application, Entry.Value.erase, isErrorAtom]
    have bad : isErrorAtom arityError = true := by
      simp [arityError, mkError, isErrorAtom, Atom.error]
    have mon : SuccessPriorityRel (fun result : Result => isErrorAtom result.1.erase) batch
        (batch.filter (fun result => !isErrorAtom result.1.erase)) :=
      .successes ⟨(application, Frame.empty), by simp [batch, readResult], ok⟩
    simpa [batch, diagnosticReports, readResult, ok, bad] using mon

#print axioms selected_at_entry
#print axioms a_rescan_would_lose_the_selected_function
#print axioms a_body_error_does_not_reopen_tuple_fallback
#print axioms tuple_fallback_runs_and_its_success_hides_the_arity_error

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEWorldCallBoundaryExamples
