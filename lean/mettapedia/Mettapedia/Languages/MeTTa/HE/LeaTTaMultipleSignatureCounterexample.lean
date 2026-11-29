import Mettapedia.Languages.MeTTa.HE.Spec.Eval
import Mettapedia.Languages.MeTTa.HE.Spec.Type.Conformance
import MettaHyperonFull.Proofs.MultipleSignatureSelection
import Std.Data.HashMap.Lemmas

/-!
# Multiple-signature evaluator counterexample

The ordered specification evaluator tries function-type candidates from left
to right and stops at the first applicable candidate.  The repaired runtime
now does the same.  This module retains the removed last-write-wins selection
as a negative canary beside the specification result and repaired selection.
-/

namespace Mettapedia.Languages.MeTTa.HE.LeaTTaMultipleSignatureCounterexample

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Match.Merge
open Spec.Type
open Spec.Eval

private def arrowA : Atom :=
  .expression [.symbol "->", .symbol "A", .symbol "RA"]

private def arrowB : Atom :=
  .expression [.symbol "->", .symbol "B", .symbol "RB"]

private def application : Atom :=
  .expression [.symbol "f", .symbol "a"]

private def multiSignatureSpace : Space :=
  Space.ofList [
    .expression [.symbol ":", .symbol "f", arrowA],
    .expression [.symbol ":", .symbol "f", arrowB],
    .expression [.symbol ":", .symbol "a", .symbol "A"]]

private def leaArrowA : Metta.Atom :=
  .expr [.sym "->", .sym "A", .sym "RA"]

private def leaArrowB : Metta.Atom :=
  .expr [.sym "->", .sym "B", .sym "RB"]

private def leaApplication : Metta.Atom :=
  .expr [.sym "f", .sym "a"]

private def multiSignatureEnv : Metta.Minimal.MinEnv :=
  Metta.Minimal.MinEnv.ofAtomsGT [
    .expr [.sym ":", .sym "f", leaArrowA],
    .expr [.sym ":", .sym "f", leaArrowB],
    .expr [.sym ":", .sym "a", .sym "A"]] []

private def noHostDispatch : Spec.Eval.GroundedDispatch where
  executable := fun _ => False
  outcome := fun _ _ _ => False

private theorem mergeEmptyEmpty :
    MergeRel equalityGroundedSemantic
      Bindings.empty Bindings.empty Bindings.empty :=
  .mk (by simp [constraints, Bindings.empty]) MergeConstraintsRel.nil

private theorem symbolicListMatchEmpty : ∀ names : List String,
    MatchListAccRel equalityGroundedSemantic
      (names.map Atom.symbol) (names.map Atom.symbol)
      Bindings.empty Bindings.empty := by
  intro names
  induction names with
  | nil => exact MatchListAccRel.nil
  | cons name names ih =>
      exact MatchListAccRel.cons
        (MatchRel.symSym name semanticLoopFree_empty)
        mergeEmptyEmpty ih

private theorem arrowATypeMatch :
    TypeMatchRel arrowA arrowA Bindings.empty Bindings.empty := by
  apply TypeMatchRel.structural
  · simp [arrowA, Atom.undefinedType]
  · simp [arrowA, Atom.atomType]
  · simp [arrowA, Atom.undefinedType]
  · simp [arrowA, Atom.atomType]
  · apply MatchRel.expression
    · simpa [arrowA] using
        symbolicListMatchEmpty ["->", "A", "RA"]
    · exact semanticLoopFree_empty
  · exact mergeEmptyEmpty

private theorem ATypeMatch :
    TypeMatchRel (.symbol "A") (.symbol "A")
      Bindings.empty Bindings.empty := by
  apply TypeMatchRel.structural
  · simp [Atom.undefinedType]
  · simp [Atom.atomType]
  · simp [Atom.undefinedType]
  · simp [Atom.atomType]
  · exact MatchRel.symSym "A" semanticLoopFree_empty
  · exact mergeEmptyEmpty

private theorem RATypeMatch :
    TypeMatchRel (.symbol "RA") (.symbol "RA")
      Bindings.empty Bindings.empty := by
  apply TypeMatchRel.structural
  · simp [Atom.undefinedType]
  · simp [Atom.atomType]
  · simp [Atom.undefinedType]
  · simp [Atom.atomType]
  · exact MatchRel.symSym "RA" semanticLoopFree_empty
  · exact mergeEmptyEmpty

private theorem fTypes :
    StorageTypesRel multiSignatureSpace (.symbol "f") [arrowA, arrowB] := by
  apply StorageTypesRel.symbolKnown
  · exact AnnotationTypesRel.hit
      (AnnotationTypesRel.hit
        (AnnotationTypesRel.skip (by simp) AnnotationTypesRel.nil))
  · simp

private theorem aTypes :
    StorageTypesRel multiSignatureSpace (.symbol "a") [.symbol "A"] := by
  apply StorageTypesRel.symbolKnown
  · exact AnnotationTypesRel.skip (by simp)
      (AnnotationTypesRel.skip (by simp)
        (AnnotationTypesRel.hit AnnotationTypesRel.nil))
  · simp

private theorem aType :
    TypeOfRel multiSignatureSpace (.symbol "a") (.symbol "A") :=
  ⟨[.symbol "A"], aTypes, by simp⟩

private theorem firstSignatureApplicable :
    ApplicabilityRel multiSignatureSpace application arrowA
      (.symbol "RA") Bindings.empty (.success Bindings.empty) := by
  apply ApplicabilityRel.success
  apply ApplicationSuccessRel.mk
      (operator := .symbol "f") (arguments := [.symbol "a"])
      (argumentTypes := [.symbol "A"]) (returnType := .symbol "RA")
      (afterArguments := Bindings.empty)
  · rfl
  · rfl
  · exact ArgumentsApplicableRel.cons
      (ArgumentKindCut.not_of_ne (by simp [Atom.atomType])
        (by simp [getMetaType, Atom.symbolType]))
      aType ATypeMatch (ArgumentsApplicableRel.nil Bindings.empty)
  · exact RATypeMatch

private theorem firstSignatureSelected :
    FunctionCandidateScanRel PublishedCandidateApplicabilityRel
      multiSignatureSpace
      application (.symbol "RA") Bindings.empty [arrowA, arrowB]
      (.success ⟨arrowA, [.symbol "A"], .symbol "RA", rfl⟩
        Bindings.empty) := by
  apply FunctionCandidateScanRel.functionSuccess
      (argumentTypes := [.symbol "A"])
      (returnType := .symbol "RA")
  · rfl
  · exact PublishedCandidateApplicabilityRel.success
        (argumentTypes := [.symbol "A"]) (returnType := .symbol "RA")
        rfl firstSignatureApplicable

private theorem fCastToFirstSignature :
    TypeCastRel multiSignatureSpace (.symbol "f") arrowA Bindings.empty
      (.symbol "f", Bindings.empty) := by
  apply TypeCastRel.success
      (types := [arrowA, arrowB]) (earlierTypes := [])
      (laterTypes := [arrowB]) (actualType := arrowA)
  · exact fTypes
  · rfl
  · simp
  · exact arrowATypeMatch

private theorem aCastToA :
    TypeCastRel multiSignatureSpace (.symbol "a") (.symbol "A")
      Bindings.empty (.symbol "a", Bindings.empty) := by
  apply TypeCastRel.success
      (types := [.symbol "A"]) (earlierTypes := [])
      (laterTypes := []) (actualType := .symbol "A")
  · exact aTypes
  · rfl
  · simp
  · exact ATypeMatch

private theorem fRaw {live : List Atom} {protectedScope : List String} :
    EvalAtomRawRel multiSignatureSpace noHostDispatch live (protectedScope := protectedScope)
      (.symbol "f") arrowA Bindings.empty
      (.symbol "f", Bindings.empty) := by
  apply EvalAtomRawRel.cast
      (.symbol "f") arrowA Atom.symbolType Bindings.empty
      (.symbol "f", Bindings.empty)
  · simp [IsEmptyOrErrorRel, IsErrorRel, Atom.empty]
  · exact MetaTypeRel.symbol "f"
  · simp [arrowA, Atom.atomType, Atom.symbolType, Atom.variableType]
  · exact Or.inl ⟨"f", rfl⟩
  · exact fCastToFirstSignature
  · exact .same .renew _

private theorem aRaw {live : List Atom} {protectedScope : List String} :
    EvalAtomRawRel multiSignatureSpace noHostDispatch live (protectedScope := protectedScope)
      (.symbol "a") (.symbol "A") Bindings.empty
      (.symbol "a", Bindings.empty) := by
  apply EvalAtomRawRel.cast
      (.symbol "a") (.symbol "A") Atom.symbolType Bindings.empty
      (.symbol "a", Bindings.empty)
  · simp [IsEmptyOrErrorRel, IsErrorRel, Atom.empty]
  · exact MetaTypeRel.symbol "a"
  · simp [Atom.atomType, Atom.symbolType, Atom.variableType]
  · exact Or.inl ⟨"a", rfl⟩
  · exact aCastToA
  · exact .same .renew _

private theorem interpretedArguments {live : List Atom} :
    InterpretArgsRel multiSignatureSpace noHostDispatch live
      [.symbol "a"] [.symbol "A"] Bindings.empty
      (argumentPacket [.symbol "a"], Bindings.empty) := by
  apply InterpretArgsRel.success
      (.symbol "a") [] (.symbol "A") [] Bindings.empty
      (.symbol "a", Bindings.empty) (argumentPacket [], Bindings.empty)
  · exact aRaw
  · exact Or.inr rfl
  · exact InterpretArgsRel.nil Bindings.empty
  · exact ⟨[], rfl⟩

private theorem interpretedFunction {live : List Atom} :
    InterpretFunctionRel multiSignatureSpace noHostDispatch live
      application arrowA (.symbol "RA") Bindings.empty
      (application, Bindings.empty) := by
  apply InterpretFunctionRel.success
      application arrowA (.symbol "RA") (.symbol "f")
      (.symbol "RA")
      [.symbol "a"] [.symbol "A"] Bindings.empty
      (.symbol "f", Bindings.empty)
      (argumentPacket [.symbol "a"], Bindings.empty)
  · rfl
  · rfl
  · exact fRaw
  · simp [IsEmptyOrErrorRel, IsErrorRel, Atom.empty]
  · exact interpretedArguments
  · exact ⟨[.symbol "a"], rfl⟩

private theorem applicationNoEquation :
    CallRel multiSignatureSpace noHostDispatch []
      application (.symbol "RA") Bindings.empty
      (application, Bindings.empty) := by
  apply CallRel.noEquation
  · simp [application, IsErrorRel]
  · exact ⟨by simp [Minimal.HostCall, noHostDispatch], by rfl⟩
  · intro freshPattern freshRhs matched ruleMatch
    obtain ⟨rawLhs, rawRhs, ruleMember, _⟩ := ruleMatch
    simp [multiSignatureSpace, Space.ofList] at ruleMember

private theorem interpretedExpression :
    InterpretExpressionRel multiSignatureSpace noHostDispatch []
      application (.symbol "RA") Bindings.empty
      (application, Bindings.empty) := by
  apply InterpretExpressionRel.functionPath
      application (.symbol "RA") (.symbol "f") [.symbol "a"]
      [arrowA, arrowB] [arrowA, arrowB]
      ⟨arrowA, [.symbol "A"], .symbol "RA", rfl⟩ (.symbol "RA")
      Bindings.empty Bindings.empty
      (application, Bindings.empty) (application, Bindings.empty)
  · rfl
  · exact fTypes
  · rfl
  · exact firstSignatureSelected
  · exact .same .renew _
  · simp [Atom.expressionType]
  · exact interpretedFunction
  · exact applicationNoEquation

/-- Independent spec result: the earlier applicable declaration wins, so
the application is a non-error normal form. -/
theorem spec_ordered_scan_accepts_earlier_signature :
    EvalRel multiSignatureSpace noHostDispatch []
      application (.symbol "RA") Bindings.empty
      (application, Bindings.empty) := by
  constructor
  · apply EvalAtomRawRel.interpretSuccess
        application (.symbol "RA") Atom.expressionType Bindings.empty
        (application, Bindings.empty)
    · simp [application, IsEmptyOrErrorRel, IsErrorRel, Atom.empty]
    · exact MetaTypeRel.expression [.symbol "f", .symbol "a"]
    · simp [Atom.atomType,
        Atom.expressionType, Atom.variableType]
    · exact ⟨.symbol "f", [.symbol "a"], rfl⟩
    · exact interpretedExpression
    · simp [application, IsErrorRel]
  · intro resultError
    simp [application, IsErrorRel] at resultError

/-- Concrete historical index defect: the removed evaluator signature table
retains only the last arrow declaration even though `getTypes` retains both. -/
theorem runtime_signature_index_keeps_only_last :
    (Metta.legacySignatureIndex [
      .expr [.sym ":", .sym "f", leaArrowA],
      .expr [.sym ":", .sym "f", leaArrowB],
      .expr [.sym ":", .sym "a", .sym "A"]]).get? "f" =
      some [.sym "B", .sym "RB"] := by
  simp [Metta.legacySignatureIndex, leaArrowA, leaArrowB]

/-- The complete runtime lookup still exposes both declarations in source
order. -/
theorem runtime_getTypes_keeps_both_signatures :
    Metta.Minimal.getTypes multiSignatureEnv (.sym "f") =
      [leaArrowA, leaArrowB] := by
  rw [Metta.Minimal.getTypes.eq_8]
  simp [multiSignatureEnv, Metta.Minimal.MinEnv.ofAtomsGT,
    leaArrowA, leaArrowB, Std.HashMap.getD_insert,
    Std.HashMap.getD_emptyWithCapacity]

/-- Permanent negative canary for the removed selection boundary: feeding only
the historical last cached signature rejects the call that the earlier
signature accepts. -/
theorem runtime_last_signature_rejects_earlier_applicable_call :
    Metta.Minimal.scanFunctionTypeCandidates multiSignatureEnv
        Metta.Minimal.World.empty leaApplication [.sym "a"] false
        [leaArrowB] =
      .exhausted [.badArgument 1 (.sym "B") (.sym "A")] false := by
  have hprep : Metta.Minimal.typePrep Metta.Minimal.World.empty
      (.sym "a") = .sym "a" := by
    simp [Metta.Minimal.typePrep, Metta.Minimal.subTokens.eq_1,
      Metta.Minimal.wrapStates.eq_3, Metta.Minimal.World.empty]
  have htypes : Metta.Minimal.getTypes multiSignatureEnv (.sym "a") =
      [.sym "A"] := by
    rw [Metta.Minimal.getTypes.eq_8]
    simp [multiSignatureEnv, Metta.Minimal.MinEnv.ofAtomsGT,
      Std.HashMap.getD_insert, Std.HashMap.getD_emptyWithCapacity]
  have hmatch : Metta.Minimal.matchType [] (.sym "B") (.sym "A") = none := by
    rfl
  simp [Metta.Minimal.scanFunctionTypeCandidates, leaArrowB,
    Metta.Minimal.typeCheckArgsDetailedOutcome,
    Metta.Minimal.typeCheckArgsDetailedOutcomeScoped,
    Metta.Minimal.scanActualTypes, hprep, htypes,
    Metta.Minimal.freshenTypeCandidate, Metta.Minimal.renameAllVars,
    Metta.instantiate, hmatch, Metta.Minimal.FunctionTypeScanOutcome.prependErrors,
    Metta.Minimal.TypeCheckArgsError.toFunctionTypeError, Metta.Bindings.resolveAtom]

/-- Positive repair canary: the runtime's sole ordered selection boundary now
chooses the earlier applicable declaration.  The fork proof module additionally
pins the resulting `mettaEval` observation. -/
theorem repaired_runtime_selects_earlier_applicable_signature :
    ∃ selected,
      Metta.Minimal.selectFunctionType multiSignatureEnv
          Metta.Minimal.World.empty (.sym "f") [.sym "a"] =
        .selected selected ∧ selected.functionType = leaArrowA := by
  have hprep : Metta.Minimal.typePrep Metta.Minimal.World.empty
      (.sym "f") = .sym "f" := by
    simp [Metta.Minimal.typePrep, Metta.Minimal.subTokens.eq_1,
      Metta.Minimal.wrapStates.eq_3, Metta.Minimal.World.empty]
  have hatypes : Metta.Minimal.getTypes multiSignatureEnv (.sym "a") =
      [.sym "A"] := by
    rw [Metta.Minimal.getTypes.eq_8]
    simp [multiSignatureEnv, Metta.Minimal.MinEnv.ofAtomsGT,
      Std.HashMap.getD_insert, Std.HashMap.getD_emptyWithCapacity]
  have hmatch : Metta.Minimal.matchType [] (.sym "A") (.sym "A") = some [] := by
    rfl
  have hprepArg : Metta.Minimal.typePrep Metta.Minimal.World.empty
      (.sym "a") = .sym "a" := by
    simp [Metta.Minimal.typePrep, Metta.Minimal.subTokens.eq_1,
      Metta.Minimal.wrapStates.eq_3, Metta.Minimal.World.empty]
  have hcheck :
      Metta.Minimal.typeCheckArgsDetailedOutcome multiSignatureEnv
          Metta.Minimal.World.empty [.sym "A"] 0 [] [.sym "a"] =
        .success [] [] := by
    simp [Metta.Minimal.typeCheckArgsDetailedOutcome,
    Metta.Minimal.typeCheckArgsDetailedOutcomeScoped,
    Metta.Minimal.scanActualTypes, hprepArg, hatypes,
      Metta.Minimal.freshenTypeCandidate, Metta.Minimal.renameAllVars,
      Metta.instantiate, hmatch]
  refine ⟨⟨leaArrowA, [.sym "A"], .sym "RA", []⟩, ?_, rfl⟩
  rw [Metta.Minimal.selectFunctionType, hprep,
    runtime_getTypes_keeps_both_signatures]
  simp [Metta.Minimal.scanFunctionTypeCandidates, leaArrowA, hcheck]

end Mettapedia.Languages.MeTTa.HE.LeaTTaMultipleSignatureCounterexample
