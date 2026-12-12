module

public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Checking.NativeDeclaredRootExecution
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Checking.NativeBranchReturnControls
import all Init.Prelude

/-!
# All-root native certificate execution controls

The same independent source/result replay tests exercise both recursive
schemas and the unchanged branch-return cases. Wrong selected endpoints and
missing recursive applications fail. These are finite open-context examples,
not a proof of termination or a contextual execution algorithm.
-/


@[expose] public section

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.UniverseLevel

set_option autoImplicit false


namespace Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeJudgmentReplay.DeclaredRootControls

open Presentation NativeIndexedFamilies BranchReturnControls

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- The positions are obtained by running the shared compiler on the actual
open declarations, not by supplying a positional descriptor as input. -/
theorem recursive_positions_compiled :
    (PayloadSchemaCompilation.compile RecursiveSchemaCertificates.listCons
      Intrinsic.consIotaLeft 4).map (fun plan => List.ofFn plan.positions) =
        some [7, 6, 3, 2, 1, 0] ∧
    (PayloadSchemaCompilation.compile RecursiveSchemaCertificates.relCons
      IntrinsicRelator.consIotaLeft 8).map (fun plan => List.ofFn plan.positions) =
        some [17, 16, 15, 14, 13, 12, 5, 4, 3, 2, 1, 0] := by
  decide +kernel

set_option maxRecDepth 10000 in
/-- An absent payload and a variable without a declared constructor spine
cannot supply a recovery plan. -/
theorem invalid_payload_compilation_rejected :
    (PayloadSchemaCompilation.compile RecursiveSchemaCertificates.listCons
      Intrinsic.consIotaLeft 5).isSome = false ∧
    (PayloadSchemaCompilation.compile RecursiveSchemaCertificates.listCons
      Intrinsic.consIotaLeft 0).isSome = false := by
  decide +kernel

set_option maxRecDepth 10000 in
/-- A recognized, typed nil payload still lacks the head and tail needed
by the recursive schema. Recognition alone is insufficient. -/
theorem missing_schema_variables_rejected :
    (DeclarationSpineReplay.declaredType (Intrinsic.nilApp (.var (5 : Fin 6)))).isSome = true ∧
    (DeclarationSpineReplay.combinedArguments Intrinsic.consIotaLeft
      (Intrinsic.nilApp (.var 5))).isSome = true ∧
    (PayloadSchemaCompilation.compilePositions Intrinsic.contextAPZSHeadTail
      Intrinsic.consIotaLeft (Intrinsic.nilApp (.var 5))).isSome = false := by
  decide +kernel

/-!
The recursive controls check the exact proposed source certificates first.
The execution theorem supplies the checked target and root observation.
The conversion control also reads the outer constructor of the result code.
-/

private def hasOuterConversion {n : Nat} : Code n → Bool
  | .convert .. => true
  | _ => false

private theorem payload_retains_convert
    {n : Nat} {schemaContext : NativeCheckedSubstitution.Context}
    (schema : NativeCheckedSubstitution.JudgmentReceipt schemaContext)
    (contextCode : ContextCode n) (subject displayed sourceType : Tower.Tm n)
    (level : Tower.Head) (source formation : Code n) (conversion : NativeRelatorConversionChecking.Code n)
    (position : Nat) (sigma : Sub Tower.Head schemaContext.arity n)
    (positions : Fin schemaContext.arity → Nat) (output : Code n)
    (computed : DeclarationSpineReplay.instantiateFromPayload schema contextCode subject displayed
      (.convert sourceType level source formation conversion) position sigma positions = some output) :
    hasOuterConversion output = true := by
  cases earlier : DeclarationSpineReplay.recover contextCode subject sourceType source with
  | none => simp [DeclarationSpineReplay.instantiateFromPayload, DeclarationSpineReplay.recover, earlier] at computed
  | some previous =>
      simp [DeclarationSpineReplay.instantiateFromPayload, DeclarationSpineReplay.recover, earlier] at computed
      cases selected : previous.arguments[position]? <;> simp [selected] at computed
      case some payload =>
        cases nested : DeclarationSpineReplay.recover contextCode payload.subject payload.type payload.code <;>
          simp [nested] at computed
        case some inner =>
          cases chosen : DeclarationSpineReplay.selectCodes (previous.arguments ++ inner.arguments) positions <;>
            simp [chosen] at computed
          case some codes =>
            rw [← computed]
            rfl

private theorem run_unwrapped_from_source {n : Nat} (context : Tower.Ctx n)
    (subject type target sourceType : Tower.Tm n) (contextCode : ContextCode n) (sourceCode : Code n)
    (root : NativeRelatorRootConversionCode.Code n)
    (contextComputed : CertificateProposal.context context = some contextCode)
    (termComputed : CertificateProposal.term 64 context subject = some (sourceType, sourceCode))
    (decoded : NativeRelatorRootConversionCode.decode root = some (subject, target))
    (accepted : check context subject type contextCode sourceCode = true) :
    BranchReturnControls.runExecution context subject type target root
      (runner := DeclaredRootExecution.checkedExecute) = true := by
  obtain ⟨result, equation, endpoint, _, _⟩ :=
    DeclaredRootExecution.execute_complete root decoded accepted
  have ran : DeclaredRootExecution.checkedExecute context contextCode subject type sourceCode root = some result := by
    simp [DeclaredRootExecution.checkedExecute, decoded, accepted, equation]
  have observed := DeclaredRootExecution.checkedExecute_sound ran
  simp [BranchReturnControls.runExecution, contextComputed, termComputed, ran, endpoint]
  simpa only [endpoint] using observed.2.2

private def isRecursiveReturn {n : Nat} : NativeRelatorRootConversionCode.Code n → Bool
  | .indexed (.cons ..) | .relCons .. => true
  | _ => false

private theorem execute_retains_convert
    {n : Nat} (contextCode : ContextCode n) (displayed sourceType : Tower.Tm n)
    (level : Tower.Head) (source formation : Code n) (conversion : NativeRelatorConversionChecking.Code n)
    (root : NativeRelatorRootConversionCode.Code n) (result : PrincipalComputation.Result n)
    (recursive : isRecursiveReturn root = true)
    (computed : DeclaredRootExecution.execute contextCode displayed
      (.convert sourceType level source formation conversion) root = some result) :
    hasOuterConversion result.code = true := by
  cases root with
  | indexed indexed =>
      cases indexed with
      | nil => cases recursive
      | identity => cases recursive
      | cons =>
          simp only [DeclaredRootExecution.execute, RecursiveRootComputation.listCons,
            PayloadSchemaCompilation.Plan.execute, Option.map_eq_some_iff] at computed
          obtain ⟨output, found, rfl⟩ := computed
          exact payload_retains_convert _ _ _ _ _ _ _ _ _ _ _ _ _ found
  | relNil => cases recursive
  | relCons =>
      simp only [DeclaredRootExecution.execute, RecursiveRootComputation.relCons,
        PayloadSchemaCompilation.Plan.execute, Option.map_eq_some_iff] at computed
      obtain ⟨output, found, rfl⟩ := computed
      exact payload_retains_convert _ _ _ _ _ _ _ _ _ _ _ _ _ found

private theorem run_wrapped_from_source {n : Nat} (context : Tower.Ctx n)
    (subject type target sourceType : Tower.Tm n) (contextCode : ContextCode n) (sourceCode : Code n)
    (root : NativeRelatorRootConversionCode.Code n) (level : Tower.Head) (formation : Code n)
    (contextComputed : CertificateProposal.context context = some contextCode)
    (termComputed : CertificateProposal.term 64 context subject = some (sourceType, sourceCode))
    (formationComputed : CertificateProposal.term 64 context type = some (.head level, formation))
    (decoded : NativeRelatorRootConversionCode.decode root = some (subject, target))
    (recursive : isRecursiveReturn root = true)
    (accepted : check context subject type contextCode
      (.convert type level sourceCode formation (.refl type)) = true) :
    BranchReturnControls.runExecution context subject type target root true
      (runner := DeclaredRootExecution.checkedExecute) = true := by
  obtain ⟨result, equation, endpoint, _, _⟩ :=
    DeclaredRootExecution.execute_complete root decoded accepted
  have ran : DeclaredRootExecution.checkedExecute context contextCode subject type
      (.convert type level sourceCode formation (.refl type)) root = some result := by
    simp [DeclaredRootExecution.checkedExecute, decoded, accepted, equation]
  have observed := DeclaredRootExecution.checkedExecute_sound ran
  have shaped := execute_retains_convert contextCode type type level sourceCode formation
    (.refl type) root result recursive equation
  have kept : (match result.code with | .convert .. => true | _ => false) = true := shaped
  have checks : check context target type contextCode result.code = true ∧
      NativeRelatorConversionChecking.checkStep result.step subject target = true := by
    simpa only [endpoint] using observed.2.2
  simp [BranchReturnControls.runExecution, contextComputed, termComputed, formationComputed,
    ran, endpoint, checks.1, checks.2]
  exact kept

private theorem reflexive_wrapper_accepted {n : Nat} (context : Tower.Ctx n)
    (subject type : Tower.Tm n) (contextCode : ContextCode n) (source formation : Code n) (level : Tower.Head)
    (contextAccepted : StructuralTypingReplay.checkContext IntrinsicRelator.rules
      NativeRelatorConversionChecking.check context contextCode = true)
    (sourceAccepted : StructuralTypingReplay.check IntrinsicRelator.rules
      NativeRelatorConversionChecking.check context subject type source = true)
    (formationAccepted : StructuralTypingReplay.check IntrinsicRelator.rules
      NativeRelatorConversionChecking.check context type (.head level) formation = true)
    (isUniverse : IntrinsicRelator.rules.isUniverse level) :
    check context subject type contextCode (.convert type level source formation (.refl type)) = true := by
  have reflexive : NativeRelatorConversionChecking.check (.refl type) type type = true :=
    StructuralConversionCode.Code.check_refl Tower.HeadEq NativeRelatorRootConversionCode.decode type
  simp [check, StructuralTypingReplay.checkJudgment, StructuralTypingReplay.check,
    contextAccepted, sourceAccepted, formationAccepted, isUniverse, reflexive]

private theorem run_recursive_pair
    (context : NativeCheckedSubstitution.Context) (subject type target : Tower.Tm context.arity)
    (root : NativeRelatorRootConversionCode.Code context.arity) (level : Tower.Head)
    (contextOrigin : CertificateProposal.context context.raw = some context.code)
    (sourcePresent : (CertificateProposal.term 64 context.raw subject).isSome = true)
    (formationPresent : (CertificateProposal.term 64 context.raw type).isSome = true)
    (sourceChecked : StructuralTypingReplay.check IntrinsicRelator.rules
      NativeRelatorConversionChecking.check context.raw subject type
      ((CertificateProposal.term 64 context.raw subject).get sourcePresent).2 = true)
    (formationHead : ((CertificateProposal.term 64 context.raw type).get formationPresent).1 = .head level)
    (formationChecked : StructuralTypingReplay.check IntrinsicRelator.rules
      NativeRelatorConversionChecking.check context.raw type (.head level)
      ((CertificateProposal.term 64 context.raw type).get formationPresent).2 = true)
    (isUniverse : IntrinsicRelator.rules.isUniverse level)
    (decoded : NativeRelatorRootConversionCode.decode root = some (subject, target))
    (recursive : isRecursiveReturn root = true) :
    runExecution context.raw subject type target root (runner := DeclaredRootExecution.checkedExecute) = true ∧
    runExecution context.raw subject type target root true (runner := DeclaredRootExecution.checkedExecute) = true := by
  let source := (CertificateProposal.term 64 context.raw subject).get sourcePresent
  let formation := (CertificateProposal.term 64 context.raw type).get formationPresent
  have sourceOrigin : CertificateProposal.term 64 context.raw subject = some (source.1, source.2) :=
    Option.eq_some_of_isSome sourcePresent
  have formationOrigin : CertificateProposal.term 64 context.raw type = some (.head level, formation.2) :=
    (Option.eq_some_of_isSome formationPresent).trans (congrArg some (Prod.ext formationHead rfl))
  have accepted : check context.raw subject type context.code source.2 = true := by
    simp only [check, StructuralTypingReplay.checkJudgment, Bool.and_eq_true]
    exact ⟨context.accepted, sourceChecked⟩
  have wrapped := reflexive_wrapper_accepted context.raw subject type context.code source.2
    formation.2 level context.accepted sourceChecked formationChecked isUniverse
  exact ⟨run_unwrapped_from_source _ _ _ _ _ _ _ _ contextOrigin sourceOrigin decoded accepted,
    run_wrapped_from_source _ _ _ _ _ _ _ _ _ _ contextOrigin sourceOrigin formationOrigin decoded recursive wrapped⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem listExecution :
    runExecution RecursiveSchemaCertificates.listContext.raw Intrinsic.consIotaLeft Intrinsic.consIotaResultType
      Intrinsic.consIotaRight NativeRelatorRootConversionCode.Examples.listConsCode (runner := DeclaredRootExecution.checkedExecute) = true ∧
    runExecution RecursiveSchemaCertificates.listContext.raw Intrinsic.consIotaLeft Intrinsic.consIotaResultType
      Intrinsic.consIotaRight NativeRelatorRootConversionCode.Examples.listConsCode true (runner := DeclaredRootExecution.checkedExecute) = true := by
  let sourcePresent :
      (CertificateProposal.term 64 RecursiveSchemaCertificates.listContext.raw Intrinsic.consIotaLeft).isSome = true := by
    decide +kernel
  let formationPresent :
      (CertificateProposal.term 64 RecursiveSchemaCertificates.listContext.raw Intrinsic.consIotaResultType).isSome = true := by
    decide +kernel
  refine run_recursive_pair RecursiveSchemaCertificates.listContext _ _ _ _ (.sort Intrinsic.motiveLevel)
    ?_ sourcePresent formationPresent ?_ ?_ ?_ ?_ rfl rfl
  · exact Option.eq_some_of_isSome (by decide +kernel)
  · decide +kernel +revert
  · decide +kernel +revert
  · decide +kernel +revert
  · decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem relationExecution :
    runExecution RecursiveSchemaCertificates.relationContext.raw IntrinsicRelator.consIotaLeft IntrinsicRelator.consIotaResultType
      IntrinsicRelator.consIotaRight NativeRelatorRootConversionCode.Examples.relConsCode (runner := DeclaredRootExecution.checkedExecute) = true ∧
    runExecution RecursiveSchemaCertificates.relationContext.raw IntrinsicRelator.consIotaLeft IntrinsicRelator.consIotaResultType
      IntrinsicRelator.consIotaRight NativeRelatorRootConversionCode.Examples.relConsCode true (runner := DeclaredRootExecution.checkedExecute) = true := by
  let sourcePresent :
      (CertificateProposal.term 64 RecursiveSchemaCertificates.relationContext.raw IntrinsicRelator.consIotaLeft).isSome = true := by
    decide +kernel
  let formationPresent :
      (CertificateProposal.term 64 RecursiveSchemaCertificates.relationContext.raw IntrinsicRelator.consIotaResultType).isSome = true := by
    decide +kernel
  refine run_recursive_pair RecursiveSchemaCertificates.relationContext _ _ _ _ (.sort IntrinsicRelator.eliminationLevel)
    ?_ sourcePresent formationPresent ?_ ?_ ?_ ?_ rfl rfl
  · exact Option.eq_some_of_isSome (by decide +kernel)
  · decide +kernel +revert
  · decide +kernel +revert
  · decide +kernel +revert
  · decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem recursive_roots_execute :
    runExecution Intrinsic.contextAPZSHeadTail Intrinsic.consIotaLeft Intrinsic.consIotaResultType
      Intrinsic.consIotaRight NativeRelatorRootConversionCode.Examples.listConsCode
      (runner := DeclaredRootExecution.checkedExecute) = true ∧
    runExecution IntrinsicRelator.contextABRPZSSourceTargetHeadSourceTargetTailHeadTail
      IntrinsicRelator.consIotaLeft IntrinsicRelator.consIotaResultType IntrinsicRelator.consIotaRight
      NativeRelatorRootConversionCode.Examples.relConsCode
      (runner := DeclaredRootExecution.checkedExecute) = true := ⟨listExecution.1, relationExecution.1⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem recursive_displayed_conversion_retained :
    runExecution Intrinsic.contextAPZSHeadTail Intrinsic.consIotaLeft Intrinsic.consIotaResultType
      Intrinsic.consIotaRight NativeRelatorRootConversionCode.Examples.listConsCode true
      (runner := DeclaredRootExecution.checkedExecute) = true ∧
    runExecution IntrinsicRelator.contextABRPZSSourceTargetHeadSourceTargetTailHeadTail
      IntrinsicRelator.consIotaLeft IntrinsicRelator.consIotaResultType IntrinsicRelator.consIotaRight
      NativeRelatorRootConversionCode.Examples.relConsCode true
      (runner := DeclaredRootExecution.checkedExecute) = true := ⟨listExecution.2, relationExecution.2⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem branch_roots_still_execute :
    runExecution Intrinsic.contextAPZS Intrinsic.nilIotaLeft Intrinsic.nilIotaResultType
      Intrinsic.nilIotaRight NativeRelatorRootConversionCode.Examples.listNilCode
      (runner := DeclaredRootExecution.checkedExecute) = true ∧
    runExecution Intrinsic.contextAXPD Intrinsic.identityIotaLeft Intrinsic.identityIotaResultType
      Intrinsic.identityIotaRight NativeRelatorRootConversionCode.Examples.identityCode
      (runner := DeclaredRootExecution.checkedExecute) = true ∧
    runExecution IntrinsicRelator.contextABRPZS IntrinsicRelator.nilIotaLeft
      IntrinsicRelator.nilIotaResultType IntrinsicRelator.nilIotaRight
      NativeRelatorRootConversionCode.Examples.relNilCode
      (runner := DeclaredRootExecution.checkedExecute) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem missing_recursive_result_rejected :
    runExecution Intrinsic.contextAPZSHeadTail Intrinsic.consIotaLeft Intrinsic.consIotaResultType
      (.app (.app (.var 2) (.var 1)) (.var 0)) NativeRelatorRootConversionCode.Examples.listConsCode
      (runner := DeclaredRootExecution.checkedExecute) = false ∧
    runExecution IntrinsicRelator.contextABRPZSSourceTargetHeadSourceTargetTailHeadTail
      IntrinsicRelator.consIotaLeft IntrinsicRelator.consIotaResultType (.var 6)
      NativeRelatorRootConversionCode.Examples.relConsCode
      (runner := DeclaredRootExecution.checkedExecute) = false := by
  decide +kernel

/-- The proposal must check at its own inferred type before rejection at the
requested result type counts as a control. An absent proposal is a failed test. -/
def checksOnlyAtOwnType {n : Nat} (context : Tower.Ctx n) (contextCode : ContextCode n)
    (subject requested : Tower.Tm n) : Bool :=
  match CertificateProposal.term 64 context subject with
  | none => false
  | some (ownType, code) =>
      check context subject ownType contextCode code &&
        !check context subject requested contextCode code

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- Without the recursive argument, both partial branch applications remain
well typed functions, but neither checks as the required dependent result. -/
theorem omitted_recursion_has_wrong_type :
    checksOnlyAtOwnType RecursiveSchemaCertificates.listContext.raw
      RecursiveSchemaCertificates.listContext.code
      (.app (.app (.var (2 : Fin 6)) (.var (1 : Fin 6))) (.var (0 : Fin 6)))
      RecursiveSchemaCertificates.listCons.type = true ∧
    checksOnlyAtOwnType RecursiveSchemaCertificates.relationContext.raw
      RecursiveSchemaCertificates.relationContext.code
      (.app (.app (.app (.app (.app (.app (.var (6 : Fin 12)) (.var (5 : Fin 12)))
        (.var (4 : Fin 12))) (.var (3 : Fin 12))) (.var (2 : Fin 12)))
        (.var (1 : Fin 12))) (.var (0 : Fin 12))) RecursiveSchemaCertificates.relCons.type = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem changed_relational_witness_rejected :
    runExecution IntrinsicRelator.contextABRPZSSourceTargetHeadSourceTargetTailHeadTail
      IntrinsicRelator.consIotaLeft IntrinsicRelator.consIotaResultType IntrinsicRelator.consIotaRight
      (.relCons (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6)
        (.var 5) (.var 4) (.var 3) (.var 2) (.var 0) (.var 0))
      (runner := DeclaredRootExecution.checkedExecute) = false := by
  decide +kernel

#print axioms recursive_roots_execute
#print axioms recursive_positions_compiled
#print axioms invalid_payload_compilation_rejected
#print axioms missing_schema_variables_rejected
#print axioms recursive_displayed_conversion_retained
#print axioms branch_roots_still_execute
#print axioms missing_recursive_result_rejected
#print axioms omitted_recursion_has_wrong_type
#print axioms changed_relational_witness_rejected

end Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeJudgmentReplay.DeclaredRootControls
