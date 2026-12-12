module

public import Mettapedia.Languages.Metamath.MM2SourceActionPlan
public import Mettapedia.Languages.Metamath.MM2SourceFormulaValidation
public import Mettapedia.Languages.Metamath.MM2SourceScopeExecution
public import Mettapedia.Languages.ProcessCalculi.MORK.ExecutableSchemaFixedHeadSafety

import all Mettapedia.Languages.Metamath.MM2SourceActionPlan
import all Mettapedia.Languages.Metamath.MM2SourceFormulaValidation
import all Mettapedia.Languages.Metamath.MM2SourceScopeExecution
import all Mettapedia.Languages.ProcessCalculi.MORK.Space

@[expose] public section

/-!
# Native `$e` declaration execution in ordinary MM2

An essential-hypothesis declaration is committed only after two independent
checks have completed.  The label lookup proves that the located label is
fresh in the permanent object ledger.  The shared formula validator proves
that the proposed tagged formula agrees with the raw located names and with
the permanent and active-variable ledgers.

The source-data transformation supplies a passive candidate extracted from
the exact source-state action delta.  Execution treats that candidate as
untrusted data: it checks the label and formula before publishing the runtime
hypothesis row or extending the active-hypothesis scope ledger.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.Metamath.InferenceEncoding
open Mettapedia.Languages.Metamath.MM2DataEncoding
open Mettapedia.Languages.Metamath.MM2OrderedEventVerifier
open Mettapedia.Languages.Metamath.MM2SourceActionExecution
open Mettapedia.Languages.Metamath.MM2SourceActionPlan
open Mettapedia.Languages.Metamath.MM2SourceEventTransformation
open Mettapedia.Languages.Metamath.MM2SourceFormulaValidation
open Mettapedia.Languages.Metamath.MM2SourceObjectLookup
open Mettapedia.Languages.Metamath.MM2SourceScopeExecution hiding hypothesisOwnerTemplate location mkRule selfTemplate sinkAtom sourceReloadCaptureTemplate sourceReloadTemplate
open Mettapedia.Languages.Metamath.MM2SourceVariableDeclaration
open Mettapedia.Languages.Metamath.SourceGSLTRawByteLexical
open Mettapedia.Languages.Metamath.SourceGSLTRawSourceComposition
open Mettapedia.Languages.Metamath.SourceGSLTState
open Mettapedia.Languages.Metamath.SourceStateGSLT
open Mettapedia.Languages.Metamath.SourceStateNativeTypes
open Mettapedia.Languages.ProcessCalculi.MORK
open Mettapedia.Languages.ProcessCalculi.MORK.Conformance.Computable
open Mettapedia.Languages.ProcessCalculi.MORK.ReflectiveComputable
open Mettapedia.Languages.ProcessCalculi.MORK.WQComputable

/-! ## Semantic authority -/

/-- Native execution is licensed by the accepted `$e` transition of the
authored source-state GSLT, classified through its OSLF-derived NTT. -/
theorem essentialDeclaration_inhabits_source_native_type
    {before after : SourceState} {label : String}
    {formula : ConstantHeadedFormula}
    (declared : declareEssential? before label formula = some after) :
    (Mettapedia.OSLF.Framework.GSLTTypeSynthesis.gsltOSLF
      SourceStateGSLT.theory).satisfies before
      (sourceStateExactTargetNativeType after).pred := by
  exact local_payload_inhabits_exact_target
    (payload := .declareEssential label formula) declared

/-! ## Source-derived passive candidates -/

def essentialCandidateAtom (owner : Atom) (position nextPosition : Nat)
    (statement : RawStatement) (label : LocatedName)
    (candidateFormula : Atom) : Atom :=
  .expression
    [.symbol "mm-source-essential-candidate", owner, natAtom position,
      natAtom nextPosition, rawStatementAtom statement, candidateFormula,
      .expression
        [.symbol "mm-hypothesis-lookup", owner, stringAtom label.name,
          candidateFormula]]

/-- Extract the one proposed runtime row from the exact source-state delta.
Unexpected deltas produce no candidate and therefore cannot enter native
execution. -/
def essentialCandidateRow? (owner : Atom)
    (plan : StatementActionPlan) : Option Atom :=
  match plan.statement, plan.actions with
  | statement@(.essential _ label _ _ _),
      [.add (.expression
        [.symbol "mm-hypothesis-lookup", actualOwner, actualLabel,
          candidateFormula])] =>
      if actualOwner == owner && actualLabel == stringAtom label.name then
        some (essentialCandidateAtom owner plan.position plan.nextPosition
          statement label candidateFormula)
      else
        none
  | _, _ => none

def essentialCandidateRows (owner : Atom)
    (plans : List StatementActionPlan) : List Atom :=
  plans.filterMap (essentialCandidateRow? owner)

@[simp] theorem essentialCandidateAtom_proofNeutral
    (owner : Atom) (position nextPosition : Nat)
    (statement : RawStatement) (label : LocatedName)
    (candidateFormula : Atom) :
    isProofNeutralInitialAtom
      (essentialCandidateAtom owner position nextPosition statement label
        candidateFormula) = true := by
  simp [essentialCandidateAtom, isProofNeutralInitialAtom,
    isVerifierTerminalObservation, isVerifierOwnedInternalRowShape,
    Mettapedia.Languages.ProcessCalculi.MORK.extractRawExecFact]

/-- Every successfully derived essential-candidate row is passive initial
data. -/
theorem essentialCandidateRow?_proofNeutral
    (owner : Atom) (plan : StatementActionPlan) (row : Atom)
    (derived : essentialCandidateRow? owner plan = some row) :
    isProofNeutralInitialAtom row = true := by
  unfold essentialCandidateRow? at derived
  split at derived <;> simp_all
  obtain ⟨_, rfl⟩ := derived
  apply essentialCandidateAtom_proofNeutral

/-- The complete essential-candidate list is proof-neutral. -/
@[simp] theorem essentialCandidateRows_all_proofNeutral
    (owner : Atom) (plans : List StatementActionPlan) :
    (essentialCandidateRows owner plans).all isProofNeutralInitialAtom =
      true := by
  apply List.all_eq_true.mpr
  intro row member
  rw [essentialCandidateRows, List.mem_filterMap] at member
  obtain ⟨plan, _, derived⟩ := member
  exact essentialCandidateRow?_proofNeutral owner plan row derived

/-! ## Protected transaction observations -/

def essentialRequestAtom (owner : Atom) (position nextPosition : Nat)
    (statement : RawStatement) (label typecode : LocatedName)
    (body : List LocatedName) (candidateFormula : Atom) : Atom :=
  .expression
    [.symbol "mm-internal-source-essential-request", owner,
      natAtom position, natAtom nextPosition, rawStatementAtom statement,
      locatedNameAtom label, locatedNameAtom typecode,
      listAtom locatedNameAtom body, candidateFormula]

def essentialControlAtom (owner : Atom) (position nextPosition : Nat)
    (statement : RawStatement) (label typecode : LocatedName)
    (body : List LocatedName) (candidateFormula : Atom) : Atom :=
  .expression
    [.symbol "mm-internal-source-essential-control", owner,
      natAtom position, natAtom nextPosition, rawStatementAtom statement,
      locatedNameAtom label, locatedNameAtom typecode,
      listAtom locatedNameAtom body, candidateFormula]

/-! ## Ordinary MM2 templates -/

protected def location (priority name : String) : Atom :=
  .expression [.symbol priority, .symbol name]
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration (location)

protected def startLocation := location "02" "mm-source-essential-start"
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration (startLocation)
protected def labelOccupiedLocation :=
  location "03" "mm-source-essential-label-occupied"
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration (labelOccupiedLocation)
protected def labelMissingLocation :=
  location "03" "mm-source-essential-label-missing"
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration (labelMissingLocation)
protected def formulaFaultLocation :=
  location "04" "mm-source-essential-formula-fault"
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration (formulaFaultLocation)
protected def commitLocation := location "05" "mm-source-essential-commit"
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration (commitLocation)

protected def essentialLabelLookupKey : Atom :=
  .symbol "mm-source-essential-label-lookup"
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration (essentialLabelLookupKey)

protected def essentialFormulaValidationKey : Atom :=
  .symbol "mm-source-essential-formula-validation"
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration (essentialFormulaValidationKey)

protected def locatedNameTemplate (stem : String) : Atom :=
  .expression
    [.symbol "mm-source-name", .var (stem ++ "-span"),
      .var (stem ++ "-name")]
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration (locatedNameTemplate)

protected def labelTemplate : Atom := locatedNameTemplate "label"
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration (labelTemplate)
protected def typecodeTemplate : Atom := locatedNameTemplate "typecode"
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration (typecodeTemplate)

protected def statementTemplate : Atom :=
  .expression
    [.symbol "mm-source-essential", .var "declaration-site", labelTemplate,
      typecodeTemplate, .var "raw-body", .var "declaration-terminator"]
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration (statementTemplate)

protected def formulaTemplate : Atom :=
  .expression
    [.symbol "mm-formula", .var "typecode-name", .var "encoded-body"]
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration (formulaTemplate)

protected def runtimeRowTemplate : Atom :=
  .expression
    [.symbol "mm-hypothesis-lookup", .var "source", .var "label-name",
      formulaTemplate]
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration (runtimeRowTemplate)

protected def currentTemplate : Atom :=
  .expression
    [.symbol "mm-source-current", .var "source", .var "position",
      .var "next-position", statementTemplate, .var "dispatch-input",
      .var "dispatch-output"]
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration (currentTemplate)

protected def candidateTemplate : Atom :=
  .expression
    [.symbol "mm-source-essential-candidate", .var "source",
      .var "position", .var "next-position", statementTemplate,
      formulaTemplate, runtimeRowTemplate]
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration (candidateTemplate)

protected def requestTemplate : Atom :=
  .expression
    [.symbol "mm-internal-source-essential-request", .var "source",
      .var "position", .var "next-position", statementTemplate,
      labelTemplate, typecodeTemplate, .var "raw-body", formulaTemplate]
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration (requestTemplate)

protected def controlTemplate : Atom :=
  .expression
    [.symbol "mm-internal-source-essential-control", .var "source",
      .var "position", .var "next-position", statementTemplate,
      labelTemplate, typecodeTemplate, .var "raw-body", formulaTemplate]
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration (controlTemplate)

protected def objectFrontierTemplate : Atom :=
  .expression
    [.symbol "mm-source-object-frontier", .var "source",
      .var "object-frontier"]
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration (objectFrontierTemplate)

protected def hypothesisOwnerTemplate : Atom :=
  .expression [.symbol "mm-source-active-hypothesis-ledger", .var "source"]
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration (hypothesisOwnerTemplate)

protected def hypothesisFrontierTemplate : Atom :=
  .expression
    [.symbol "mm-source-activity-frontier", hypothesisOwnerTemplate,
      .var "hypothesis-frontier"]
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration (hypothesisFrontierTemplate)

protected def labelLookupTemplate : Atom :=
  .expression
    [.symbol "mm-source-keyed-object-lookup", .var "source",
      essentialLabelLookupKey, requestTemplate, labelTemplate, objectRootKey,
      .var "object-frontier"]
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration (labelLookupTemplate)

protected def labelFoundTemplate : Atom :=
  .expression
    [.symbol "mm-source-object-found", .var "source", requestTemplate,
      labelTemplate, .var "occupied-object"]
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration (labelFoundTemplate)

protected def labelMissingTemplate : Atom :=
  .expression
    [.symbol "mm-source-object-missing", .var "source", requestTemplate,
      labelTemplate]
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration (labelMissingTemplate)

protected def formulaRequestTemplate : Atom :=
  .expression
    [.symbol "mm-internal-source-formula-validation-request", .var "source",
      .var "position", essentialFormulaValidationKey, typecodeTemplate,
      .var "raw-body", formulaTemplate]
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration (formulaRequestTemplate)

protected def formulaCompleteTemplate : Atom :=
  .expression
    [.symbol "mm-internal-source-formula-validation-complete", .var "source",
      .var "position", essentialFormulaValidationKey, typecodeTemplate,
      .var "raw-body", formulaTemplate]
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration (formulaCompleteTemplate)

protected def formulaFaultTemplate : Atom :=
  .expression
    [.symbol "mm-internal-source-formula-validation-fault", .var "source",
      .var "position", essentialFormulaValidationKey, typecodeTemplate,
      .var "raw-body", formulaTemplate, .var "formula-fault-reason"]
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration (formulaFaultTemplate)

protected def objectReloadTemplate : Atom :=
  .expression [.symbol "mm-reload-source-object-lookup", .var "source"]
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration (objectReloadTemplate)

protected def sourceReloadTemplate : Atom :=
  .expression [.symbol "mm-reload-source-verifier", .var "source"]
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration (sourceReloadTemplate)

protected def sourceReloadCaptureTemplate : Atom :=
  .expression
    [.symbol "mm-internal-source-essential-reload",
      .var "source-verifier-reload-rule"]
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration (sourceReloadCaptureTemplate)

def essentialSourceReloadCaptureRow : Atom :=
  .expression
    [.symbol "mm-internal-source-essential-reload", sourceVerifierReloadRule]

protected def formulaStartCaptureTemplate : Atom :=
  .expression
    [.symbol "mm-internal-source-essential-formula-start",
      .var "formula-validation-start-rule"]
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration (formulaStartCaptureTemplate)

def essentialFormulaStartCaptureRow : Atom :=
  .expression
    [.symbol "mm-internal-source-essential-formula-start",
      validationStartRule]

protected def labelEntryTemplate : Atom :=
  .expression
    [.symbol "mm-source-object-entry", .symbol "mm-source-object-label",
      labelTemplate]
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration (labelEntryTemplate)

protected def appendedLabelLinkTemplate : Atom :=
  .expression
    [.symbol "mm-source-object-link", .var "source", .var "object-frontier",
      labelTemplate, labelEntryTemplate]
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration (appendedLabelLinkTemplate)

protected def appendedLabelFrontierTemplate : Atom :=
  .expression
    [.symbol "mm-source-object-frontier", .var "source", labelTemplate]
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration (appendedLabelFrontierTemplate)

protected def appendedHypothesisLinkTemplate : Atom :=
  .expression
    [.symbol "mm-source-active-hypothesis-link", hypothesisOwnerTemplate,
      .var "hypothesis-frontier", labelTemplate,
      .expression
        [.symbol "mm-essential", .var "label-name", formulaTemplate],
      runtimeRowTemplate]
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration (appendedHypothesisLinkTemplate)

protected def appendedHypothesisFrontierTemplate : Atom :=
  .expression
    [.symbol "mm-source-activity-frontier", hypothesisOwnerTemplate,
      labelTemplate]
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration (appendedHypothesisFrontierTemplate)

protected def nextSourceControlTemplate : Atom :=
  .expression
    [.symbol "mm-source-control", .var "source", .var "next-position"]
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration (nextSourceControlTemplate)

protected def statementAppliedTemplate : Atom :=
  .expression
    [.symbol "mm-source-statement-applied", .var "source", .var "position",
      statementTemplate]
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration (statementAppliedTemplate)

protected def rejectedTemplate (reason evidence : Atom) : Atom :=
  .expression
    [.symbol "mm-source-statement-rejected", .var "source", .var "position",
      statementTemplate, reason, evidence]
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration (rejectedTemplate)

protected def selfTemplate (loc : Atom) (stem : String) : Atom :=
  .expression
    [.symbol "exec", loc, .var (stem ++ "-input"),
      .var (stem ++ "-output")]
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration (selfTemplate)

protected def sinkAtom : Sink → Atom
  | .add atom => .expression [.symbol "+", atom]
  | .remove atom => .expression [.symbol "-", atom]
  | .head count atom => .expression [.symbol "head", natAtom count, atom]
  | .tail count atom => .expression [.symbol "tail", natAtom count, atom]
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration (sinkAtom)

protected def mkRule (loc : Atom) (patterns : List Atom)
    (sinks : List Sink) : Atom :=
  .expression
    [.symbol "exec", loc, .expression (.symbol "," :: patterns),
      .expression (.symbol "O" :: sinks.map sinkAtom)]
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration (mkRule)

protected def mkDirective (atom loc : Atom) (priority : Nat) (name : String)
    (patterns : List Atom) (sinks : List Sink) : SourceExecFact :=
  { atom
    loc
    rule :=
      { priority
        name
        input := .compat (mkPattern patterns)
        guards := []
        tmpl := mkTemplate sinks } }
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration (mkDirective)

protected def persistentRule (loc : Atom) (priority : Nat) (name stem : String)
    (patterns : List Atom) (sinks : List Sink) : Atom × SourceExecFact :=
  let self := selfTemplate loc stem
  let allPatterns := self :: patterns
  let allSinks := .add self :: sinks
  let atom := mkRule loc allPatterns allSinks
  (atom, mkDirective atom loc priority name allPatterns allSinks)
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration (persistentRule)

/-! ## Declaration stages -/

protected def startPair : Atom × SourceExecFact :=
  persistentRule startLocation 2 "mm-source-essential-start"
    "essential-start" [currentTemplate, candidateTemplate,
      objectFrontierTemplate]
    [.remove currentTemplate, .remove candidateTemplate,
      .add labelLookupTemplate, .add objectReloadTemplate]
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration (startPair)

def essentialStartRule : Atom := startPair.1
def essentialStartDirective : SourceExecFact := startPair.2

protected def labelOccupiedPair : Atom × SourceExecFact :=
  persistentRule labelOccupiedLocation 3
    "mm-source-essential-label-occupied" "essential-label-occupied"
    [labelFoundTemplate]
    [.remove labelFoundTemplate,
      .add (rejectedTemplate (.symbol "occupied-essential-label")
        (.var "occupied-object"))]
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration (labelOccupiedPair)

def essentialLabelOccupiedRule : Atom := labelOccupiedPair.1
def essentialLabelOccupiedDirective : SourceExecFact := labelOccupiedPair.2

protected def labelMissingPair : Atom × SourceExecFact :=
  persistentRule labelMissingLocation 3
    "mm-source-essential-label-missing" "essential-label-missing"
    [labelMissingTemplate, formulaStartCaptureTemplate]
    [.remove labelMissingTemplate, .add controlTemplate,
      .add formulaRequestTemplate,
      .add (.var "formula-validation-start-rule")]
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration (labelMissingPair)

def essentialLabelMissingRule : Atom := labelMissingPair.1
def essentialLabelMissingDirective : SourceExecFact := labelMissingPair.2

protected def formulaFaultPair : Atom × SourceExecFact :=
  persistentRule formulaFaultLocation 4
    "mm-source-essential-formula-fault" "essential-formula-fault"
    [controlTemplate, formulaFaultTemplate]
    [.remove controlTemplate, .remove formulaFaultTemplate,
      .add (rejectedTemplate (.symbol "invalid-essential-formula")
        (.var "formula-fault-reason"))]
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration (formulaFaultPair)

def essentialFormulaFaultRule : Atom := formulaFaultPair.1
def essentialFormulaFaultDirective : SourceExecFact := formulaFaultPair.2

protected def commitPair : Atom × SourceExecFact :=
  persistentRule commitLocation 5 "mm-source-essential-commit"
    "essential-commit"
    [controlTemplate, formulaCompleteTemplate, objectFrontierTemplate,
      hypothesisFrontierTemplate, sourceReloadCaptureTemplate]
    [.remove controlTemplate, .remove formulaCompleteTemplate,
      .remove objectFrontierTemplate, .remove hypothesisFrontierTemplate,
      .add appendedLabelLinkTemplate, .add appendedLabelFrontierTemplate,
      .add runtimeRowTemplate, .add appendedHypothesisLinkTemplate,
      .add appendedHypothesisFrontierTemplate,
      .add nextSourceControlTemplate, .add statementAppliedTemplate,
      .add sourceReloadTemplate,
      .add (.var "source-verifier-reload-rule")]
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration (commitPair)

def essentialCommitRule : Atom := commitPair.1
def essentialCommitDirective : SourceExecFact := commitPair.2

/-! ## Rule inventory and reload rows -/

def essentialDeclarationOwnRules : List Atom :=
  [essentialStartRule, essentialLabelOccupiedRule,
   essentialLabelMissingRule, essentialFormulaFaultRule,
   essentialCommitRule]

/-- No essential-declaration rule contains a variable-headed expression. -/
theorem essentialDeclarationOwnRules_fixedExpressionHeads :
    essentialDeclarationOwnRules.all fixedExpressionHeads = true := by
  decide +kernel

def essentialDeclarationOwnDirectives : List SourceExecFact :=
  [essentialStartDirective, essentialLabelOccupiedDirective,
   essentialLabelMissingDirective, essentialFormulaFaultDirective,
   essentialCommitDirective]

def essentialDeclarationRules : List Atom :=
  essentialDeclarationOwnRules ++ formulaValidationRules ++ lookupRules

def essentialDeclarationDirectives : List SourceExecFact :=
  essentialDeclarationOwnDirectives ++ formulaValidationDirectives ++
    lookupDirectives

def essentialLookupStaticRows : List Atom :=
  [objectLookupFoundContinuationRow essentialLabelLookupKey .constant
      essentialLabelOccupiedRule,
   objectLookupFoundContinuationRow essentialLabelLookupKey .variable
      essentialLabelOccupiedRule,
   objectLookupFoundContinuationRow essentialLabelLookupKey .label
      essentialLabelOccupiedRule,
   objectLookupMissingContinuationRow essentialLabelLookupKey
      essentialLabelMissingRule]

def essentialFormulaContinuationStaticRows : List Atom :=
  [formulaValidationFaultContinuationRow essentialFormulaValidationKey
      essentialFormulaFaultRule,
   formulaValidationCompleteContinuationRow essentialFormulaValidationKey
      essentialCommitRule]

def essentialDeclarationStaticRows : List Atom :=
  essentialLookupStaticRows ++ essentialFormulaContinuationStaticRows ++
    formulaValidationStaticRows ++
      [essentialSourceReloadCaptureRow, essentialFormulaStartCaptureRow]

/-- No essential-declaration static row is a normal body cursor. -/
theorem essentialDeclarationStaticRows_no_normal_body_carrier :
    essentialDeclarationStaticRows.all (fun a => !isNormalBodyCarrierShape a) = true := by
  decide +kernel

/-- No essential-declaration static row contains a variable-headed expression. -/
theorem essentialDeclarationStaticRows_fixedExpressionHeads :
    essentialDeclarationStaticRows.all fixedExpressionHeads = true := by
  decide +kernel

theorem essentialDeclarationRules_extract_exact :
    essentialDeclarationRules.filterMap extractSupportedSourceExecFact =
      essentialDeclarationDirectives := by
  rfl

theorem essentialLookupStaticRows_not_proofNeutral
    {row : Atom} (member : row ∈ essentialLookupStaticRows) :
    isProofNeutralInitialAtom row = false := by
  simp only [essentialLookupStaticRows, List.mem_cons, List.not_mem_nil,
    or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact objectLookupFoundContinuationRow_not_proofNeutral _ _ _
  · exact objectLookupFoundContinuationRow_not_proofNeutral _ _ _
  · exact objectLookupFoundContinuationRow_not_proofNeutral _ _ _
  · exact objectLookupMissingContinuationRow_not_proofNeutral _ _

theorem essentialFormulaContinuationStaticRows_not_proofNeutral
    {row : Atom} (member : row ∈ essentialFormulaContinuationStaticRows) :
    isProofNeutralInitialAtom row = false := by
  simp only [essentialFormulaContinuationStaticRows, List.mem_cons,
    List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact formulaValidationFaultContinuationRow_not_proofNeutral _ _
  · exact formulaValidationCompleteContinuationRow_not_proofNeutral _ _

@[simp] theorem essentialSourceReloadCaptureRow_not_proofNeutral :
    isProofNeutralInitialAtom essentialSourceReloadCaptureRow = false := by
  exact verifier_owned_internal_prefix_not_proofNeutral
    "mm-internal-source-essential-reload" [sourceVerifierReloadRule]
      (by decide)

@[simp] theorem essentialFormulaStartCaptureRow_not_proofNeutral :
    isProofNeutralInitialAtom essentialFormulaStartCaptureRow = false := by
  exact verifier_owned_internal_prefix_not_proofNeutral
    "mm-internal-source-essential-formula-start" [validationStartRule]
      (by decide)

/-! ## Positive and hostile controls -/

protected def fixtureSpan (start stop : Nat) : LocatedByteSpan :=
  { fileId := "essential.mm", start, stop }

protected def fixtureName (name : String) (start stop : Nat) : LocatedName :=
  { span := MM2SourceEssentialDeclaration.fixtureSpan start stop, name }

protected def fixtureSite : LocatedByteSpan := MM2SourceEssentialDeclaration.fixtureSpan 0 2
protected def fixtureLabel : LocatedName := MM2SourceEssentialDeclaration.fixtureName "ex" 3 5
protected def fixtureTypecode : LocatedName := MM2SourceEssentialDeclaration.fixtureName "wff" 6 9
protected def fixtureVariable : LocatedName := MM2SourceEssentialDeclaration.fixtureName "x" 10 11
protected def fixtureTerminator : LocatedByteSpan := MM2SourceEssentialDeclaration.fixtureSpan 12 14
protected def fixtureBody : List LocatedName := [MM2SourceEssentialDeclaration.fixtureVariable]
protected def fixtureStatement : RawStatement :=
  .essential MM2SourceEssentialDeclaration.fixtureSite MM2SourceEssentialDeclaration.fixtureLabel MM2SourceEssentialDeclaration.fixtureTypecode MM2SourceEssentialDeclaration.fixtureBody
    MM2SourceEssentialDeclaration.fixtureTerminator
protected def fixtureFormula : ConstantHeadedFormula :=
  { typecode := "wff", body := [.var "x"] }
protected def fixtureFormulaAtom : Atom := formulaAtom MM2SourceEssentialDeclaration.fixtureFormula
protected def fixtureOwner : Atom := .symbol "essential-source"
protected def fixtureObjectEntries : List ObjectOccurrence :=
  [{ kind := .constant, occurrence := MM2SourceEssentialDeclaration.fixtureTypecode },
   { kind := .variable, occurrence := MM2SourceEssentialDeclaration.fixtureVariable }]
protected def fixtureObjectFrontier : Atom :=
  objectFrontierKey MM2SourceEssentialDeclaration.fixtureObjectEntries
protected def fixtureCandidate : Atom :=
  essentialCandidateAtom MM2SourceEssentialDeclaration.fixtureOwner 2 3 MM2SourceEssentialDeclaration.fixtureStatement MM2SourceEssentialDeclaration.fixtureLabel
    MM2SourceEssentialDeclaration.fixtureFormulaAtom
protected def fixtureCurrent : Atom :=
  .expression
    [.symbol "mm-source-current", MM2SourceEssentialDeclaration.fixtureOwner, natAtom 2, natAtom 3,
      rawStatementAtom MM2SourceEssentialDeclaration.fixtureStatement, .symbol "dispatch-input",
      .symbol "dispatch-output"]

protected def fixturePlan : StatementActionPlan :=
  { position := 2
    nextPosition := 3
    statement := MM2SourceEssentialDeclaration.fixtureStatement
    gate := .immediate
    actions :=
      [.add (hypothesisLookupRow MM2SourceEssentialDeclaration.fixtureOwner
        (.essential "ex" MM2SourceEssentialDeclaration.fixtureFormula))] }

@[simp] theorem essentialCandidateRow?_fixturePlan :
    essentialCandidateRow? MM2SourceEssentialDeclaration.fixtureOwner MM2SourceEssentialDeclaration.fixturePlan =
      some MM2SourceEssentialDeclaration.fixtureCandidate := by
  rfl

protected def startCanaryAtoms : List Atom :=
  [essentialStartRule, MM2SourceEssentialDeclaration.fixtureCurrent, MM2SourceEssentialDeclaration.fixtureCandidate,
   objectFrontierAtom MM2SourceEssentialDeclaration.fixtureOwner MM2SourceEssentialDeclaration.fixtureObjectFrontier]

protected def startCanarySpace : Space := MM2SourceEssentialDeclaration.startCanaryAtoms.toFinset

private theorem startCanaryAtoms_nodup : MM2SourceEssentialDeclaration.startCanaryAtoms.Nodup := by
  decide +kernel

private theorem startCanaryAtoms_supported :
    cSupportedSourceExecFacts MM2SourceEssentialDeclaration.startCanaryAtoms =
      [essentialStartDirective] := by
  rfl

theorem startCanary_selects_directive :
    selectNextScheduled (supportedSourceExecFactsOfSpace MM2SourceEssentialDeclaration.startCanarySpace) =
      some essentialStartDirective := by
  exact reflective_selects_of_computable_supported_singleton
    MM2SourceEssentialDeclaration.startCanaryAtoms essentialStartDirective startCanaryAtoms_nodup
    startCanaryAtoms_supported

theorem startCanary_inhabits_target_native_type :
    (Mettapedia.OSLF.Framework.GSLTTypeSynthesis.gsltOSLF
      (reflectiveSourceExecGSLT .leaveInert)).satisfies MM2SourceEssentialDeclaration.startCanarySpace
      (reflectiveSourceExecExactTargetNativeType
        (fireReflectiveSourceExecFact MM2SourceEssentialDeclaration.startCanarySpace
          essentialStartDirective)).pred := by
  exact reflective_event_inhabits_exact_target
    (reflectiveEventOfSelected startCanary_selects_directive)

protected def fixtureRequest : Atom :=
  essentialRequestAtom MM2SourceEssentialDeclaration.fixtureOwner 2 3 MM2SourceEssentialDeclaration.fixtureStatement MM2SourceEssentialDeclaration.fixtureLabel
    MM2SourceEssentialDeclaration.fixtureTypecode MM2SourceEssentialDeclaration.fixtureBody MM2SourceEssentialDeclaration.fixtureFormulaAtom

protected def expectedLabelLookup : Atom :=
  keyedLookupAtom MM2SourceEssentialDeclaration.fixtureOwner essentialLabelLookupKey MM2SourceEssentialDeclaration.fixtureRequest
    MM2SourceEssentialDeclaration.fixtureLabel objectRootKey MM2SourceEssentialDeclaration.fixtureObjectFrontier

theorem startCanary_emits_exact_label_lookup :
    MM2SourceEssentialDeclaration.expectedLabelLookup ∈
      cFireReflectiveSourceExecFact MM2SourceEssentialDeclaration.startCanaryAtoms
        essentialStartDirective := by
  decide +kernel

protected def fixtureControl : Atom :=
  essentialControlAtom MM2SourceEssentialDeclaration.fixtureOwner 2 3 MM2SourceEssentialDeclaration.fixtureStatement MM2SourceEssentialDeclaration.fixtureLabel
    MM2SourceEssentialDeclaration.fixtureTypecode MM2SourceEssentialDeclaration.fixtureBody MM2SourceEssentialDeclaration.fixtureFormulaAtom

protected def fixtureComplete : Atom :=
  formulaValidationCompleteAtom MM2SourceEssentialDeclaration.fixtureOwner 2
    essentialFormulaValidationKey MM2SourceEssentialDeclaration.fixtureTypecode MM2SourceEssentialDeclaration.fixtureBody MM2SourceEssentialDeclaration.fixtureFormulaAtom

protected def fixtureHypothesisFrontier : Atom := objectRootKey

protected def commitCanaryAtoms : List Atom :=
  [essentialCommitRule, MM2SourceEssentialDeclaration.fixtureControl, MM2SourceEssentialDeclaration.fixtureComplete,
   objectFrontierAtom MM2SourceEssentialDeclaration.fixtureOwner MM2SourceEssentialDeclaration.fixtureObjectFrontier,
   sourceActivityFrontierAtom
     (activeHypothesisLedgerOwner MM2SourceEssentialDeclaration.fixtureOwner) MM2SourceEssentialDeclaration.fixtureHypothesisFrontier,
   essentialSourceReloadCaptureRow]

protected def commitCanarySpace : Space := MM2SourceEssentialDeclaration.commitCanaryAtoms.toFinset

private theorem commitCanaryAtoms_nodup : MM2SourceEssentialDeclaration.commitCanaryAtoms.Nodup := by
  decide +kernel

private theorem commitCanaryAtoms_supported :
    cSupportedSourceExecFacts MM2SourceEssentialDeclaration.commitCanaryAtoms =
      [essentialCommitDirective] := by
  rfl

theorem commitCanary_selects_directive :
    selectNextScheduled (supportedSourceExecFactsOfSpace MM2SourceEssentialDeclaration.commitCanarySpace) =
      some essentialCommitDirective := by
  exact reflective_selects_of_computable_supported_singleton
    MM2SourceEssentialDeclaration.commitCanaryAtoms essentialCommitDirective commitCanaryAtoms_nodup
    commitCanaryAtoms_supported

theorem commitCanary_inhabits_target_native_type :
    (Mettapedia.OSLF.Framework.GSLTTypeSynthesis.gsltOSLF
      (reflectiveSourceExecGSLT .leaveInert)).satisfies MM2SourceEssentialDeclaration.commitCanarySpace
      (reflectiveSourceExecExactTargetNativeType
        (fireReflectiveSourceExecFact MM2SourceEssentialDeclaration.commitCanarySpace
          essentialCommitDirective)).pred := by
  exact reflective_event_inhabits_exact_target
    (reflectiveEventOfSelected commitCanary_selects_directive)

theorem commitCanary_publishes_exact_runtime_row :
    hypothesisLookupRow MM2SourceEssentialDeclaration.fixtureOwner (.essential "ex" MM2SourceEssentialDeclaration.fixtureFormula) ∈
      cFireReflectiveSourceExecFact MM2SourceEssentialDeclaration.commitCanaryAtoms
        essentialCommitDirective := by
  decide +kernel

theorem commitCanary_extends_active_scope_with_same_row :
    activeHypothesisLinkAtom MM2SourceEssentialDeclaration.fixtureOwner MM2SourceEssentialDeclaration.fixtureHypothesisFrontier
        (locatedNameAtom MM2SourceEssentialDeclaration.fixtureLabel)
        (.essential "ex" MM2SourceEssentialDeclaration.fixtureFormula) ∈
      cFireReflectiveSourceExecFact MM2SourceEssentialDeclaration.commitCanaryAtoms
        essentialCommitDirective := by
  decide +kernel

protected def fixtureFault : Atom :=
  formulaValidationFaultAtom MM2SourceEssentialDeclaration.fixtureOwner 2 essentialFormulaValidationKey
    MM2SourceEssentialDeclaration.fixtureTypecode MM2SourceEssentialDeclaration.fixtureBody MM2SourceEssentialDeclaration.fixtureFormulaAtom "body-tag-mismatch"

protected def faultCanaryAtoms : List Atom :=
  [essentialFormulaFaultRule, MM2SourceEssentialDeclaration.fixtureControl, MM2SourceEssentialDeclaration.fixtureFault]

theorem formulaFaultCanary_rejects_without_runtime_publication :
    (.expression
        [.symbol "mm-source-statement-rejected", MM2SourceEssentialDeclaration.fixtureOwner, natAtom 2,
          rawStatementAtom MM2SourceEssentialDeclaration.fixtureStatement,
          .symbol "invalid-essential-formula",
          .symbol "body-tag-mismatch"] ∈
        cFireReflectiveSourceExecFact MM2SourceEssentialDeclaration.faultCanaryAtoms
          essentialFormulaFaultDirective) ∧
      hypothesisLookupRow MM2SourceEssentialDeclaration.fixtureOwner (.essential "ex" MM2SourceEssentialDeclaration.fixtureFormula) ∉
        cFireReflectiveSourceExecFact MM2SourceEssentialDeclaration.faultCanaryAtoms
          essentialFormulaFaultDirective := by
  decide +kernel

section AxiomAudit

#print axioms essentialDeclaration_inhabits_source_native_type
#print axioms essentialCandidateAtom_proofNeutral
#print axioms essentialCandidateRow?_proofNeutral
#print axioms essentialCandidateRows_all_proofNeutral
#print axioms essentialCandidateRow?_fixturePlan
#print axioms essentialDeclarationRules_extract_exact
#print axioms essentialLookupStaticRows_not_proofNeutral
#print axioms essentialFormulaContinuationStaticRows_not_proofNeutral
#print axioms essentialSourceReloadCaptureRow_not_proofNeutral
#print axioms essentialFormulaStartCaptureRow_not_proofNeutral
#print axioms startCanary_selects_directive
#print axioms startCanary_inhabits_target_native_type
#print axioms startCanary_emits_exact_label_lookup
#print axioms commitCanary_selects_directive
#print axioms commitCanary_inhabits_target_native_type
#print axioms commitCanary_publishes_exact_runtime_row
#print axioms commitCanary_extends_active_scope_with_same_row
#print axioms formulaFaultCanary_rejects_without_runtime_publication

end AxiomAudit

end Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration
