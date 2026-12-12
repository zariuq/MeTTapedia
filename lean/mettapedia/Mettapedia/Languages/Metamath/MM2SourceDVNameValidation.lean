module

public import Mettapedia.Languages.Metamath.MM2SourceDVPairCommit
public import Mettapedia.Languages.Metamath.MM2SourceVariableDeclaration

import all Mettapedia.Languages.Metamath.MM2SourceDVPairCommit
import all Mettapedia.Languages.Metamath.MM2SourceScopeExecution
import all Mettapedia.Languages.Metamath.MM2SourceObjectLookup
import all Mettapedia.Languages.Metamath.MM2SourceDVOccurrenceLookup
import all Mettapedia.GSLT.Core.FiniteOccurrenceLookup
import all Mettapedia.Languages.Metamath.MM2OrderedEventVerifier
import all Mettapedia.Languages.Metamath.MM2SourceActionPlan
import all Mettapedia.Languages.Metamath.MM2DataEncoding
import all Mettapedia.Languages.Metamath.MM2SourceEventTransformation
import all Mettapedia.Languages.ProcessCalculi.MORK.ReflectiveExecution
import all Mettapedia.GSLT.LanguageDef.InferenceLanguageWireFormat
import all Mettapedia.Languages.ProcessCalculi.MORK.MM2Surface
import all Mettapedia.Languages.Metamath.MM2NormalLabelInventory
import all Mettapedia.Languages.Metamath.SourceGSLTRawSourceComposition
import all Mettapedia.OSLF.MeTTaIL.ContextualStep
import all Mettapedia.OSLF.MeTTaIL.DerivedContexts
import all Mettapedia.GSLT.Core.ClosureCriteria
import all Mettapedia.Languages.ProcessCalculi.MORK.GSLTSemantics
import all Mettapedia.GSLT.LanguageDef.CertificateGSLTWireFormat
import all Mettapedia.Languages.Metamath.SourceGSLTIncludeDAG
import all Mettapedia.Languages.Metamath.SourceGSLTStatementPlan
import all Mettapedia.Languages.Metamath.InferenceProjectionInvariants
import all Mettapedia.Languages.Metamath.SourceGSLTRawByteLexical
import all Mettapedia.Languages.ProcessCalculi.MORK.MeTTaILBridge
import all Mettapedia.OSLF.MeTTaIL.Engine
import all Mettapedia.OSLF.MeTTaIL.Syntax
import all Mettapedia.GSLT.Core.Composition
import all Mettapedia.Languages.ProcessCalculi.MORK.WorkQueueExec
import all Mettapedia.Languages.ProcessCalculi.MORK.Conformance
import all Mettapedia.GSLT.LanguageDef.CarrierWellSorted
import all Mettapedia.GSLT.Parsing.ClassAwareParserPackCorrespondence
import all Mettapedia.GSLT.Parsing.LanguageDefSyntaxCorrespondence
import all Mettapedia.GSLT.Parsing.PresentationExprSemantics
import all Mettapedia.Languages.Metamath.InferenceOneShotByteLog
import all Mettapedia.GSLT.Parsing.SeparatorPlanCorrespondence
import all Mettapedia.OSLF.MeTTaIL.Match
import all Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical
import all Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution
import all Mettapedia.OSLF.MeTTaIL.Substitution
import all Mettapedia.OSLF.MeTTaIL.Syntax.Surface
import all Mettapedia.Util.LinearHash
import all Mettapedia.Tools.ExposedRepr
import all Mettapedia.Tools.ConstructorMatcher
import all Mettapedia.GSLT.LanguageDef.CertificateGSLTOpenDAG
import all Mettapedia.Languages.ProcessCalculi.MORK.Space
import all Mettapedia.GSLT.LanguageDef.CalculusAsLanguage
import all Mettapedia.GSLT.LanguageDef.EquationSemantics
import all Mettapedia.GSLT.LanguageDef.WellSortedChecker
import all Mettapedia.GSLT.LanguageDef.GrammarInferenceExtraction
import all Mettapedia.OSLF.MeTTaIL.ScopedPattern
import all Mettapedia.OSLF.MeTTaIL.PatternCode
import all Mettapedia.Languages.ProcessCalculi.RhoCalculus.SemanticSubstitution
import all Mettapedia.Data.List.EraseDups
import all Mettapedia.Languages.Metamath.SourceInferenceOperationalAdequacy
import all Mettapedia.OSLF.Formula
@[expose] public section

/-!
# Active-name validation for Metamath `$d` statements in ordinary MM2

Before any disjoint pair can be committed, every located name in the current
`$d` statement must be found in the active-variable ledger as a variable.  A
successful scan emits one verifier-owned marker per exact source occurrence
and a completion marker.  It changes no durable source ledger.

The pair validator consumes these markers and separately checks arity,
within-statement uniqueness, pair order, and pair count.  This separation lets
an inactive name stop the transaction before any pair capability is published.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.Metamath.MM2SourceDVNameValidation

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.Metamath.MM2DataEncoding
open Mettapedia.Languages.Metamath.MM2OrderedEventVerifier
open Mettapedia.Languages.Metamath.MM2SourceEventTransformation
open Mettapedia.Languages.Metamath.MM2SourceObjectLookup
open Mettapedia.Languages.Metamath.MM2SourceVariableDeclaration
open Mettapedia.Languages.Metamath.SourceGSLTRawByteLexical
open Mettapedia.Languages.Metamath.SourceGSLTRawSourceComposition
open Mettapedia.Languages.ProcessCalculi.MORK
open Mettapedia.Languages.ProcessCalculi.MORK.Conformance.Computable
open Mettapedia.Languages.ProcessCalculi.MORK.ReflectiveComputable
open Mettapedia.Languages.ProcessCalculi.MORK.WQComputable

/-! ## Protected controls and observations -/

def dvNameValidationRequestAtom (owner : Atom)
    (statementPosition : Nat) : Atom :=
  .expression
    [.symbol "mm-internal-source-dv-name-validation-request", owner,
      natAtom statementPosition]

def dvNameValidatedAtom (owner : Atom) (statementPosition : Nat)
    (name : LocatedName) : Atom :=
  .expression
    [.symbol "mm-internal-source-dv-name-validated", owner,
      natAtom statementPosition, locatedNameAtom name]

def dvNameValidationCompleteAtom (owner : Atom)
    (statementPosition : Nat) : Atom :=
  .expression
    [.symbol "mm-internal-source-dv-name-validation-complete", owner,
      natAtom statementPosition]

def dvNameValidationFaultAtom (owner : Atom) (statementPosition : Nat)
    (reason : String) : Atom :=
  .expression
    [.symbol "mm-internal-source-dv-name-validation-fault", owner,
      natAtom statementPosition, .symbol reason]

@[simp] theorem dvNameValidationRequestAtom_not_proofNeutral
    (owner : Atom) (statementPosition : Nat) :
    isProofNeutralInitialAtom
      (dvNameValidationRequestAtom owner statementPosition) = false := by
  exact verifier_owned_internal_prefix_not_proofNeutral
    "mm-internal-source-dv-name-validation-request"
    [owner, natAtom statementPosition] (by decide)

@[simp] theorem dvNameValidatedAtom_not_proofNeutral
    (owner : Atom) (statementPosition : Nat) (name : LocatedName) :
    isProofNeutralInitialAtom
      (dvNameValidatedAtom owner statementPosition name) = false := by
  exact verifier_owned_internal_prefix_not_proofNeutral
    "mm-internal-source-dv-name-validated"
    [owner, natAtom statementPosition, locatedNameAtom name] (by decide)

/-! ## Exact active-ledger scan -/

protected def location (priority name : String) : Atom :=
  .expression [.symbol priority, .symbol name]

protected def startLocation :=
  MM2SourceDVNameValidation.location "02" "mm-source-dv-name-validation-start"
protected def arityEmptyLocation :=
  MM2SourceDVNameValidation.location "02" "mm-source-dv-name-validation-arity-empty"
protected def aritySingleLocation :=
  MM2SourceDVNameValidation.location "02" "mm-source-dv-name-validation-arity-single"
protected def foundMoreLocation :=
  MM2SourceDVNameValidation.location "03" "mm-source-dv-name-validation-found-more"
protected def foundLastLocation :=
  MM2SourceDVNameValidation.location "03" "mm-source-dv-name-validation-found-last"
protected def missingLocation :=
  MM2SourceDVNameValidation.location "03" "mm-source-dv-name-validation-missing"
protected def constantLocation :=
  MM2SourceDVNameValidation.location "03" "mm-source-dv-name-validation-constant"
protected def labelLocation :=
  MM2SourceDVNameValidation.location "03" "mm-source-dv-name-validation-label"
protected def reloadLocation :=
  MM2SourceDVNameValidation.location "36" "mm-source-dv-name-validation-reload"

protected def nilTemplate : Atom := .expression [.symbol "mm-nil"]

protected def locatedNameTemplate (stem : String) : Atom :=
  .expression
    [.symbol "mm-source-name", .var (stem ++ "-span"),
      .var (stem ++ "-name")]

protected def candidateTemplate : Atom := MM2SourceDVNameValidation.locatedNameTemplate "candidate"
protected def nextTemplate : Atom := MM2SourceDVNameValidation.locatedNameTemplate "next"

protected def validNamesTemplate : Atom :=
  .expression
    [.symbol "mm-cons", MM2SourceDVNameValidation.candidateTemplate,
      .expression [.symbol "mm-cons", MM2SourceDVNameValidation.nextTemplate, .var "after-next"]]

protected def emptyStatementTemplate : Atom :=
  .expression
    [.symbol "mm-source-dv", .var "declaration-site", MM2SourceDVNameValidation.nilTemplate,
      .var "declaration-terminator"]

protected def singleStatementTemplate : Atom :=
  .expression
    [.symbol "mm-source-dv", .var "declaration-site",
      .expression [.symbol "mm-cons", MM2SourceDVNameValidation.candidateTemplate, MM2SourceDVNameValidation.nilTemplate],
      .var "declaration-terminator"]

protected def validStatementTemplate : Atom :=
  .expression
    [.symbol "mm-source-dv", .var "declaration-site", MM2SourceDVNameValidation.validNamesTemplate,
      .var "declaration-terminator"]

protected def currentTemplate (statement : Atom) : Atom :=
  .expression
    [.symbol "mm-source-current", .var "source",
      .var "statement-position", .var "next-statement-position", statement,
      .var "dispatch-input", .var "dispatch-output"]

protected def requestTemplate : Atom :=
  .expression
    [.symbol "mm-internal-source-dv-name-validation-request",
      .var "source", .var "statement-position"]

protected def activeOwnerTemplate : Atom :=
  .expression [.symbol "mm-source-active-variable-ledger", .var "source"]

protected def activeFrontierTemplate : Atom :=
  .expression
    [.symbol "mm-source-object-frontier", MM2SourceDVNameValidation.activeOwnerTemplate,
      .var "active-frontier"]

protected def controlTemplate (candidate remaining : Atom) : Atom :=
  .expression
    [.symbol "mm-internal-source-dv-name-validation", .var "source",
      .var "statement-position", candidate, remaining,
      .var "active-frontier"]

protected def initialControlTemplate : Atom :=
  MM2SourceDVNameValidation.controlTemplate MM2SourceDVNameValidation.candidateTemplate
    (.expression
      [.symbol "mm-cons", MM2SourceDVNameValidation.nextTemplate, .var "after-next"])

protected def moreControlTemplate : Atom :=
  MM2SourceDVNameValidation.controlTemplate MM2SourceDVNameValidation.candidateTemplate
    (.expression
      [.symbol "mm-cons", MM2SourceDVNameValidation.nextTemplate, .var "remaining-after-next"])

protected def lastControlTemplate : Atom :=
  MM2SourceDVNameValidation.controlTemplate MM2SourceDVNameValidation.candidateTemplate MM2SourceDVNameValidation.nilTemplate

protected def nextControlTemplate : Atom :=
  MM2SourceDVNameValidation.controlTemplate MM2SourceDVNameValidation.nextTemplate (.var "remaining-after-next")

protected def anyControlTemplate : Atom :=
  MM2SourceDVNameValidation.controlTemplate MM2SourceDVNameValidation.candidateTemplate (.var "remaining-names")

protected def lookupTemplate (control candidate : Atom) : Atom :=
  .expression
    [.symbol "mm-source-object-lookup", MM2SourceDVNameValidation.activeOwnerTemplate, control,
      candidate, objectRootKey, .var "active-frontier"]

protected def foundTemplate (control candidate kind : Atom) : Atom :=
  .expression
    [.symbol "mm-source-object-found", MM2SourceDVNameValidation.activeOwnerTemplate, control,
      candidate,
      .expression
        [.symbol "mm-source-object-entry", kind,
          .expression
            [.symbol "mm-source-name", .var "active-span",
              .var "candidate-name"]]]

protected def missingTemplate (control candidate : Atom) : Atom :=
  .expression
    [.symbol "mm-source-object-missing", MM2SourceDVNameValidation.activeOwnerTemplate, control,
      candidate]

protected def validatedTemplate : Atom :=
  .expression
    [.symbol "mm-internal-source-dv-name-validated", .var "source",
      .var "statement-position", MM2SourceDVNameValidation.candidateTemplate]

protected def completeTemplate : Atom :=
  .expression
    [.symbol "mm-internal-source-dv-name-validation-complete",
      .var "source", .var "statement-position"]

protected def faultTemplate (reason : String) : Atom :=
  .expression
    [.symbol "mm-internal-source-dv-name-validation-fault",
      .var "source", .var "statement-position", .symbol reason]

protected def objectReloadTemplate : Atom :=
  .expression [.symbol "mm-reload-source-object-lookup", MM2SourceDVNameValidation.activeOwnerTemplate]

protected def reloadTriggerTemplate : Atom :=
  .expression [.symbol "mm-reload-source-dv-name-validation", .var "source"]

def dvNameValidationReloadTriggerAtom (owner : Atom) : Atom :=
  .expression [.symbol "mm-reload-source-dv-name-validation", owner]

protected def selfTemplate (loc : Atom) (stem : String) : Atom :=
  .expression
    [.symbol "exec", loc, .var (stem ++ "-input"),
      .var (stem ++ "-output")]

protected def sinkAtom : Sink → Atom
  | .add atom => .expression [.symbol "+", atom]
  | .remove atom => .expression [.symbol "-", atom]
  | .head count atom => .expression [.symbol "head", natAtom count, atom]
  | .tail count atom => .expression [.symbol "tail", natAtom count, atom]

protected def mkRule (loc : Atom) (patterns : List Atom)
    (sinks : List Sink) : Atom :=
  .expression
    [.symbol "exec", loc, .expression (.symbol "," :: patterns),
      .expression (.symbol "O" :: sinks.map MM2SourceDVNameValidation.sinkAtom)]

protected def mkCompatDirective (atom loc : Atom) (priority : Nat)
    (name : String) (patterns : List Atom) (sinks : List Sink) :
    SourceExecFact :=
  { atom
    loc
    rule :=
      { priority
        name
        input := .compat (mkPattern patterns)
        guards := []
        tmpl := mkTemplate sinks } }

protected def startSelf : Atom :=
  MM2SourceDVNameValidation.selfTemplate MM2SourceDVNameValidation.startLocation "dv-name-validation-start"
protected def startPatterns : List Atom :=
  [MM2SourceDVNameValidation.startSelf, MM2SourceDVNameValidation.requestTemplate, MM2SourceDVNameValidation.currentTemplate MM2SourceDVNameValidation.validStatementTemplate,
    MM2SourceDVNameValidation.activeFrontierTemplate]
protected def startSinks : List Sink :=
  [.add MM2SourceDVNameValidation.startSelf, .remove MM2SourceDVNameValidation.requestTemplate,
    .add (MM2SourceDVNameValidation.lookupTemplate MM2SourceDVNameValidation.initialControlTemplate MM2SourceDVNameValidation.candidateTemplate),
    .add MM2SourceDVNameValidation.objectReloadTemplate, .add MM2SourceDVNameValidation.reloadTriggerTemplate]

def validationStartRule : Atom := MM2SourceDVNameValidation.mkRule MM2SourceDVNameValidation.startLocation MM2SourceDVNameValidation.startPatterns MM2SourceDVNameValidation.startSinks
def validationStartDirective : SourceExecFact :=
  MM2SourceDVNameValidation.mkCompatDirective validationStartRule MM2SourceDVNameValidation.startLocation 2
    "mm-source-dv-name-validation-start" MM2SourceDVNameValidation.startPatterns MM2SourceDVNameValidation.startSinks

protected def arityRuleFor (loc : Atom) (stem : String) (statement : Atom)
    (reason : String) : Atom × SourceExecFact :=
  let self := MM2SourceDVNameValidation.selfTemplate loc stem
  let patterns := [self, MM2SourceDVNameValidation.requestTemplate, MM2SourceDVNameValidation.currentTemplate statement]
  let sinks : List Sink :=
    [.add self, .remove MM2SourceDVNameValidation.requestTemplate, .add (MM2SourceDVNameValidation.faultTemplate reason)]
  let atom := MM2SourceDVNameValidation.mkRule loc patterns sinks
  (atom, MM2SourceDVNameValidation.mkCompatDirective atom loc 2 stem patterns sinks)

def validationArityEmptyRule : Atom :=
  (MM2SourceDVNameValidation.arityRuleFor MM2SourceDVNameValidation.arityEmptyLocation
    "mm-source-dv-name-validation-arity-empty" MM2SourceDVNameValidation.emptyStatementTemplate
    "arity").1
def validationArityEmptyDirective : SourceExecFact :=
  (MM2SourceDVNameValidation.arityRuleFor MM2SourceDVNameValidation.arityEmptyLocation
    "mm-source-dv-name-validation-arity-empty" MM2SourceDVNameValidation.emptyStatementTemplate
    "arity").2

def validationAritySingleRule : Atom :=
  (MM2SourceDVNameValidation.arityRuleFor MM2SourceDVNameValidation.aritySingleLocation
    "mm-source-dv-name-validation-arity-single" MM2SourceDVNameValidation.singleStatementTemplate
    "arity").1
def validationAritySingleDirective : SourceExecFact :=
  (MM2SourceDVNameValidation.arityRuleFor MM2SourceDVNameValidation.aritySingleLocation
    "mm-source-dv-name-validation-arity-single" MM2SourceDVNameValidation.singleStatementTemplate
    "arity").2

protected def foundRuleFor (loc : Atom) (stem : String) (control : Atom)
    (more : Bool) : Atom × SourceExecFact :=
  let self := MM2SourceDVNameValidation.selfTemplate loc stem
  let found := MM2SourceDVNameValidation.foundTemplate control MM2SourceDVNameValidation.candidateTemplate
    (.symbol "mm-source-object-variable")
  let patterns := [self, found]
  let sinks : List Sink :=
    if more then
      [.add self, .remove found, .add MM2SourceDVNameValidation.validatedTemplate,
        .add (MM2SourceDVNameValidation.lookupTemplate MM2SourceDVNameValidation.nextControlTemplate MM2SourceDVNameValidation.nextTemplate),
        .add MM2SourceDVNameValidation.objectReloadTemplate, .add MM2SourceDVNameValidation.reloadTriggerTemplate]
    else
      [.add self, .remove found, .add MM2SourceDVNameValidation.validatedTemplate,
        .add MM2SourceDVNameValidation.completeTemplate]
  let atom := MM2SourceDVNameValidation.mkRule loc patterns sinks
  (atom, MM2SourceDVNameValidation.mkCompatDirective atom loc 3 stem patterns sinks)

def validationFoundMoreRule : Atom :=
  (MM2SourceDVNameValidation.foundRuleFor MM2SourceDVNameValidation.foundMoreLocation
    "mm-source-dv-name-validation-found-more" MM2SourceDVNameValidation.moreControlTemplate true).1
def validationFoundMoreDirective : SourceExecFact :=
  (MM2SourceDVNameValidation.foundRuleFor MM2SourceDVNameValidation.foundMoreLocation
    "mm-source-dv-name-validation-found-more" MM2SourceDVNameValidation.moreControlTemplate true).2

def validationFoundLastRule : Atom :=
  (MM2SourceDVNameValidation.foundRuleFor MM2SourceDVNameValidation.foundLastLocation
    "mm-source-dv-name-validation-found-last" MM2SourceDVNameValidation.lastControlTemplate false).1
def validationFoundLastDirective : SourceExecFact :=
  (MM2SourceDVNameValidation.foundRuleFor MM2SourceDVNameValidation.foundLastLocation
    "mm-source-dv-name-validation-found-last" MM2SourceDVNameValidation.lastControlTemplate false).2

protected def failureRuleFor (loc : Atom) (stem reason : String)
    (observation : Atom) : Atom × SourceExecFact :=
  let self := MM2SourceDVNameValidation.selfTemplate loc stem
  let patterns := [self, observation]
  let sinks : List Sink :=
    [.add self, .remove observation, .add (MM2SourceDVNameValidation.faultTemplate reason)]
  let atom := MM2SourceDVNameValidation.mkRule loc patterns sinks
  (atom, MM2SourceDVNameValidation.mkCompatDirective atom loc 3 stem patterns sinks)

def validationMissingRule : Atom :=
  (MM2SourceDVNameValidation.failureRuleFor MM2SourceDVNameValidation.missingLocation "mm-source-dv-name-validation-missing"
    "inactive-variable"
    (MM2SourceDVNameValidation.missingTemplate MM2SourceDVNameValidation.anyControlTemplate MM2SourceDVNameValidation.candidateTemplate)).1
def validationMissingDirective : SourceExecFact :=
  (MM2SourceDVNameValidation.failureRuleFor MM2SourceDVNameValidation.missingLocation "mm-source-dv-name-validation-missing"
    "inactive-variable"
    (MM2SourceDVNameValidation.missingTemplate MM2SourceDVNameValidation.anyControlTemplate MM2SourceDVNameValidation.candidateTemplate)).2

protected def wrongKindRuleFor (loc : Atom) (stem : String)
    (kind : ObjectKind) : Atom × SourceExecFact :=
  MM2SourceDVNameValidation.failureRuleFor loc stem "wrong-active-kind"
    (MM2SourceDVNameValidation.foundTemplate MM2SourceDVNameValidation.anyControlTemplate MM2SourceDVNameValidation.candidateTemplate (objectKindAtom kind))

def validationConstantRule : Atom :=
  (MM2SourceDVNameValidation.wrongKindRuleFor MM2SourceDVNameValidation.constantLocation
    "mm-source-dv-name-validation-constant" .constant).1
def validationConstantDirective : SourceExecFact :=
  (MM2SourceDVNameValidation.wrongKindRuleFor MM2SourceDVNameValidation.constantLocation
    "mm-source-dv-name-validation-constant" .constant).2

def validationLabelRule : Atom :=
  (MM2SourceDVNameValidation.wrongKindRuleFor MM2SourceDVNameValidation.labelLocation
    "mm-source-dv-name-validation-label" .label).1
def validationLabelDirective : SourceExecFact :=
  (MM2SourceDVNameValidation.wrongKindRuleFor MM2SourceDVNameValidation.labelLocation
    "mm-source-dv-name-validation-label" .label).2

theorem extract_validationStartRule_exact :
    extractSupportedSourceExecFact validationStartRule =
      some validationStartDirective := by rfl
theorem extract_validationArityEmptyRule_exact :
    extractSupportedSourceExecFact validationArityEmptyRule =
      some validationArityEmptyDirective := by rfl
theorem extract_validationAritySingleRule_exact :
    extractSupportedSourceExecFact validationAritySingleRule =
      some validationAritySingleDirective := by rfl
theorem extract_validationFoundMoreRule_exact :
    extractSupportedSourceExecFact validationFoundMoreRule =
      some validationFoundMoreDirective := by rfl
theorem extract_validationFoundLastRule_exact :
    extractSupportedSourceExecFact validationFoundLastRule =
      some validationFoundLastDirective := by rfl
theorem extract_validationMissingRule_exact :
    extractSupportedSourceExecFact validationMissingRule =
      some validationMissingDirective := by rfl
theorem extract_validationConstantRule_exact :
    extractSupportedSourceExecFact validationConstantRule =
      some validationConstantDirective := by rfl
theorem extract_validationLabelRule_exact :
    extractSupportedSourceExecFact validationLabelRule =
      some validationLabelDirective := by rfl

def validationStepRules : List Atom :=
  [validationFoundMoreRule, validationFoundLastRule,
    validationMissingRule, validationConstantRule, validationLabelRule]

def validationStepDirectives : List SourceExecFact :=
  [validationFoundMoreDirective, validationFoundLastDirective,
    validationMissingDirective, validationConstantDirective,
    validationLabelDirective]

def validationRuleRow (rule : Atom) : Atom :=
  .expression [.symbol "mm-internal-source-dv-name-validation-rule", rule]

@[simp] theorem validationRuleRow_not_proofNeutral (rule : Atom) :
    isProofNeutralInitialAtom (validationRuleRow rule) = false := by
  exact verifier_owned_internal_prefix_not_proofNeutral
    "mm-internal-source-dv-name-validation-rule" [rule] (by decide)

def validationStaticRows : List Atom :=
  validationStepRules.map validationRuleRow

protected def reloadSelf : Atom :=
  MM2SourceDVNameValidation.selfTemplate MM2SourceDVNameValidation.reloadLocation "dv-name-validation-reload"
protected def reloadRuleTemplate : Atom :=
  .expression
    [.symbol "mm-internal-source-dv-name-validation-rule",
      .var "dv-name-validation-rule"]
protected def reloadPatterns : List Atom :=
  [MM2SourceDVNameValidation.reloadSelf, MM2SourceDVNameValidation.reloadTriggerTemplate, MM2SourceDVNameValidation.reloadRuleTemplate]
protected def reloadSinks : List Sink :=
  [.add MM2SourceDVNameValidation.reloadSelf, .remove MM2SourceDVNameValidation.reloadTriggerTemplate,
    .add (.var "dv-name-validation-rule")]

def validationReloadRule : Atom :=
  MM2SourceDVNameValidation.mkRule MM2SourceDVNameValidation.reloadLocation MM2SourceDVNameValidation.reloadPatterns MM2SourceDVNameValidation.reloadSinks
def validationReloadDirective : SourceExecFact :=
  MM2SourceDVNameValidation.mkCompatDirective validationReloadRule MM2SourceDVNameValidation.reloadLocation 36
    "mm-source-dv-name-validation-reload" MM2SourceDVNameValidation.reloadPatterns MM2SourceDVNameValidation.reloadSinks

theorem extract_validationReloadRule_exact :
    extractSupportedSourceExecFact validationReloadRule =
      some validationReloadDirective := by rfl

def validationRules : List Atom :=
  [validationStartRule, validationArityEmptyRule,
    validationAritySingleRule] ++ validationStepRules ++
      [validationReloadRule]

def validationDirectives : List SourceExecFact :=
  [validationStartDirective, validationArityEmptyDirective,
    validationAritySingleDirective] ++ validationStepDirectives ++
      [validationReloadDirective]

theorem validationRules_extract_exact :
    validationRules.filterMap extractSupportedSourceExecFact =
      validationDirectives := by
  rfl

/-! ## Complete active-name trace and negative controls -/

protected def fixtureOwner : Atom := .symbol "dv-name-validation-source"
protected def fixtureSpan (start stop : Nat) : LocatedByteSpan :=
  { fileId := "dv-name-validation.mm", start, stop }
protected def fixtureName (name : String) (start : Nat) : LocatedName :=
  { span := MM2SourceDVNameValidation.fixtureSpan start (start + 1), name }
protected def xName : LocatedName := MM2SourceDVNameValidation.fixtureName "x" 3
protected def yName : LocatedName := MM2SourceDVNameValidation.fixtureName "y" 5
protected def zName : LocatedName := MM2SourceDVNameValidation.fixtureName "z" 7
protected def fixtureStatement : RawStatement :=
  .djDecl (MM2SourceDVNameValidation.fixtureSpan 0 2) [MM2SourceDVNameValidation.xName, MM2SourceDVNameValidation.yName, MM2SourceDVNameValidation.zName] (MM2SourceDVNameValidation.fixtureSpan 9 11)
protected def fixtureRequest : Atom :=
  dvNameValidationRequestAtom MM2SourceDVNameValidation.fixtureOwner 0

def dvNameValidationControlAtom (owner : Atom) (statementPosition : Nat)
    (candidate : LocatedName) (remaining : List LocatedName)
    (activeFrontier : Atom) : Atom :=
  .expression
    [.symbol "mm-internal-source-dv-name-validation", owner,
      natAtom statementPosition, locatedNameAtom candidate,
      listAtom locatedNameAtom remaining, activeFrontier]

protected def fixtureActiveEntries : List ObjectOccurrence :=
  [activeOccurrenceEntry MM2SourceDVNameValidation.xName, activeOccurrenceEntry MM2SourceDVNameValidation.yName,
    activeOccurrenceEntry MM2SourceDVNameValidation.zName]

protected def fixtureActiveFrontier : Atom :=
  objectFrontierKey MM2SourceDVNameValidation.fixtureActiveEntries

protected def xControl : Atom :=
  dvNameValidationControlAtom MM2SourceDVNameValidation.fixtureOwner 0 MM2SourceDVNameValidation.xName [MM2SourceDVNameValidation.yName, MM2SourceDVNameValidation.zName]
    MM2SourceDVNameValidation.fixtureActiveFrontier

protected def yControl : Atom :=
  dvNameValidationControlAtom MM2SourceDVNameValidation.fixtureOwner 0 MM2SourceDVNameValidation.yName [MM2SourceDVNameValidation.zName]
    MM2SourceDVNameValidation.fixtureActiveFrontier

protected def zControl : Atom :=
  dvNameValidationControlAtom MM2SourceDVNameValidation.fixtureOwner 0 MM2SourceDVNameValidation.zName [] MM2SourceDVNameValidation.fixtureActiveFrontier

protected def startCanaryAtoms : List Atom :=
  [validationStartRule, MM2SourceDVNameValidation.fixtureRequest,
    sourceCurrentAtom MM2SourceDVNameValidation.fixtureOwner 0 1 MM2SourceDVNameValidation.fixtureStatement,
    objectFrontierAtom (activeVariableLedgerOwner MM2SourceDVNameValidation.fixtureOwner)
      MM2SourceDVNameValidation.fixtureActiveFrontier]

protected def startCanarySpace : Space := MM2SourceDVNameValidation.startCanaryAtoms.toFinset

private theorem startCanaryAtoms_nodup : MM2SourceDVNameValidation.startCanaryAtoms.Nodup := by
  decide +kernel

private theorem startCanaryAtoms_supported :
    cSupportedSourceExecFacts MM2SourceDVNameValidation.startCanaryAtoms =
      [validationStartDirective] := by
  rfl

theorem startCanary_selects_directive :
    selectNextScheduled (supportedSourceExecFactsOfSpace MM2SourceDVNameValidation.startCanarySpace) =
      some validationStartDirective := by
  exact reflective_selects_of_computable_supported_singleton
    MM2SourceDVNameValidation.startCanaryAtoms validationStartDirective startCanaryAtoms_nodup
    startCanaryAtoms_supported

theorem startCanary_inhabits_target_native_type :
    (Mettapedia.OSLF.Framework.GSLTTypeSynthesis.gsltOSLF
        (reflectiveSourceExecGSLT .leaveInert)).satisfies MM2SourceDVNameValidation.startCanarySpace
      (reflectiveSourceExecExactTargetNativeType
        (fireReflectiveSourceExecFact MM2SourceDVNameValidation.startCanarySpace
          validationStartDirective)).pred := by
  exact reflective_event_inhabits_exact_target
    (reflectiveEventOfSelected startCanary_selects_directive)

private theorem startCanary_fire_agreement :
    (cFireReflectiveSourceExecFact MM2SourceDVNameValidation.startCanaryAtoms
        validationStartDirective).toFinset =
      fireReflectiveSourceExecFact MM2SourceDVNameValidation.startCanarySpace
        validationStartDirective := by
  exact reflectiveSourceFiringAgreement_of_supportAlignment
    MM2SourceDVNameValidation.startCanaryAtoms validationStartDirective startCanaryAtoms_nodup
    ((all_reflectiveSupportSetSinkB_eq_true_iff
      validationStartDirective.rule.tmpl).1 (by decide +kernel))
    (reflectiveSourceRowSupportAlignment_of_nodup
      MM2SourceDVNameValidation.startCanaryAtoms validationStartDirective startCanaryAtoms_nodup)

theorem startCanary_emits_exact_first_lookup :
    lookupAtom (activeVariableLedgerOwner MM2SourceDVNameValidation.fixtureOwner) MM2SourceDVNameValidation.xControl MM2SourceDVNameValidation.xName
        objectRootKey MM2SourceDVNameValidation.fixtureActiveFrontier ∈
      fireReflectiveSourceExecFact MM2SourceDVNameValidation.startCanarySpace
        validationStartDirective := by
  rw [← startCanary_fire_agreement]
  exact List.mem_toFinset.mpr (by decide +kernel)

protected def foundMoreCanaryAtoms : List Atom :=
  [validationFoundMoreRule,
    lookupFoundAtom (activeVariableLedgerOwner MM2SourceDVNameValidation.fixtureOwner) MM2SourceDVNameValidation.xControl MM2SourceDVNameValidation.xName
      (activeOccurrenceEntry MM2SourceDVNameValidation.xName)]

protected def foundMoreCanarySpace : Space := MM2SourceDVNameValidation.foundMoreCanaryAtoms.toFinset

private theorem foundMoreCanaryAtoms_nodup :
    MM2SourceDVNameValidation.foundMoreCanaryAtoms.Nodup := by decide +kernel

private theorem foundMoreCanaryAtoms_supported :
    cSupportedSourceExecFacts MM2SourceDVNameValidation.foundMoreCanaryAtoms =
      [validationFoundMoreDirective] := by rfl

theorem foundMoreCanary_selects_directive :
    selectNextScheduled
        (supportedSourceExecFactsOfSpace MM2SourceDVNameValidation.foundMoreCanarySpace) =
      some validationFoundMoreDirective := by
  exact reflective_selects_of_computable_supported_singleton
    MM2SourceDVNameValidation.foundMoreCanaryAtoms validationFoundMoreDirective
    foundMoreCanaryAtoms_nodup foundMoreCanaryAtoms_supported

private theorem foundMoreCanary_fire_agreement :
    (cFireReflectiveSourceExecFact MM2SourceDVNameValidation.foundMoreCanaryAtoms
        validationFoundMoreDirective).toFinset =
      fireReflectiveSourceExecFact MM2SourceDVNameValidation.foundMoreCanarySpace
        validationFoundMoreDirective := by
  exact reflectiveSourceFiringAgreement_of_supportAlignment
    MM2SourceDVNameValidation.foundMoreCanaryAtoms validationFoundMoreDirective
    foundMoreCanaryAtoms_nodup
    ((all_reflectiveSupportSetSinkB_eq_true_iff
      validationFoundMoreDirective.rule.tmpl).1 (by decide +kernel))
    (reflectiveSourceRowSupportAlignment_of_nodup
      MM2SourceDVNameValidation.foundMoreCanaryAtoms validationFoundMoreDirective
      foundMoreCanaryAtoms_nodup)

theorem foundMoreCanary_marks_current_and_requests_next :
    dvNameValidatedAtom MM2SourceDVNameValidation.fixtureOwner 0 MM2SourceDVNameValidation.xName ∈
        fireReflectiveSourceExecFact MM2SourceDVNameValidation.foundMoreCanarySpace
          validationFoundMoreDirective ∧
      lookupAtom (activeVariableLedgerOwner MM2SourceDVNameValidation.fixtureOwner) MM2SourceDVNameValidation.yControl MM2SourceDVNameValidation.yName
          objectRootKey MM2SourceDVNameValidation.fixtureActiveFrontier ∈
        fireReflectiveSourceExecFact MM2SourceDVNameValidation.foundMoreCanarySpace
          validationFoundMoreDirective := by
  rw [← foundMoreCanary_fire_agreement]
  decide +kernel

protected def foundLastCanaryAtoms : List Atom :=
  [validationFoundLastRule,
    lookupFoundAtom (activeVariableLedgerOwner MM2SourceDVNameValidation.fixtureOwner) MM2SourceDVNameValidation.zControl MM2SourceDVNameValidation.zName
      (activeOccurrenceEntry MM2SourceDVNameValidation.zName)]

protected def foundLastCanarySpace : Space := MM2SourceDVNameValidation.foundLastCanaryAtoms.toFinset

private theorem foundLastCanaryAtoms_nodup :
    MM2SourceDVNameValidation.foundLastCanaryAtoms.Nodup := by decide +kernel

private theorem foundLastCanaryAtoms_supported :
    cSupportedSourceExecFacts MM2SourceDVNameValidation.foundLastCanaryAtoms =
      [validationFoundLastDirective] := by rfl

private theorem foundLastCanary_fire_agreement :
    (cFireReflectiveSourceExecFact MM2SourceDVNameValidation.foundLastCanaryAtoms
        validationFoundLastDirective).toFinset =
      fireReflectiveSourceExecFact MM2SourceDVNameValidation.foundLastCanarySpace
        validationFoundLastDirective := by
  exact reflectiveSourceFiringAgreement_of_supportAlignment
    MM2SourceDVNameValidation.foundLastCanaryAtoms validationFoundLastDirective
    foundLastCanaryAtoms_nodup
    ((all_reflectiveSupportSetSinkB_eq_true_iff
      validationFoundLastDirective.rule.tmpl).1 (by decide +kernel))
    (reflectiveSourceRowSupportAlignment_of_nodup
      MM2SourceDVNameValidation.foundLastCanaryAtoms validationFoundLastDirective
      foundLastCanaryAtoms_nodup)

theorem foundLastCanary_marks_current_and_completes :
    dvNameValidatedAtom MM2SourceDVNameValidation.fixtureOwner 0 MM2SourceDVNameValidation.zName ∈
        fireReflectiveSourceExecFact MM2SourceDVNameValidation.foundLastCanarySpace
          validationFoundLastDirective ∧
      dvNameValidationCompleteAtom MM2SourceDVNameValidation.fixtureOwner 0 ∈
        fireReflectiveSourceExecFact MM2SourceDVNameValidation.foundLastCanarySpace
          validationFoundLastDirective := by
  rw [← foundLastCanary_fire_agreement]
  decide +kernel

protected def inactiveCanaryAtoms : List Atom :=
  [validationMissingRule,
    lookupMissingAtom (activeVariableLedgerOwner MM2SourceDVNameValidation.fixtureOwner) MM2SourceDVNameValidation.zControl MM2SourceDVNameValidation.zName]

protected def inactiveCanarySpace : Space := MM2SourceDVNameValidation.inactiveCanaryAtoms.toFinset

private theorem inactiveCanaryAtoms_nodup :
    MM2SourceDVNameValidation.inactiveCanaryAtoms.Nodup := by decide +kernel

private theorem inactiveCanaryAtoms_supported :
    cSupportedSourceExecFacts MM2SourceDVNameValidation.inactiveCanaryAtoms =
      [validationMissingDirective] := by rfl

private theorem inactiveCanary_fire_agreement :
    (cFireReflectiveSourceExecFact MM2SourceDVNameValidation.inactiveCanaryAtoms
        validationMissingDirective).toFinset =
      fireReflectiveSourceExecFact MM2SourceDVNameValidation.inactiveCanarySpace
        validationMissingDirective := by
  exact reflectiveSourceFiringAgreement_of_supportAlignment
    MM2SourceDVNameValidation.inactiveCanaryAtoms validationMissingDirective inactiveCanaryAtoms_nodup
    ((all_reflectiveSupportSetSinkB_eq_true_iff
      validationMissingDirective.rule.tmpl).1 (by decide +kernel))
    (reflectiveSourceRowSupportAlignment_of_nodup
      MM2SourceDVNameValidation.inactiveCanaryAtoms validationMissingDirective inactiveCanaryAtoms_nodup)

theorem inactiveCanary_emits_fault_not_completion :
    dvNameValidationFaultAtom MM2SourceDVNameValidation.fixtureOwner 0 "inactive-variable" ∈
        fireReflectiveSourceExecFact MM2SourceDVNameValidation.inactiveCanarySpace
          validationMissingDirective ∧
      dvNameValidationCompleteAtom MM2SourceDVNameValidation.fixtureOwner 0 ∉
        fireReflectiveSourceExecFact MM2SourceDVNameValidation.inactiveCanarySpace
          validationMissingDirective := by
  rw [← inactiveCanary_fire_agreement]
  decide +kernel

protected def wrongKindCanaryAtoms : List Atom :=
  [validationConstantRule,
    lookupFoundAtom (activeVariableLedgerOwner MM2SourceDVNameValidation.fixtureOwner) MM2SourceDVNameValidation.zControl MM2SourceDVNameValidation.zName
      { kind := .constant, occurrence := MM2SourceDVNameValidation.zName }]

protected def wrongKindCanarySpace : Space := MM2SourceDVNameValidation.wrongKindCanaryAtoms.toFinset

private theorem wrongKindCanaryAtoms_nodup :
    MM2SourceDVNameValidation.wrongKindCanaryAtoms.Nodup := by decide +kernel

private theorem wrongKindCanaryAtoms_supported :
    cSupportedSourceExecFacts MM2SourceDVNameValidation.wrongKindCanaryAtoms =
      [validationConstantDirective] := by rfl

private theorem wrongKindCanary_fire_agreement :
    (cFireReflectiveSourceExecFact MM2SourceDVNameValidation.wrongKindCanaryAtoms
        validationConstantDirective).toFinset =
      fireReflectiveSourceExecFact MM2SourceDVNameValidation.wrongKindCanarySpace
        validationConstantDirective := by
  exact reflectiveSourceFiringAgreement_of_supportAlignment
    MM2SourceDVNameValidation.wrongKindCanaryAtoms validationConstantDirective
    wrongKindCanaryAtoms_nodup
    ((all_reflectiveSupportSetSinkB_eq_true_iff
      validationConstantDirective.rule.tmpl).1 (by decide +kernel))
    (reflectiveSourceRowSupportAlignment_of_nodup
      MM2SourceDVNameValidation.wrongKindCanaryAtoms validationConstantDirective
      wrongKindCanaryAtoms_nodup)

theorem wrongKindCanary_emits_fault_not_completion :
    dvNameValidationFaultAtom MM2SourceDVNameValidation.fixtureOwner 0 "wrong-active-kind" ∈
        fireReflectiveSourceExecFact MM2SourceDVNameValidation.wrongKindCanarySpace
          validationConstantDirective ∧
      dvNameValidationCompleteAtom MM2SourceDVNameValidation.fixtureOwner 0 ∉
        fireReflectiveSourceExecFact MM2SourceDVNameValidation.wrongKindCanarySpace
          validationConstantDirective := by
  rw [← wrongKindCanary_fire_agreement]
  decide +kernel

protected def singletonStatement : RawStatement :=
  .djDecl (MM2SourceDVNameValidation.fixtureSpan 0 2) [MM2SourceDVNameValidation.xName] (MM2SourceDVNameValidation.fixtureSpan 5 7)

protected def singletonCanaryAtoms : List Atom :=
  [validationAritySingleRule, MM2SourceDVNameValidation.fixtureRequest,
    sourceCurrentAtom MM2SourceDVNameValidation.fixtureOwner 0 1 MM2SourceDVNameValidation.singletonStatement]

protected def singletonCanarySpace : Space := MM2SourceDVNameValidation.singletonCanaryAtoms.toFinset

private theorem singletonCanaryAtoms_nodup :
    MM2SourceDVNameValidation.singletonCanaryAtoms.Nodup := by decide +kernel

private theorem singletonCanaryAtoms_supported :
    cSupportedSourceExecFacts MM2SourceDVNameValidation.singletonCanaryAtoms =
      [validationAritySingleDirective] := by rfl

private theorem singletonCanary_fire_agreement :
    (cFireReflectiveSourceExecFact MM2SourceDVNameValidation.singletonCanaryAtoms
        validationAritySingleDirective).toFinset =
      fireReflectiveSourceExecFact MM2SourceDVNameValidation.singletonCanarySpace
        validationAritySingleDirective := by
  exact reflectiveSourceFiringAgreement_of_supportAlignment
    MM2SourceDVNameValidation.singletonCanaryAtoms validationAritySingleDirective
    singletonCanaryAtoms_nodup
    ((all_reflectiveSupportSetSinkB_eq_true_iff
      validationAritySingleDirective.rule.tmpl).1 (by decide +kernel))
    (reflectiveSourceRowSupportAlignment_of_nodup
      MM2SourceDVNameValidation.singletonCanaryAtoms validationAritySingleDirective
      singletonCanaryAtoms_nodup)

theorem singletonCanary_emits_arity_fault :
    dvNameValidationFaultAtom MM2SourceDVNameValidation.fixtureOwner 0 "arity" ∈
      fireReflectiveSourceExecFact MM2SourceDVNameValidation.singletonCanarySpace
        validationAritySingleDirective := by
  rw [← singletonCanary_fire_agreement]
  exact List.mem_toFinset.mpr (by decide +kernel)

section AxiomAudit

#print axioms dvNameValidationRequestAtom_not_proofNeutral
#print axioms dvNameValidatedAtom_not_proofNeutral
#print axioms extract_validationStartRule_exact
#print axioms extract_validationArityEmptyRule_exact
#print axioms extract_validationAritySingleRule_exact
#print axioms extract_validationFoundMoreRule_exact
#print axioms extract_validationFoundLastRule_exact
#print axioms extract_validationMissingRule_exact
#print axioms extract_validationConstantRule_exact
#print axioms extract_validationLabelRule_exact
#print axioms extract_validationReloadRule_exact
#print axioms validationRules_extract_exact
#print axioms validationRuleRow_not_proofNeutral
#print axioms startCanary_selects_directive
#print axioms startCanary_inhabits_target_native_type
#print axioms startCanary_emits_exact_first_lookup
#print axioms foundMoreCanary_selects_directive
#print axioms foundMoreCanary_marks_current_and_requests_next
#print axioms foundLastCanary_marks_current_and_completes
#print axioms inactiveCanary_emits_fault_not_completion
#print axioms wrongKindCanary_emits_fault_not_completion
#print axioms singletonCanary_emits_arity_fault

end AxiomAudit

end Mettapedia.Languages.Metamath.MM2SourceDVNameValidation

end
