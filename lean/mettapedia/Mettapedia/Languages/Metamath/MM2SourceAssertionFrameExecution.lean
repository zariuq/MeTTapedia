module

public import Mettapedia.Languages.Metamath.MM2SourceAssertionFrame
public import Mettapedia.Languages.Metamath.MM2SourceFormulaValidation
public import Mettapedia.Languages.ProcessCalculi.MORK.MM2RuleScopedExecution

import all Mettapedia.Languages.Metamath.MM2SourceAssertionFrame
import all Mettapedia.Languages.ProcessCalculi.MORK.MM2RuleScopedExecution
import all Mettapedia.Languages.Metamath.MM2SourceFormulaValidation
import all Mettapedia.Languages.ProcessCalculi.MORK.Space
import all Mathlib.Data.List.Nodup
import all Init.Data.List.Pairwise
import all Init.Data.List.Find
import all Init.Control.Basic
import all Init.Data.Option.Basic
import all Init.Data.Option.Lemmas
import all Init.Data.BitVec.Basic
import all Init.Data.UInt.Basic
import all Mathlib.Data.Finset.Defs
import all Mettapedia.Languages.Metamath.MM2SourceAssertionPlan
import all Mettapedia.Languages.Metamath.MM2SourceScopeExecution
import all Mettapedia.Languages.Metamath.MM2SourceVariableDeclaration
import all Mettapedia.Languages.MeTTa.SubstitutionAlgebra
import all Mettapedia.Languages.ProcessCalculi.MORK.ReflectiveExecution
import all Mettapedia.Languages.ProcessCalculi.MORK.Syntax
import all Mettapedia.OSLF.Framework.GSLTTypeSynthesis

@[expose] public section

/-!
# Native assertion-frame snapshot execution

This module begins the ordinary-MM2 transaction for a source `$a`
declaration.  It checks the raw formula through the shared source formula
validator, then snapshots the active hypothesis and distinct-variable ledgers
in chronological order.  Ledger links are read newest-first and prepended to
the transaction accumulator, implementing `prependReverseSnapshot`.

No assertion runtime row is published here.  The resulting snapshot remains
private until the certificate and candidate frame have been checked by later
transaction stages.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution

open Mettapedia.GSLT
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.Metamath.InferenceEncoding
open Mettapedia.Languages.Metamath.InferenceProjection
open Mettapedia.Languages.Metamath.MM2DataEncoding
open Mettapedia.Languages.Metamath.MM2OrderedEventVerifier
open Mettapedia.Languages.Metamath.MM2SourceActionPlan
open Mettapedia.Languages.Metamath.MM2SourceAssertionPlan
open Mettapedia.Languages.Metamath.MM2SourceDVLicenseProjection
open Mettapedia.Languages.Metamath.MM2SourceDVOccurrenceLookup
open Mettapedia.Languages.Metamath.MM2SourceEventTransformation
open Mettapedia.Languages.Metamath.MM2SourceFormulaValidation
open Mettapedia.Languages.Metamath.MM2SourceObjectLookup
open Mettapedia.Languages.Metamath.MM2SourceScopeExecution hiding distinctOwnerTemplate hypothesisOwnerTemplate location mkRule selfTemplate sinkAtom
open Mettapedia.Languages.Metamath.SourceGSLTRawByteLexical
open Mettapedia.Languages.Metamath.SourceGSLTRawSourceComposition
open Mettapedia.Languages.Metamath.SourceInferenceProjection
open Mettapedia.Languages.ProcessCalculi.MORK
open Mettapedia.Languages.ProcessCalculi.MORK.Conformance.Computable
open Mettapedia.Languages.ProcessCalculi.MORK.ReflectiveComputable
open Mettapedia.Languages.ProcessCalculi.MORK.WQComputable

/-! ## Typed transaction context -/

/-- Source-bound semantic data retained after the current row and passive
candidate are consumed.  Source resumption is authorized separately by the
captured reload rule and the ordinary successor protocol. -/
structure AssertionFrameContext where
  position : Nat
  nextPosition : Nat
  statement : RawStatement
  assertionPosition : Nat
  nextAssertionPosition : Nat
  certificate : List String
  assertion : SourceAssertion
deriving DecidableEq

def assertionFrameContextAtom (context : AssertionFrameContext) : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-frame-context",
      natAtom context.position, natAtom context.nextPosition,
      rawStatementAtom context.statement, natAtom context.assertionPosition,
      natAtom context.nextAssertionPosition,
      listAtom stringAtom context.certificate,
      sourceAssertionAtom context.assertion]

def decodeAssertionFrameContextAtom : Atom -> Option AssertionFrameContext
  | .expression
      [.symbol tag, encodedPosition, encodedNextPosition, encodedStatement,
        encodedAssertionPosition,
        encodedNextAssertionPosition,
        encodedCertificate, encodedAssertion] => do
      guard (tag == "mm-internal-source-assertion-frame-context")
      let position <- decodeNatAtom encodedPosition
      let nextPosition <- decodeNatAtom encodedNextPosition
      let statement <- decodeRawStatementAtom encodedStatement
      let assertionPosition <- decodeNatAtom encodedAssertionPosition
      let nextAssertionPosition <-
        decodeNatAtom encodedNextAssertionPosition
      let certificate <- decodeListAtom decodeStringAtom encodedCertificate
      let assertion <- decodeSourceAssertionAtom encodedAssertion
      pure
        { position, nextPosition, statement, assertionPosition,
          nextAssertionPosition, certificate, assertion }
  | _ => none

@[simp] theorem decodeAssertionFrameContextAtom_encoded
    (context : AssertionFrameContext) :
    decodeAssertionFrameContextAtom (assertionFrameContextAtom context) =
      some context := by
  cases context
  simp [decodeAssertionFrameContextAtom, assertionFrameContextAtom]

theorem assertionFrameContextAtom_injective :
    Function.Injective assertionFrameContextAtom := by
  intro left right equal
  have decoded := congrArg decodeAssertionFrameContextAtom equal
  simpa using decoded

def assertionFrameRunningAtom (owner hypothesisFrontier distinctFrontier : Atom)
    (context : AssertionFrameContext) : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-frame-running", owner,
      assertionFrameContextAtom context, hypothesisFrontier,
      distinctFrontier]

def assertionHypothesisSnapshotControlAtom (owner cursor snapshot
    distinctFrontier : Atom) (context : AssertionFrameContext) : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-hypothesis-snapshot", owner,
      assertionFrameContextAtom context, cursor, snapshot, distinctFrontier]

def assertionDistinctSnapshotControlAtom (owner hypothesisSnapshot cursor
    snapshot : Atom) (context : AssertionFrameContext) : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-distinct-snapshot", owner,
      assertionFrameContextAtom context, hypothesisSnapshot, cursor, snapshot]

def assertionFrameSnapshotAtom (owner hypothesisSnapshot distinctSnapshot : Atom)
    (context : AssertionFrameContext) : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-frame-snapshot", owner,
      assertionFrameContextAtom context, hypothesisSnapshot, distinctSnapshot]

def assertionPhaseReloadTriggerAtom (phase : String) (owner : Atom) : Atom :=
  .expression [.symbol ("mm-reload-source-assertion-" ++ phase), owner]

def assertionFrameReloadTriggerAtom (owner : Atom) : Atom :=
  assertionPhaseReloadTriggerAtom "frame" owner

def assertionCertificateReloadCapabilityRow (rule : Atom) : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-certificate-reloader", rule]

/-! ## Ordinary MM2 templates -/

protected def location (priority name : String) : Atom :=
  .expression [.symbol priority, .symbol name]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (location)

protected def startLocation :=
  location "02" "mm-source-assertion-frame-start"
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (startLocation)
protected def formulaFaultLocation :=
  location "04" "mm-source-assertion-frame-formula-fault"
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (formulaFaultLocation)
protected def formulaCompleteLocation :=
  location "04" "mm-source-assertion-frame-formula-complete"
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (formulaCompleteLocation)
protected def hypothesisFloatingLocation :=
  location "05" "mm-source-assertion-frame-hypothesis-floating"
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (hypothesisFloatingLocation)
protected def hypothesisEssentialLocation :=
  location "05" "mm-source-assertion-frame-hypothesis-essential"
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (hypothesisEssentialLocation)
protected def hypothesisDoneLocation :=
  location "05" "mm-source-assertion-frame-hypothesis-done"
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (hypothesisDoneLocation)
protected def distinctFirstLiveLocation :=
  location "06" "mm-source-assertion-frame-distinct-first-live"
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (distinctFirstLiveLocation)
protected def distinctFirstInertLocation :=
  location "06" "mm-source-assertion-frame-distinct-first-inert"
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (distinctFirstInertLocation)
protected def distinctDuplicateLocation :=
  location "06" "mm-source-assertion-frame-distinct-duplicate"
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (distinctDuplicateLocation)
protected def distinctDoneLocation :=
  location "06" "mm-source-assertion-frame-distinct-done"
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (distinctDoneLocation)
protected def reloadLocation :=
  location "34" "mm-source-assertion-frame-reload"
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (reloadLocation)

def assertionFrameFormulaValidationKey : Atom :=
  .symbol "mm-source-assertion-frame-formula"

protected def nilTemplate : Atom := .expression [.symbol "mm-nil"]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (nilTemplate)

protected def locatedNameTemplate (stem : String) : Atom :=
  .expression
    [.symbol "mm-source-name", .var (stem ++ "-span"),
      .var (stem ++ "-name")]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (locatedNameTemplate)

protected def labelTemplate : Atom := locatedNameTemplate "assertion-label"
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (labelTemplate)
protected def typecodeTemplate : Atom := locatedNameTemplate "assertion-typecode"
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (typecodeTemplate)

protected def axiomStatementTemplate : Atom :=
  .expression
    [.symbol "mm-source-axiom", .var "declaration-site", labelTemplate,
      typecodeTemplate, .var "raw-body", .var "declaration-terminator"]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (axiomStatementTemplate)

protected def formulaTemplate : Atom :=
  .expression
    [.symbol "mm-formula", .var "assertion-typecode-name",
      .var "encoded-body"]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (formulaTemplate)

protected def frameTemplate : Atom :=
  .expression
    [.symbol "mm-frame", .var "candidate-distinct-variables",
      .var "candidate-hypothesis-labels"]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (frameTemplate)

protected def assertionTemplate : Atom :=
  .expression
    [.symbol "mm-assertion", .var "assertion-label-name", formulaTemplate,
      frameTemplate, .var "candidate-hypotheses"]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (assertionTemplate)

protected def contextTemplate : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-frame-context", .var "position",
      .var "next-position", axiomStatementTemplate, .var "assertion-position",
      .var "next-assertion-position",
      .var "mandatory-variables", assertionTemplate]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (contextTemplate)

protected def currentTemplate : Atom :=
  .expression
    [.symbol "mm-source-current", .var "source", .var "position",
      .var "next-position", axiomStatementTemplate, .var "dispatch-input",
      .var "dispatch-output"]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (currentTemplate)

protected def candidateTemplate : Atom :=
  .expression
    [.symbol "mm-source-assertion-candidate", .var "source",
      .var "position", .var "next-position", axiomStatementTemplate,
      .var "assertion-position", .var "next-assertion-position",
      .symbol "mm-source-action-immediate",
      .var "mandatory-variables", assertionTemplate]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (candidateTemplate)

protected def environmentTemplate : Atom :=
  .expression
    [.symbol "mm-source-environment", .var "source", .var "scope-stack",
      .var "next-hypothesis", .var "assertion-position"]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (environmentTemplate)

protected def hypothesisOwnerTemplate : Atom :=
  .expression [.symbol "mm-source-active-hypothesis-ledger", .var "source"]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (hypothesisOwnerTemplate)

protected def distinctOwnerTemplate : Atom :=
  .expression [.symbol "mm-source-active-distinct-ledger", .var "source"]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (distinctOwnerTemplate)

protected def hypothesisFrontierTemplate : Atom :=
  .expression
    [.symbol "mm-source-activity-frontier", hypothesisOwnerTemplate,
      .var "hypothesis-frontier"]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (hypothesisFrontierTemplate)

protected def distinctFrontierTemplate : Atom :=
  .expression
    [.symbol "mm-source-activity-frontier", distinctOwnerTemplate,
      .var "distinct-frontier"]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (distinctFrontierTemplate)

protected def runningTemplate : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-frame-running", .var "source",
      contextTemplate, .var "hypothesis-frontier", .var "distinct-frontier"]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (runningTemplate)

protected def formulaRequestTemplate : Atom :=
  .expression
    [.symbol "mm-internal-source-formula-validation-request", .var "source",
      .var "position", assertionFrameFormulaValidationKey, typecodeTemplate,
      .var "raw-body", formulaTemplate]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (formulaRequestTemplate)

protected def formulaCompleteTemplate : Atom :=
  .expression
    [.symbol "mm-internal-source-formula-validation-complete", .var "source",
      .var "position", assertionFrameFormulaValidationKey, typecodeTemplate,
      .var "raw-body", formulaTemplate]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (formulaCompleteTemplate)

protected def formulaFaultTemplate : Atom :=
  .expression
    [.symbol "mm-internal-source-formula-validation-fault", .var "source",
      .var "position", assertionFrameFormulaValidationKey, typecodeTemplate,
      .var "raw-body", formulaTemplate, .var "formula-fault-reason"]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (formulaFaultTemplate)

protected def hypothesisSnapshotControlTemplate (cursor snapshot : Atom) : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-hypothesis-snapshot",
      .var "source", contextTemplate, cursor, snapshot,
      .var "distinct-frontier"]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (hypothesisSnapshotControlTemplate)

protected def currentHypothesisSnapshotControlTemplate : Atom :=
  hypothesisSnapshotControlTemplate (.var "hypothesis-cursor")
    (.var "hypothesis-snapshot")
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (currentHypothesisSnapshotControlTemplate)

protected def previousHypothesisSnapshotControlTemplate
    (encodedHypothesis : Atom) : Atom :=
  hypothesisSnapshotControlTemplate (.var "previous-hypothesis-cursor")
    (.expression
      [.symbol "mm-cons", encodedHypothesis, .var "hypothesis-snapshot"])
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (previousHypothesisSnapshotControlTemplate)

protected def floatingHypothesisTemplate : Atom :=
  .expression
    [.symbol "mm-floating", .var "hypothesis-label",
      .var "hypothesis-typecode", .var "hypothesis-variable"]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (floatingHypothesisTemplate)

protected def floatingRuntimeTemplate : Atom :=
  .expression
    [.symbol "mm-hypothesis-lookup", .var "source",
      .var "hypothesis-label",
      .expression
        [.symbol "mm-formula", .var "hypothesis-typecode",
          .expression
            [.symbol "mm-cons",
              .expression
                [.symbol "mm-variable", .var "hypothesis-variable"],
              nilTemplate]]]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (floatingRuntimeTemplate)

protected def essentialHypothesisTemplate : Atom :=
  .expression
    [.symbol "mm-essential", .var "hypothesis-label",
      .var "hypothesis-formula"]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (essentialHypothesisTemplate)

protected def essentialRuntimeTemplate : Atom :=
  .expression
    [.symbol "mm-hypothesis-lookup", .var "source",
      .var "hypothesis-label", .var "hypothesis-formula"]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (essentialRuntimeTemplate)

protected def hypothesisLinkTemplate (encodedHypothesis runtimeRow : Atom) : Atom :=
  .expression
    [.symbol "mm-source-active-hypothesis-link", hypothesisOwnerTemplate,
      .var "previous-hypothesis-cursor", .var "hypothesis-cursor",
      encodedHypothesis, runtimeRow]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (hypothesisLinkTemplate)

protected def distinctSnapshotControlTemplate
    (cursor snapshot : Atom) : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-distinct-snapshot",
      .var "source", contextTemplate, .var "hypothesis-snapshot", cursor,
      snapshot]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (distinctSnapshotControlTemplate)

protected def currentDistinctSnapshotControlTemplate : Atom :=
  distinctSnapshotControlTemplate (.var "distinct-cursor")
    (.var "distinct-snapshot")
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (currentDistinctSnapshotControlTemplate)

protected def pairTemplate : Atom :=
  .expression
    [.symbol "mm-pair", .var "distinct-left-name",
      .var "distinct-right-name"]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (pairTemplate)

protected def previousDistinctSnapshotControlTemplate : Atom :=
  distinctSnapshotControlTemplate (.var "previous-distinct-cursor")
    (.expression [.symbol "mm-cons", pairTemplate, .var "distinct-snapshot"])
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (previousDistinctSnapshotControlTemplate)

protected def distinctLinkTemplate (occurrence : DVOccurrenceKind)
    (capability : ActiveDistinctCapabilityKind) : Atom :=
  .expression
    [.symbol "mm-source-active-distinct-link", distinctOwnerTemplate,
      .var "previous-distinct-cursor", .var "distinct-cursor",
      dvOccurrenceKindAtom occurrence,
      activeDistinctCapabilityKindAtom capability,
      .expression
        [.symbol "mm-caller-dv", .var "source", .var "distinct-left-name",
          .var "distinct-right-name"],
      .expression
        [.symbol "mm-caller-dv", .var "source", .var "distinct-right-name",
          .var "distinct-left-name"]]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (distinctLinkTemplate)

protected def completedSnapshotTemplate : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-frame-snapshot", .var "source",
      contextTemplate, .var "hypothesis-snapshot", .var "distinct-snapshot"]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (completedSnapshotTemplate)

protected def rejectedTemplate (reason evidence : Atom) : Atom :=
  .expression
    [.symbol "mm-source-statement-rejected", .var "source", .var "position",
      axiomStatementTemplate, reason, evidence]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (rejectedTemplate)

protected def selfTemplate (loc : Atom) (stem : String) : Atom :=
  .expression
    [.symbol "exec", loc, .var (stem ++ "-input"),
      .var (stem ++ "-output")]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (selfTemplate)

protected def sinkAtom : Sink -> Atom
  | .add atom => .expression [.symbol "+", atom]
  | .remove atom => .expression [.symbol "-", atom]
  | .head count atom => .expression [.symbol "head", natAtom count, atom]
  | .tail count atom => .expression [.symbol "tail", natAtom count, atom]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (sinkAtom)

protected def mkRule (loc : Atom) (patterns : List Atom)
    (sinks : List Sink) : Atom :=
  .expression
    [.symbol "exec", loc, .expression (.symbol "," :: patterns),
      .expression (.symbol "O" :: sinks.map sinkAtom)]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (mkRule)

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
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (mkDirective)

protected def frameReloadRuleCaptureTemplate : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-frame-reloader",
      .var "assertion-frame-reload-rule"]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (frameReloadRuleCaptureTemplate)

protected def certificateReloadRuleCaptureTemplate : Atom :=
  assertionCertificateReloadCapabilityRow
    (.var "assertion-certificate-reload-rule")
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (certificateReloadRuleCaptureTemplate)

protected def persistentRule (loc : Atom) (priority : Nat) (name stem : String)
    (patterns : List Atom) (sinks : List Sink) : Atom × SourceExecFact :=
  let self := selfTemplate loc stem
  let allPatterns := self :: frameReloadRuleCaptureTemplate :: patterns
  let allSinks :=
    .add self ::
      .add (.var "assertion-frame-reload-rule") ::
      .add (assertionFrameReloadTriggerAtom (.var "source")) :: sinks
  let atom := mkRule loc allPatterns allSinks
  (atom, mkDirective atom loc priority name allPatterns allSinks)
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (persistentRule)

/-! ## Formula validation and ledger snapshot rules -/

protected def startPair : Atom × SourceExecFact :=
  persistentRule startLocation 2 "mm-source-assertion-frame-start"
    "assertion-frame-start"
    [currentTemplate, candidateTemplate, environmentTemplate,
      hypothesisFrontierTemplate, distinctFrontierTemplate]
    [.remove currentTemplate, .remove candidateTemplate,
      .add runningTemplate, .add formulaRequestTemplate]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (startPair)

def assertionFrameStartRule : Atom := startPair.1
def assertionFrameStartDirective : SourceExecFact := startPair.2

protected def formulaFaultPair : Atom × SourceExecFact :=
  persistentRule formulaFaultLocation 4
    "mm-source-assertion-frame-formula-fault" "assertion-frame-formula-fault"
    [runningTemplate, formulaFaultTemplate]
    [.remove runningTemplate, .remove formulaFaultTemplate,
      .add (rejectedTemplate (.symbol "invalid-assertion-formula")
        (.var "formula-fault-reason"))]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (formulaFaultPair)

def assertionFrameFormulaFaultRule : Atom := formulaFaultPair.1
def assertionFrameFormulaFaultDirective : SourceExecFact := formulaFaultPair.2

protected def formulaCompletePair : Atom × SourceExecFact :=
  persistentRule formulaCompleteLocation 4
    "mm-source-assertion-frame-formula-complete"
    "assertion-frame-formula-complete"
    [runningTemplate, formulaCompleteTemplate]
    [.remove runningTemplate, .remove formulaCompleteTemplate,
      .add (hypothesisSnapshotControlTemplate (.var "hypothesis-frontier")
        nilTemplate)]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (formulaCompletePair)

def assertionFrameFormulaCompleteRule : Atom := formulaCompletePair.1
def assertionFrameFormulaCompleteDirective : SourceExecFact :=
  formulaCompletePair.2

protected def hypothesisFloatingPair : Atom × SourceExecFact :=
  persistentRule hypothesisFloatingLocation 5
    "mm-source-assertion-frame-hypothesis-floating"
    "assertion-frame-hypothesis-floating"
    [currentHypothesisSnapshotControlTemplate,
      hypothesisLinkTemplate floatingHypothesisTemplate
        floatingRuntimeTemplate]
    [.remove currentHypothesisSnapshotControlTemplate,
      .add (previousHypothesisSnapshotControlTemplate
        floatingHypothesisTemplate)]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (hypothesisFloatingPair)

def assertionFrameHypothesisFloatingRule : Atom := hypothesisFloatingPair.1
def assertionFrameHypothesisFloatingDirective : SourceExecFact :=
  hypothesisFloatingPair.2

protected def hypothesisEssentialPair : Atom × SourceExecFact :=
  persistentRule hypothesisEssentialLocation 5
    "mm-source-assertion-frame-hypothesis-essential"
    "assertion-frame-hypothesis-essential"
    [currentHypothesisSnapshotControlTemplate,
      hypothesisLinkTemplate essentialHypothesisTemplate
        essentialRuntimeTemplate]
    [.remove currentHypothesisSnapshotControlTemplate,
      .add (previousHypothesisSnapshotControlTemplate
        essentialHypothesisTemplate)]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (hypothesisEssentialPair)

def assertionFrameHypothesisEssentialRule : Atom := hypothesisEssentialPair.1
def assertionFrameHypothesisEssentialDirective : SourceExecFact :=
  hypothesisEssentialPair.2

protected def hypothesisDonePair : Atom × SourceExecFact :=
  persistentRule hypothesisDoneLocation 5
    "mm-source-assertion-frame-hypothesis-done"
    "assertion-frame-hypothesis-done"
    [hypothesisSnapshotControlTemplate objectRootKey
      (.var "hypothesis-snapshot")]
    [.remove (hypothesisSnapshotControlTemplate objectRootKey
        (.var "hypothesis-snapshot")),
      .add (distinctSnapshotControlTemplate (.var "distinct-frontier")
        nilTemplate)]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (hypothesisDonePair)

def assertionFrameHypothesisDoneRule : Atom := hypothesisDonePair.1
def assertionFrameHypothesisDoneDirective : SourceExecFact :=
  hypothesisDonePair.2

protected def distinctPair (loc : Atom) (priority : Nat) (name stem : String)
    (occurrence : DVOccurrenceKind)
    (capability : ActiveDistinctCapabilityKind) : Atom × SourceExecFact :=
  persistentRule loc priority name stem
    [currentDistinctSnapshotControlTemplate,
      distinctLinkTemplate occurrence capability]
    [.remove currentDistinctSnapshotControlTemplate,
      .add previousDistinctSnapshotControlTemplate]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (distinctPair)

def assertionFrameDistinctFirstLiveRule : Atom :=
  (distinctPair distinctFirstLiveLocation 6
    "mm-source-assertion-frame-distinct-first-live"
    "assertion-frame-distinct-first-live" .first .live).1
def assertionFrameDistinctFirstLiveDirective : SourceExecFact :=
  (distinctPair distinctFirstLiveLocation 6
    "mm-source-assertion-frame-distinct-first-live"
    "assertion-frame-distinct-first-live" .first .live).2

def assertionFrameDistinctFirstInertRule : Atom :=
  (distinctPair distinctFirstInertLocation 6
    "mm-source-assertion-frame-distinct-first-inert"
    "assertion-frame-distinct-first-inert" .first .inert).1
def assertionFrameDistinctFirstInertDirective : SourceExecFact :=
  (distinctPair distinctFirstInertLocation 6
    "mm-source-assertion-frame-distinct-first-inert"
    "assertion-frame-distinct-first-inert" .first .inert).2

def assertionFrameDistinctDuplicateRule : Atom :=
  (distinctPair distinctDuplicateLocation 6
    "mm-source-assertion-frame-distinct-duplicate"
    "assertion-frame-distinct-duplicate" .duplicate .shared).1
def assertionFrameDistinctDuplicateDirective : SourceExecFact :=
  (distinctPair distinctDuplicateLocation 6
    "mm-source-assertion-frame-distinct-duplicate"
    "assertion-frame-distinct-duplicate" .duplicate .shared).2

protected def distinctDonePair : Atom × SourceExecFact :=
  persistentRule distinctDoneLocation 6
    "mm-source-assertion-frame-distinct-done"
    "assertion-frame-distinct-done"
    [distinctSnapshotControlTemplate objectRootKey
      (.var "distinct-snapshot"), certificateReloadRuleCaptureTemplate]
    [.remove (distinctSnapshotControlTemplate objectRootKey
        (.var "distinct-snapshot")),
      .add completedSnapshotTemplate,
      .add (.var "assertion-certificate-reload-rule"),
      .add (assertionPhaseReloadTriggerAtom "certificate" (.var "source"))]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (distinctDonePair)

def assertionFrameDistinctDoneRule : Atom := distinctDonePair.1
def assertionFrameDistinctDoneDirective : SourceExecFact := distinctDonePair.2

def assertionFrameSnapshotRules : List Atom :=
  [assertionFrameStartRule, assertionFrameFormulaFaultRule,
   assertionFrameFormulaCompleteRule,
   assertionFrameHypothesisFloatingRule,
   assertionFrameHypothesisEssentialRule,
   assertionFrameHypothesisDoneRule,
   assertionFrameDistinctFirstLiveRule,
   assertionFrameDistinctFirstInertRule,
   assertionFrameDistinctDuplicateRule,
   assertionFrameDistinctDoneRule]

def assertionFrameSnapshotDirectives : List SourceExecFact :=
  [assertionFrameStartDirective, assertionFrameFormulaFaultDirective,
   assertionFrameFormulaCompleteDirective,
   assertionFrameHypothesisFloatingDirective,
   assertionFrameHypothesisEssentialDirective,
   assertionFrameHypothesisDoneDirective,
   assertionFrameDistinctFirstLiveDirective,
   assertionFrameDistinctFirstInertDirective,
   assertionFrameDistinctDuplicateDirective,
   assertionFrameDistinctDoneDirective]

/-- Every variable authored in an assertion-frame transaction sink is
inherited from that directive's input.  The transaction therefore cannot
mint an unresolved data variable. -/
theorem assertionFrameSnapshotDirectives_dataVariablesInherited :
    (assertionFrameSnapshotDirectives.all fun directive =>
      ruleSinksVariablesInherited directive.rule.input
        directive.rule.tmpl.sinks) = true := by
  decide

theorem assertionFrameSnapshotRules_extract_exact :
    assertionFrameSnapshotRules.filterMap extractSupportedSourceExecFact =
      assertionFrameSnapshotDirectives := by
  rfl

/-! ## Finite inventory and opaque reload -/

protected def snapshotRuleKinds : List String :=
  ["start", "formula-fault", "formula-complete", "hypothesis-floating",
   "hypothesis-essential", "hypothesis-done", "distinct-first-live",
   "distinct-first-inert", "distinct-duplicate", "distinct-done"]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (snapshotRuleKinds)

protected def snapshotRuleVariables : List String :=
  ["frame-rule-start", "frame-rule-formula-fault",
   "frame-rule-formula-complete", "frame-rule-hypothesis-floating",
   "frame-rule-hypothesis-essential", "frame-rule-hypothesis-done",
   "frame-rule-distinct-first-live", "frame-rule-distinct-first-inert",
   "frame-rule-distinct-duplicate", "frame-rule-distinct-done"]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (snapshotRuleVariables)

def assertionFrameRuleCaptureRow (kind : String) (rule : Atom) : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-frame-rule", .symbol kind, rule]

protected def assertionFrameRuleCaptureTemplate
    (kind variableName : String) : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-frame-rule", .symbol kind,
      .var variableName]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (assertionFrameRuleCaptureTemplate)

def assertionFrameRuleCaptureRows : List Atom :=
  List.zipWith assertionFrameRuleCaptureRow snapshotRuleKinds
    assertionFrameSnapshotRules

protected def reloadTriggerTemplate : Atom :=
  assertionFrameReloadTriggerAtom (.var "source")
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (reloadTriggerTemplate)

protected def reloadPatterns : List Atom :=
  reloadTriggerTemplate ::
    List.zipWith assertionFrameRuleCaptureTemplate snapshotRuleKinds
      snapshotRuleVariables
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (reloadPatterns)

protected def reloadSinks : List Sink :=
  [.remove reloadTriggerTemplate] ++
    snapshotRuleVariables.map fun variableName => .add (.var variableName)
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution (reloadSinks)

def assertionFrameReloadRule : Atom :=
  mkRule reloadLocation reloadPatterns reloadSinks

def assertionFrameReloadDirective : SourceExecFact :=
  { atom := assertionFrameReloadRule
    loc := reloadLocation
    rule :=
      { priority := 34
        name := "mm-source-assertion-frame-reload"
        input := .compat (mkPattern reloadPatterns)
        guards := []
        tmpl := mkTemplate reloadSinks } }

theorem extract_assertionFrameReloadRule_exact :
    extractSupportedSourceExecFact assertionFrameReloadRule =
      some assertionFrameReloadDirective := by
  rfl

def assertionFrameReloadRuleCaptureRow : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-frame-reloader",
      assertionFrameReloadRule]

def assertionFrameFormulaContinuationRows : List Atom :=
  [formulaValidationFaultContinuationRow assertionFrameFormulaValidationKey
      assertionFrameFormulaFaultRule,
   formulaValidationCompleteContinuationRow assertionFrameFormulaValidationKey
      assertionFrameFormulaCompleteRule]

def assertionFrameSnapshotStaticRows : List Atom :=
  assertionFrameFormulaContinuationRows ++ assertionFrameRuleCaptureRows ++
    [assertionFrameReloadRuleCaptureRow]

theorem assertionFrameFormulaContinuationRows_not_proofNeutral
    {row : Atom} (member : row ∈ assertionFrameFormulaContinuationRows) :
    isProofNeutralInitialAtom row = false := by
  simp only [assertionFrameFormulaContinuationRows, List.mem_cons,
    List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact formulaValidationFaultContinuationRow_not_proofNeutral _ _
  · exact formulaValidationCompleteContinuationRow_not_proofNeutral _ _

/-! ## Focused scheduled and hostile controls -/

protected def fixtureSpan (start stop : Nat) : LocatedByteSpan :=
  { fileId := "assertion-frame.mm", start, stop }

protected def fixtureName (name : String) (start stop : Nat) : LocatedName :=
  { span := MM2SourceAssertionFrameExecution.fixtureSpan start stop, name }

protected def fixtureStatement : RawStatement :=
  .axiomatic (MM2SourceAssertionFrameExecution.fixtureSpan 0 2) (MM2SourceAssertionFrameExecution.fixtureName "ax" 3 5)
    (MM2SourceAssertionFrameExecution.fixtureName "wff" 6 9) [] (MM2SourceAssertionFrameExecution.fixtureSpan 10 12)

protected def fixtureFormula : ConstantHeadedFormula :=
  { typecode := "wff", body := [] }

protected def fixtureAssertion : SourceAssertion :=
  { label := "ax"
    formula := MM2SourceAssertionFrameExecution.fixtureFormula
    frame := { distinctVariables := [], hypothesisLabels := [] }
    hypotheses := [] }

protected def fixtureContext : AssertionFrameContext :=
  { position := 2
    nextPosition := 3
    statement := MM2SourceAssertionFrameExecution.fixtureStatement
    assertionPosition := 0
    nextAssertionPosition := 1
    certificate := []
    assertion := MM2SourceAssertionFrameExecution.fixtureAssertion }

protected def fixtureOwner : Atom := .symbol "assertion-frame-source"

protected def fixtureCandidate : SourceAssertionCandidate :=
  { position := 2
    nextPosition := 3
    statement := MM2SourceAssertionFrameExecution.fixtureStatement
    assertionPosition := 0
    nextAssertionPosition := 1
    gate := .immediate
    mandatoryVariables := []
    assertion := MM2SourceAssertionFrameExecution.fixtureAssertion }

protected def fixtureCurrent : Atom :=
  .expression
    [.symbol "mm-source-current", MM2SourceAssertionFrameExecution.fixtureOwner, natAtom 2, natAtom 3,
      rawStatementAtom MM2SourceAssertionFrameExecution.fixtureStatement, .symbol "dispatch-input",
      .symbol "dispatch-output"]

protected def startCanaryAtoms : List Atom :=
  [assertionFrameStartRule, assertionFrameReloadRuleCaptureRow, MM2SourceAssertionFrameExecution.fixtureCurrent,
   sourceAssertionCandidateAtom MM2SourceAssertionFrameExecution.fixtureOwner MM2SourceAssertionFrameExecution.fixtureCandidate,
   sourceInitialEnvironmentAtom MM2SourceAssertionFrameExecution.fixtureOwner,
   sourceActivityFrontierAtom (activeHypothesisLedgerOwner MM2SourceAssertionFrameExecution.fixtureOwner)
      objectRootKey,
   sourceActivityFrontierAtom (activeDistinctLedgerOwner MM2SourceAssertionFrameExecution.fixtureOwner)
      objectRootKey]

protected def startCanarySpace : Space := MM2SourceAssertionFrameExecution.startCanaryAtoms.toFinset

private theorem startCanaryAtoms_nodup : MM2SourceAssertionFrameExecution.startCanaryAtoms.Nodup := by
  decide +kernel

private theorem startCanaryAtoms_supported :
    cSupportedSourceExecFacts MM2SourceAssertionFrameExecution.startCanaryAtoms =
      [assertionFrameStartDirective] := by
  rfl

theorem startCanary_selects_directive :
    selectNextScheduled (supportedSourceExecFactsOfSpace MM2SourceAssertionFrameExecution.startCanarySpace) =
      some assertionFrameStartDirective := by
  exact reflective_selects_of_computable_supported_singleton
    MM2SourceAssertionFrameExecution.startCanaryAtoms assertionFrameStartDirective startCanaryAtoms_nodup
    startCanaryAtoms_supported

theorem startCanary_inhabits_target_native_type :
    (Mettapedia.OSLF.Framework.GSLTTypeSynthesis.gsltOSLF
      (reflectiveSourceExecGSLT .leaveInert)).satisfies MM2SourceAssertionFrameExecution.startCanarySpace
      (reflectiveSourceExecExactTargetNativeType
        (fireReflectiveSourceExecFact MM2SourceAssertionFrameExecution.startCanarySpace
          assertionFrameStartDirective)).pred := by
  exact reflective_event_inhabits_exact_target
    (reflectiveEventOfSelected startCanary_selects_directive)

theorem startCanary_emits_source_bound_formula_request :
    assertionFrameRunningAtom MM2SourceAssertionFrameExecution.fixtureOwner objectRootKey objectRootKey
        MM2SourceAssertionFrameExecution.fixtureContext ∈
      cFireReflectiveSourceExecFact MM2SourceAssertionFrameExecution.startCanaryAtoms
        assertionFrameStartDirective /\
    formulaValidationRequestAtom MM2SourceAssertionFrameExecution.fixtureOwner 2
        assertionFrameFormulaValidationKey (MM2SourceAssertionFrameExecution.fixtureName "wff" 6 9) []
        (formulaAtom MM2SourceAssertionFrameExecution.fixtureFormula) ∈
      cFireReflectiveSourceExecFact MM2SourceAssertionFrameExecution.startCanaryAtoms
        assertionFrameStartDirective := by
  decide +kernel

protected def wrongGateCandidate : SourceAssertionCandidate :=
  { MM2SourceAssertionFrameExecution.fixtureCandidate with gate := .afterProof }

theorem startPattern_rejects_afterProof_candidate_for_axiom :
    cmatchInputSpec []
      [assertionFrameStartRule, MM2SourceAssertionFrameExecution.fixtureCurrent,
       assertionFrameReloadRuleCaptureRow,
       sourceAssertionCandidateAtom MM2SourceAssertionFrameExecution.fixtureOwner MM2SourceAssertionFrameExecution.wrongGateCandidate,
       sourceInitialEnvironmentAtom MM2SourceAssertionFrameExecution.fixtureOwner,
       sourceActivityFrontierAtom (activeHypothesisLedgerOwner MM2SourceAssertionFrameExecution.fixtureOwner)
         objectRootKey,
       sourceActivityFrontierAtom (activeDistinctLedgerOwner MM2SourceAssertionFrameExecution.fixtureOwner)
         objectRootKey]
      assertionFrameStartDirective.rule.input = [] := by
  decide +kernel

protected def floatingHypothesis : HypothesisView :=
  .floating "vx" "setvar" "x"

protected def hypothesisSnapshotControl : Atom :=
  assertionHypothesisSnapshotControlAtom MM2SourceAssertionFrameExecution.fixtureOwner
    (stringAtom "vx") (listAtom id []) objectRootKey MM2SourceAssertionFrameExecution.fixtureContext

protected def exactFloatingLink : Atom :=
  activeHypothesisLinkAtom MM2SourceAssertionFrameExecution.fixtureOwner objectRootKey (stringAtom "vx")
    MM2SourceAssertionFrameExecution.floatingHypothesis

protected def floatingSnapshotCanaryAtoms : List Atom :=
  [assertionFrameHypothesisFloatingRule, assertionFrameReloadRuleCaptureRow,
   MM2SourceAssertionFrameExecution.hypothesisSnapshotControl,
   MM2SourceAssertionFrameExecution.exactFloatingLink]

theorem floatingSnapshot_prepends_exact_hypothesis :
    assertionHypothesisSnapshotControlAtom MM2SourceAssertionFrameExecution.fixtureOwner objectRootKey
        (listAtom hypothesisAtom [MM2SourceAssertionFrameExecution.floatingHypothesis]) objectRootKey
        MM2SourceAssertionFrameExecution.fixtureContext ∈
      cFireReflectiveSourceExecFact MM2SourceAssertionFrameExecution.floatingSnapshotCanaryAtoms
        assertionFrameHypothesisFloatingDirective := by
  decide +kernel

protected def forgedFloatingLink : Atom :=
  activeHypothesisLinkRawAtom MM2SourceAssertionFrameExecution.fixtureOwner objectRootKey (stringAtom "vx")
    (hypothesisAtom MM2SourceAssertionFrameExecution.floatingHypothesis)
    (hypothesisLookupRow MM2SourceAssertionFrameExecution.fixtureOwner
      (.floating "vx" "class" "x"))

theorem floatingSnapshot_rejects_inconsistent_runtime_row :
    cmatchInputSpec []
      [assertionFrameHypothesisFloatingRule, MM2SourceAssertionFrameExecution.hypothesisSnapshotControl,
       assertionFrameReloadRuleCaptureRow,
       MM2SourceAssertionFrameExecution.forgedFloatingLink]
      assertionFrameHypothesisFloatingDirective.rule.input = [] := by
  decide +kernel

protected def distinctControl : Atom :=
  assertionDistinctSnapshotControlAtom MM2SourceAssertionFrameExecution.fixtureOwner (listAtom id [])
    (stringAtom "d1") (listAtom id []) MM2SourceAssertionFrameExecution.fixtureContext

protected def distinctLink : Atom :=
  activeDistinctLinkAtom MM2SourceAssertionFrameExecution.fixtureOwner objectRootKey (stringAtom "d1")
    .duplicate .shared
    (.expression
      [.symbol "mm-caller-dv", MM2SourceAssertionFrameExecution.fixtureOwner, stringAtom "x", stringAtom "y"])
    (.expression
      [.symbol "mm-caller-dv", MM2SourceAssertionFrameExecution.fixtureOwner, stringAtom "y", stringAtom "x"])

protected def distinctSnapshotCanaryAtoms : List Atom :=
  [assertionFrameDistinctDuplicateRule, assertionFrameReloadRuleCaptureRow,
   MM2SourceAssertionFrameExecution.distinctControl, MM2SourceAssertionFrameExecution.distinctLink]

theorem distinctSnapshot_preserves_duplicate_occurrence :
    assertionDistinctSnapshotControlAtom MM2SourceAssertionFrameExecution.fixtureOwner (listAtom id [])
        objectRootKey (listAtom stringPairAtom [("x", "y")]) MM2SourceAssertionFrameExecution.fixtureContext ∈
      cFireReflectiveSourceExecFact MM2SourceAssertionFrameExecution.distinctSnapshotCanaryAtoms
        assertionFrameDistinctDuplicateDirective := by
  decide +kernel

protected def continuousEssentialHypothesis : HypothesisView :=
  .essential "e1"
    { typecode := "wff", body := [.var "x", .var "y"] }

protected def continuousFloatingFrontier : Atom := stringAtom "vx"
protected def continuousEssentialFrontier : Atom := stringAtom "e1"
protected def continuousDistinctFirstFrontier : Atom := stringAtom "d1"
protected def continuousDistinctDuplicateFrontier : Atom := stringAtom "d2"

protected def continuousLeftRow : Atom :=
  .expression
    [.symbol "mm-caller-dv", MM2SourceAssertionFrameExecution.fixtureOwner, stringAtom "x", stringAtom "y"]

protected def continuousRightRow : Atom :=
  .expression
    [.symbol "mm-caller-dv", MM2SourceAssertionFrameExecution.fixtureOwner, stringAtom "y", stringAtom "x"]

protected def continuousSnapshotProgram : List Atom :=
  assertionFrameSnapshotRules ++
    [assertionFrameReloadRuleCaptureRow,
     assertionCertificateReloadCapabilityRow
       (.symbol "certificate-reload-rule"),
     assertionHypothesisSnapshotControlAtom MM2SourceAssertionFrameExecution.fixtureOwner
        MM2SourceAssertionFrameExecution.continuousEssentialFrontier (listAtom id [])
        MM2SourceAssertionFrameExecution.continuousDistinctDuplicateFrontier MM2SourceAssertionFrameExecution.fixtureContext,
     activeHypothesisLinkAtom MM2SourceAssertionFrameExecution.fixtureOwner objectRootKey
       MM2SourceAssertionFrameExecution.continuousFloatingFrontier MM2SourceAssertionFrameExecution.floatingHypothesis,
     activeHypothesisLinkAtom MM2SourceAssertionFrameExecution.fixtureOwner MM2SourceAssertionFrameExecution.continuousFloatingFrontier
       MM2SourceAssertionFrameExecution.continuousEssentialFrontier MM2SourceAssertionFrameExecution.continuousEssentialHypothesis,
     activeDistinctLinkAtom MM2SourceAssertionFrameExecution.fixtureOwner objectRootKey
       MM2SourceAssertionFrameExecution.continuousDistinctFirstFrontier .first .live
       MM2SourceAssertionFrameExecution.continuousLeftRow MM2SourceAssertionFrameExecution.continuousRightRow,
     activeDistinctLinkAtom MM2SourceAssertionFrameExecution.fixtureOwner MM2SourceAssertionFrameExecution.continuousDistinctFirstFrontier
       MM2SourceAssertionFrameExecution.continuousDistinctDuplicateFrontier .duplicate .shared
       MM2SourceAssertionFrameExecution.continuousLeftRow MM2SourceAssertionFrameExecution.continuousRightRow]

protected def continuousExpectedHypotheses : Atom :=
  listAtom hypothesisAtom [MM2SourceAssertionFrameExecution.floatingHypothesis, MM2SourceAssertionFrameExecution.continuousEssentialHypothesis]

protected def continuousExpectedDistinct : Atom :=
  listAtom stringPairAtom [("x", "y"), ("x", "y")]

/-- The data path followed by the scheduled snapshot rules has the exact
chronological target.  This symbolic receipt is deliberately separate from
the executable `RunN` trace below, avoiding whole-trace normalization. -/
theorem continuousSnapshot_reference_order_exact :
    Mettapedia.Languages.Metamath.MM2SourceAssertionFrame.prependReverseSnapshot
        [MM2SourceAssertionFrameExecution.continuousEssentialHypothesis, MM2SourceAssertionFrameExecution.floatingHypothesis] =
      [MM2SourceAssertionFrameExecution.floatingHypothesis, MM2SourceAssertionFrameExecution.continuousEssentialHypothesis] /\
    Mettapedia.Languages.Metamath.MM2SourceAssertionFrame.prependReverseSnapshot
        [("x", "y"), ("x", "y")] =
      [("x", "y"), ("x", "y")] := by
  decide +kernel

def continuousSnapshotProgram_has_oslf_native_trace :
    ReflectiveNativeTypeTrace .leaveInert 10 MM2SourceAssertionFrameExecution.continuousSnapshotProgram
      (cReflectiveSourceWorkQueueRunN .leaveInert 10
        MM2SourceAssertionFrameExecution.continuousSnapshotProgram).1 :=
  cReflectiveSourceWorkQueueRunN_nativeTypeTrace .leaveInert 10
    MM2SourceAssertionFrameExecution.continuousSnapshotProgram

#print axioms decodeAssertionFrameContextAtom_encoded
#print axioms assertionFrameContextAtom_injective
#print axioms assertionFrameSnapshotDirectives_dataVariablesInherited
#print axioms assertionFrameSnapshotRules_extract_exact
#print axioms extract_assertionFrameReloadRule_exact
#print axioms assertionFrameFormulaContinuationRows_not_proofNeutral
#print axioms startCanary_selects_directive
#print axioms startCanary_inhabits_target_native_type
#print axioms startCanary_emits_source_bound_formula_request
#print axioms startPattern_rejects_afterProof_candidate_for_axiom
#print axioms floatingSnapshot_prepends_exact_hypothesis
#print axioms floatingSnapshot_rejects_inconsistent_runtime_row
#print axioms distinctSnapshot_preserves_duplicate_occurrence
#print axioms continuousSnapshot_reference_order_exact
#print axioms continuousSnapshotProgram_has_oslf_native_trace

end Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution
