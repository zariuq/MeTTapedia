module

public import Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution

import all Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution
import all Mettapedia.Languages.ProcessCalculi.MORK.Space

@[expose] public section

/-!
# Native assertion-frame selection execution

This module consumes source-derived certificate evidence and checks the
candidate assertion frame against the active source snapshots.  Essential
hypotheses are synchronized directly.  Floating hypotheses are retained
exactly when their variable occurs in the checked certificate.  Active
distinct-variable occurrences are retained exactly when both endpoints occur
in that certificate.

All membership decisions run through the shared ordinary-MM2 finite-list
machine.  Source order and repeated active `$d` occurrences are preserved.
The terminal row remains private; assertion runtime publication is a later
transaction stage.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.Metamath.MM2SourceAssertionFrameSelectionExecution

open Mettapedia.GSLT
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.Metamath.InferenceEncoding
open Mettapedia.Languages.Metamath.InferenceProjection
open Mettapedia.Languages.Metamath.MM2DataEncoding
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrame
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution
open Mettapedia.Languages.Metamath.SourceInferenceProjection
open Mettapedia.Languages.ProcessCalculi.MORK
open Mettapedia.Languages.ProcessCalculi.MORK.Conformance.Computable
open Mettapedia.Languages.ProcessCalculi.MORK.MM2FiniteListMembership
open Mettapedia.Languages.ProcessCalculi.MORK.ReflectiveComputable
open Mettapedia.Languages.ProcessCalculi.MORK.WQComputable
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis

/-! ## Typed finite comparison -/

structure AssertionFrameSelectionEvidence where
  context : AssertionFrameContext
deriving DecidableEq

def assertionFrameSelectionEvidenceAtom (owner : Atom)
    (evidence : AssertionFrameSelectionEvidence) : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-frame-valid", owner,
      assertionFrameContextAtom evidence.context]

def decodeAssertionFrameSelectionEvidenceAtom (owner : Atom) :
    Atom → Option AssertionFrameSelectionEvidence
  | .expression [.symbol tag, actualOwner, encodedContext] => do
      guard (tag == "mm-internal-source-assertion-frame-valid")
      guard (actualOwner == owner)
      let context <- decodeAssertionFrameContextAtom encodedContext
      pure { context }
  | _ => none

@[simp] theorem decodeAssertionFrameSelectionEvidenceAtom_encoded
    (owner : Atom) (evidence : AssertionFrameSelectionEvidence) :
    decodeAssertionFrameSelectionEvidenceAtom owner
        (assertionFrameSelectionEvidenceAtom owner evidence) =
      some evidence := by
  cases evidence
  simp [decodeAssertionFrameSelectionEvidenceAtom,
    assertionFrameSelectionEvidenceAtom]

theorem assertionFrameSelectionEvidenceAtom_injective (owner : Atom) :
    Function.Injective (assertionFrameSelectionEvidenceAtom owner) := by
  intro left right equal
  have decoded :=
    congrArg (decodeAssertionFrameSelectionEvidenceAtom owner) equal
  simpa using decoded

/-- Pure reference comparison.  It consumes no target artifact and does not
interpret the private terminal tag as authority. -/
def selectAssertionFrame?
    (certificateEvidence : AssertionCertificateEvidence) :
    Option AssertionFrameSelectionEvidence :=
  if assertionFrameChecksSnapshot
      certificateEvidence.context.certificate
      certificateEvidence.activeHypotheses
      certificateEvidence.activeDistinctVariables
      certificateEvidence.context.assertion then
    some { context := certificateEvidence.context }
  else
    none

theorem selectAssertionFrame?_eq_some_iff
    (certificateEvidence : AssertionCertificateEvidence)
    (selectionEvidence : AssertionFrameSelectionEvidence) :
    selectAssertionFrame? certificateEvidence = some selectionEvidence ↔
      assertionFrameChecksSnapshot
          certificateEvidence.context.certificate
          certificateEvidence.activeHypotheses
          certificateEvidence.activeDistinctVariables
          certificateEvidence.context.assertion = true ∧
        selectionEvidence.context = certificateEvidence.context := by
  unfold selectAssertionFrame?
  split
  next checkTrue =>
    constructor
    · intro selected
      have recordEq :
          ({ context := certificateEvidence.context } :
            AssertionFrameSelectionEvidence) = selectionEvidence :=
        Option.some.inj selected
      exact
        ⟨checkTrue,
          (congrArg AssertionFrameSelectionEvidence.context recordEq).symm⟩
    · rintro ⟨_, contextEq⟩
      cases selectionEvidence with
      | mk selectionContext =>
          change selectionContext = certificateEvidence.context at contextEq
          cases contextEq
          rfl
  next checkFalse =>
    constructor
    · intro impossible
      contradiction
    · rintro ⟨checkTrue, _⟩
      exact absurd checkTrue (by simpa using checkFalse)

/-! ## Ordinary-MM2 templates -/

protected def nilTemplate : Atom := .expression [.symbol "mm-nil"]

protected def consTemplate (head tail : Atom) : Atom :=
  .expression [.symbol "mm-cons", head, tail]

protected def location (name : String) : Atom :=
  .expression [.symbol "08", .symbol name]

protected def reloadLocation : Atom :=
  .expression [.symbol "37", .symbol "mm-source-assertion-frame-selection-reload"]

protected def selfTemplate (loc : Atom) (stem : String) : Atom :=
  .expression
    [.symbol "exec", loc, .var (stem ++ "-input"),
      .var (stem ++ "-output")]

protected def sinkAtom : Sink → Atom
  | .add atom => .expression [.symbol "+", atom]
  | .remove atom => .expression [.symbol "-", atom]
  | .head count atom =>
      .expression [.symbol "head", natAtom count, atom]
  | .tail count atom =>
      .expression [.symbol "tail", natAtom count, atom]

protected def mkRule (loc : Atom) (patterns : List Atom)
    (sinks : List Sink) : Atom :=
  .expression
    [.symbol "exec", loc, .expression (.symbol "," :: patterns),
      .expression (.symbol "O" :: sinks.map MM2SourceAssertionFrameSelectionExecution.sinkAtom)]

protected def mkDirective (atom loc : Atom) (name : String)
    (patterns : List Atom) (sinks : List Sink) : SourceExecFact :=
  { atom
    loc
    rule :=
      { priority := 8
        name
        input := .compat (mkPattern patterns)
        guards := []
        tmpl := mkTemplate sinks } }

protected def selectionReloadRuleCaptureTemplate : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-frame-selection-reloader",
      .var "assertion-frame-selection-reload-rule"]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameSelectionExecution (selectionReloadRuleCaptureTemplate)

protected def rulePair (name stem : String) (patterns : List Atom)
    (sinks : List Sink) : Atom × SourceExecFact :=
  let loc := MM2SourceAssertionFrameSelectionExecution.location name
  let self := MM2SourceAssertionFrameSelectionExecution.selfTemplate loc stem
  let allPatterns := self :: selectionReloadRuleCaptureTemplate :: patterns
  let allSinks :=
    .add (.var "assertion-frame-selection-reload-rule") :: sinks
  let atom := MM2SourceAssertionFrameSelectionExecution.mkRule loc allPatterns allSinks
  (atom, MM2SourceAssertionFrameSelectionExecution.mkDirective atom loc name allPatterns allSinks)
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameSelectionExecution (rulePair)

/-! ## Source-bound shared fields -/

protected def formulaShapeTemplate : Atom :=
  .expression
    [.symbol "mm-formula", .var "selection-typecode",
      .var "selection-formula-body"]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameSelectionExecution (formulaShapeTemplate)

protected def frameShapeTemplate : Atom :=
  .expression
    [.symbol "mm-frame", .var "selection-candidate-distinct",
      .var "selection-candidate-labels"]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameSelectionExecution (frameShapeTemplate)

protected def assertionShapeTemplate : Atom :=
  .expression
    [.symbol "mm-assertion", .var "selection-assertion-label",
      formulaShapeTemplate, frameShapeTemplate,
      .var "selection-candidate-hypotheses"]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameSelectionExecution (assertionShapeTemplate)

protected def contextShapeTemplate : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-frame-context",
      .var "selection-position", .var "selection-next-position",
      .var "selection-statement",
      .var "selection-assertion-position",
      .var "selection-next-assertion-position",
      .var "selection-mandatory-variables", assertionShapeTemplate]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameSelectionExecution (contextShapeTemplate)

protected def certificateEvidenceTemplate : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-certificate-valid",
      .var "selection-source", contextShapeTemplate,
      .var "selection-all-hypotheses", .var "selection-all-distinct",
      .var "selection-occurrences"]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameSelectionExecution (certificateEvidenceTemplate)

protected def hypothesisControlTemplate
    (remaining candidateHypotheses candidateLabels : Atom) : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-frame-select-hypotheses",
      .var "selection-source", contextShapeTemplate,
      .var "selection-all-hypotheses", .var "selection-all-distinct",
      .var "selection-occurrences", remaining, candidateHypotheses,
      candidateLabels]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameSelectionExecution (hypothesisControlTemplate)

protected def distinctControlTemplate
    (remaining candidateDistinct : Atom) : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-frame-select-distinct",
      .var "selection-source", contextShapeTemplate,
      .var "selection-all-hypotheses", .var "selection-all-distinct",
      .var "selection-occurrences", remaining, candidateDistinct]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameSelectionExecution (distinctControlTemplate)

protected def floatingHypothesisTemplate : Atom :=
  .expression
    [.symbol "mm-floating", .var "selection-floating-label",
      .var "selection-floating-typecode",
      .var "selection-floating-variable"]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameSelectionExecution (floatingHypothesisTemplate)

protected def essentialHypothesisTemplate : Atom :=
  .expression
    [.symbol "mm-essential", .var "selection-essential-label",
      .var "selection-essential-formula"]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameSelectionExecution (essentialHypothesisTemplate)

protected def pairTemplate : Atom :=
  .expression
    [.symbol "mm-pair", .var "selection-distinct-left",
      .var "selection-distinct-right"]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameSelectionExecution (pairTemplate)

protected def reloadTriggerTemplate : Atom :=
  .expression
    [.symbol "mm-reload-source-assertion-frame-selection",
      .var "selection-source"]

def assertionFrameSelectionReloadTriggerAtom (owner : Atom) : Atom :=
  assertionPhaseReloadTriggerAtom "frame-selection" owner

def assertionPublicationReloadCapabilityRow (rule : Atom) : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-publication-reloader", rule]

protected def membershipReloadTemplate : Atom :=
  .expression
    [.symbol "mm-reload-list-membership", .var "selection-source"]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameSelectionExecution (membershipReloadTemplate)

protected def membershipReloadRuleCaptureTemplate : Atom :=
  membershipReloadCapabilityRow (.var "membership-reload-rule")
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameSelectionExecution (membershipReloadRuleCaptureTemplate)

protected def membershipReturnTemplate (ticket : Atom) : Atom :=
  membershipReturnCapabilityRow (.var "selection-source") ticket
    (.var "assertion-frame-selection-reload-rule")
    MM2SourceAssertionFrameSelectionExecution.reloadTriggerTemplate
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameSelectionExecution (membershipReturnTemplate)

protected def membershipRequestTemplate
    (ticket target remaining : Atom) : Atom :=
  membershipRequestRawAtom (.var "selection-source") ticket target
    MM2SourceAssertionFrameSelectionExecution.nilTemplate remaining
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameSelectionExecution (membershipRequestTemplate)

protected def membershipFoundTemplate (ticket target : Atom) : Atom :=
  membershipFoundRawAtom (.var "selection-source") ticket target
    (.var "selection-membership-visited")
    (.var "selection-membership-remaining")
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameSelectionExecution (membershipFoundTemplate)

protected def membershipMissingTemplate (ticket target : Atom) : Atom :=
  membershipMissingRawAtom (.var "selection-source") ticket target
    (.var "selection-membership-visited")
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameSelectionExecution (membershipMissingTemplate)

protected def validTemplate : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-frame-valid",
      .var "selection-source", contextShapeTemplate]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameSelectionExecution (validTemplate)

/-! ## Hypothesis synchronization -/

protected def startPair : Atom × SourceExecFact :=
  rulePair "mm-source-assertion-frame-selection-start"
    "assertion-frame-selection-start" [certificateEvidenceTemplate]
    [.remove certificateEvidenceTemplate,
      .add (hypothesisControlTemplate
        (.var "selection-all-hypotheses")
        (.var "selection-candidate-hypotheses")
        (.var "selection-candidate-labels")),
      .add MM2SourceAssertionFrameSelectionExecution.reloadTriggerTemplate]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameSelectionExecution (startPair)

def assertionFrameSelectionStartRule : Atom := startPair.1
def assertionFrameSelectionStartDirective : SourceExecFact := startPair.2

protected def essentialPair : Atom × SourceExecFact :=
  let control :=
    hypothesisControlTemplate
      (MM2SourceAssertionFrameSelectionExecution.consTemplate essentialHypothesisTemplate
        (.var "selection-hypothesis-tail"))
      (MM2SourceAssertionFrameSelectionExecution.consTemplate essentialHypothesisTemplate
        (.var "selection-candidate-hypothesis-tail"))
      (MM2SourceAssertionFrameSelectionExecution.consTemplate (.var "selection-essential-label")
        (.var "selection-candidate-label-tail"))
  rulePair "mm-source-assertion-frame-selection-essential"
    "assertion-frame-selection-essential"
    [control]
    [.remove control,
      .add (hypothesisControlTemplate
        (.var "selection-hypothesis-tail")
        (.var "selection-candidate-hypothesis-tail")
        (.var "selection-candidate-label-tail")),
      .add MM2SourceAssertionFrameSelectionExecution.reloadTriggerTemplate]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameSelectionExecution (essentialPair)

def assertionFrameSelectionEssentialRule : Atom := essentialPair.1
def assertionFrameSelectionEssentialDirective : SourceExecFact := essentialPair.2

protected def floatingTicketTemplate
    (remaining candidateHypotheses candidateLabels : Atom) : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-frame-floating-ticket",
      .var "selection-source", contextShapeTemplate,
      .var "selection-all-hypotheses", .var "selection-all-distinct",
      .var "selection-occurrences", remaining, candidateHypotheses,
      candidateLabels, floatingHypothesisTemplate]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameSelectionExecution (floatingTicketTemplate)

protected def currentFloatingTicketTemplate : Atom :=
  floatingTicketTemplate (.var "selection-hypothesis-tail")
    (.var "selection-candidate-hypothesis-remaining")
    (.var "selection-candidate-label-remaining")
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameSelectionExecution (currentFloatingTicketTemplate)

protected def floatingFoundTicketTemplate : Atom :=
  floatingTicketTemplate (.var "selection-hypothesis-tail")
    (MM2SourceAssertionFrameSelectionExecution.consTemplate floatingHypothesisTemplate
      (.var "selection-candidate-hypothesis-tail"))
    (MM2SourceAssertionFrameSelectionExecution.consTemplate (.var "selection-floating-label")
      (.var "selection-candidate-label-tail"))
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameSelectionExecution (floatingFoundTicketTemplate)

protected def floatingLaunchPair : Atom × SourceExecFact :=
  let control :=
    hypothesisControlTemplate
      (MM2SourceAssertionFrameSelectionExecution.consTemplate floatingHypothesisTemplate
        (.var "selection-hypothesis-tail"))
      (.var "selection-candidate-hypothesis-remaining")
      (.var "selection-candidate-label-remaining")
  rulePair "mm-source-assertion-frame-selection-floating-launch"
    "assertion-frame-selection-floating-launch"
    [control, membershipReloadRuleCaptureTemplate]
    [.remove control,
      .add (.var "membership-reload-rule"),
      .add (membershipRequestTemplate currentFloatingTicketTemplate
        (.var "selection-floating-variable")
        (.var "selection-mandatory-variables")),
      .add (membershipReturnTemplate currentFloatingTicketTemplate),
      .add membershipReloadTemplate]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameSelectionExecution (floatingLaunchPair)

def assertionFrameSelectionFloatingLaunchRule : Atom := floatingLaunchPair.1
def assertionFrameSelectionFloatingLaunchDirective : SourceExecFact :=
  floatingLaunchPair.2

protected def floatingFoundPair : Atom × SourceExecFact :=
  rulePair "mm-source-assertion-frame-selection-floating-found"
    "assertion-frame-selection-floating-found"
    [membershipFoundTemplate floatingFoundTicketTemplate
      (.var "selection-floating-variable")]
    [.remove (membershipFoundTemplate floatingFoundTicketTemplate
      (.var "selection-floating-variable")),
      .add (hypothesisControlTemplate
        (.var "selection-hypothesis-tail")
        (.var "selection-candidate-hypothesis-tail")
        (.var "selection-candidate-label-tail")),
      .add MM2SourceAssertionFrameSelectionExecution.reloadTriggerTemplate]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameSelectionExecution (floatingFoundPair)

def assertionFrameSelectionFloatingFoundRule : Atom := floatingFoundPair.1
def assertionFrameSelectionFloatingFoundDirective : SourceExecFact :=
  floatingFoundPair.2

protected def floatingMissingPair : Atom × SourceExecFact :=
  rulePair "mm-source-assertion-frame-selection-floating-missing"
    "assertion-frame-selection-floating-missing"
    [membershipMissingTemplate currentFloatingTicketTemplate
      (.var "selection-floating-variable")]
    [.remove (membershipMissingTemplate currentFloatingTicketTemplate
      (.var "selection-floating-variable")),
      .add (hypothesisControlTemplate
        (.var "selection-hypothesis-tail")
        (.var "selection-candidate-hypothesis-remaining")
        (.var "selection-candidate-label-remaining")),
      .add MM2SourceAssertionFrameSelectionExecution.reloadTriggerTemplate]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameSelectionExecution (floatingMissingPair)

def assertionFrameSelectionFloatingMissingRule : Atom := floatingMissingPair.1
def assertionFrameSelectionFloatingMissingDirective : SourceExecFact :=
  floatingMissingPair.2

protected def hypothesesDonePair : Atom × SourceExecFact :=
  let control :=
    hypothesisControlTemplate MM2SourceAssertionFrameSelectionExecution.nilTemplate
      MM2SourceAssertionFrameSelectionExecution.nilTemplate
      MM2SourceAssertionFrameSelectionExecution.nilTemplate
  rulePair "mm-source-assertion-frame-selection-hypotheses-done"
    "assertion-frame-selection-hypotheses-done"
    [control]
    [.remove control,
      .add (distinctControlTemplate (.var "selection-all-distinct")
        (.var "selection-candidate-distinct")),
      .add MM2SourceAssertionFrameSelectionExecution.reloadTriggerTemplate]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameSelectionExecution (hypothesesDonePair)

def assertionFrameSelectionHypothesesDoneRule : Atom := hypothesesDonePair.1
def assertionFrameSelectionHypothesesDoneDirective : SourceExecFact :=
  hypothesesDonePair.2

/-! ## Distinct-variable synchronization -/

protected def distinctLeftTicketTemplate
    (remaining candidateDistinct : Atom) : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-frame-distinct-left-ticket",
      .var "selection-source", contextShapeTemplate,
      .var "selection-all-hypotheses", .var "selection-all-distinct",
      .var "selection-occurrences", remaining, candidateDistinct,
      pairTemplate]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameSelectionExecution (distinctLeftTicketTemplate)

protected def currentDistinctLeftTicketTemplate : Atom :=
  distinctLeftTicketTemplate (.var "selection-distinct-tail")
    (.var "selection-candidate-distinct-remaining")
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameSelectionExecution (currentDistinctLeftTicketTemplate)

protected def distinctRightTicketTemplate
    (remaining candidateDistinct : Atom) : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-frame-distinct-right-ticket",
      .var "selection-source", contextShapeTemplate,
      .var "selection-all-hypotheses", .var "selection-all-distinct",
      .var "selection-occurrences", remaining, candidateDistinct,
      pairTemplate]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameSelectionExecution (distinctRightTicketTemplate)

protected def currentDistinctRightTicketTemplate : Atom :=
  distinctRightTicketTemplate (.var "selection-distinct-tail")
    (.var "selection-candidate-distinct-remaining")
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameSelectionExecution (currentDistinctRightTicketTemplate)

protected def distinctRightFoundTicketTemplate : Atom :=
  distinctRightTicketTemplate (.var "selection-distinct-tail")
    (MM2SourceAssertionFrameSelectionExecution.consTemplate pairTemplate
      (.var "selection-candidate-distinct-tail"))
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameSelectionExecution (distinctRightFoundTicketTemplate)

protected def distinctLeftLaunchPair : Atom × SourceExecFact :=
  let control :=
    distinctControlTemplate
      (MM2SourceAssertionFrameSelectionExecution.consTemplate pairTemplate
        (.var "selection-distinct-tail"))
      (.var "selection-candidate-distinct-remaining")
  rulePair "mm-source-assertion-frame-selection-distinct-left-launch"
    "assertion-frame-selection-distinct-left-launch"
    [control, membershipReloadRuleCaptureTemplate]
    [.remove control,
      .add (.var "membership-reload-rule"),
      .add (membershipRequestTemplate currentDistinctLeftTicketTemplate
        (.var "selection-distinct-left")
        (.var "selection-mandatory-variables")),
      .add (membershipReturnTemplate currentDistinctLeftTicketTemplate),
      .add membershipReloadTemplate]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameSelectionExecution (distinctLeftLaunchPair)

def assertionFrameSelectionDistinctLeftLaunchRule : Atom :=
  distinctLeftLaunchPair.1
def assertionFrameSelectionDistinctLeftLaunchDirective : SourceExecFact :=
  distinctLeftLaunchPair.2

protected def distinctLeftFoundPair : Atom × SourceExecFact :=
  rulePair "mm-source-assertion-frame-selection-distinct-left-found"
    "assertion-frame-selection-distinct-left-found"
    [membershipFoundTemplate currentDistinctLeftTicketTemplate
      (.var "selection-distinct-left"),
      membershipReloadRuleCaptureTemplate]
    [.remove (membershipFoundTemplate currentDistinctLeftTicketTemplate
      (.var "selection-distinct-left")),
      .add (.var "membership-reload-rule"),
      .add (membershipRequestTemplate currentDistinctRightTicketTemplate
        (.var "selection-distinct-right")
        (.var "selection-mandatory-variables")),
      .add (membershipReturnTemplate currentDistinctRightTicketTemplate),
      .add membershipReloadTemplate]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameSelectionExecution (distinctLeftFoundPair)

def assertionFrameSelectionDistinctLeftFoundRule : Atom :=
  distinctLeftFoundPair.1
def assertionFrameSelectionDistinctLeftFoundDirective : SourceExecFact :=
  distinctLeftFoundPair.2

protected def distinctLeftMissingPair : Atom × SourceExecFact :=
  rulePair "mm-source-assertion-frame-selection-distinct-left-missing"
    "assertion-frame-selection-distinct-left-missing"
    [membershipMissingTemplate currentDistinctLeftTicketTemplate
      (.var "selection-distinct-left")]
    [.remove (membershipMissingTemplate currentDistinctLeftTicketTemplate
      (.var "selection-distinct-left")),
      .add (distinctControlTemplate (.var "selection-distinct-tail")
        (.var "selection-candidate-distinct-remaining")),
      .add MM2SourceAssertionFrameSelectionExecution.reloadTriggerTemplate]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameSelectionExecution (distinctLeftMissingPair)

def assertionFrameSelectionDistinctLeftMissingRule : Atom :=
  distinctLeftMissingPair.1
def assertionFrameSelectionDistinctLeftMissingDirective : SourceExecFact :=
  distinctLeftMissingPair.2

protected def distinctRightFoundPair : Atom × SourceExecFact :=
  rulePair "mm-source-assertion-frame-selection-distinct-right-found"
    "assertion-frame-selection-distinct-right-found"
    [membershipFoundTemplate distinctRightFoundTicketTemplate
      (.var "selection-distinct-right")]
    [.remove (membershipFoundTemplate distinctRightFoundTicketTemplate
      (.var "selection-distinct-right")),
      .add (distinctControlTemplate (.var "selection-distinct-tail")
        (.var "selection-candidate-distinct-tail")),
      .add MM2SourceAssertionFrameSelectionExecution.reloadTriggerTemplate]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameSelectionExecution (distinctRightFoundPair)

def assertionFrameSelectionDistinctRightFoundRule : Atom :=
  distinctRightFoundPair.1
def assertionFrameSelectionDistinctRightFoundDirective : SourceExecFact :=
  distinctRightFoundPair.2

protected def distinctRightMissingPair : Atom × SourceExecFact :=
  rulePair "mm-source-assertion-frame-selection-distinct-right-missing"
    "assertion-frame-selection-distinct-right-missing"
    [membershipMissingTemplate currentDistinctRightTicketTemplate
      (.var "selection-distinct-right")]
    [.remove (membershipMissingTemplate currentDistinctRightTicketTemplate
      (.var "selection-distinct-right")),
      .add (distinctControlTemplate (.var "selection-distinct-tail")
        (.var "selection-candidate-distinct-remaining")),
      .add MM2SourceAssertionFrameSelectionExecution.reloadTriggerTemplate]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameSelectionExecution (distinctRightMissingPair)

def assertionFrameSelectionDistinctRightMissingRule : Atom :=
  distinctRightMissingPair.1
def assertionFrameSelectionDistinctRightMissingDirective : SourceExecFact :=
  distinctRightMissingPair.2

protected def distinctDonePair : Atom × SourceExecFact :=
  let control :=
    distinctControlTemplate MM2SourceAssertionFrameSelectionExecution.nilTemplate
      MM2SourceAssertionFrameSelectionExecution.nilTemplate
  rulePair "mm-source-assertion-frame-selection-distinct-done"
    "assertion-frame-selection-distinct-done"
    [control,
      assertionPublicationReloadCapabilityRow
        (.var "assertion-publication-reload-rule")]
    [.remove control, .add validTemplate,
      .add (.var "assertion-publication-reload-rule"),
      .add (assertionPhaseReloadTriggerAtom "publication"
        (.var "selection-source"))]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameSelectionExecution (distinctDonePair)

def assertionFrameSelectionDistinctDoneRule : Atom := distinctDonePair.1
def assertionFrameSelectionDistinctDoneDirective : SourceExecFact :=
  distinctDonePair.2

/-! ## Finite inventory and opaque reload -/

def assertionFrameSelectionRules : List Atom :=
  [assertionFrameSelectionStartRule,
   assertionFrameSelectionEssentialRule,
   assertionFrameSelectionFloatingLaunchRule,
   assertionFrameSelectionFloatingFoundRule,
   assertionFrameSelectionFloatingMissingRule,
   assertionFrameSelectionHypothesesDoneRule,
   assertionFrameSelectionDistinctLeftLaunchRule,
   assertionFrameSelectionDistinctLeftFoundRule,
   assertionFrameSelectionDistinctLeftMissingRule,
   assertionFrameSelectionDistinctRightFoundRule,
   assertionFrameSelectionDistinctRightMissingRule,
   assertionFrameSelectionDistinctDoneRule]

def assertionFrameSelectionDirectives : List SourceExecFact :=
  [assertionFrameSelectionStartDirective,
   assertionFrameSelectionEssentialDirective,
   assertionFrameSelectionFloatingLaunchDirective,
   assertionFrameSelectionFloatingFoundDirective,
   assertionFrameSelectionFloatingMissingDirective,
   assertionFrameSelectionHypothesesDoneDirective,
   assertionFrameSelectionDistinctLeftLaunchDirective,
   assertionFrameSelectionDistinctLeftFoundDirective,
   assertionFrameSelectionDistinctLeftMissingDirective,
   assertionFrameSelectionDistinctRightFoundDirective,
   assertionFrameSelectionDistinctRightMissingDirective,
   assertionFrameSelectionDistinctDoneDirective]

/-- Every variable authored in a frame-selection transaction sink is
inherited from that directive's input.  Selection can forward captured rows,
but it cannot introduce an unresolved data variable. -/
theorem assertionFrameSelectionDirectives_dataVariablesInherited :
    (assertionFrameSelectionDirectives.all fun directive =>
      ruleSinksVariablesInherited directive.rule.input
        directive.rule.tmpl.sinks) = true := by
  decide

theorem assertionFrameSelectionRules_extract_exact :
    assertionFrameSelectionRules.filterMap extractSupportedSourceExecFact =
      assertionFrameSelectionDirectives := by
  rfl

protected def ruleKinds : List String :=
  ["start", "essential", "floating-launch", "floating-found",
   "floating-missing", "hypotheses-done", "distinct-left-launch",
   "distinct-left-found", "distinct-left-missing", "distinct-right-found",
   "distinct-right-missing", "distinct-done"]
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameSelectionExecution (ruleKinds)

protected def ruleVariables : List String :=
  ["selection-rule-start", "selection-rule-essential",
   "selection-rule-floating-launch", "selection-rule-floating-found",
   "selection-rule-floating-missing", "selection-rule-hypotheses-done",
   "selection-rule-distinct-left-launch",
   "selection-rule-distinct-left-found",
   "selection-rule-distinct-left-missing",
   "selection-rule-distinct-right-found",
   "selection-rule-distinct-right-missing",
   "selection-rule-distinct-done"]

def assertionFrameSelectionRuleCaptureRow (kind : String)
    (rule : Atom) : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-frame-selection-rule",
      .symbol kind, rule]

protected def ruleCaptureTemplate (kind variableName : String) : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-frame-selection-rule",
      .symbol kind, .var variableName]

def assertionFrameSelectionRuleCaptureRows : List Atom :=
  List.zipWith assertionFrameSelectionRuleCaptureRow ruleKinds
    assertionFrameSelectionRules

protected def reloadPatterns : List Atom :=
  MM2SourceAssertionFrameSelectionExecution.reloadTriggerTemplate ::
    List.zipWith MM2SourceAssertionFrameSelectionExecution.ruleCaptureTemplate ruleKinds
      MM2SourceAssertionFrameSelectionExecution.ruleVariables

protected def reloadSinks : List Sink :=
  [.remove MM2SourceAssertionFrameSelectionExecution.reloadTriggerTemplate] ++
    MM2SourceAssertionFrameSelectionExecution.ruleVariables.map fun variableName =>
      .add (.var variableName)

def assertionFrameSelectionReloadRule : Atom :=
  MM2SourceAssertionFrameSelectionExecution.mkRule
    MM2SourceAssertionFrameSelectionExecution.reloadLocation
    MM2SourceAssertionFrameSelectionExecution.reloadPatterns
    MM2SourceAssertionFrameSelectionExecution.reloadSinks

def assertionFrameSelectionReloadDirective : SourceExecFact :=
  { atom := assertionFrameSelectionReloadRule
    loc := MM2SourceAssertionFrameSelectionExecution.reloadLocation
    rule :=
      { priority := 37
        name := "mm-source-assertion-frame-selection-reload"
        input := .compat (mkPattern MM2SourceAssertionFrameSelectionExecution.reloadPatterns)
        guards := []
        tmpl := mkTemplate MM2SourceAssertionFrameSelectionExecution.reloadSinks } }

theorem extract_assertionFrameSelectionReloadRule_exact :
    extractSupportedSourceExecFact assertionFrameSelectionReloadRule =
      some assertionFrameSelectionReloadDirective := by
  rfl

def assertionFrameSelectionReloadRuleCaptureRow : Atom :=
  assertionFrameSelectionReloadCapabilityRow
    assertionFrameSelectionReloadRule

/-! ## Focused executable controls -/

protected def fixtureOwner : Atom := .symbol "frame-selection-source"

protected def floatingX : HypothesisView := .floating "vx" "setvar" "x"
protected def floatingZ : HypothesisView := .floating "vz" "setvar" "z"
protected def essentialY : HypothesisView :=
  .essential "e1" { typecode := "wff", body := [.var "y"] }

protected def fixtureHypotheses : List HypothesisView :=
  [MM2SourceAssertionFrameSelectionExecution.floatingX, MM2SourceAssertionFrameSelectionExecution.floatingZ, MM2SourceAssertionFrameSelectionExecution.essentialY]

protected def fixtureDistinct : List (String × String) :=
  [("x", "y"), ("x", "z"), ("x", "y")]

protected def fixtureFormula : ConstantHeadedFormula :=
  { typecode := "wff", body := [.var "x", .var "y"] }

protected def fixtureState :=
  sourceStateFromAssertionSnapshot MM2SourceAssertionFrameSelectionExecution.fixtureHypotheses MM2SourceAssertionFrameSelectionExecution.fixtureDistinct

protected def fixtureAssertion : SourceAssertion :=
  sourceAssertionFromCertificate MM2SourceAssertionFrameSelectionExecution.fixtureState "ax" MM2SourceAssertionFrameSelectionExecution.fixtureFormula ["x", "y"]

protected def fixtureContext : AssertionFrameContext :=
  { position := 3
    nextPosition := 4
    statement :=
      .axiomatic
        { fileId := "frame-selection.mm", start := 0, stop := 2 }
        { span := { fileId := "frame-selection.mm", start := 3, stop := 5 },
          name := "ax" }
        { span := { fileId := "frame-selection.mm", start := 6, stop := 9 },
          name := "wff" }
        [] { fileId := "frame-selection.mm", start := 10, stop := 12 }
    assertionPosition := 0
    nextAssertionPosition := 1
    certificate := ["x", "y"]
    assertion := MM2SourceAssertionFrameSelectionExecution.fixtureAssertion }

protected def fixtureCertificateEvidence : AssertionCertificateEvidence :=
  { context := MM2SourceAssertionFrameSelectionExecution.fixtureContext
    activeHypotheses := MM2SourceAssertionFrameSelectionExecution.fixtureHypotheses
    activeDistinctVariables := MM2SourceAssertionFrameSelectionExecution.fixtureDistinct
    requiredOccurrences := ["y", "x"] }

protected def fixtureHypothesisControl
    (remaining candidateHypotheses candidateLabels : List Atom) : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-frame-select-hypotheses",
      MM2SourceAssertionFrameSelectionExecution.fixtureOwner, assertionFrameContextAtom MM2SourceAssertionFrameSelectionExecution.fixtureContext,
      listAtom hypothesisAtom MM2SourceAssertionFrameSelectionExecution.fixtureHypotheses,
      listAtom stringPairAtom MM2SourceAssertionFrameSelectionExecution.fixtureDistinct,
      listAtom stringAtom MM2SourceAssertionFrameSelectionExecution.fixtureCertificateEvidence.requiredOccurrences,
      encodedListAtom remaining, encodedListAtom candidateHypotheses,
      encodedListAtom candidateLabels]

protected def fixtureDistinctControl
    (remaining candidateDistinct : List Atom) : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-frame-select-distinct",
      MM2SourceAssertionFrameSelectionExecution.fixtureOwner, assertionFrameContextAtom MM2SourceAssertionFrameSelectionExecution.fixtureContext,
      listAtom hypothesisAtom MM2SourceAssertionFrameSelectionExecution.fixtureHypotheses,
      listAtom stringPairAtom MM2SourceAssertionFrameSelectionExecution.fixtureDistinct,
      listAtom stringAtom MM2SourceAssertionFrameSelectionExecution.fixtureCertificateEvidence.requiredOccurrences,
      encodedListAtom remaining, encodedListAtom candidateDistinct]

protected def fixtureFloatingTicket (remaining candidateHypotheses
    candidateLabels : List Atom) (hypothesis : Atom) : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-frame-floating-ticket",
      MM2SourceAssertionFrameSelectionExecution.fixtureOwner, assertionFrameContextAtom MM2SourceAssertionFrameSelectionExecution.fixtureContext,
      listAtom hypothesisAtom MM2SourceAssertionFrameSelectionExecution.fixtureHypotheses,
      listAtom stringPairAtom MM2SourceAssertionFrameSelectionExecution.fixtureDistinct,
      listAtom stringAtom MM2SourceAssertionFrameSelectionExecution.fixtureCertificateEvidence.requiredOccurrences,
      encodedListAtom remaining, encodedListAtom candidateHypotheses,
      encodedListAtom candidateLabels, hypothesis]

protected def fixtureDistinctLeftTicket (remaining candidateDistinct : List Atom)
    (pair : Atom) : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-frame-distinct-left-ticket",
      MM2SourceAssertionFrameSelectionExecution.fixtureOwner, assertionFrameContextAtom MM2SourceAssertionFrameSelectionExecution.fixtureContext,
      listAtom hypothesisAtom MM2SourceAssertionFrameSelectionExecution.fixtureHypotheses,
      listAtom stringPairAtom MM2SourceAssertionFrameSelectionExecution.fixtureDistinct,
      listAtom stringAtom MM2SourceAssertionFrameSelectionExecution.fixtureCertificateEvidence.requiredOccurrences,
      encodedListAtom remaining, encodedListAtom candidateDistinct, pair]

protected def fixtureDistinctRightTicket (remaining candidateDistinct : List Atom)
    (pair : Atom) : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-frame-distinct-right-ticket",
      MM2SourceAssertionFrameSelectionExecution.fixtureOwner, assertionFrameContextAtom MM2SourceAssertionFrameSelectionExecution.fixtureContext,
      listAtom hypothesisAtom MM2SourceAssertionFrameSelectionExecution.fixtureHypotheses,
      listAtom stringPairAtom MM2SourceAssertionFrameSelectionExecution.fixtureDistinct,
      listAtom stringAtom MM2SourceAssertionFrameSelectionExecution.fixtureCertificateEvidence.requiredOccurrences,
      encodedListAtom remaining, encodedListAtom candidateDistinct, pair]

protected def startCanaryProgram : List Atom :=
  [assertionFrameSelectionStartRule,
   assertionFrameSelectionReloadRuleCaptureRow,
   assertionCertificateEvidenceAtom MM2SourceAssertionFrameSelectionExecution.fixtureOwner MM2SourceAssertionFrameSelectionExecution.fixtureCertificateEvidence]

def startCanaryTarget : List Atom :=
  cFireReflectiveSourceExecFact MM2SourceAssertionFrameSelectionExecution.startCanaryProgram
    assertionFrameSelectionStartDirective

theorem startCanary_emits_exact_synchronized_lists :
    MM2SourceAssertionFrameSelectionExecution.fixtureHypothesisControl
        (MM2SourceAssertionFrameSelectionExecution.fixtureHypotheses.map hypothesisAtom)
        (MM2SourceAssertionFrameSelectionExecution.fixtureAssertion.hypotheses.map hypothesisAtom)
        (MM2SourceAssertionFrameSelectionExecution.fixtureAssertion.frame.hypothesisLabels.map stringAtom) ∈
      startCanaryTarget := by
  decide +kernel

theorem startCanary_inhabits_exact_native_target :
    (gsltOSLF (reflectiveNativeListExecGSLT .leaveInert)).satisfies
      MM2SourceAssertionFrameSelectionExecution.startCanaryProgram
      (reflectiveNativeListExactTargetNativeType .leaveInert
        startCanaryTarget).pred := by
  apply
    (satisfies_reflectiveNativeListExactTargetNativeType_iff_step
      .leaveInert MM2SourceAssertionFrameSelectionExecution.startCanaryProgram startCanaryTarget).2
  rfl

protected def essentialCanaryProgram : List Atom :=
  [assertionFrameSelectionEssentialRule,
   assertionFrameSelectionReloadRuleCaptureRow,
   MM2SourceAssertionFrameSelectionExecution.fixtureHypothesisControl [hypothesisAtom MM2SourceAssertionFrameSelectionExecution.essentialY]
     [hypothesisAtom MM2SourceAssertionFrameSelectionExecution.essentialY] [stringAtom "e1"]]

theorem essentialCanary_consumes_exact_hypothesis_and_label :
    MM2SourceAssertionFrameSelectionExecution.fixtureHypothesisControl [] [] [] ∈
      cFireReflectiveSourceExecFact MM2SourceAssertionFrameSelectionExecution.essentialCanaryProgram
        assertionFrameSelectionEssentialDirective := by
  decide +kernel

protected def floatingLaunchCanaryProgram : List Atom :=
  [assertionFrameSelectionFloatingLaunchRule,
   assertionFrameSelectionReloadRuleCaptureRow,
   membershipReloadRuleCaptureRow,
   MM2SourceAssertionFrameSelectionExecution.fixtureHypothesisControl [hypothesisAtom MM2SourceAssertionFrameSelectionExecution.floatingX]
     [hypothesisAtom MM2SourceAssertionFrameSelectionExecution.floatingX] [stringAtom "vx"]]

theorem floatingLaunchCanary_queries_exact_certificate :
    ∃ request,
      membershipRequestRawAtom MM2SourceAssertionFrameSelectionExecution.fixtureOwner request (stringAtom "x")
          (encodedListAtom []) (listAtom stringAtom ["x", "y"]) ∈
        cFireReflectiveSourceExecFact MM2SourceAssertionFrameSelectionExecution.floatingLaunchCanaryProgram
          assertionFrameSelectionFloatingLaunchDirective := by
  refine ⟨?_, ?_⟩
  · exact
      MM2SourceAssertionFrameSelectionExecution.fixtureFloatingTicket [] [hypothesisAtom MM2SourceAssertionFrameSelectionExecution.floatingX]
        [stringAtom "vx"] (hypothesisAtom MM2SourceAssertionFrameSelectionExecution.floatingX)
  · decide +kernel

protected def floatingFoundCanaryProgram : List Atom :=
  [assertionFrameSelectionFloatingFoundRule,
   assertionFrameSelectionReloadRuleCaptureRow,
   membershipFoundRawAtom MM2SourceAssertionFrameSelectionExecution.fixtureOwner
     (MM2SourceAssertionFrameSelectionExecution.fixtureFloatingTicket [] [hypothesisAtom MM2SourceAssertionFrameSelectionExecution.floatingX]
       [stringAtom "vx"] (hypothesisAtom MM2SourceAssertionFrameSelectionExecution.floatingX))
     (stringAtom "x") (encodedListAtom [])
     (listAtom stringAtom ["y"])]

theorem floatingFoundCanary_consumes_exact_candidate :
    MM2SourceAssertionFrameSelectionExecution.fixtureHypothesisControl [] [] [] ∈
      cFireReflectiveSourceExecFact MM2SourceAssertionFrameSelectionExecution.floatingFoundCanaryProgram
        assertionFrameSelectionFloatingFoundDirective := by
  decide +kernel

protected def floatingMissingCanaryProgram : List Atom :=
  [assertionFrameSelectionFloatingMissingRule,
   assertionFrameSelectionReloadRuleCaptureRow,
   membershipMissingRawAtom MM2SourceAssertionFrameSelectionExecution.fixtureOwner
     (MM2SourceAssertionFrameSelectionExecution.fixtureFloatingTicket [] [] [] (hypothesisAtom MM2SourceAssertionFrameSelectionExecution.floatingZ))
     (stringAtom "z") (listAtom stringAtom ["y", "x"])]

theorem floatingMissingCanary_skips_unselected_source_entry :
    MM2SourceAssertionFrameSelectionExecution.fixtureHypothesisControl [] [] [] ∈
      cFireReflectiveSourceExecFact MM2SourceAssertionFrameSelectionExecution.floatingMissingCanaryProgram
        assertionFrameSelectionFloatingMissingDirective := by
  decide +kernel

protected def hypothesesDoneCanaryProgram : List Atom :=
  [assertionFrameSelectionHypothesesDoneRule,
   assertionFrameSelectionReloadRuleCaptureRow,
   MM2SourceAssertionFrameSelectionExecution.fixtureHypothesisControl [] [] []]

theorem hypothesesDoneCanary_starts_exact_distinct_comparison :
    MM2SourceAssertionFrameSelectionExecution.fixtureDistinctControl (MM2SourceAssertionFrameSelectionExecution.fixtureDistinct.map stringPairAtom)
        (MM2SourceAssertionFrameSelectionExecution.fixtureAssertion.frame.distinctVariables.map stringPairAtom) ∈
      cFireReflectiveSourceExecFact MM2SourceAssertionFrameSelectionExecution.hypothesesDoneCanaryProgram
        assertionFrameSelectionHypothesesDoneDirective := by
  decide +kernel

protected def xyPairAtom : Atom := stringPairAtom ("x", "y")
protected def xzPairAtom : Atom := stringPairAtom ("x", "z")
protected def zxPairAtom : Atom := stringPairAtom ("z", "x")

protected def distinctLeftFoundCanaryProgram : List Atom :=
  [assertionFrameSelectionDistinctLeftFoundRule,
   assertionFrameSelectionReloadRuleCaptureRow,
   membershipReloadRuleCaptureRow,
   membershipFoundRawAtom MM2SourceAssertionFrameSelectionExecution.fixtureOwner
     (MM2SourceAssertionFrameSelectionExecution.fixtureDistinctLeftTicket [] [MM2SourceAssertionFrameSelectionExecution.xyPairAtom] MM2SourceAssertionFrameSelectionExecution.xyPairAtom)
     (stringAtom "x") (encodedListAtom [])
     (listAtom stringAtom ["y"])]

theorem distinctLeftFoundCanary_queries_right_endpoint :
    membershipRequestRawAtom MM2SourceAssertionFrameSelectionExecution.fixtureOwner
        (MM2SourceAssertionFrameSelectionExecution.fixtureDistinctRightTicket [] [MM2SourceAssertionFrameSelectionExecution.xyPairAtom] MM2SourceAssertionFrameSelectionExecution.xyPairAtom)
        (stringAtom "y") (encodedListAtom [])
        (listAtom stringAtom ["x", "y"]) ∈
      cFireReflectiveSourceExecFact MM2SourceAssertionFrameSelectionExecution.distinctLeftFoundCanaryProgram
        assertionFrameSelectionDistinctLeftFoundDirective := by
  decide +kernel

protected def distinctLeftMissingCanaryProgram : List Atom :=
  [assertionFrameSelectionDistinctLeftMissingRule,
   assertionFrameSelectionReloadRuleCaptureRow,
   membershipMissingRawAtom MM2SourceAssertionFrameSelectionExecution.fixtureOwner
     (MM2SourceAssertionFrameSelectionExecution.fixtureDistinctLeftTicket [] [] MM2SourceAssertionFrameSelectionExecution.zxPairAtom)
     (stringAtom "z") (listAtom stringAtom ["y", "x"])]

theorem distinctLeftMissingCanary_skips_source_pair :
    MM2SourceAssertionFrameSelectionExecution.fixtureDistinctControl [] [] ∈
      cFireReflectiveSourceExecFact MM2SourceAssertionFrameSelectionExecution.distinctLeftMissingCanaryProgram
        assertionFrameSelectionDistinctLeftMissingDirective := by
  decide +kernel

protected def distinctRightFoundCanaryProgram : List Atom :=
  [assertionFrameSelectionDistinctRightFoundRule,
   assertionFrameSelectionReloadRuleCaptureRow,
   membershipFoundRawAtom MM2SourceAssertionFrameSelectionExecution.fixtureOwner
     (MM2SourceAssertionFrameSelectionExecution.fixtureDistinctRightTicket [] [MM2SourceAssertionFrameSelectionExecution.xyPairAtom] MM2SourceAssertionFrameSelectionExecution.xyPairAtom)
     (stringAtom "y") (listAtom stringAtom ["x"])
     (encodedListAtom [])]

theorem distinctRightFoundCanary_consumes_exact_candidate_occurrence :
    MM2SourceAssertionFrameSelectionExecution.fixtureDistinctControl [] [] ∈
      cFireReflectiveSourceExecFact MM2SourceAssertionFrameSelectionExecution.distinctRightFoundCanaryProgram
        assertionFrameSelectionDistinctRightFoundDirective := by
  decide +kernel

protected def distinctRightMissingCanaryProgram : List Atom :=
  [assertionFrameSelectionDistinctRightMissingRule,
   assertionFrameSelectionReloadRuleCaptureRow,
   membershipMissingRawAtom MM2SourceAssertionFrameSelectionExecution.fixtureOwner
     (MM2SourceAssertionFrameSelectionExecution.fixtureDistinctRightTicket [] [] MM2SourceAssertionFrameSelectionExecution.xzPairAtom)
     (stringAtom "z") (listAtom stringAtom ["y", "x"])]

theorem distinctRightMissingCanary_skips_source_pair :
    MM2SourceAssertionFrameSelectionExecution.fixtureDistinctControl [] [] ∈
      cFireReflectiveSourceExecFact MM2SourceAssertionFrameSelectionExecution.distinctRightMissingCanaryProgram
        assertionFrameSelectionDistinctRightMissingDirective := by
  decide +kernel

protected def distinctDoneCanaryProgram : List Atom :=
  [assertionFrameSelectionDistinctDoneRule,
   assertionFrameSelectionReloadRuleCaptureRow,
   assertionPublicationReloadCapabilityRow
     (.symbol "publication-reload-rule"),
   MM2SourceAssertionFrameSelectionExecution.fixtureDistinctControl [] []]

theorem distinctDoneCanary_emits_typed_evidence :
    assertionFrameSelectionEvidenceAtom MM2SourceAssertionFrameSelectionExecution.fixtureOwner
        { context := MM2SourceAssertionFrameSelectionExecution.fixtureContext } ∈
      cFireReflectiveSourceExecFact MM2SourceAssertionFrameSelectionExecution.distinctDoneCanaryProgram
        assertionFrameSelectionDistinctDoneDirective := by
  decide +kernel

protected def wrongEssentialCanaryProgram : List Atom :=
  [assertionFrameSelectionEssentialRule,
   assertionFrameSelectionReloadRuleCaptureRow,
   MM2SourceAssertionFrameSelectionExecution.fixtureHypothesisControl [hypothesisAtom MM2SourceAssertionFrameSelectionExecution.essentialY]
     [hypothesisAtom MM2SourceAssertionFrameSelectionExecution.floatingX] [stringAtom "vx"]]

theorem wrongEssentialCanary_preserves_control_without_validation :
    MM2SourceAssertionFrameSelectionExecution.fixtureHypothesisControl [hypothesisAtom MM2SourceAssertionFrameSelectionExecution.essentialY]
        [hypothesisAtom MM2SourceAssertionFrameSelectionExecution.floatingX] [stringAtom "vx"] ∈
      cFireReflectiveSourceExecFact MM2SourceAssertionFrameSelectionExecution.wrongEssentialCanaryProgram
        assertionFrameSelectionEssentialDirective ∧
    assertionFrameSelectionEvidenceAtom MM2SourceAssertionFrameSelectionExecution.fixtureOwner
        { context := MM2SourceAssertionFrameSelectionExecution.fixtureContext } ∉
      cFireReflectiveSourceExecFact MM2SourceAssertionFrameSelectionExecution.wrongEssentialCanaryProgram
        assertionFrameSelectionEssentialDirective := by
  decide +kernel

protected def extraCandidateCanaryProgram : List Atom :=
  [assertionFrameSelectionDistinctDoneRule,
   assertionFrameSelectionReloadRuleCaptureRow,
   assertionPublicationReloadCapabilityRow
     (.symbol "publication-reload-rule"),
   MM2SourceAssertionFrameSelectionExecution.fixtureDistinctControl [] [MM2SourceAssertionFrameSelectionExecution.xyPairAtom]]

theorem extraCandidateCanary_preserves_control_without_validation :
    MM2SourceAssertionFrameSelectionExecution.fixtureDistinctControl [] [MM2SourceAssertionFrameSelectionExecution.xyPairAtom] ∈
      cFireReflectiveSourceExecFact MM2SourceAssertionFrameSelectionExecution.extraCandidateCanaryProgram
        assertionFrameSelectionDistinctDoneDirective ∧
    assertionFrameSelectionEvidenceAtom MM2SourceAssertionFrameSelectionExecution.fixtureOwner
        { context := MM2SourceAssertionFrameSelectionExecution.fixtureContext } ∉
      cFireReflectiveSourceExecFact MM2SourceAssertionFrameSelectionExecution.extraCandidateCanaryProgram
        assertionFrameSelectionDistinctDoneDirective := by
  decide +kernel

theorem fixture_reference_comparison_is_exact :
    selectAssertionFrame? MM2SourceAssertionFrameSelectionExecution.fixtureCertificateEvidence =
      some { context := MM2SourceAssertionFrameSelectionExecution.fixtureContext } := by
  decide +kernel

#print axioms decodeAssertionFrameSelectionEvidenceAtom_encoded
#print axioms assertionFrameSelectionEvidenceAtom_injective
#print axioms assertionFrameSelectionDirectives_dataVariablesInherited
#print axioms selectAssertionFrame?_eq_some_iff
#print axioms assertionFrameSelectionRules_extract_exact
#print axioms extract_assertionFrameSelectionReloadRule_exact
#print axioms startCanary_emits_exact_synchronized_lists
#print axioms startCanary_inhabits_exact_native_target
#print axioms essentialCanary_consumes_exact_hypothesis_and_label
#print axioms floatingLaunchCanary_queries_exact_certificate
#print axioms floatingFoundCanary_consumes_exact_candidate
#print axioms floatingMissingCanary_skips_unselected_source_entry
#print axioms hypothesesDoneCanary_starts_exact_distinct_comparison
#print axioms distinctLeftFoundCanary_queries_right_endpoint
#print axioms distinctLeftMissingCanary_skips_source_pair
#print axioms distinctRightFoundCanary_consumes_exact_candidate_occurrence
#print axioms distinctRightMissingCanary_skips_source_pair
#print axioms distinctDoneCanary_emits_typed_evidence
#print axioms wrongEssentialCanary_preserves_control_without_validation
#print axioms extraCandidateCanary_preserves_control_without_validation
#print axioms fixture_reference_comparison_is_exact

end Mettapedia.Languages.Metamath.MM2SourceAssertionFrameSelectionExecution
