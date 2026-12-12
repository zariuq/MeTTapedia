module

public import Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution
public import Mettapedia.Languages.ProcessCalculi.MORK.MM2FiniteListMembership

import all Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution
import all Mettapedia.Languages.ProcessCalculi.MORK.MM2FiniteListMembership
import all Mettapedia.Languages.ProcessCalculi.MORK.Space

@[expose] public section

/-!
# Native assertion-certificate execution

This module derives the mandatory-variable occurrence stream from the checked
assertion formula and the active-hypothesis snapshot.  It then uses the shared
ordinary-MM2 finite-membership machine in both directions:

* every derived occurrence must be present in the candidate certificate;
* every certificate entry must occur in the derived stream;
* every certificate entry must be absent from its own tail.

The last check establishes duplicate freedom.  No candidate frame or
candidate hypothesis list authorizes these checks.  A successful transaction
emits one typed private evidence row; publication of assertion runtime rows is
left to the next transaction stage.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution

open Mettapedia.GSLT
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.Metamath.InferenceEncoding
open Mettapedia.Languages.Metamath.InferenceProjection
open Mettapedia.Languages.Metamath.MM2DataEncoding
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrame
open Mettapedia.Languages.Metamath.MM2SourceAssertionFrameExecution
open Mettapedia.Languages.Metamath.MM2SourceEventTransformation
open Mettapedia.Languages.Metamath.SourceGSLTRawByteLexical
open Mettapedia.Languages.Metamath.SourceGSLTRawSourceComposition
open Mettapedia.Languages.Metamath.SourceGSLTState
open Mettapedia.Languages.Metamath.SourceInferenceProjection
open Mettapedia.Languages.ProcessCalculi.MORK
open Mettapedia.Languages.ProcessCalculi.MORK.Conformance.Computable
open Mettapedia.Languages.ProcessCalculi.MORK.MM2FiniteListMembership
open Mettapedia.Languages.ProcessCalculi.MORK.ReflectiveComputable
open Mettapedia.Languages.ProcessCalculi.MORK.WQComputable
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis

/-! ## Typed terminal evidence -/

structure AssertionCertificateEvidence where
  context : AssertionFrameContext
  activeHypotheses : List HypothesisView
  activeDistinctVariables : List (String × String)
  requiredOccurrences : List String
deriving DecidableEq

def assertionCertificateEvidenceAtom (owner : Atom)
    (evidence : AssertionCertificateEvidence) : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-certificate-valid", owner,
      assertionFrameContextAtom evidence.context,
      listAtom hypothesisAtom evidence.activeHypotheses,
      listAtom stringPairAtom evidence.activeDistinctVariables,
      listAtom stringAtom evidence.requiredOccurrences]

def decodeAssertionCertificateEvidenceAtom (owner : Atom) :
    Atom → Option AssertionCertificateEvidence
  | .expression
      [.symbol tag, actualOwner, encodedContext, encodedHypotheses,
        encodedDistinct, encodedOccurrences] => do
      guard (tag == "mm-internal-source-assertion-certificate-valid")
      guard (actualOwner == owner)
      let context <- decodeAssertionFrameContextAtom encodedContext
      let activeHypotheses <-
        decodeListAtom decodeHypothesisAtom encodedHypotheses
      let activeDistinctVariables <-
        decodeListAtom decodeStringPairAtom encodedDistinct
      let requiredOccurrences <-
        decodeListAtom decodeStringAtom encodedOccurrences
      pure
        { context, activeHypotheses, activeDistinctVariables,
          requiredOccurrences }
  | _ => none

@[simp] theorem decodeAssertionCertificateEvidenceAtom_encoded
    (owner : Atom) (evidence : AssertionCertificateEvidence) :
    decodeAssertionCertificateEvidenceAtom owner
        (assertionCertificateEvidenceAtom owner evidence) =
      some evidence := by
  cases evidence
  simp [decodeAssertionCertificateEvidenceAtom,
    assertionCertificateEvidenceAtom]

theorem assertionCertificateEvidenceAtom_injective (owner : Atom) :
    Function.Injective (assertionCertificateEvidenceAtom owner) := by
  intro left right equal
  have decoded :=
    congrArg (decodeAssertionCertificateEvidenceAtom owner) equal
  simpa using decoded

def assertionCertificateFaultAtom (owner : Atom)
    (context reason evidence : Atom) : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-certificate-fault", owner,
      context, reason, evidence]

/-! ## Ordinary-MM2 templates -/

protected def nilTemplate : Atom :=
  .expression [.symbol "mm-nil"]

protected def consTemplate (head tail : Atom) : Atom :=
  .expression [.symbol "mm-cons", head, tail]

protected def location (name : String) : Atom :=
  .expression [.symbol "07", .symbol name]

protected def reloadLocation : Atom :=
  .expression [.symbol "36", .symbol "mm-source-assertion-certificate-reload"]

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
      .expression (.symbol "O" :: sinks.map MM2SourceAssertionCertificateExecution.sinkAtom)]

protected def mkDirective (atom loc : Atom) (name : String)
    (patterns : List Atom) (sinks : List Sink) : SourceExecFact :=
  { atom
    loc
    rule :=
      { priority := 7
        name
        input := .compat (mkPattern patterns)
        guards := []
        tmpl := mkTemplate sinks } }

protected def certificateReloadRuleCaptureTemplate : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-certificate-reloader",
      .var "assertion-certificate-reload-rule"]
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (certificateReloadRuleCaptureTemplate)

protected def rulePair (name stem : String) (patterns : List Atom)
    (sinks : List Sink) : Atom × SourceExecFact :=
  let loc := MM2SourceAssertionCertificateExecution.location name
  let self := MM2SourceAssertionCertificateExecution.selfTemplate loc stem
  let allPatterns := self :: certificateReloadRuleCaptureTemplate :: patterns
  let allSinks := .add (.var "assertion-certificate-reload-rule") :: sinks
  let atom := MM2SourceAssertionCertificateExecution.mkRule loc allPatterns allSinks
  (atom, MM2SourceAssertionCertificateExecution.mkDirective atom loc name allPatterns allSinks)
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (rulePair)

/-! ## Shared transaction fields -/

protected def formulaShapeTemplate : Atom :=
  .expression
    [.symbol "mm-formula", .var "certificate-typecode",
      .var "certificate-formula-body"]
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (formulaShapeTemplate)

protected def assertionShapeTemplate : Atom :=
  .expression
    [.symbol "mm-assertion", .var "certificate-assertion-label",
      formulaShapeTemplate, .var "certificate-candidate-frame",
      .var "certificate-candidate-hypotheses"]
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (assertionShapeTemplate)

protected def contextShapeTemplate : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-frame-context",
      .var "certificate-position", .var "certificate-next-position",
      .var "certificate-statement",
      .var "certificate-assertion-position",
      .var "certificate-next-assertion-position",
      .var "certificate-mandatory-variables", assertionShapeTemplate]
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (contextShapeTemplate)

protected def detailedSnapshotTemplate : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-frame-snapshot",
      .var "certificate-source", contextShapeTemplate,
      .var "certificate-hypotheses", .var "certificate-distinct"]
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (detailedSnapshotTemplate)

protected def formulaControlTemplate (body occurrences : Atom) : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-certificate-formula",
      .var "certificate-source", contextShapeTemplate,
      .var "certificate-hypotheses", .var "certificate-distinct", body,
      occurrences, .var "certificate-mandatory-variables"]
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (formulaControlTemplate)

protected def hypothesisControlTemplate
    (allHypotheses hypotheses occurrences : Atom) : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-certificate-hypotheses",
      .var "certificate-source", contextShapeTemplate,
      allHypotheses, hypotheses, .var "certificate-distinct", occurrences,
      .var "certificate-mandatory-variables"]
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (hypothesisControlTemplate)

protected def essentialControlTemplate (hypotheses body occurrences : Atom) :
    Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-certificate-essential",
      .var "certificate-source", contextShapeTemplate, hypotheses,
      .var "certificate-all-hypotheses", .var "certificate-distinct", body,
      occurrences, .var "certificate-mandatory-variables"]
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (essentialControlTemplate)

protected def requiredControlTemplate (occurrences remaining : Atom) : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-certificate-required",
      .var "certificate-source", contextShapeTemplate,
      .var "certificate-all-hypotheses", .var "certificate-distinct",
      occurrences, remaining, .var "certificate-mandatory-variables"]
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (requiredControlTemplate)

protected def certificateControlTemplate (occurrences certificate : Atom) : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-certificate-entries",
      .var "certificate-source", contextShapeTemplate,
      .var "certificate-all-hypotheses", .var "certificate-distinct",
      occurrences, certificate]
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (certificateControlTemplate)

protected def faultTemplate (reason evidence : Atom) : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-certificate-fault",
      .var "certificate-source", contextShapeTemplate, reason,
      evidence]
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (faultTemplate)

protected def validTemplate : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-certificate-valid",
      .var "certificate-source", contextShapeTemplate,
      .var "certificate-all-hypotheses", .var "certificate-distinct",
      .var "certificate-occurrences"]
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (validTemplate)

protected def reloadTriggerTemplate : Atom :=
  .expression
    [.symbol "mm-reload-source-assertion-certificate",
      .var "certificate-source"]

def assertionCertificateReloadTriggerAtom (owner : Atom) : Atom :=
  assertionPhaseReloadTriggerAtom "certificate" owner

def assertionFrameSelectionReloadCapabilityRow (rule : Atom) : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-frame-selection-reloader", rule]

/-! ## Occurrence extraction -/

protected def startPair : Atom × SourceExecFact :=
  rulePair "mm-source-assertion-certificate-start"
    "assertion-certificate-start"
    [detailedSnapshotTemplate]
    [.remove detailedSnapshotTemplate,
      .add (formulaControlTemplate (.var "certificate-formula-body")
        MM2SourceAssertionCertificateExecution.nilTemplate),
      .add MM2SourceAssertionCertificateExecution.reloadTriggerTemplate]
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (startPair)

def assertionCertificateStartRule : Atom := startPair.1
def assertionCertificateStartDirective : SourceExecFact := startPair.2

protected def formulaConstHead : Atom :=
  .expression
    [.symbol constTag, .var "certificate-formula-constant"]
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (formulaConstHead)

protected def formulaVariableHead : Atom :=
  .expression
    [.symbol variableTag, .var "certificate-formula-variable"]
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (formulaVariableHead)

protected def formulaConstPair : Atom × SourceExecFact :=
  let control :=
    formulaControlTemplate
      (MM2SourceAssertionCertificateExecution.consTemplate formulaConstHead (.var "certificate-formula-tail"))
      (.var "certificate-occurrences")
  rulePair "mm-source-assertion-certificate-formula-constant"
    "assertion-certificate-formula-constant"
    [control]
    [.remove control,
      .add (formulaControlTemplate (.var "certificate-formula-tail")
        (.var "certificate-occurrences")),
      .add MM2SourceAssertionCertificateExecution.reloadTriggerTemplate]
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (formulaConstPair)

def assertionCertificateFormulaConstantRule : Atom := formulaConstPair.1
def assertionCertificateFormulaConstantDirective : SourceExecFact :=
  formulaConstPair.2

protected def formulaVariablePair : Atom × SourceExecFact :=
  let control :=
    formulaControlTemplate
      (MM2SourceAssertionCertificateExecution.consTemplate formulaVariableHead (.var "certificate-formula-tail"))
      (.var "certificate-occurrences")
  rulePair "mm-source-assertion-certificate-formula-variable"
    "assertion-certificate-formula-variable"
    [control]
    [.remove control,
      .add (formulaControlTemplate (.var "certificate-formula-tail")
        (MM2SourceAssertionCertificateExecution.consTemplate (.var "certificate-formula-variable")
          (.var "certificate-occurrences"))),
      .add MM2SourceAssertionCertificateExecution.reloadTriggerTemplate]
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (formulaVariablePair)

def assertionCertificateFormulaVariableRule : Atom := formulaVariablePair.1
def assertionCertificateFormulaVariableDirective : SourceExecFact :=
  formulaVariablePair.2

protected def formulaDonePair : Atom × SourceExecFact :=
  let control :=
    formulaControlTemplate MM2SourceAssertionCertificateExecution.nilTemplate (.var "certificate-occurrences")
  rulePair "mm-source-assertion-certificate-formula-done"
    "assertion-certificate-formula-done"
    [control]
    [.remove control,
      .add (hypothesisControlTemplate (.var "certificate-hypotheses")
        (.var "certificate-hypotheses")
        (.var "certificate-occurrences")),
      .add MM2SourceAssertionCertificateExecution.reloadTriggerTemplate]
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (formulaDonePair)

def assertionCertificateFormulaDoneRule : Atom := formulaDonePair.1
def assertionCertificateFormulaDoneDirective : SourceExecFact :=
  formulaDonePair.2

protected def floatingHypothesisHead : Atom :=
  .expression
    [.symbol "mm-floating", .var "certificate-floating-label",
      .var "certificate-floating-typecode",
      .var "certificate-floating-variable"]
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (floatingHypothesisHead)

protected def essentialHypothesisHead : Atom :=
  .expression
    [.symbol "mm-essential", .var "certificate-essential-label",
      .expression
        [.symbol "mm-formula", .var "certificate-essential-typecode",
          .var "certificate-essential-body"]]
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (essentialHypothesisHead)

protected def hypothesisFloatingPair : Atom × SourceExecFact :=
  let control :=
    hypothesisControlTemplate
      (.var "certificate-all-hypotheses")
      (MM2SourceAssertionCertificateExecution.consTemplate floatingHypothesisHead
        (.var "certificate-hypothesis-tail"))
      (.var "certificate-occurrences")
  rulePair "mm-source-assertion-certificate-hypothesis-floating"
    "assertion-certificate-hypothesis-floating"
    [control]
    [.remove control,
      .add (hypothesisControlTemplate
        (.var "certificate-all-hypotheses")
        (.var "certificate-hypothesis-tail")
        (.var "certificate-occurrences")),
      .add MM2SourceAssertionCertificateExecution.reloadTriggerTemplate]
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (hypothesisFloatingPair)

def assertionCertificateHypothesisFloatingRule : Atom :=
  hypothesisFloatingPair.1
def assertionCertificateHypothesisFloatingDirective : SourceExecFact :=
  hypothesisFloatingPair.2

protected def hypothesisEssentialPair : Atom × SourceExecFact :=
  let control :=
    hypothesisControlTemplate
      (.var "certificate-all-hypotheses")
      (MM2SourceAssertionCertificateExecution.consTemplate essentialHypothesisHead
        (.var "certificate-hypothesis-tail"))
      (.var "certificate-occurrences")
  rulePair "mm-source-assertion-certificate-hypothesis-essential"
    "assertion-certificate-hypothesis-essential"
    [control]
    [.remove control,
      .add (essentialControlTemplate
        (.var "certificate-hypothesis-tail")
        (.var "certificate-essential-body")
        (.var "certificate-occurrences")),
      .add MM2SourceAssertionCertificateExecution.reloadTriggerTemplate]
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (hypothesisEssentialPair)

def assertionCertificateHypothesisEssentialRule : Atom :=
  hypothesisEssentialPair.1
def assertionCertificateHypothesisEssentialDirective : SourceExecFact :=
  hypothesisEssentialPair.2

protected def hypothesisDonePair : Atom × SourceExecFact :=
  let control :=
    hypothesisControlTemplate (.var "certificate-all-hypotheses")
      MM2SourceAssertionCertificateExecution.nilTemplate (.var "certificate-occurrences")
  rulePair "mm-source-assertion-certificate-hypothesis-done"
    "assertion-certificate-hypothesis-done"
    [control]
    [.remove control,
      .add (requiredControlTemplate (.var "certificate-occurrences")
        (.var "certificate-occurrences")),
      .add MM2SourceAssertionCertificateExecution.reloadTriggerTemplate]
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (hypothesisDonePair)

def assertionCertificateHypothesisDoneRule : Atom := hypothesisDonePair.1
def assertionCertificateHypothesisDoneDirective : SourceExecFact :=
  hypothesisDonePair.2

protected def essentialConstPair : Atom × SourceExecFact :=
  let control :=
    essentialControlTemplate (.var "certificate-remaining-hypotheses")
      (MM2SourceAssertionCertificateExecution.consTemplate formulaConstHead (.var "certificate-essential-tail"))
      (.var "certificate-occurrences")
  rulePair "mm-source-assertion-certificate-essential-constant"
    "assertion-certificate-essential-constant"
    [control]
    [.remove control,
      .add (essentialControlTemplate
        (.var "certificate-remaining-hypotheses")
        (.var "certificate-essential-tail")
        (.var "certificate-occurrences")),
      .add MM2SourceAssertionCertificateExecution.reloadTriggerTemplate]
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (essentialConstPair)

def assertionCertificateEssentialConstantRule : Atom := essentialConstPair.1
def assertionCertificateEssentialConstantDirective : SourceExecFact :=
  essentialConstPair.2

protected def essentialVariablePair : Atom × SourceExecFact :=
  let control :=
    essentialControlTemplate (.var "certificate-remaining-hypotheses")
      (MM2SourceAssertionCertificateExecution.consTemplate formulaVariableHead (.var "certificate-essential-tail"))
      (.var "certificate-occurrences")
  rulePair "mm-source-assertion-certificate-essential-variable"
    "assertion-certificate-essential-variable"
    [control]
    [.remove control,
      .add (essentialControlTemplate
        (.var "certificate-remaining-hypotheses")
        (.var "certificate-essential-tail")
        (MM2SourceAssertionCertificateExecution.consTemplate (.var "certificate-formula-variable")
          (.var "certificate-occurrences"))),
      .add MM2SourceAssertionCertificateExecution.reloadTriggerTemplate]
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (essentialVariablePair)

def assertionCertificateEssentialVariableRule : Atom := essentialVariablePair.1
def assertionCertificateEssentialVariableDirective : SourceExecFact :=
  essentialVariablePair.2

protected def essentialDonePair : Atom × SourceExecFact :=
  let control :=
    essentialControlTemplate (.var "certificate-remaining-hypotheses")
      MM2SourceAssertionCertificateExecution.nilTemplate (.var "certificate-occurrences")
  rulePair "mm-source-assertion-certificate-essential-done"
    "assertion-certificate-essential-done"
    [control]
    [.remove control,
      .add (hypothesisControlTemplate
        (.var "certificate-all-hypotheses")
        (.var "certificate-remaining-hypotheses")
        (.var "certificate-occurrences")),
      .add MM2SourceAssertionCertificateExecution.reloadTriggerTemplate]
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (essentialDonePair)

def assertionCertificateEssentialDoneRule : Atom := essentialDonePair.1
def assertionCertificateEssentialDoneDirective : SourceExecFact :=
  essentialDonePair.2

/-! ## Two-sided certificate checks through finite membership -/

protected def requiredTicketTemplate (remaining target : Atom) : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-certificate-required-ticket",
      .var "certificate-source", contextShapeTemplate,
      .var "certificate-all-hypotheses", .var "certificate-distinct",
      .var "certificate-occurrences", remaining,
      .var "certificate-mandatory-variables", target]
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (requiredTicketTemplate)

protected def currentRequiredTicketTemplate : Atom :=
  requiredTicketTemplate (.var "certificate-required-tail")
    (.var "certificate-required-name")
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (currentRequiredTicketTemplate)

protected def membershipRequestTemplate (ticket target remaining : Atom) : Atom :=
  membershipRequestRawAtom (.var "certificate-source") ticket target
    MM2SourceAssertionCertificateExecution.nilTemplate remaining
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (membershipRequestTemplate)

protected def membershipFoundTemplate (ticket target : Atom) : Atom :=
  membershipFoundRawAtom (.var "certificate-source") ticket target
    (.var "certificate-membership-visited")
    (.var "certificate-membership-remaining")
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (membershipFoundTemplate)

protected def membershipMissingTemplate (ticket target : Atom) : Atom :=
  membershipMissingRawAtom (.var "certificate-source") ticket target
    (.var "certificate-membership-visited")
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (membershipMissingTemplate)

protected def membershipReloadTemplate : Atom :=
  .expression
    [.symbol "mm-reload-list-membership", .var "certificate-source"]
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (membershipReloadTemplate)

protected def membershipReloadRuleCaptureTemplate : Atom :=
  membershipReloadCapabilityRow (.var "membership-reload-rule")
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (membershipReloadRuleCaptureTemplate)

protected def membershipReturnTemplate (ticket : Atom) : Atom :=
  membershipReturnCapabilityRow (.var "certificate-source") ticket
    (.var "assertion-certificate-reload-rule") MM2SourceAssertionCertificateExecution.reloadTriggerTemplate
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (membershipReturnTemplate)

protected def requiredLaunchPair : Atom × SourceExecFact :=
  let control :=
    requiredControlTemplate (.var "certificate-occurrences")
      (MM2SourceAssertionCertificateExecution.consTemplate (.var "certificate-required-name")
        (.var "certificate-required-tail"))
  rulePair "mm-source-assertion-certificate-required-launch"
    "assertion-certificate-required-launch"
    [control, membershipReloadRuleCaptureTemplate]
    [.remove control,
      .add (.var "membership-reload-rule"),
      .add (membershipRequestTemplate currentRequiredTicketTemplate
        (.var "certificate-required-name")
        (.var "certificate-mandatory-variables")),
      .add (membershipReturnTemplate currentRequiredTicketTemplate),
      .add membershipReloadTemplate]
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (requiredLaunchPair)

def assertionCertificateRequiredLaunchRule : Atom := requiredLaunchPair.1
def assertionCertificateRequiredLaunchDirective : SourceExecFact :=
  requiredLaunchPair.2

protected def requiredFoundPair : Atom × SourceExecFact :=
  rulePair "mm-source-assertion-certificate-required-found"
    "assertion-certificate-required-found"
    [membershipFoundTemplate currentRequiredTicketTemplate
      (.var "certificate-required-name")]
    [.remove (membershipFoundTemplate currentRequiredTicketTemplate
      (.var "certificate-required-name")),
      .add (requiredControlTemplate (.var "certificate-occurrences")
        (.var "certificate-required-tail")),
      .add MM2SourceAssertionCertificateExecution.reloadTriggerTemplate]
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (requiredFoundPair)

def assertionCertificateRequiredFoundRule : Atom := requiredFoundPair.1
def assertionCertificateRequiredFoundDirective : SourceExecFact :=
  requiredFoundPair.2

protected def requiredMissingPair : Atom × SourceExecFact :=
  rulePair "mm-source-assertion-certificate-required-missing"
    "assertion-certificate-required-missing"
    [membershipMissingTemplate currentRequiredTicketTemplate
      (.var "certificate-required-name")]
    [.remove (membershipMissingTemplate currentRequiredTicketTemplate
      (.var "certificate-required-name")),
      .add (faultTemplate (.symbol "missing-mandatory-variable")
        (.var "certificate-required-name"))]
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (requiredMissingPair)

def assertionCertificateRequiredMissingRule : Atom := requiredMissingPair.1
def assertionCertificateRequiredMissingDirective : SourceExecFact :=
  requiredMissingPair.2

protected def requiredDonePair : Atom × SourceExecFact :=
  let control :=
    requiredControlTemplate (.var "certificate-occurrences") MM2SourceAssertionCertificateExecution.nilTemplate
  rulePair "mm-source-assertion-certificate-required-done"
    "assertion-certificate-required-done"
    [control]
    [.remove control,
      .add (certificateControlTemplate (.var "certificate-occurrences")
        (.var "certificate-mandatory-variables")),
      .add MM2SourceAssertionCertificateExecution.reloadTriggerTemplate]
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (requiredDonePair)

def assertionCertificateRequiredDoneRule : Atom := requiredDonePair.1
def assertionCertificateRequiredDoneDirective : SourceExecFact :=
  requiredDonePair.2

protected def coverageTicketTemplate (tail target : Atom) : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-certificate-coverage-ticket",
      .var "certificate-source", contextShapeTemplate,
      .var "certificate-all-hypotheses", .var "certificate-distinct",
      .var "certificate-occurrences", tail, target]
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (coverageTicketTemplate)

protected def currentCoverageTicketTemplate : Atom :=
  coverageTicketTemplate (.var "certificate-entry-tail")
    (.var "certificate-entry-name")
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (currentCoverageTicketTemplate)

protected def duplicateTicketTemplate (tail target : Atom) : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-certificate-duplicate-ticket",
      .var "certificate-source", contextShapeTemplate,
      .var "certificate-all-hypotheses", .var "certificate-distinct",
      .var "certificate-occurrences", tail, target]
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (duplicateTicketTemplate)

protected def currentDuplicateTicketTemplate : Atom :=
  duplicateTicketTemplate (.var "certificate-entry-tail")
    (.var "certificate-entry-name")
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (currentDuplicateTicketTemplate)

protected def certificateLaunchPair : Atom × SourceExecFact :=
  let control :=
    certificateControlTemplate (.var "certificate-occurrences")
      (MM2SourceAssertionCertificateExecution.consTemplate (.var "certificate-entry-name")
        (.var "certificate-entry-tail"))
  rulePair "mm-source-assertion-certificate-entry-launch"
    "assertion-certificate-entry-launch"
    [control, membershipReloadRuleCaptureTemplate]
    [.remove control,
      .add (.var "membership-reload-rule"),
      .add (membershipRequestTemplate currentCoverageTicketTemplate
        (.var "certificate-entry-name")
        (.var "certificate-occurrences")),
      .add (membershipReturnTemplate currentCoverageTicketTemplate),
      .add membershipReloadTemplate]
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (certificateLaunchPair)

def assertionCertificateEntryLaunchRule : Atom := certificateLaunchPair.1
def assertionCertificateEntryLaunchDirective : SourceExecFact :=
  certificateLaunchPair.2

protected def coverageFoundPair : Atom × SourceExecFact :=
  rulePair "mm-source-assertion-certificate-entry-covered"
    "assertion-certificate-entry-covered"
    [membershipFoundTemplate currentCoverageTicketTemplate
      (.var "certificate-entry-name"),
      membershipReloadRuleCaptureTemplate]
    [.remove (membershipFoundTemplate currentCoverageTicketTemplate
      (.var "certificate-entry-name")),
      .add (.var "membership-reload-rule"),
      .add (membershipRequestTemplate currentDuplicateTicketTemplate
        (.var "certificate-entry-name")
        (.var "certificate-entry-tail")),
      .add (membershipReturnTemplate currentDuplicateTicketTemplate),
      .add membershipReloadTemplate]
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (coverageFoundPair)

def assertionCertificateEntryCoveredRule : Atom := coverageFoundPair.1
def assertionCertificateEntryCoveredDirective : SourceExecFact :=
  coverageFoundPair.2

protected def coverageMissingPair : Atom × SourceExecFact :=
  rulePair "mm-source-assertion-certificate-entry-extra"
    "assertion-certificate-entry-extra"
    [membershipMissingTemplate currentCoverageTicketTemplate
      (.var "certificate-entry-name")]
    [.remove (membershipMissingTemplate currentCoverageTicketTemplate
      (.var "certificate-entry-name")),
      .add (faultTemplate (.symbol "extra-mandatory-variable")
        (.var "certificate-entry-name"))]
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (coverageMissingPair)

def assertionCertificateEntryExtraRule : Atom := coverageMissingPair.1
def assertionCertificateEntryExtraDirective : SourceExecFact :=
  coverageMissingPair.2

protected def duplicateFoundPair : Atom × SourceExecFact :=
  rulePair "mm-source-assertion-certificate-entry-duplicate"
    "assertion-certificate-entry-duplicate"
    [membershipFoundTemplate currentDuplicateTicketTemplate
      (.var "certificate-entry-name")]
    [.remove (membershipFoundTemplate currentDuplicateTicketTemplate
      (.var "certificate-entry-name")),
      .add (faultTemplate (.symbol "duplicate-mandatory-variable")
        (.var "certificate-entry-name"))]
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (duplicateFoundPair)

def assertionCertificateEntryDuplicateRule : Atom := duplicateFoundPair.1
def assertionCertificateEntryDuplicateDirective : SourceExecFact :=
  duplicateFoundPair.2

protected def duplicateMissingPair : Atom × SourceExecFact :=
  rulePair "mm-source-assertion-certificate-entry-unique"
    "assertion-certificate-entry-unique"
    [membershipMissingTemplate currentDuplicateTicketTemplate
      (.var "certificate-entry-name")]
    [.remove (membershipMissingTemplate currentDuplicateTicketTemplate
      (.var "certificate-entry-name")),
      .add (certificateControlTemplate (.var "certificate-occurrences")
        (.var "certificate-entry-tail")),
      .add MM2SourceAssertionCertificateExecution.reloadTriggerTemplate]
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (duplicateMissingPair)

def assertionCertificateEntryUniqueRule : Atom := duplicateMissingPair.1
def assertionCertificateEntryUniqueDirective : SourceExecFact :=
  duplicateMissingPair.2

protected def certificateDonePair : Atom × SourceExecFact :=
  let control :=
    certificateControlTemplate (.var "certificate-occurrences") MM2SourceAssertionCertificateExecution.nilTemplate
  rulePair "mm-source-assertion-certificate-entries-done"
    "assertion-certificate-entries-done"
    [control,
      assertionFrameSelectionReloadCapabilityRow
        (.var "assertion-frame-selection-reload-rule")]
    [.remove control, .add validTemplate,
      .add (.var "assertion-frame-selection-reload-rule"),
      .add (assertionPhaseReloadTriggerAtom "frame-selection"
        (.var "certificate-source"))]
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (certificateDonePair)

def assertionCertificateEntriesDoneRule : Atom := certificateDonePair.1
def assertionCertificateEntriesDoneDirective : SourceExecFact :=
  certificateDonePair.2

/-! ## Opaque finite rule inventory -/

def assertionCertificateRules : List Atom :=
  [assertionCertificateStartRule,
   assertionCertificateFormulaConstantRule,
   assertionCertificateFormulaVariableRule,
   assertionCertificateFormulaDoneRule,
   assertionCertificateHypothesisFloatingRule,
   assertionCertificateHypothesisEssentialRule,
   assertionCertificateHypothesisDoneRule,
   assertionCertificateEssentialConstantRule,
   assertionCertificateEssentialVariableRule,
   assertionCertificateEssentialDoneRule,
   assertionCertificateRequiredLaunchRule,
   assertionCertificateRequiredFoundRule,
   assertionCertificateRequiredMissingRule,
   assertionCertificateRequiredDoneRule,
   assertionCertificateEntryLaunchRule,
   assertionCertificateEntryCoveredRule,
   assertionCertificateEntryExtraRule,
   assertionCertificateEntryDuplicateRule,
   assertionCertificateEntryUniqueRule,
   assertionCertificateEntriesDoneRule]

def assertionCertificateDirectives : List SourceExecFact :=
  [assertionCertificateStartDirective,
   assertionCertificateFormulaConstantDirective,
   assertionCertificateFormulaVariableDirective,
   assertionCertificateFormulaDoneDirective,
   assertionCertificateHypothesisFloatingDirective,
   assertionCertificateHypothesisEssentialDirective,
   assertionCertificateHypothesisDoneDirective,
   assertionCertificateEssentialConstantDirective,
   assertionCertificateEssentialVariableDirective,
   assertionCertificateEssentialDoneDirective,
   assertionCertificateRequiredLaunchDirective,
   assertionCertificateRequiredFoundDirective,
   assertionCertificateRequiredMissingDirective,
   assertionCertificateRequiredDoneDirective,
   assertionCertificateEntryLaunchDirective,
   assertionCertificateEntryCoveredDirective,
   assertionCertificateEntryExtraDirective,
   assertionCertificateEntryDuplicateDirective,
   assertionCertificateEntryUniqueDirective,
   assertionCertificateEntriesDoneDirective]

/-- Every variable authored in a certificate-transaction sink is inherited
from that directive's input.  In particular, the threaded all-hypotheses
snapshot cannot be recreated as an output-local variable. -/
theorem assertionCertificateDirectives_dataVariablesInherited :
    (assertionCertificateDirectives.all fun directive =>
      ruleSinksVariablesInherited directive.rule.input
        directive.rule.tmpl.sinks) = true := by
  decide

theorem assertionCertificateRules_extract_exact :
    assertionCertificateRules.filterMap extractSupportedSourceExecFact =
      assertionCertificateDirectives := by
  rfl

protected def ruleKinds : List String :=
  ["start", "formula-constant", "formula-variable", "formula-done",
   "hypothesis-floating", "hypothesis-essential", "hypothesis-done",
   "essential-constant", "essential-variable", "essential-done",
   "required-launch", "required-found", "required-missing",
   "required-done", "entry-launch", "entry-covered", "entry-extra",
   "entry-duplicate", "entry-unique", "entries-done"]
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (ruleKinds)

protected def ruleVariables : List String :=
  ["certificate-rule-start", "certificate-rule-formula-constant",
   "certificate-rule-formula-variable", "certificate-rule-formula-done",
   "certificate-rule-hypothesis-floating",
   "certificate-rule-hypothesis-essential",
   "certificate-rule-hypothesis-done",
   "certificate-rule-essential-constant",
   "certificate-rule-essential-variable",
   "certificate-rule-essential-done",
   "certificate-rule-required-launch", "certificate-rule-required-found",
   "certificate-rule-required-missing", "certificate-rule-required-done",
   "certificate-rule-entry-launch", "certificate-rule-entry-covered",
   "certificate-rule-entry-extra", "certificate-rule-entry-duplicate",
   "certificate-rule-entry-unique", "certificate-rule-entries-done"]
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (ruleVariables)

def assertionCertificateRuleCaptureRow (kind : String) (rule : Atom) : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-certificate-rule",
      .symbol kind, rule]

protected def assertionCertificateRuleCaptureTemplate
    (kind variableName : String) : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-certificate-rule",
      .symbol kind, .var variableName]
open Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution (assertionCertificateRuleCaptureTemplate)

def assertionCertificateRuleCaptureRows : List Atom :=
  List.zipWith assertionCertificateRuleCaptureRow ruleKinds
    assertionCertificateRules

protected def reloadPatterns : List Atom :=
  MM2SourceAssertionCertificateExecution.reloadTriggerTemplate ::
    List.zipWith assertionCertificateRuleCaptureTemplate ruleKinds
      ruleVariables

protected def reloadSinks : List Sink :=
  [.remove MM2SourceAssertionCertificateExecution.reloadTriggerTemplate] ++
    ruleVariables.map fun variableName => .add (.var variableName)

def assertionCertificateReloadRule : Atom :=
  MM2SourceAssertionCertificateExecution.mkRule MM2SourceAssertionCertificateExecution.reloadLocation MM2SourceAssertionCertificateExecution.reloadPatterns MM2SourceAssertionCertificateExecution.reloadSinks

def assertionCertificateReloadDirective : SourceExecFact :=
  { atom := assertionCertificateReloadRule
    loc := MM2SourceAssertionCertificateExecution.reloadLocation
    rule :=
      { priority := 36
        name := "mm-source-assertion-certificate-reload"
        input := .compat (mkPattern MM2SourceAssertionCertificateExecution.reloadPatterns)
        guards := []
        tmpl := mkTemplate MM2SourceAssertionCertificateExecution.reloadSinks } }

theorem extract_assertionCertificateReloadRule_exact :
    extractSupportedSourceExecFact assertionCertificateReloadRule =
      some assertionCertificateReloadDirective := by
  rfl

def assertionCertificateReloadRuleCaptureRow : Atom :=
  assertionCertificateReloadCapabilityRow assertionCertificateReloadRule

/-! ## Focused semantic and executable controls -/

protected def fixtureSpan (start stop : Nat) : LocatedByteSpan :=
  { fileId := "assertion-certificate.mm", start, stop }

protected def fixtureName (name : String) (start stop : Nat) : LocatedName :=
  { span := MM2SourceAssertionCertificateExecution.fixtureSpan start stop, name }

protected def fixtureStatement : RawStatement :=
  .axiomatic (MM2SourceAssertionCertificateExecution.fixtureSpan 0 2) (MM2SourceAssertionCertificateExecution.fixtureName "ax" 3 5)
    (MM2SourceAssertionCertificateExecution.fixtureName "wff" 6 9)
    [MM2SourceAssertionCertificateExecution.fixtureName "x" 10 11] (MM2SourceAssertionCertificateExecution.fixtureSpan 12 14)

protected def fixtureFormula : ConstantHeadedFormula :=
  { typecode := "wff", body := [.var "x"] }

protected def fixtureHypothesis : HypothesisView :=
  .essential "e1" { typecode := "wff", body := [.var "y"] }

protected def fixtureAssertion : SourceAssertion :=
  { label := "ax"
    formula := MM2SourceAssertionCertificateExecution.fixtureFormula
    frame := { distinctVariables := [], hypothesisLabels := ["e1"] }
    hypotheses := [MM2SourceAssertionCertificateExecution.fixtureHypothesis] }

protected def fixtureContext : AssertionFrameContext :=
  { position := 2
    nextPosition := 3
    statement := MM2SourceAssertionCertificateExecution.fixtureStatement
    assertionPosition := 0
    nextAssertionPosition := 1
    certificate := ["x", "y"]
    assertion := MM2SourceAssertionCertificateExecution.fixtureAssertion }

protected def fixtureOwner : Atom := .symbol "assertion-certificate-source"

protected def fixtureSnapshot : Atom :=
  assertionFrameSnapshotAtom MM2SourceAssertionCertificateExecution.fixtureOwner
    (listAtom hypothesisAtom [MM2SourceAssertionCertificateExecution.fixtureHypothesis])
    (listAtom stringPairAtom []) MM2SourceAssertionCertificateExecution.fixtureContext

protected def fixtureFormulaControl (body occurrences : Atom) : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-certificate-formula",
      MM2SourceAssertionCertificateExecution.fixtureOwner, assertionFrameContextAtom MM2SourceAssertionCertificateExecution.fixtureContext,
      listAtom hypothesisAtom [MM2SourceAssertionCertificateExecution.fixtureHypothesis], listAtom stringPairAtom [],
      body, occurrences, listAtom stringAtom MM2SourceAssertionCertificateExecution.fixtureContext.certificate]

protected def fixtureRequiredControl (occurrences remaining : Atom) : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-certificate-required",
      MM2SourceAssertionCertificateExecution.fixtureOwner, assertionFrameContextAtom MM2SourceAssertionCertificateExecution.fixtureContext,
      listAtom hypothesisAtom [MM2SourceAssertionCertificateExecution.fixtureHypothesis], listAtom stringPairAtom [],
      occurrences, remaining, listAtom stringAtom MM2SourceAssertionCertificateExecution.fixtureContext.certificate]

protected def fixtureCertificateControl
    (occurrences certificate : Atom) : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-certificate-entries",
      MM2SourceAssertionCertificateExecution.fixtureOwner, assertionFrameContextAtom MM2SourceAssertionCertificateExecution.fixtureContext,
      listAtom hypothesisAtom [MM2SourceAssertionCertificateExecution.fixtureHypothesis], listAtom stringPairAtom [],
      occurrences, certificate]

protected def fixtureRequiredTicket (remaining target : Atom) : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-certificate-required-ticket",
      MM2SourceAssertionCertificateExecution.fixtureOwner, assertionFrameContextAtom MM2SourceAssertionCertificateExecution.fixtureContext,
      listAtom hypothesisAtom [MM2SourceAssertionCertificateExecution.fixtureHypothesis], listAtom stringPairAtom [],
      listAtom stringAtom ["x", "y"], remaining,
      listAtom stringAtom MM2SourceAssertionCertificateExecution.fixtureContext.certificate, target]

protected def fixtureDuplicateTicket (tail target : Atom) : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-certificate-duplicate-ticket",
      MM2SourceAssertionCertificateExecution.fixtureOwner, assertionFrameContextAtom MM2SourceAssertionCertificateExecution.fixtureContext,
      listAtom hypothesisAtom [MM2SourceAssertionCertificateExecution.fixtureHypothesis], listAtom stringPairAtom [],
      listAtom stringAtom ["x", "y"], tail, target]

protected def fixtureFault (reason evidence : Atom) : Atom :=
  .expression
    [.symbol "mm-internal-source-assertion-certificate-fault",
      MM2SourceAssertionCertificateExecution.fixtureOwner, assertionFrameContextAtom MM2SourceAssertionCertificateExecution.fixtureContext, reason, evidence]

protected def startCanaryProgram : List Atom :=
  [assertionCertificateStartRule, assertionCertificateReloadRuleCaptureRow,
   MM2SourceAssertionCertificateExecution.fixtureSnapshot]

def startCanaryTarget : List Atom :=
  cFireReflectiveSourceExecFact MM2SourceAssertionCertificateExecution.startCanaryProgram
    assertionCertificateStartDirective

theorem startCanary_begins_from_checked_formula :
    MM2SourceAssertionCertificateExecution.fixtureFormulaControl (listAtom runtimeSymAtom MM2SourceAssertionCertificateExecution.fixtureFormula.body)
        MM2SourceAssertionCertificateExecution.nilTemplate ∈ startCanaryTarget := by
  decide +kernel

theorem startCanary_inhabits_exact_native_target :
    (gsltOSLF (reflectiveNativeListExecGSLT .leaveInert)).satisfies
      MM2SourceAssertionCertificateExecution.startCanaryProgram
      (reflectiveNativeListExactTargetNativeType .leaveInert
        startCanaryTarget).pred := by
  apply
    (satisfies_reflectiveNativeListExactTargetNativeType_iff_step
      .leaveInert MM2SourceAssertionCertificateExecution.startCanaryProgram startCanaryTarget).2
  rfl

protected def formulaVariableCanaryProgram : List Atom :=
  [assertionCertificateFormulaVariableRule,
   assertionCertificateReloadRuleCaptureRow,
   MM2SourceAssertionCertificateExecution.fixtureFormulaControl (listAtom runtimeSymAtom [.var "x"])
     MM2SourceAssertionCertificateExecution.nilTemplate]

theorem formulaVariableCanary_retains_occurrence :
    MM2SourceAssertionCertificateExecution.fixtureFormulaControl MM2SourceAssertionCertificateExecution.nilTemplate
        (listAtom stringAtom ["x"]) ∈
      cFireReflectiveSourceExecFact MM2SourceAssertionCertificateExecution.formulaVariableCanaryProgram
        assertionCertificateFormulaVariableDirective := by
  decide +kernel

protected def requiredLaunchCanaryProgram : List Atom :=
  [assertionCertificateRequiredLaunchRule,
   assertionCertificateReloadRuleCaptureRow,
   membershipReloadRuleCaptureRow,
   MM2SourceAssertionCertificateExecution.fixtureRequiredControl (listAtom stringAtom ["x", "y"])
     (listAtom stringAtom ["x", "y"])]

theorem requiredLaunchCanary_queries_exact_certificate :
    membershipRequestRawAtom MM2SourceAssertionCertificateExecution.fixtureOwner
        (MM2SourceAssertionCertificateExecution.fixtureRequiredTicket (listAtom stringAtom ["y"])
          (stringAtom "x"))
        (stringAtom "x") MM2SourceAssertionCertificateExecution.nilTemplate
        (listAtom stringAtom ["x", "y"]) ∈
      cFireReflectiveSourceExecFact MM2SourceAssertionCertificateExecution.requiredLaunchCanaryProgram
        assertionCertificateRequiredLaunchDirective := by
  decide +kernel

protected def duplicateTicketCanary : Atom :=
  MM2SourceAssertionCertificateExecution.fixtureDuplicateTicket (listAtom stringAtom ["x"])
    (stringAtom "x")

protected def duplicateFoundCanaryProgram : List Atom :=
  [assertionCertificateEntryDuplicateRule,
   assertionCertificateReloadRuleCaptureRow,
   membershipFoundRawAtom MM2SourceAssertionCertificateExecution.fixtureOwner MM2SourceAssertionCertificateExecution.duplicateTicketCanary
     (stringAtom "x") MM2SourceAssertionCertificateExecution.nilTemplate MM2SourceAssertionCertificateExecution.nilTemplate]

theorem duplicateFoundCanary_emits_fault :
    MM2SourceAssertionCertificateExecution.fixtureFault (.symbol "duplicate-mandatory-variable")
        (stringAtom "x") ∈
      cFireReflectiveSourceExecFact MM2SourceAssertionCertificateExecution.duplicateFoundCanaryProgram
        assertionCertificateEntryDuplicateDirective := by
  decide +kernel

protected def fixtureEvidence : AssertionCertificateEvidence :=
  { context := MM2SourceAssertionCertificateExecution.fixtureContext
    activeHypotheses := [MM2SourceAssertionCertificateExecution.fixtureHypothesis]
    activeDistinctVariables := []
    requiredOccurrences := ["y", "x"] }

protected def doneCanaryProgram : List Atom :=
  [assertionCertificateEntriesDoneRule,
   assertionCertificateReloadRuleCaptureRow,
   assertionFrameSelectionReloadCapabilityRow
     (.symbol "frame-selection-reload-rule"),
   MM2SourceAssertionCertificateExecution.fixtureCertificateControl
     (listAtom stringAtom MM2SourceAssertionCertificateExecution.fixtureEvidence.requiredOccurrences) MM2SourceAssertionCertificateExecution.nilTemplate]

theorem doneCanary_emits_typed_evidence :
    assertionCertificateEvidenceAtom MM2SourceAssertionCertificateExecution.fixtureOwner MM2SourceAssertionCertificateExecution.fixtureEvidence ∈
      cFireReflectiveSourceExecFact MM2SourceAssertionCertificateExecution.doneCanaryProgram
        assertionCertificateEntriesDoneDirective := by
  decide +kernel

protected def fixtureSemanticState : SourceState :=
  { initialState with activeHypotheses := [MM2SourceAssertionCertificateExecution.fixtureHypothesis] }

theorem fixture_finite_check_is_exact_certificate :
    certificateChecksOccurrences MM2SourceAssertionCertificateExecution.fixtureContext.certificate
        (requiredVariableOccurrences MM2SourceAssertionCertificateExecution.fixtureFormula
          MM2SourceAssertionCertificateExecution.fixtureSemanticState.activeHypotheses) = true /\
      MandatoryVariableCertificate MM2SourceAssertionCertificateExecution.fixtureSemanticState MM2SourceAssertionCertificateExecution.fixtureFormula
        MM2SourceAssertionCertificateExecution.fixtureContext.certificate := by
  constructor
  · decide +kernel
  · exact
      (certificateChecksRequiredOccurrences_iff MM2SourceAssertionCertificateExecution.fixtureSemanticState
        MM2SourceAssertionCertificateExecution.fixtureFormula MM2SourceAssertionCertificateExecution.fixtureContext.certificate).mp (by decide +kernel)

#print axioms decodeAssertionCertificateEvidenceAtom_encoded
#print axioms assertionCertificateEvidenceAtom_injective
#print axioms assertionCertificateDirectives_dataVariablesInherited
#print axioms assertionCertificateRules_extract_exact
#print axioms extract_assertionCertificateReloadRule_exact
#print axioms startCanary_begins_from_checked_formula
#print axioms startCanary_inhabits_exact_native_target
#print axioms formulaVariableCanary_retains_occurrence
#print axioms requiredLaunchCanary_queries_exact_certificate
#print axioms duplicateFoundCanary_emits_fault
#print axioms doneCanary_emits_typed_evidence
#print axioms fixture_finite_check_is_exact_certificate

end Mettapedia.Languages.Metamath.MM2SourceAssertionCertificateExecution
