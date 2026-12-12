module

public import Mettapedia.Languages.Metamath.MM2SourceActiveFloatingLookup
public import Mettapedia.Languages.ProcessCalculi.MORK.ComputableMatchWitness

import all Mettapedia.Languages.Metamath.MM2SourceActiveFloatingLookup
import all Mettapedia.Languages.ProcessCalculi.MORK.ComputableMatchWitness
import all Mettapedia.Languages.ProcessCalculi.MORK.Space

@[expose] public section

/-!
# `$d` endpoint classification in ordinary MM2

After the complete pair plan has been validated, each derived pair is checked
against the scoped active floating-hypothesis ledger.  Both endpoints found
means the pair is live for proof execution; either endpoint missing means the
source-level pair is retained but inert in the proof-facing projection.

This module emits a protected status row.  It deliberately does not authorize
or commit the pair: statement-wide staging must collect every status before
any durable `$d` effect is published.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.Metamath.MM2SourceDVEndpointClassification

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.Metamath.InferenceProjection
open Mettapedia.Languages.Metamath.MM2DataEncoding
open Mettapedia.Languages.Metamath.MM2OrderedEventVerifier
open Mettapedia.Languages.Metamath.MM2SourceActiveFloatingLookup
open Mettapedia.Languages.Metamath.MM2SourceDVNameValidation
open Mettapedia.Languages.Metamath.MM2SourceDVPairCommit
open Mettapedia.Languages.Metamath.MM2SourceDVPairPlan
open Mettapedia.Languages.Metamath.MM2SourceDVPairValidation
open Mettapedia.Languages.Metamath.MM2SourceEventTransformation
open Mettapedia.Languages.Metamath.MM2SourceObjectLookup
open Mettapedia.Languages.Metamath.MM2SourceScopeExecution
open Mettapedia.Languages.Metamath.SourceGSLTRawByteLexical
open Mettapedia.Languages.Metamath.SourceGSLTRawSourceComposition
open Mettapedia.Languages.ProcessCalculi.MORK
open Mettapedia.Languages.ProcessCalculi.MORK.Conformance.Computable
open Mettapedia.Languages.ProcessCalculi.MORK.ReflectiveComputable
open Mettapedia.Languages.ProcessCalculi.MORK.WQComputable

abbrev DVPair := String × String

/-! ## Protected request, controls, and result -/

def dvEndpointClassificationRequestAtom (owner : Atom)
    (statementPosition pairCount pairPosition : Nat) (pair : DVPair) : Atom :=
  .expression
    [.symbol "mm-internal-source-dv-endpoint-request", owner,
      natAtom statementPosition, natAtom pairCount, natAtom pairPosition,
      stringPairAtom pair]

def dvEndpointLeftControlAtom (owner : Atom)
    (statementPosition pairCount pairPosition : Nat) (pair : DVPair)
    (right : LocatedName) (frontier : Atom) : Atom :=
  .expression
    [.symbol "mm-internal-source-dv-endpoint-left", owner,
      natAtom statementPosition, natAtom pairCount, natAtom pairPosition,
      stringPairAtom pair, locatedNameAtom right, frontier]

def dvEndpointRightControlAtom (owner : Atom)
    (statementPosition pairCount pairPosition : Nat) (pair : DVPair) : Atom :=
  .expression
    [.symbol "mm-internal-source-dv-endpoint-right", owner,
      natAtom statementPosition, natAtom pairCount, natAtom pairPosition,
      stringPairAtom pair]

def dvEndpointClassificationAtom (owner : Atom)
    (statementPosition pairPosition : Nat) (pair : DVPair)
    (status : DVEndpointStatus) : Atom :=
  .expression
    [.symbol "mm-internal-source-dv-endpoint-status", owner,
      natAtom statementPosition, natAtom pairPosition, stringPairAtom pair,
      dvEndpointStatusAtom status]

def decodeDVEndpointClassificationAtom (owner : Atom) :
    Atom → Option (Nat × Nat × DVPair × DVEndpointStatus)
  | .expression
      [.symbol "mm-internal-source-dv-endpoint-status", actualOwner,
        encodedStatementPosition, encodedPairPosition, encodedPair,
        encodedStatus] => do
      guard (actualOwner == owner)
      let statementPosition <- decodeNatAtom encodedStatementPosition
      let pairPosition <- decodeNatAtom encodedPairPosition
      let pair <- decodeStringPairAtom encodedPair
      let status <- decodeDVEndpointStatusAtom encodedStatus
      pure (statementPosition, pairPosition, pair, status)
  | _ => none

@[simp] theorem decodeDVEndpointClassificationAtom_encoded
    (owner : Atom) (statementPosition pairPosition : Nat) (pair : DVPair)
    (status : DVEndpointStatus) :
    decodeDVEndpointClassificationAtom owner
        (dvEndpointClassificationAtom owner statementPosition pairPosition
          pair status) =
      some (statementPosition, pairPosition, pair, status) := by
  simp [decodeDVEndpointClassificationAtom, dvEndpointClassificationAtom]

@[simp] theorem dvEndpointClassificationRequestAtom_not_proofNeutral
    (owner : Atom) (statementPosition pairCount pairPosition : Nat)
    (pair : DVPair) :
    isProofNeutralInitialAtom
      (dvEndpointClassificationRequestAtom owner statementPosition pairCount
        pairPosition pair) = false := by
  exact verifier_owned_internal_prefix_not_proofNeutral
    "mm-internal-source-dv-endpoint-request"
    [owner, natAtom statementPosition, natAtom pairCount, natAtom pairPosition,
      stringPairAtom pair] (by decide)

/-! ## Exact two-endpoint protocol -/

def location (priority name : String) : Atom :=
  .expression [.symbol priority, .symbol name]

def startLocation :=
  location "02" "mm-source-dv-endpoint-start"
protected def leftFoundLocation :=
  location "03" "mm-source-dv-endpoint-left-found"
open Mettapedia.Languages.Metamath.MM2SourceDVEndpointClassification (leftFoundLocation)
protected def leftMissingLocation :=
  location "03" "mm-source-dv-endpoint-left-missing"
open Mettapedia.Languages.Metamath.MM2SourceDVEndpointClassification (leftMissingLocation)
protected def rightFoundLocation :=
  location "03" "mm-source-dv-endpoint-right-found"
open Mettapedia.Languages.Metamath.MM2SourceDVEndpointClassification (rightFoundLocation)
protected def rightMissingLocation :=
  location "03" "mm-source-dv-endpoint-right-missing"
open Mettapedia.Languages.Metamath.MM2SourceDVEndpointClassification (rightMissingLocation)
protected def reloadLocation :=
  location "36" "mm-source-dv-endpoint-reload"
open Mettapedia.Languages.Metamath.MM2SourceDVEndpointClassification (reloadLocation)

def leftNameTemplate : Atom :=
  .expression
    [.symbol "mm-source-name", .var "left-span", .var "left-name"]
def rightNameTemplate : Atom :=
  .expression
    [.symbol "mm-source-name", .var "right-span", .var "right-name"]
def pairTemplate : Atom :=
  .expression
    [.symbol "mm-pair", .var "left-name", .var "right-name"]

def requestTemplate : Atom :=
  .expression
    [.symbol "mm-internal-source-dv-endpoint-request", .var "source",
      .var "statement-position", .var "pair-count", .var "pair-position",
      pairTemplate]

protected def validatedPairTemplate : Atom :=
  .expression
    [.symbol "mm-internal-source-dv-pair-validated", .var "source",
      .var "statement-position", .var "pair-position", pairTemplate,
      leftNameTemplate, rightNameTemplate]
open Mettapedia.Languages.Metamath.MM2SourceDVEndpointClassification (validatedPairTemplate)

protected def pairValidationCompleteTemplate : Atom :=
  .expression
    [.symbol "mm-internal-source-dv-pair-validation-complete",
      .var "source", .var "statement-position", .var "pair-count"]
open Mettapedia.Languages.Metamath.MM2SourceDVEndpointClassification (pairValidationCompleteTemplate)

protected def activeOwnerTemplate : Atom :=
  .expression [.symbol "mm-source-active-hypothesis-ledger", .var "source"]
open Mettapedia.Languages.Metamath.MM2SourceDVEndpointClassification (activeOwnerTemplate)
protected def activeFrontierTemplate : Atom :=
  .expression
    [.symbol "mm-source-activity-frontier", activeOwnerTemplate,
      .var "active-floating-frontier"]
open Mettapedia.Languages.Metamath.MM2SourceDVEndpointClassification (activeFrontierTemplate)

def leftControlTemplate : Atom :=
  .expression
    [.symbol "mm-internal-source-dv-endpoint-left", .var "source",
      .var "statement-position", .var "pair-count", .var "pair-position",
      pairTemplate, rightNameTemplate, .var "active-floating-frontier"]

protected def rightControlTemplate : Atom :=
  .expression
    [.symbol "mm-internal-source-dv-endpoint-right", .var "source",
      .var "statement-position", .var "pair-count", .var "pair-position",
      pairTemplate]
open Mettapedia.Languages.Metamath.MM2SourceDVEndpointClassification (rightControlTemplate)

def floatingLookupTemplate (control candidate : Atom) : Atom :=
  .expression
    [.symbol "mm-internal-source-active-floating-lookup", .var "source",
      control, candidate, objectRootKey,
      .var "active-floating-frontier"]

protected def floatingFoundTemplate (control candidate : Atom) : Atom :=
  .expression
    [.symbol "mm-internal-source-active-floating-found", .var "source",
      control, candidate, .var "floating-runtime-row"]
open Mettapedia.Languages.Metamath.MM2SourceDVEndpointClassification (floatingFoundTemplate)

protected def floatingMissingTemplate (control candidate : Atom) : Atom :=
  .expression
    [.symbol "mm-internal-source-active-floating-missing", .var "source",
      control, candidate]
open Mettapedia.Languages.Metamath.MM2SourceDVEndpointClassification (floatingMissingTemplate)

protected def liveTemplate : Atom :=
  .expression
    [.symbol "mm-internal-source-dv-endpoint-status", .var "source",
      .var "statement-position", .var "pair-position", pairTemplate,
      .symbol "mm-source-dv-endpoints-live"]
open Mettapedia.Languages.Metamath.MM2SourceDVEndpointClassification (liveTemplate)

protected def inertTemplate : Atom :=
  .expression
    [.symbol "mm-internal-source-dv-endpoint-status", .var "source",
      .var "statement-position", .var "pair-position", pairTemplate,
      .symbol "mm-source-dv-endpoints-inert"]
open Mettapedia.Languages.Metamath.MM2SourceDVEndpointClassification (inertTemplate)

def activeFloatingReloadTemplate : Atom :=
  .expression [.symbol "mm-reload-source-active-floating", .var "source"]
def reloadTriggerTemplate : Atom :=
  .expression [.symbol "mm-reload-source-dv-endpoint", .var "source"]

def dvEndpointReloadTriggerAtom (owner : Atom) : Atom :=
  .expression [.symbol "mm-reload-source-dv-endpoint", owner]

def selfTemplate (loc : Atom) (stem : String) : Atom :=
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
      .expression (.symbol "O" :: sinks.map MM2SourceDVEndpointClassification.sinkAtom)]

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
open Mettapedia.Languages.Metamath.MM2SourceDVEndpointClassification (mkCompatDirective)

def startSelf : Atom := selfTemplate startLocation "dv-endpoint-start"
protected def startPatterns : List Atom :=
  [startSelf, requestTemplate, validatedPairTemplate,
    pairValidationCompleteTemplate, activeFrontierTemplate]
open Mettapedia.Languages.Metamath.MM2SourceDVEndpointClassification (startPatterns)
def startSinks : List Sink :=
  [.add startSelf, .remove requestTemplate,
    .add (floatingLookupTemplate leftControlTemplate leftNameTemplate),
    .add activeFloatingReloadTemplate, .add reloadTriggerTemplate]

def endpointStartRule : Atom := MM2SourceDVEndpointClassification.mkRule startLocation startPatterns startSinks
def endpointStartDirective : SourceExecFact :=
  mkCompatDirective endpointStartRule startLocation 2
    "mm-source-dv-endpoint-start" startPatterns startSinks

protected def leftFoundSelf : Atom :=
  selfTemplate leftFoundLocation "dv-endpoint-left-found"
open Mettapedia.Languages.Metamath.MM2SourceDVEndpointClassification (leftFoundSelf)
protected def leftFoundObservation : Atom :=
  floatingFoundTemplate leftControlTemplate leftNameTemplate
open Mettapedia.Languages.Metamath.MM2SourceDVEndpointClassification (leftFoundObservation)
protected def leftFoundPatterns : List Atom :=
  [leftFoundSelf, leftFoundObservation]
open Mettapedia.Languages.Metamath.MM2SourceDVEndpointClassification (leftFoundPatterns)
protected def leftFoundSinks : List Sink :=
  [.add leftFoundSelf, .remove leftFoundObservation,
    .add (floatingLookupTemplate rightControlTemplate rightNameTemplate),
    .add activeFloatingReloadTemplate, .add reloadTriggerTemplate]
open Mettapedia.Languages.Metamath.MM2SourceDVEndpointClassification (leftFoundSinks)

def endpointLeftFoundRule : Atom :=
  MM2SourceDVEndpointClassification.mkRule leftFoundLocation leftFoundPatterns leftFoundSinks
def endpointLeftFoundDirective : SourceExecFact :=
  mkCompatDirective endpointLeftFoundRule leftFoundLocation 3
    "mm-source-dv-endpoint-left-found" leftFoundPatterns leftFoundSinks

protected def terminalRuleFor (loc : Atom) (stem : String)
    (observation result : Atom) : Atom × SourceExecFact :=
  let self := selfTemplate loc stem
  let patterns := [self, observation]
  let sinks : List Sink := [.add self, .remove observation, .add result]
  let atom := MM2SourceDVEndpointClassification.mkRule loc patterns sinks
  (atom, mkCompatDirective atom loc 3 stem patterns sinks)
open Mettapedia.Languages.Metamath.MM2SourceDVEndpointClassification (terminalRuleFor)

def endpointLeftMissingRule : Atom :=
  (terminalRuleFor leftMissingLocation "mm-source-dv-endpoint-left-missing"
    (floatingMissingTemplate leftControlTemplate leftNameTemplate)
    inertTemplate).1
def endpointLeftMissingDirective : SourceExecFact :=
  (terminalRuleFor leftMissingLocation "mm-source-dv-endpoint-left-missing"
    (floatingMissingTemplate leftControlTemplate leftNameTemplate)
    inertTemplate).2

def endpointRightFoundRule : Atom :=
  (terminalRuleFor rightFoundLocation "mm-source-dv-endpoint-right-found"
    (floatingFoundTemplate rightControlTemplate rightNameTemplate)
    liveTemplate).1
def endpointRightFoundDirective : SourceExecFact :=
  (terminalRuleFor rightFoundLocation "mm-source-dv-endpoint-right-found"
    (floatingFoundTemplate rightControlTemplate rightNameTemplate)
    liveTemplate).2

def endpointRightMissingRule : Atom :=
  (terminalRuleFor rightMissingLocation "mm-source-dv-endpoint-right-missing"
    (floatingMissingTemplate rightControlTemplate rightNameTemplate)
    inertTemplate).1
def endpointRightMissingDirective : SourceExecFact :=
  (terminalRuleFor rightMissingLocation "mm-source-dv-endpoint-right-missing"
    (floatingMissingTemplate rightControlTemplate rightNameTemplate)
    inertTemplate).2

theorem extract_endpointStartRule_exact :
    extractSupportedSourceExecFact endpointStartRule =
      some endpointStartDirective := by rfl
theorem extract_endpointLeftFoundRule_exact :
    extractSupportedSourceExecFact endpointLeftFoundRule =
      some endpointLeftFoundDirective := by rfl
theorem extract_endpointLeftMissingRule_exact :
    extractSupportedSourceExecFact endpointLeftMissingRule =
      some endpointLeftMissingDirective := by rfl
theorem extract_endpointRightFoundRule_exact :
    extractSupportedSourceExecFact endpointRightFoundRule =
      some endpointRightFoundDirective := by rfl
theorem extract_endpointRightMissingRule_exact :
    extractSupportedSourceExecFact endpointRightMissingRule =
      some endpointRightMissingDirective := by rfl

def endpointStepRules : List Atom :=
  [endpointLeftFoundRule, endpointLeftMissingRule,
    endpointRightFoundRule, endpointRightMissingRule]
def endpointStepDirectives : List SourceExecFact :=
  [endpointLeftFoundDirective, endpointLeftMissingDirective,
    endpointRightFoundDirective, endpointRightMissingDirective]

def endpointRuleRow (rule : Atom) : Atom :=
  .expression [.symbol "mm-internal-source-dv-endpoint-rule", rule]

@[simp] theorem endpointRuleRow_not_proofNeutral (rule : Atom) :
    isProofNeutralInitialAtom (endpointRuleRow rule) = false := by
  exact verifier_owned_internal_prefix_not_proofNeutral
    "mm-internal-source-dv-endpoint-rule" [rule] (by decide)

def endpointStaticRows : List Atom := endpointStepRules.map endpointRuleRow

protected def reloadSelf : Atom :=
  selfTemplate reloadLocation "dv-endpoint-reload"
open Mettapedia.Languages.Metamath.MM2SourceDVEndpointClassification (reloadSelf)
protected def reloadRuleTemplate : Atom :=
  .expression
    [.symbol "mm-internal-source-dv-endpoint-rule",
      .var "dv-endpoint-rule"]
open Mettapedia.Languages.Metamath.MM2SourceDVEndpointClassification (reloadRuleTemplate)
protected def reloadPatterns : List Atom :=
  [reloadSelf, reloadTriggerTemplate, reloadRuleTemplate]
open Mettapedia.Languages.Metamath.MM2SourceDVEndpointClassification (reloadPatterns)
protected def reloadSinks : List Sink :=
  [.add reloadSelf, .remove reloadTriggerTemplate,
    .add (.var "dv-endpoint-rule")]
open Mettapedia.Languages.Metamath.MM2SourceDVEndpointClassification (reloadSinks)

def endpointReloadRule : Atom := MM2SourceDVEndpointClassification.mkRule reloadLocation reloadPatterns reloadSinks
def endpointReloadDirective : SourceExecFact :=
  mkCompatDirective endpointReloadRule reloadLocation 36
    "mm-source-dv-endpoint-reload" reloadPatterns reloadSinks

theorem extract_endpointReloadRule_exact :
    extractSupportedSourceExecFact endpointReloadRule =
      some endpointReloadDirective := by rfl

def endpointRules : List Atom :=
  endpointStartRule :: endpointStepRules ++ [endpointReloadRule]
def endpointDirectives : List SourceExecFact :=
  endpointStartDirective :: endpointStepDirectives ++ [endpointReloadDirective]

theorem endpointRules_extract_exact :
    endpointRules.filterMap extractSupportedSourceExecFact =
      endpointDirectives := by rfl

/-! ## Rule-local execution receipts -/

protected def fixtureOwner : Atom := .symbol "dv-endpoint-source"
protected def fixturePair : DVPair := ("x", "y")
protected def fixtureSpan (start stop : Nat) : LocatedByteSpan :=
  { fileId := "dv-endpoint.mm", start, stop }
protected def leftName : LocatedName :=
  { span := MM2SourceDVEndpointClassification.fixtureSpan 3 4, name := "x" }
protected def rightName : LocatedName :=
  { span := MM2SourceDVEndpointClassification.fixtureSpan 5 6, name := "y" }
protected def frontier : Atom := .expression [.symbol "active-hypothesis-frontier"]
protected def request : Atom :=
  dvEndpointClassificationRequestAtom MM2SourceDVEndpointClassification.fixtureOwner 0 1 0 MM2SourceDVEndpointClassification.fixturePair
protected def leftControl : Atom :=
  dvEndpointLeftControlAtom MM2SourceDVEndpointClassification.fixtureOwner 0 1 0 MM2SourceDVEndpointClassification.fixturePair MM2SourceDVEndpointClassification.rightName MM2SourceDVEndpointClassification.frontier
protected def rightControl : Atom :=
  dvEndpointRightControlAtom MM2SourceDVEndpointClassification.fixtureOwner 0 1 0 MM2SourceDVEndpointClassification.fixturePair
protected def leftRuntime : Atom :=
  hypothesisLookupRow MM2SourceDVEndpointClassification.fixtureOwner (.floating "wx" "wff" "x")
protected def rightRuntime : Atom :=
  hypothesisLookupRow MM2SourceDVEndpointClassification.fixtureOwner (.floating "wy" "wff" "y")

theorem endpointStartDirective_sinks_exact :
    endpointStartDirective.rule.tmpl.sinks = startSinks := by
  rfl

protected def startCertificate : Atom :=
  dvPairValidatedAtom MM2SourceDVEndpointClassification.fixtureOwner 0 0 MM2SourceDVEndpointClassification.fixturePair MM2SourceDVEndpointClassification.leftName MM2SourceDVEndpointClassification.rightName
protected def startComplete : Atom :=
  dvPairValidationCompleteAtom MM2SourceDVEndpointClassification.fixtureOwner 0 1
protected def startFrontier : Atom :=
  sourceActivityFrontierAtom (activeHypothesisLedgerOwner MM2SourceDVEndpointClassification.fixtureOwner)
    MM2SourceDVEndpointClassification.frontier
protected def startData : List Atom :=
  [MM2SourceDVEndpointClassification.request, MM2SourceDVEndpointClassification.startCertificate, MM2SourceDVEndpointClassification.startComplete, MM2SourceDVEndpointClassification.startFrontier]
protected def startRead : List Atom := endpointStartRule :: MM2SourceDVEndpointClassification.startData
protected def startSubst₁ : Subst :=
  (cmatchAtom [] startSelf endpointStartRule).getD []
protected def startSubst₂ : Subst :=
  (cmatchAtom MM2SourceDVEndpointClassification.startSubst₁ requestTemplate MM2SourceDVEndpointClassification.request).getD []
protected def startSubst₃ : Subst :=
  (cmatchAtom MM2SourceDVEndpointClassification.startSubst₂ validatedPairTemplate MM2SourceDVEndpointClassification.startCertificate).getD []
protected def startSubst₄ : Subst :=
  (cmatchAtom MM2SourceDVEndpointClassification.startSubst₃ pairValidationCompleteTemplate MM2SourceDVEndpointClassification.startComplete).getD []
protected def startSubst₅ : Subst :=
  (cmatchAtom MM2SourceDVEndpointClassification.startSubst₄ activeFrontierTemplate MM2SourceDVEndpointClassification.startFrontier).getD []

private theorem start_match_path :
    MatchWitnessPath MM2SourceDVEndpointClassification.startRead startPatterns [] [] MM2SourceDVEndpointClassification.startSubst₅
      [MM2SourceDVEndpointClassification.startFrontier, MM2SourceDVEndpointClassification.startComplete, MM2SourceDVEndpointClassification.startCertificate, MM2SourceDVEndpointClassification.request,
        endpointStartRule] := by
  apply MatchWitnessPath.cons (witness := endpointStartRule)
    (after := MM2SourceDVEndpointClassification.startSubst₁) (by simp [MM2SourceDVEndpointClassification.startRead]) (by rfl)
  apply MatchWitnessPath.cons (witness := MM2SourceDVEndpointClassification.request)
    (after := MM2SourceDVEndpointClassification.startSubst₂) (by
      change MM2SourceDVEndpointClassification.request ∈ endpointStartRule :: MM2SourceDVEndpointClassification.startData
      apply List.mem_cons_of_mem
      change MM2SourceDVEndpointClassification.request ∈ MM2SourceDVEndpointClassification.request :: [MM2SourceDVEndpointClassification.startCertificate, MM2SourceDVEndpointClassification.startComplete,
        MM2SourceDVEndpointClassification.startFrontier]
      exact List.mem_cons_self) (by rfl)
  apply MatchWitnessPath.cons (witness := MM2SourceDVEndpointClassification.startCertificate)
    (after := MM2SourceDVEndpointClassification.startSubst₃) (by
      change MM2SourceDVEndpointClassification.startCertificate ∈ endpointStartRule :: MM2SourceDVEndpointClassification.startData
      apply List.mem_cons_of_mem
      change MM2SourceDVEndpointClassification.startCertificate ∈ MM2SourceDVEndpointClassification.request :: MM2SourceDVEndpointClassification.startCertificate ::
        [MM2SourceDVEndpointClassification.startComplete, MM2SourceDVEndpointClassification.startFrontier]
      exact List.mem_cons_of_mem _ List.mem_cons_self) (by rfl)
  apply MatchWitnessPath.cons (witness := MM2SourceDVEndpointClassification.startComplete)
    (after := MM2SourceDVEndpointClassification.startSubst₄) (by
      change MM2SourceDVEndpointClassification.startComplete ∈ endpointStartRule :: MM2SourceDVEndpointClassification.startData
      apply List.mem_cons_of_mem
      change MM2SourceDVEndpointClassification.startComplete ∈ MM2SourceDVEndpointClassification.request :: MM2SourceDVEndpointClassification.startCertificate :: MM2SourceDVEndpointClassification.startComplete ::
        [MM2SourceDVEndpointClassification.startFrontier]
      exact List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)) (by rfl)
  apply MatchWitnessPath.cons (witness := MM2SourceDVEndpointClassification.startFrontier)
    (after := MM2SourceDVEndpointClassification.startSubst₅) (by
      change MM2SourceDVEndpointClassification.startFrontier ∈ endpointStartRule :: MM2SourceDVEndpointClassification.startData
      apply List.mem_cons_of_mem
      change MM2SourceDVEndpointClassification.startFrontier ∈ MM2SourceDVEndpointClassification.request :: MM2SourceDVEndpointClassification.startCertificate :: MM2SourceDVEndpointClassification.startComplete ::
        [MM2SourceDVEndpointClassification.startFrontier]
      exact List.mem_cons_of_mem _
        (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))) (by rfl)
  exact MatchWitnessPath.nil _ _

private theorem start_match_row :
    MM2SourceDVEndpointClassification.startSubst₅ ∈
      (cmatchInputSpec []
        (endpointStartDirective.atom :: MM2SourceDVEndpointClassification.startData.erase
          endpointStartDirective.atom)
        endpointStartDirective.rule.input).map Prod.fst := by
  have pathMember := matchWitnessPath_mem_cmatchInputSpec start_match_path
  have eraseExact :
      MM2SourceDVEndpointClassification.startData.erase endpointStartDirective.atom = MM2SourceDVEndpointClassification.startData := by
    decide +kernel
  rw [eraseExact]
  rw [show endpointStartDirective.atom = endpointStartRule by rfl]
  rw [show endpointStartDirective.rule.input =
    .compat { atoms := startPatterns } by rfl]
  simpa only [MM2SourceDVEndpointClassification.startRead] using pathMember

theorem startCanary_emits_exact_left_lookup :
    activeFloatingLookupAtom MM2SourceDVEndpointClassification.fixtureOwner MM2SourceDVEndpointClassification.leftControl MM2SourceDVEndpointClassification.leftName objectRootKey
        MM2SourceDVEndpointClassification.frontier ∈
      cFireReflectiveSourceExecFact MM2SourceDVEndpointClassification.startData endpointStartDirective := by
  apply mem_cFireReflectiveSourceExecFact_of_add_sink MM2SourceDVEndpointClassification.startData
    endpointStartDirective [.add startSelf, .remove requestTemplate]
    (floatingLookupTemplate leftControlTemplate leftNameTemplate)
    (activeFloatingLookupAtom MM2SourceDVEndpointClassification.fixtureOwner MM2SourceDVEndpointClassification.leftControl MM2SourceDVEndpointClassification.leftName objectRootKey
      MM2SourceDVEndpointClassification.frontier)
    [.add activeFloatingReloadTemplate, .add reloadTriggerTemplate]
    (by rfl) MM2SourceDVEndpointClassification.startSubst₅ start_match_row (by rfl)
  intro sink member
  simp at member
  rcases member with rfl | rfl <;> exact ⟨_, rfl⟩

protected def leftFoundObservedAtom : Atom :=
  activeFloatingFoundAtom MM2SourceDVEndpointClassification.fixtureOwner MM2SourceDVEndpointClassification.leftControl MM2SourceDVEndpointClassification.leftName MM2SourceDVEndpointClassification.leftRuntime
protected def leftFoundData : List Atom := [MM2SourceDVEndpointClassification.leftFoundObservedAtom]
protected def leftFoundRead : List Atom :=
  [endpointLeftFoundRule, MM2SourceDVEndpointClassification.leftFoundObservedAtom]
protected def leftFoundSubst₁ : Subst :=
  (cmatchAtom [] leftFoundSelf endpointLeftFoundRule).getD []
protected def leftFoundSubst₂ : Subst :=
  (cmatchAtom MM2SourceDVEndpointClassification.leftFoundSubst₁ leftFoundObservation
    MM2SourceDVEndpointClassification.leftFoundObservedAtom).getD []

private theorem leftFound_match_path :
    MatchWitnessPath MM2SourceDVEndpointClassification.leftFoundRead leftFoundPatterns [] [] MM2SourceDVEndpointClassification.leftFoundSubst₂
      [MM2SourceDVEndpointClassification.leftFoundObservedAtom, endpointLeftFoundRule] := by
  apply MatchWitnessPath.cons (witness := endpointLeftFoundRule)
    (after := MM2SourceDVEndpointClassification.leftFoundSubst₁) (by simp [MM2SourceDVEndpointClassification.leftFoundRead]) (by rfl)
  apply MatchWitnessPath.cons (witness := MM2SourceDVEndpointClassification.leftFoundObservedAtom)
    (after := MM2SourceDVEndpointClassification.leftFoundSubst₂) (by simp [MM2SourceDVEndpointClassification.leftFoundRead]) (by rfl)
  exact MatchWitnessPath.nil _ _

private theorem leftFound_match_row :
    MM2SourceDVEndpointClassification.leftFoundSubst₂ ∈
      (cmatchInputSpec []
        (endpointLeftFoundDirective.atom :: MM2SourceDVEndpointClassification.leftFoundData.erase
          endpointLeftFoundDirective.atom)
        endpointLeftFoundDirective.rule.input).map Prod.fst := by
  have pathMember := matchWitnessPath_mem_cmatchInputSpec leftFound_match_path
  have eraseExact :
      MM2SourceDVEndpointClassification.leftFoundData.erase endpointLeftFoundDirective.atom =
        MM2SourceDVEndpointClassification.leftFoundData := by
    decide +kernel
  rw [eraseExact]
  rw [show endpointLeftFoundDirective.atom = endpointLeftFoundRule by rfl]
  rw [show endpointLeftFoundDirective.rule.input =
    .compat { atoms := leftFoundPatterns } by rfl]
  simpa only [MM2SourceDVEndpointClassification.leftFoundRead, MM2SourceDVEndpointClassification.leftFoundData] using pathMember

theorem leftFoundCanary_emits_exact_right_lookup :
    activeFloatingLookupAtom MM2SourceDVEndpointClassification.fixtureOwner MM2SourceDVEndpointClassification.rightControl MM2SourceDVEndpointClassification.rightName objectRootKey
        MM2SourceDVEndpointClassification.frontier ∈
      cFireReflectiveSourceExecFact MM2SourceDVEndpointClassification.leftFoundData
        endpointLeftFoundDirective := by
  apply mem_cFireReflectiveSourceExecFact_of_add_sink MM2SourceDVEndpointClassification.leftFoundData
    endpointLeftFoundDirective
    [.add leftFoundSelf, .remove leftFoundObservation]
    (floatingLookupTemplate rightControlTemplate rightNameTemplate)
    (activeFloatingLookupAtom MM2SourceDVEndpointClassification.fixtureOwner MM2SourceDVEndpointClassification.rightControl MM2SourceDVEndpointClassification.rightName objectRootKey
      MM2SourceDVEndpointClassification.frontier)
    [.add activeFloatingReloadTemplate, .add reloadTriggerTemplate]
    (by rfl) MM2SourceDVEndpointClassification.leftFoundSubst₂ leftFound_match_row (by rfl)
  intro sink member
  simp at member
  rcases member with rfl | rfl <;> exact ⟨_, rfl⟩

protected def rightFoundSelf : Atom :=
  selfTemplate rightFoundLocation "mm-source-dv-endpoint-right-found"
protected def rightFoundObservationTemplate : Atom :=
  floatingFoundTemplate rightControlTemplate rightNameTemplate
protected def rightFoundPatterns : List Atom :=
  [MM2SourceDVEndpointClassification.rightFoundSelf, MM2SourceDVEndpointClassification.rightFoundObservationTemplate]
protected def leftMissingSelf : Atom :=
  selfTemplate leftMissingLocation "mm-source-dv-endpoint-left-missing"
protected def leftMissingObservationTemplate : Atom :=
  floatingMissingTemplate leftControlTemplate leftNameTemplate
protected def leftMissingPatterns : List Atom :=
  [MM2SourceDVEndpointClassification.leftMissingSelf, MM2SourceDVEndpointClassification.leftMissingObservationTemplate]
protected def rightMissingSelf : Atom :=
  selfTemplate rightMissingLocation "mm-source-dv-endpoint-right-missing"
protected def rightMissingObservationTemplate : Atom :=
  floatingMissingTemplate rightControlTemplate rightNameTemplate
protected def rightMissingPatterns : List Atom :=
  [MM2SourceDVEndpointClassification.rightMissingSelf, MM2SourceDVEndpointClassification.rightMissingObservationTemplate]

protected def liveObservation : Atom :=
  activeFloatingFoundAtom MM2SourceDVEndpointClassification.fixtureOwner MM2SourceDVEndpointClassification.rightControl MM2SourceDVEndpointClassification.rightName MM2SourceDVEndpointClassification.rightRuntime
protected def leftMissingObservation : Atom :=
  activeFloatingMissingAtom MM2SourceDVEndpointClassification.fixtureOwner MM2SourceDVEndpointClassification.leftControl MM2SourceDVEndpointClassification.leftName
protected def rightMissingObservation : Atom :=
  activeFloatingMissingAtom MM2SourceDVEndpointClassification.fixtureOwner MM2SourceDVEndpointClassification.rightControl MM2SourceDVEndpointClassification.rightName

private theorem terminalCanary_emits_result
    (rule self observationPattern observed resultTemplate result : Atom)
    (directive : SourceExecFact)
    (patterns : List Atom)
    (sinks_exact : directive.rule.tmpl.sinks =
      [.add self, .remove observationPattern] ++ [.add resultTemplate])
    (first : Subst)
    (first_match : cmatchAtom [] self rule = some first)
    (final : Subst)
    (second_match :
      cmatchAtom first observationPattern observed = some final)
    (atom_exact : directive.atom = rule)
    (input_exact : directive.rule.input = .compat { atoms := patterns })
    (patterns_exact : patterns = [self, observationPattern])
    (observed_ne_rule : observed ≠ rule)
    (instantiates :
      instantiateTemplateAtom? final resultTemplate = some result) :
    result ∈ cFireReflectiveSourceExecFact [observed] directive := by
  have path : MatchWitnessPath [rule, observed] patterns [] [] final
      [observed, rule] := by
    rw [patterns_exact]
    apply MatchWitnessPath.cons (witness := rule) (after := first)
      (by simp) first_match
    apply MatchWitnessPath.cons (witness := observed) (after := final)
      (by simp) second_match
    exact MatchWitnessPath.nil _ _
  have pathMember := matchWitnessPath_mem_cmatchInputSpec path
  have rowMember : final ∈
      (cmatchInputSpec []
        (directive.atom :: [observed].erase directive.atom)
        directive.rule.input).map Prod.fst := by
    rw [atom_exact, input_exact]
    simpa [observed_ne_rule] using pathMember
  exact mem_cFireReflectiveSourceExecFact_of_last_add [observed]
    directive [.add self, .remove observationPattern] resultTemplate result
    sinks_exact final rowMember instantiates

theorem rightFoundCanary_emits_live :
    dvEndpointClassificationAtom MM2SourceDVEndpointClassification.fixtureOwner 0 0 MM2SourceDVEndpointClassification.fixturePair .live ∈
      cFireReflectiveSourceExecFact [MM2SourceDVEndpointClassification.liveObservation]
        endpointRightFoundDirective := by
  apply terminalCanary_emits_result endpointRightFoundRule MM2SourceDVEndpointClassification.rightFoundSelf
    MM2SourceDVEndpointClassification.rightFoundObservationTemplate MM2SourceDVEndpointClassification.liveObservation liveTemplate
    (dvEndpointClassificationAtom MM2SourceDVEndpointClassification.fixtureOwner 0 0 MM2SourceDVEndpointClassification.fixturePair .live)
    endpointRightFoundDirective MM2SourceDVEndpointClassification.rightFoundPatterns (by rfl)
    ((cmatchAtom [] MM2SourceDVEndpointClassification.rightFoundSelf endpointRightFoundRule).getD []) (by rfl)
    ((cmatchAtom
      ((cmatchAtom [] MM2SourceDVEndpointClassification.rightFoundSelf endpointRightFoundRule).getD [])
      MM2SourceDVEndpointClassification.rightFoundObservationTemplate MM2SourceDVEndpointClassification.liveObservation).getD []) (by rfl)
    (by rfl) (by rfl) (by rfl) (by decide) (by rfl)

protected def rightFoundOSLFAtoms : List Atom :=
  [endpointRightFoundRule, MM2SourceDVEndpointClassification.liveObservation]
protected def rightFoundOSLFSource : Space := MM2SourceDVEndpointClassification.rightFoundOSLFAtoms.toFinset
private theorem rightFoundOSLFAtoms_nodup : MM2SourceDVEndpointClassification.rightFoundOSLFAtoms.Nodup := by
  decide +kernel
private theorem rightFoundOSLFAtoms_supported :
    cSupportedSourceExecFacts MM2SourceDVEndpointClassification.rightFoundOSLFAtoms =
      [endpointRightFoundDirective] := by
  rfl
private theorem rightFoundOSLF_selects :
    selectNextScheduled
        (supportedSourceExecFactsOfSpace MM2SourceDVEndpointClassification.rightFoundOSLFSource) =
      some endpointRightFoundDirective := by
  exact reflective_selects_of_computable_supported_singleton
    MM2SourceDVEndpointClassification.rightFoundOSLFAtoms endpointRightFoundDirective
    rightFoundOSLFAtoms_nodup rightFoundOSLFAtoms_supported

theorem rightFoundCanary_inhabits_target_native_type :
    let target := fireReflectiveSourceExecFact MM2SourceDVEndpointClassification.rightFoundOSLFSource
      endpointRightFoundDirective
    (Mettapedia.OSLF.Framework.GSLTTypeSynthesis.gsltOSLF
      (reflectiveSourceExecGSLT .leaveInert)).satisfies
      MM2SourceDVEndpointClassification.rightFoundOSLFSource
      (reflectiveSourceExecExactTargetNativeType target).pred := by
  dsimp only
  exact reflective_event_inhabits_exact_target
    (reflectiveEventOfSelected rightFoundOSLF_selects)

theorem leftMissingCanary_emits_inert :
    dvEndpointClassificationAtom MM2SourceDVEndpointClassification.fixtureOwner 0 0 MM2SourceDVEndpointClassification.fixturePair .inert ∈
      cFireReflectiveSourceExecFact [MM2SourceDVEndpointClassification.leftMissingObservation]
        endpointLeftMissingDirective := by
  apply terminalCanary_emits_result endpointLeftMissingRule MM2SourceDVEndpointClassification.leftMissingSelf
    MM2SourceDVEndpointClassification.leftMissingObservationTemplate MM2SourceDVEndpointClassification.leftMissingObservation inertTemplate
    (dvEndpointClassificationAtom MM2SourceDVEndpointClassification.fixtureOwner 0 0 MM2SourceDVEndpointClassification.fixturePair .inert)
    endpointLeftMissingDirective MM2SourceDVEndpointClassification.leftMissingPatterns (by rfl)
    ((cmatchAtom [] MM2SourceDVEndpointClassification.leftMissingSelf endpointLeftMissingRule).getD []) (by rfl)
    ((cmatchAtom
      ((cmatchAtom [] MM2SourceDVEndpointClassification.leftMissingSelf endpointLeftMissingRule).getD [])
      MM2SourceDVEndpointClassification.leftMissingObservationTemplate MM2SourceDVEndpointClassification.leftMissingObservation).getD []) (by rfl)
    (by rfl) (by rfl) (by rfl) (by decide) (by rfl)

theorem rightMissingCanary_emits_inert :
    dvEndpointClassificationAtom MM2SourceDVEndpointClassification.fixtureOwner 0 0 MM2SourceDVEndpointClassification.fixturePair .inert ∈
      cFireReflectiveSourceExecFact [MM2SourceDVEndpointClassification.rightMissingObservation]
        endpointRightMissingDirective := by
  apply terminalCanary_emits_result endpointRightMissingRule MM2SourceDVEndpointClassification.rightMissingSelf
    MM2SourceDVEndpointClassification.rightMissingObservationTemplate MM2SourceDVEndpointClassification.rightMissingObservation inertTemplate
    (dvEndpointClassificationAtom MM2SourceDVEndpointClassification.fixtureOwner 0 0 MM2SourceDVEndpointClassification.fixturePair .inert)
    endpointRightMissingDirective MM2SourceDVEndpointClassification.rightMissingPatterns (by rfl)
    ((cmatchAtom [] MM2SourceDVEndpointClassification.rightMissingSelf endpointRightMissingRule).getD []) (by rfl)
    ((cmatchAtom
      ((cmatchAtom [] MM2SourceDVEndpointClassification.rightMissingSelf endpointRightMissingRule).getD [])
      MM2SourceDVEndpointClassification.rightMissingObservationTemplate MM2SourceDVEndpointClassification.rightMissingObservation).getD [])
      (by rfl)
    (by rfl) (by rfl) (by rfl) (by decide) (by rfl)

section AxiomAudit

#print axioms decodeDVEndpointClassificationAtom_encoded
#print axioms dvEndpointClassificationRequestAtom_not_proofNeutral
#print axioms extract_endpointStartRule_exact
#print axioms extract_endpointLeftFoundRule_exact
#print axioms extract_endpointLeftMissingRule_exact
#print axioms extract_endpointRightFoundRule_exact
#print axioms extract_endpointRightMissingRule_exact
#print axioms extract_endpointReloadRule_exact
#print axioms endpointRules_extract_exact
#print axioms endpointRuleRow_not_proofNeutral
#print axioms endpointStartDirective_sinks_exact
#print axioms leftFoundCanary_emits_exact_right_lookup
#print axioms rightFoundCanary_emits_live
#print axioms rightFoundCanary_inhabits_target_native_type
#print axioms leftMissingCanary_emits_inert
#print axioms rightMissingCanary_emits_inert

end AxiomAudit

end Mettapedia.Languages.Metamath.MM2SourceDVEndpointClassification
