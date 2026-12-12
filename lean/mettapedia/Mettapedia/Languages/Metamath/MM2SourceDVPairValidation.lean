module

public import Mettapedia.Languages.Metamath.MM2SourceDVNameValidation
import all Mettapedia.Languages.Metamath.MM2SourceDVNameValidation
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
import all Mathlib.Data.List.Nodup
import all Init.Data.List.Pairwise
import all Init.Data.List.Find
import all Init.Control.Basic
import all Init.Data.Option.Basic
import all Init.Data.Option.Lemmas
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Mathlib.Data.Finset.Defs
@[expose] public section

/-!
# Exact `$d` pair-plan validation in ordinary MM2

The source transformation retains a passive pair plan and a passive witness
for each pair.  This module validates those rows against the exact ordered
name list in the current `$d` statement.  Its nested scan uses suffix identity:
for each current name, an inner cursor walks the original name list until it
reaches the same located occurrence.  Every earlier occurrence must have one
pair row and one witness row at the same explicit successor position.

The pair may use either orientation.  Metamath disjointness is symmetric, and
the commit kernel publishes both lookup orientations, so validation does not
need an unrelated lexical string comparator.  The resulting derived-pair row
is verifier-owned.  The name validator supplies active-variable membership
and statement-local uniqueness; this module consumes those exact occurrence
markers and also emits an occurrence-rich validated-pair certificate.  That
certificate remains separate from endpoint-liveness authorization.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.Metamath.MM2SourceDVPairValidation

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.Metamath.MM2DataEncoding
open Mettapedia.Languages.Metamath.MM2OrderedEventVerifier
open Mettapedia.Languages.Metamath.MM2SourceDVNameValidation
open Mettapedia.Languages.Metamath.MM2SourceDVPairPlan
open Mettapedia.Languages.Metamath.MM2SourceEventTransformation
open Mettapedia.Languages.Metamath.SourceGSLTRawByteLexical
open Mettapedia.Languages.Metamath.SourceGSLTRawSourceComposition
open Mettapedia.Languages.ProcessCalculi.MORK
open Mettapedia.Languages.ProcessCalculi.MORK.Conformance.Computable
open Mettapedia.Languages.ProcessCalculi.MORK.ReflectiveComputable
open Mettapedia.Languages.ProcessCalculi.MORK.WQComputable

abbrev DVPair := String × String

/-! ## Controls and observations -/

def dvPairValidationRequestAtom (owner : Atom)
    (statementPosition : Nat) : Atom :=
  .expression
    [.symbol "mm-internal-source-dv-pair-validation-request", owner,
      natAtom statementPosition]

def dvPairDerivedAtom (owner : Atom)
    (statementPosition pairPosition : Nat) (pair : DVPair) : Atom :=
  .expression
    [.symbol "mm-internal-source-dv-pair-derived", owner,
      natAtom statementPosition, natAtom pairPosition, stringPairAtom pair]

/-- An occurrence-rich pair certificate produced only after the passive pair
plan, its source witness, and both validated source-name occurrences agree. -/
def dvPairValidatedAtom (owner : Atom)
    (statementPosition pairPosition : Nat) (pair : DVPair)
    (left right : LocatedName) : Atom :=
  .expression
    [.symbol "mm-internal-source-dv-pair-validated", owner,
      natAtom statementPosition, natAtom pairPosition, stringPairAtom pair,
      locatedNameAtom left, locatedNameAtom right]

def dvPairValidationCompleteAtom (owner : Atom)
    (statementPosition count : Nat) : Atom :=
  .expression
    [.symbol "mm-internal-source-dv-pair-validation-complete", owner,
      natAtom statementPosition, natAtom count]

def dvPairValidationFaultAtom (owner : Atom)
    (statementPosition pairPosition : Nat) (reason : String) : Atom :=
  .expression
    [.symbol "mm-internal-source-dv-pair-validation-fault", owner,
      natAtom statementPosition, natAtom pairPosition, .symbol reason]

def dvPairValidationControlAtom (owner : Atom)
    (statementPosition planCount : Nat) (fullNames outer inner : List LocatedName)
    (pairPosition : Nat) : Atom :=
  .expression
    [.symbol "mm-internal-source-dv-pair-validation", owner,
      natAtom statementPosition, natAtom planCount,
      listAtom locatedNameAtom fullNames, listAtom locatedNameAtom outer,
      listAtom locatedNameAtom inner, natAtom pairPosition]

@[simp] theorem dvPairValidationRequestAtom_not_proofNeutral (owner : Atom)
    (statementPosition : Nat) :
    isProofNeutralInitialAtom
      (dvPairValidationRequestAtom owner statementPosition) = false := by
  exact verifier_owned_internal_prefix_not_proofNeutral
    "mm-internal-source-dv-pair-validation-request"
    [owner, natAtom statementPosition] (by decide)

/-! ## Nested ordered scan -/

protected def location (priority name : String) : Atom :=
  .expression [.symbol priority, .symbol name]

protected def startLocation :=
  MM2SourceDVPairValidation.location "02" "mm-source-dv-pair-validation-start"
protected def boundaryMoreLocation :=
  MM2SourceDVPairValidation.location "03" "mm-source-dv-pair-validation-boundary-more"
protected def boundaryLastLocation :=
  MM2SourceDVPairValidation.location "03" "mm-source-dv-pair-validation-boundary-last"
protected def duplicateLocation :=
  MM2SourceDVPairValidation.location "03" "mm-source-dv-pair-validation-duplicate-name"
protected def directLocation :=
  MM2SourceDVPairValidation.location "04" "mm-source-dv-pair-validation-direct"
protected def reverseLocation :=
  MM2SourceDVPairValidation.location "04" "mm-source-dv-pair-validation-reverse"
protected def reloadLocation :=
  MM2SourceDVPairValidation.location "36" "mm-source-dv-pair-validation-reload"

protected def nilTemplate : Atom := .expression [.symbol "mm-nil"]

protected def locatedNameTemplate (stem : String) : Atom :=
  .expression
    [.symbol "mm-source-name", .var (stem ++ "-span"),
      .var (stem ++ "-name")]

protected def firstNameTemplate : Atom := MM2SourceDVPairValidation.locatedNameTemplate "first"
protected def secondNameTemplate : Atom := MM2SourceDVPairValidation.locatedNameTemplate "second"
protected def currentNameTemplate : Atom := MM2SourceDVPairValidation.locatedNameTemplate "current"
protected def duplicateCurrentNameTemplate : Atom :=
  .expression
    [.symbol "mm-source-name", .var "current-span", .var "earlier-name"]
protected def earlierNameTemplate : Atom := MM2SourceDVPairValidation.locatedNameTemplate "earlier"
protected def nextNameTemplate : Atom := MM2SourceDVPairValidation.locatedNameTemplate "next"

protected def currentOuterTailTemplate : Atom :=
  .var "current-outer-tail"

protected def fullAfterSecondTemplate : Atom :=
  .var "full-after-second-names"

protected def nonemptyOuterTailTemplate : Atom :=
  .expression
    [.symbol "mm-cons", MM2SourceDVPairValidation.nextNameTemplate, .var "after-next-names"]

protected def outerTemplate (tail : Atom) : Atom :=
  .expression [.symbol "mm-cons", MM2SourceDVPairValidation.currentNameTemplate, tail]

protected def innerEarlierTemplate : Atom :=
  .expression
    [.symbol "mm-cons", MM2SourceDVPairValidation.earlierNameTemplate, .var "inner-tail"]

protected def innerAtCurrentTemplate (tail : Atom) : Atom :=
  .expression [.symbol "mm-cons", MM2SourceDVPairValidation.currentNameTemplate, tail]

protected def fullNamesTemplate : Atom :=
  .expression
    [.symbol "mm-cons", MM2SourceDVPairValidation.firstNameTemplate,
      .expression
        [.symbol "mm-cons", MM2SourceDVPairValidation.secondNameTemplate,
          MM2SourceDVPairValidation.fullAfterSecondTemplate]]

protected def statementTemplate : Atom :=
  .expression
    [.symbol "mm-source-dv", .var "declaration-site", MM2SourceDVPairValidation.fullNamesTemplate,
      .var "declaration-terminator"]

protected def currentStatementTemplate : Atom :=
  .expression
    [.symbol "mm-source-current", .var "source",
      .var "statement-position", .var "next-statement-position",
      MM2SourceDVPairValidation.statementTemplate, .var "dispatch-input", .var "dispatch-output"]

protected def planOwnerTemplate : Atom :=
  .expression
    [.symbol "mm-source-dv-pair-plan-owner", .var "source",
      .var "statement-position"]

protected def planHeaderTemplate : Atom :=
  .expression
    [.symbol "mm-source-dv-pair-plan-header", .var "source",
      .var "statement-position", MM2SourceDVPairValidation.statementTemplate, .var "plan-count"]

protected def requestTemplate : Atom :=
  .expression
    [.symbol "mm-internal-source-dv-pair-validation-request",
      .var "source", .var "statement-position"]

protected def namesCompleteTemplate : Atom :=
  .expression
    [.symbol "mm-internal-source-dv-name-validation-complete",
      .var "source", .var "statement-position"]

protected def validationControlTemplate (outer inner pairCursor : Atom) : Atom :=
  .expression
    [.symbol "mm-internal-source-dv-pair-validation", .var "source",
      .var "statement-position", .var "plan-count", MM2SourceDVPairValidation.fullNamesTemplate,
      outer, inner, pairCursor]

protected def initialOuterTemplate : Atom :=
  .expression
    [.symbol "mm-cons", MM2SourceDVPairValidation.secondNameTemplate, MM2SourceDVPairValidation.fullAfterSecondTemplate]

protected def initialControlTemplate : Atom :=
  MM2SourceDVPairValidation.validationControlTemplate MM2SourceDVPairValidation.initialOuterTemplate MM2SourceDVPairValidation.fullNamesTemplate
    (natAtom 0)

protected def currentPairControlTemplate : Atom :=
  MM2SourceDVPairValidation.validationControlTemplate
    (MM2SourceDVPairValidation.outerTemplate MM2SourceDVPairValidation.currentOuterTailTemplate) MM2SourceDVPairValidation.innerEarlierTemplate
    (.var "pair-position")

protected def duplicatePairControlTemplate : Atom :=
  MM2SourceDVPairValidation.validationControlTemplate
    (.expression
      [.symbol "mm-cons", MM2SourceDVPairValidation.duplicateCurrentNameTemplate,
        MM2SourceDVPairValidation.currentOuterTailTemplate])
    MM2SourceDVPairValidation.innerEarlierTemplate (.var "pair-position")

protected def nextPairControlTemplate : Atom :=
  MM2SourceDVPairValidation.validationControlTemplate
    (MM2SourceDVPairValidation.outerTemplate MM2SourceDVPairValidation.currentOuterTailTemplate) (.var "inner-tail")
    (.var "next-pair-position")

protected def boundaryMoreControlTemplate : Atom :=
  MM2SourceDVPairValidation.validationControlTemplate
    (MM2SourceDVPairValidation.outerTemplate MM2SourceDVPairValidation.nonemptyOuterTailTemplate)
    (MM2SourceDVPairValidation.innerAtCurrentTemplate MM2SourceDVPairValidation.nonemptyOuterTailTemplate)
    (.var "pair-position")

protected def boundaryMoreNextControlTemplate : Atom :=
  MM2SourceDVPairValidation.validationControlTemplate MM2SourceDVPairValidation.nonemptyOuterTailTemplate MM2SourceDVPairValidation.fullNamesTemplate
    (.var "pair-position")

protected def boundaryLastControlTemplate : Atom :=
  MM2SourceDVPairValidation.validationControlTemplate (MM2SourceDVPairValidation.outerTemplate MM2SourceDVPairValidation.nilTemplate)
    (MM2SourceDVPairValidation.innerAtCurrentTemplate MM2SourceDVPairValidation.nilTemplate) (.var "plan-count")

protected def planFrontierTemplate : Atom :=
  .expression
    [.symbol "mm-source-dv-pair-plan-frontier", MM2SourceDVPairValidation.planOwnerTemplate,
      .var "plan-count"]

protected def pairDirectTemplate : Atom :=
  .expression
    [.symbol "mm-pair", .var "earlier-name", .var "current-name"]

protected def pairReverseTemplate : Atom :=
  .expression
    [.symbol "mm-pair", .var "current-name", .var "earlier-name"]

protected def pairDuplicateTemplate : Atom :=
  .expression
    [.symbol "mm-pair", .var "earlier-name", .var "earlier-name"]

protected def pairPlanLinkTemplate (pair : Atom) : Atom :=
  .expression
    [.symbol "mm-linked-row", MM2SourceDVPairValidation.planOwnerTemplate,
      .symbol "source-dv-pair-plan", .var "pair-position",
      .var "next-pair-position", pair]

protected def pairWitnessLinkTemplate (pair : Atom) : Atom :=
  .expression
    [.symbol "mm-linked-row", MM2SourceDVPairValidation.planOwnerTemplate,
      .symbol "source-dv-pair-witness", .var "pair-position",
      .var "next-pair-position",
      .expression
        [.symbol "mm-source-dv-pair-witness", .var "earlier-name",
          .var "current-name", pair]]

protected def duplicateWitnessLinkTemplate : Atom :=
  .expression
    [.symbol "mm-linked-row", MM2SourceDVPairValidation.planOwnerTemplate,
      .symbol "source-dv-pair-witness", .var "pair-position",
      .var "next-pair-position",
      .expression
        [.symbol "mm-source-dv-pair-witness", .var "earlier-name",
          .var "earlier-name", MM2SourceDVPairValidation.pairDuplicateTemplate]]

protected def validatedEarlierTemplate : Atom :=
  .expression
    [.symbol "mm-internal-source-dv-name-validated", .var "source",
      .var "statement-position", MM2SourceDVPairValidation.earlierNameTemplate]

protected def validatedCurrentTemplate : Atom :=
  .expression
    [.symbol "mm-internal-source-dv-name-validated", .var "source",
      .var "statement-position", MM2SourceDVPairValidation.currentNameTemplate]

protected def derivedPairTemplate (pair : Atom) : Atom :=
  .expression
    [.symbol "mm-internal-source-dv-pair-derived", .var "source",
      .var "statement-position", .var "pair-position", pair]

protected def validatedPairTemplate (pair left right : Atom) : Atom :=
  .expression
    [.symbol "mm-internal-source-dv-pair-validated", .var "source",
      .var "statement-position", .var "pair-position", pair, left, right]

protected def completeTemplate : Atom :=
  .expression
    [.symbol "mm-internal-source-dv-pair-validation-complete",
      .var "source", .var "statement-position", .var "plan-count"]

protected def duplicateFaultTemplate : Atom :=
  .expression
    [.symbol "mm-internal-source-dv-pair-validation-fault",
      .var "source", .var "statement-position", .var "pair-position",
      .symbol "duplicate-name"]

protected def reloadTriggerTemplate : Atom :=
  .expression
    [.symbol "mm-reload-source-dv-pair-validation", .var "source"]

def dvPairValidationReloadTriggerAtom (owner : Atom) : Atom :=
  .expression [.symbol "mm-reload-source-dv-pair-validation", owner]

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
      .expression (.symbol "O" :: sinks.map MM2SourceDVPairValidation.sinkAtom)]

protected def startSelf : Atom :=
  MM2SourceDVPairValidation.selfTemplate MM2SourceDVPairValidation.startLocation "dv-pair-validation-start"
protected def startPatterns : List Atom :=
  [MM2SourceDVPairValidation.startSelf, MM2SourceDVPairValidation.requestTemplate, MM2SourceDVPairValidation.namesCompleteTemplate,
    MM2SourceDVPairValidation.currentStatementTemplate, MM2SourceDVPairValidation.planHeaderTemplate]
protected def startSinks : List Sink :=
  [.add MM2SourceDVPairValidation.startSelf, .remove MM2SourceDVPairValidation.requestTemplate, .add MM2SourceDVPairValidation.initialControlTemplate,
    .add MM2SourceDVPairValidation.reloadTriggerTemplate]

def validationStartRule : Atom :=
  MM2SourceDVPairValidation.mkRule MM2SourceDVPairValidation.startLocation MM2SourceDVPairValidation.startPatterns MM2SourceDVPairValidation.startSinks

def validationStartDirective : SourceExecFact where
  atom := validationStartRule
  loc := MM2SourceDVPairValidation.startLocation
  rule :=
    { priority := 2
      name := "mm-source-dv-pair-validation-start"
      input := .compat (mkPattern MM2SourceDVPairValidation.startPatterns)
      guards := []
      tmpl := mkTemplate MM2SourceDVPairValidation.startSinks }

protected def boundaryMoreSelf : Atom :=
  MM2SourceDVPairValidation.selfTemplate MM2SourceDVPairValidation.boundaryMoreLocation "dv-pair-validation-boundary-more"
protected def boundaryMorePatterns : List Atom :=
  [MM2SourceDVPairValidation.boundaryMoreSelf, MM2SourceDVPairValidation.boundaryMoreControlTemplate]
protected def boundaryMoreSinks : List Sink :=
  [.add MM2SourceDVPairValidation.boundaryMoreSelf, .remove MM2SourceDVPairValidation.boundaryMoreControlTemplate,
    .add MM2SourceDVPairValidation.boundaryMoreNextControlTemplate, .add MM2SourceDVPairValidation.reloadTriggerTemplate]

def validationBoundaryMoreRule : Atom :=
  MM2SourceDVPairValidation.mkRule MM2SourceDVPairValidation.boundaryMoreLocation MM2SourceDVPairValidation.boundaryMorePatterns MM2SourceDVPairValidation.boundaryMoreSinks

def validationBoundaryMoreDirective : SourceExecFact where
  atom := validationBoundaryMoreRule
  loc := MM2SourceDVPairValidation.boundaryMoreLocation
  rule :=
    { priority := 3
      name := "mm-source-dv-pair-validation-boundary-more"
      input := .compat (mkPattern MM2SourceDVPairValidation.boundaryMorePatterns)
      guards := []
      tmpl := mkTemplate MM2SourceDVPairValidation.boundaryMoreSinks }

protected def boundaryLastSelf : Atom :=
  MM2SourceDVPairValidation.selfTemplate MM2SourceDVPairValidation.boundaryLastLocation "dv-pair-validation-boundary-last"
protected def boundaryLastPatterns : List Atom :=
  [MM2SourceDVPairValidation.boundaryLastSelf, MM2SourceDVPairValidation.boundaryLastControlTemplate, MM2SourceDVPairValidation.planFrontierTemplate]
protected def boundaryLastSinks : List Sink :=
  [.add MM2SourceDVPairValidation.boundaryLastSelf, .remove MM2SourceDVPairValidation.boundaryLastControlTemplate,
    .add MM2SourceDVPairValidation.completeTemplate]

def validationBoundaryLastRule : Atom :=
  MM2SourceDVPairValidation.mkRule MM2SourceDVPairValidation.boundaryLastLocation MM2SourceDVPairValidation.boundaryLastPatterns MM2SourceDVPairValidation.boundaryLastSinks

def validationBoundaryLastDirective : SourceExecFact where
  atom := validationBoundaryLastRule
  loc := MM2SourceDVPairValidation.boundaryLastLocation
  rule :=
    { priority := 3
      name := "mm-source-dv-pair-validation-boundary-last"
      input := .compat (mkPattern MM2SourceDVPairValidation.boundaryLastPatterns)
      guards := []
      tmpl := mkTemplate MM2SourceDVPairValidation.boundaryLastSinks }

protected def duplicateSelf : Atom :=
  MM2SourceDVPairValidation.selfTemplate MM2SourceDVPairValidation.duplicateLocation "dv-pair-validation-duplicate-name"
protected def duplicatePlanLinkTemplate : Atom :=
  MM2SourceDVPairValidation.pairPlanLinkTemplate MM2SourceDVPairValidation.pairDuplicateTemplate
protected def duplicatePatterns : List Atom :=
  [MM2SourceDVPairValidation.duplicateSelf, MM2SourceDVPairValidation.duplicatePairControlTemplate, MM2SourceDVPairValidation.duplicatePlanLinkTemplate,
    MM2SourceDVPairValidation.duplicateWitnessLinkTemplate]
protected def duplicateSinks : List Sink :=
  [.add MM2SourceDVPairValidation.duplicateSelf, .remove MM2SourceDVPairValidation.duplicatePairControlTemplate,
    .add MM2SourceDVPairValidation.duplicateFaultTemplate]

def validationDuplicateRule : Atom :=
  MM2SourceDVPairValidation.mkRule MM2SourceDVPairValidation.duplicateLocation MM2SourceDVPairValidation.duplicatePatterns MM2SourceDVPairValidation.duplicateSinks

def validationDuplicateDirective : SourceExecFact where
  atom := validationDuplicateRule
  loc := MM2SourceDVPairValidation.duplicateLocation
  rule :=
    { priority := 3
      name := "mm-source-dv-pair-validation-duplicate-name"
      input := .compat (mkPattern MM2SourceDVPairValidation.duplicatePatterns)
      guards := []
      tmpl := mkTemplate MM2SourceDVPairValidation.duplicateSinks }

protected def pairStepRuleFor (loc : Atom) (stem : String)
    (pair left right : Atom) :
    Atom × SourceExecFact :=
  let self := MM2SourceDVPairValidation.selfTemplate loc stem
  let planLink := MM2SourceDVPairValidation.pairPlanLinkTemplate pair
  let witnessLink := MM2SourceDVPairValidation.pairWitnessLinkTemplate pair
  let patterns :=
    [self, MM2SourceDVPairValidation.currentPairControlTemplate, planLink, witnessLink,
      MM2SourceDVPairValidation.validatedEarlierTemplate, MM2SourceDVPairValidation.validatedCurrentTemplate]
  let sinks : List Sink :=
    [.add self, .remove MM2SourceDVPairValidation.currentPairControlTemplate,
      .add MM2SourceDVPairValidation.nextPairControlTemplate, .add (MM2SourceDVPairValidation.derivedPairTemplate pair),
      .add (MM2SourceDVPairValidation.validatedPairTemplate pair left right),
      .add MM2SourceDVPairValidation.reloadTriggerTemplate]
  let atom := MM2SourceDVPairValidation.mkRule loc patterns sinks
  (atom,
    { atom
      loc
      rule :=
        { priority := 4
          name := stem
          input := .compat (mkPattern patterns)
          guards := []
          tmpl := mkTemplate sinks } })

def validationDirectRule : Atom :=
  (MM2SourceDVPairValidation.pairStepRuleFor MM2SourceDVPairValidation.directLocation
    "mm-source-dv-pair-validation-direct" MM2SourceDVPairValidation.pairDirectTemplate
    MM2SourceDVPairValidation.earlierNameTemplate MM2SourceDVPairValidation.currentNameTemplate).1

def validationDirectDirective : SourceExecFact :=
  (MM2SourceDVPairValidation.pairStepRuleFor MM2SourceDVPairValidation.directLocation
    "mm-source-dv-pair-validation-direct" MM2SourceDVPairValidation.pairDirectTemplate
    MM2SourceDVPairValidation.earlierNameTemplate MM2SourceDVPairValidation.currentNameTemplate).2

def validationReverseRule : Atom :=
  (MM2SourceDVPairValidation.pairStepRuleFor MM2SourceDVPairValidation.reverseLocation
    "mm-source-dv-pair-validation-reverse" MM2SourceDVPairValidation.pairReverseTemplate
    MM2SourceDVPairValidation.currentNameTemplate MM2SourceDVPairValidation.earlierNameTemplate).1

def validationReverseDirective : SourceExecFact :=
  (MM2SourceDVPairValidation.pairStepRuleFor MM2SourceDVPairValidation.reverseLocation
    "mm-source-dv-pair-validation-reverse" MM2SourceDVPairValidation.pairReverseTemplate
    MM2SourceDVPairValidation.currentNameTemplate MM2SourceDVPairValidation.earlierNameTemplate).2

theorem extract_validationStartRule_exact :
    extractSupportedSourceExecFact validationStartRule =
      some validationStartDirective := by rfl

theorem extract_validationBoundaryMoreRule_exact :
    extractSupportedSourceExecFact validationBoundaryMoreRule =
      some validationBoundaryMoreDirective := by rfl

theorem extract_validationBoundaryLastRule_exact :
    extractSupportedSourceExecFact validationBoundaryLastRule =
      some validationBoundaryLastDirective := by rfl

theorem extract_validationDuplicateRule_exact :
    extractSupportedSourceExecFact validationDuplicateRule =
      some validationDuplicateDirective := by rfl

theorem extract_validationDirectRule_exact :
    extractSupportedSourceExecFact validationDirectRule =
      some validationDirectDirective := by rfl

theorem extract_validationReverseRule_exact :
    extractSupportedSourceExecFact validationReverseRule =
      some validationReverseDirective := by rfl

def validationStepRules : List Atom :=
  [validationBoundaryMoreRule, validationBoundaryLastRule,
    validationDuplicateRule,
    validationDirectRule, validationReverseRule]

def validationStepDirectives : List SourceExecFact :=
  [validationBoundaryMoreDirective, validationBoundaryLastDirective,
    validationDuplicateDirective,
    validationDirectDirective, validationReverseDirective]

def validationRuleRow (rule : Atom) : Atom :=
  .expression [.symbol "mm-internal-source-dv-pair-validation-rule", rule]

@[simp] theorem validationRuleRow_not_proofNeutral (rule : Atom) :
    isProofNeutralInitialAtom (validationRuleRow rule) = false := by
  exact verifier_owned_internal_prefix_not_proofNeutral
    "mm-internal-source-dv-pair-validation-rule" [rule] (by decide)

def validationStaticRows : List Atom :=
  validationStepRules.map validationRuleRow

protected def reloadSelf : Atom :=
  MM2SourceDVPairValidation.selfTemplate MM2SourceDVPairValidation.reloadLocation "dv-pair-validation-reload"
protected def reloadRuleTemplate : Atom :=
  .expression
    [.symbol "mm-internal-source-dv-pair-validation-rule",
      .var "dv-pair-validation-rule"]
protected def reloadPatterns : List Atom :=
  [MM2SourceDVPairValidation.reloadSelf, MM2SourceDVPairValidation.reloadTriggerTemplate, MM2SourceDVPairValidation.reloadRuleTemplate]
protected def reloadSinks : List Sink :=
  [.add MM2SourceDVPairValidation.reloadSelf, .remove MM2SourceDVPairValidation.reloadTriggerTemplate,
    .add (.var "dv-pair-validation-rule")]

def validationReloadRule : Atom :=
  MM2SourceDVPairValidation.mkRule MM2SourceDVPairValidation.reloadLocation MM2SourceDVPairValidation.reloadPatterns MM2SourceDVPairValidation.reloadSinks

def validationReloadDirective : SourceExecFact where
  atom := validationReloadRule
  loc := MM2SourceDVPairValidation.reloadLocation
  rule :=
    { priority := 36
      name := "mm-source-dv-pair-validation-reload"
      input := .compat (mkPattern MM2SourceDVPairValidation.reloadPatterns)
      guards := []
      tmpl := mkTemplate MM2SourceDVPairValidation.reloadSinks }

theorem extract_validationReloadRule_exact :
    extractSupportedSourceExecFact validationReloadRule =
      some validationReloadDirective := by rfl

def validationRules : List Atom :=
  validationStartRule :: validationStepRules ++ [validationReloadRule]

def validationDirectives : List SourceExecFact :=
  validationStartDirective :: validationStepDirectives ++
    [validationReloadDirective]

theorem validationRules_extract_exact :
    validationRules.filterMap extractSupportedSourceExecFact =
      validationDirectives := by
  rfl

/-! ## Full three-name trace and mutations -/

protected def fixtureOwner : Atom := .symbol "dv-pair-validation-source"

protected def fixtureSpan (start stop : Nat) : LocatedByteSpan :=
  { fileId := "dv-validation.mm", start, stop }

protected def fixtureName (name : String) (start : Nat) : LocatedName :=
  { span := MM2SourceDVPairValidation.fixtureSpan start (start + 1), name }

protected def xName : LocatedName := MM2SourceDVPairValidation.fixtureName "x" 3
protected def yName : LocatedName := MM2SourceDVPairValidation.fixtureName "y" 5
protected def zName : LocatedName := MM2SourceDVPairValidation.fixtureName "z" 7

protected def fixtureStatement : RawStatement :=
  .djDecl (MM2SourceDVPairValidation.fixtureSpan 0 2) [MM2SourceDVPairValidation.xName, MM2SourceDVPairValidation.yName, MM2SourceDVPairValidation.zName] (MM2SourceDVPairValidation.fixtureSpan 9 11)

protected def fixturePlan : SourceDVPairPlan :=
  { position := 0
    statement := MM2SourceDVPairValidation.fixtureStatement
    pairs := [("x", "y"), ("x", "z"), ("y", "z")] }

private theorem fixturePlan_witnesses_exact :
    MM2SourceDVPairValidation.fixturePlan.witnesses =
      [sourceDVPairWitness "x" "y", sourceDVPairWitness "x" "z",
        sourceDVPairWitness "y" "z"] := by
  simp [SourceDVPairPlan.witnesses, MM2SourceDVPairValidation.fixturePlan, MM2SourceDVPairValidation.fixtureStatement,
    sourceDVPairWitnesses, sourceDVPairWitnessesFrom, MM2SourceDVPairValidation.xName, MM2SourceDVPairValidation.yName, MM2SourceDVPairValidation.zName,
    MM2SourceDVPairValidation.fixtureName]

protected def fixtureRequest : Atom :=
  dvPairValidationRequestAtom MM2SourceDVPairValidation.fixtureOwner 0

protected def fixtureNameValidationRows : List Atom :=
  [dvNameValidationCompleteAtom MM2SourceDVPairValidation.fixtureOwner 0,
    dvNameValidatedAtom MM2SourceDVPairValidation.fixtureOwner 0 MM2SourceDVPairValidation.xName,
    dvNameValidatedAtom MM2SourceDVPairValidation.fixtureOwner 0 MM2SourceDVPairValidation.yName,
    dvNameValidatedAtom MM2SourceDVPairValidation.fixtureOwner 0 MM2SourceDVPairValidation.zName]

protected def fixtureProgram : List Atom :=
  validationRules ++ validationStaticRows ++
    [MM2SourceDVPairValidation.fixtureRequest,
      sourceCurrentAtom MM2SourceDVPairValidation.fixtureOwner 0 1 MM2SourceDVPairValidation.fixtureStatement] ++
    MM2SourceDVPairValidation.fixtureNameValidationRows ++ MM2SourceDVPairValidation.fixturePlan.rows MM2SourceDVPairValidation.fixtureOwner ++
      MM2SourceDVPairValidation.fixturePlan.witnessRows MM2SourceDVPairValidation.fixtureOwner

theorem fixtureProgram_validates_all_pairs_in_order :
    let final :=
      (cReflectiveSourceWorkQueueRunN .leaveInert 48 MM2SourceDVPairValidation.fixtureProgram).1
    dvPairDerivedAtom MM2SourceDVPairValidation.fixtureOwner 0 0 ("x", "y") ∈ final ∧
      dvPairDerivedAtom MM2SourceDVPairValidation.fixtureOwner 0 1 ("x", "z") ∈ final ∧
      dvPairDerivedAtom MM2SourceDVPairValidation.fixtureOwner 0 2 ("y", "z") ∈ final ∧
      dvPairValidationCompleteAtom MM2SourceDVPairValidation.fixtureOwner 0 3 ∈ final ∧
      MM2SourceDVPairValidation.fixtureRequest ∉ final := by
  decide +kernel

theorem fixtureProgram_retains_exact_pair_occurrences :
    let final :=
      (cReflectiveSourceWorkQueueRunN .leaveInert 48 MM2SourceDVPairValidation.fixtureProgram).1
    dvPairValidatedAtom MM2SourceDVPairValidation.fixtureOwner 0 0 ("x", "y") MM2SourceDVPairValidation.xName MM2SourceDVPairValidation.yName ∈ final ∧
      dvPairValidatedAtom MM2SourceDVPairValidation.fixtureOwner 0 1 ("x", "z") MM2SourceDVPairValidation.xName MM2SourceDVPairValidation.zName ∈ final ∧
      dvPairValidatedAtom MM2SourceDVPairValidation.fixtureOwner 0 2 ("y", "z") MM2SourceDVPairValidation.yName MM2SourceDVPairValidation.zName ∈ final := by
  decide +kernel

def fixtureProgram_has_oslf_native_trace :
    ReflectiveNativeTypeTrace .leaveInert 48 MM2SourceDVPairValidation.fixtureProgram
      (cReflectiveSourceWorkQueueRunN .leaveInert 48 MM2SourceDVPairValidation.fixtureProgram).1 :=
  cReflectiveSourceWorkQueueRunN_nativeTypeTrace .leaveInert 48 MM2SourceDVPairValidation.fixtureProgram

protected def badFirstWitness : SourceDVPairWitness :=
  { earlier := "x", current := "z", pair := ("x", "y") }

protected def badWitnessProgram : List Atom :=
  validationRules ++ validationStaticRows ++
    [MM2SourceDVPairValidation.fixtureRequest,
      sourceCurrentAtom MM2SourceDVPairValidation.fixtureOwner 0 1 MM2SourceDVPairValidation.fixtureStatement] ++
    MM2SourceDVPairValidation.fixtureNameValidationRows ++ MM2SourceDVPairValidation.fixturePlan.rows MM2SourceDVPairValidation.fixtureOwner ++
    (sourceDVPairWitnessLinkAtom MM2SourceDVPairValidation.fixtureOwner 0 0 MM2SourceDVPairValidation.badFirstWitness ::
      (MM2SourceDVPairValidation.fixturePlan.witnessRows MM2SourceDVPairValidation.fixtureOwner).drop 1)

theorem badWitnessProgram_cannot_complete :
    dvPairValidationCompleteAtom MM2SourceDVPairValidation.fixtureOwner 0 3 ∉
      (cReflectiveSourceWorkQueueRunN .leaveInert 48 MM2SourceDVPairValidation.badWitnessProgram).1 := by
  decide +kernel

protected def missingMiddlePairProgram : List Atom :=
  validationRules ++ validationStaticRows ++
    [MM2SourceDVPairValidation.fixtureRequest,
      sourceCurrentAtom MM2SourceDVPairValidation.fixtureOwner 0 1 MM2SourceDVPairValidation.fixtureStatement] ++
    MM2SourceDVPairValidation.fixtureNameValidationRows ++
    (MM2SourceDVPairValidation.fixturePlan.rows MM2SourceDVPairValidation.fixtureOwner).erase
      (sourceDVPairPlanLinkAtom MM2SourceDVPairValidation.fixtureOwner 0 1 ("x", "z")) ++
    MM2SourceDVPairValidation.fixturePlan.witnessRows MM2SourceDVPairValidation.fixtureOwner

theorem missingMiddlePairProgram_cannot_complete :
    dvPairValidationCompleteAtom MM2SourceDVPairValidation.fixtureOwner 0 3 ∉
      (cReflectiveSourceWorkQueueRunN .leaveInert 48
        MM2SourceDVPairValidation.missingMiddlePairProgram).1 := by
  decide +kernel

protected def wrongCountHeader : Atom :=
  .expression
    [.symbol "mm-source-dv-pair-plan-header", MM2SourceDVPairValidation.fixtureOwner, natAtom 0,
      rawStatementAtom MM2SourceDVPairValidation.fixtureStatement, natAtom 2]

protected def wrongCountProgram : List Atom :=
  validationRules ++ validationStaticRows ++
    [MM2SourceDVPairValidation.fixtureRequest,
      sourceCurrentAtom MM2SourceDVPairValidation.fixtureOwner 0 1 MM2SourceDVPairValidation.fixtureStatement,
      MM2SourceDVPairValidation.wrongCountHeader] ++ MM2SourceDVPairValidation.fixtureNameValidationRows ++
    (MM2SourceDVPairValidation.fixturePlan.rows MM2SourceDVPairValidation.fixtureOwner).drop 1 ++
      MM2SourceDVPairValidation.fixturePlan.witnessRows MM2SourceDVPairValidation.fixtureOwner

theorem wrongCountProgram_cannot_complete :
    dvPairValidationCompleteAtom MM2SourceDVPairValidation.fixtureOwner 0 2 ∉
      (cReflectiveSourceWorkQueueRunN .leaveInert 48 MM2SourceDVPairValidation.wrongCountProgram).1 := by
  decide +kernel

protected def duplicateFirst : LocatedName := MM2SourceDVPairValidation.fixtureName "x" 13
protected def duplicateSecond : LocatedName := MM2SourceDVPairValidation.fixtureName "x" 15
protected def duplicatePair : DVPair := ("x", "x")
protected def duplicateWitness : SourceDVPairWitness :=
  { earlier := "x", current := "x", pair := MM2SourceDVPairValidation.duplicatePair }
protected def duplicateControl : Atom :=
  dvPairValidationControlAtom MM2SourceDVPairValidation.fixtureOwner 4 1
    [MM2SourceDVPairValidation.duplicateFirst, MM2SourceDVPairValidation.duplicateSecond] [MM2SourceDVPairValidation.duplicateSecond]
    [MM2SourceDVPairValidation.duplicateFirst, MM2SourceDVPairValidation.duplicateSecond] 0
protected def duplicateCanaryAtoms : List Atom :=
  [validationDuplicateRule, MM2SourceDVPairValidation.duplicateControl,
    sourceDVPairPlanLinkAtom MM2SourceDVPairValidation.fixtureOwner 4 0 MM2SourceDVPairValidation.duplicatePair,
    sourceDVPairWitnessLinkAtom MM2SourceDVPairValidation.fixtureOwner 4 0 MM2SourceDVPairValidation.duplicateWitness]
protected def duplicateCanarySpace : Space := MM2SourceDVPairValidation.duplicateCanaryAtoms.toFinset
private theorem duplicateCanaryAtoms_nodup : MM2SourceDVPairValidation.duplicateCanaryAtoms.Nodup := by
  decide +kernel
private theorem duplicateCanaryAtoms_supported :
    cSupportedSourceExecFacts MM2SourceDVPairValidation.duplicateCanaryAtoms =
      [validationDuplicateDirective] := by rfl
private theorem duplicateCanary_fire_agreement :
    (cFireReflectiveSourceExecFact MM2SourceDVPairValidation.duplicateCanaryAtoms
        validationDuplicateDirective).toFinset =
      fireReflectiveSourceExecFact MM2SourceDVPairValidation.duplicateCanarySpace
        validationDuplicateDirective := by
  exact reflectiveSourceFiringAgreement_of_supportAlignment
    MM2SourceDVPairValidation.duplicateCanaryAtoms validationDuplicateDirective
    duplicateCanaryAtoms_nodup
    ((all_reflectiveSupportSetSinkB_eq_true_iff
      validationDuplicateDirective.rule.tmpl).1 (by decide +kernel))
    (reflectiveSourceRowSupportAlignment_of_nodup
      MM2SourceDVPairValidation.duplicateCanaryAtoms validationDuplicateDirective
      duplicateCanaryAtoms_nodup)

theorem duplicateCanary_emits_fault_not_derived_pair :
    dvPairValidationFaultAtom MM2SourceDVPairValidation.fixtureOwner 4 0 "duplicate-name" ∈
        fireReflectiveSourceExecFact MM2SourceDVPairValidation.duplicateCanarySpace
          validationDuplicateDirective ∧
      dvPairDerivedAtom MM2SourceDVPairValidation.fixtureOwner 4 0 MM2SourceDVPairValidation.duplicatePair ∉
        fireReflectiveSourceExecFact MM2SourceDVPairValidation.duplicateCanarySpace
          validationDuplicateDirective := by
  rw [← duplicateCanary_fire_agreement]
  decide +kernel

section AxiomAudit

#print axioms dvPairValidationRequestAtom_not_proofNeutral
#print axioms extract_validationStartRule_exact
#print axioms extract_validationBoundaryMoreRule_exact
#print axioms extract_validationBoundaryLastRule_exact
#print axioms extract_validationDuplicateRule_exact
#print axioms extract_validationDirectRule_exact
#print axioms extract_validationReverseRule_exact
#print axioms extract_validationReloadRule_exact
#print axioms validationRules_extract_exact
#print axioms validationRuleRow_not_proofNeutral
#print axioms fixtureProgram_validates_all_pairs_in_order
#print axioms fixtureProgram_retains_exact_pair_occurrences
#print axioms fixtureProgram_has_oslf_native_trace
#print axioms badWitnessProgram_cannot_complete
#print axioms missingMiddlePairProgram_cannot_complete
#print axioms wrongCountProgram_cannot_complete
#print axioms duplicateCanary_emits_fault_not_derived_pair

end AxiomAudit

end Mettapedia.Languages.Metamath.MM2SourceDVPairValidation

end
