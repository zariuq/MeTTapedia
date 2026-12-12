module

public import Mettapedia.Languages.Metamath.MM2CompressedProofData

/-!
# Incremental compressed-proof header loading in MM2

The loader consumes the source-derived mandatory prefix and explicit label
suffix in order.  It allocates distinct heap and node identities, rejects an
explicit duplicate of a mandatory hypothesis, and releases body scanning only
after the exact header-end position is reached.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Metamath.MM2CompressedProofHeaderExecution

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.Metamath.MM2CompressedProofExecution
open Mettapedia.Languages.Metamath.MM2DataEncoding
open Mettapedia.Languages.ProcessCalculi.MORK

protected def sinkSurface : Sink → Atom
  | .add atom => .expression [.symbol "+", atom]
  | .remove atom => .expression [.symbol "-", atom]
  | .head count atom =>
      .expression [.symbol "head", natAtom count, atom]
  | .tail count atom =>
      .expression [.symbol "tail", natAtom count, atom]

protected def inputSurface (patterns : List Atom) : Atom :=
  .expression (.symbol "," :: patterns)

protected def outputSurface (sinks : List Sink) : Atom :=
  .expression (.symbol "O" :: sinks.map MM2CompressedProofHeaderExecution.sinkSurface)

def duplicateLocation : Atom :=
  .expression [.symbol "02", .symbol "mm-compressed-header-duplicate"]

def mandatoryLocation : Atom :=
  .expression [.symbol "03", .symbol "mm-compressed-header-mandatory"]

def explicitHypothesisLocation : Atom :=
  .expression [.symbol "03", .symbol "mm-compressed-header-hypothesis"]

def explicitAssertionLocation : Atom :=
  .expression [.symbol "03", .symbol "mm-compressed-header-assertion"]

def finishLocation : Atom :=
  .expression [.symbol "04", .symbol "mm-compressed-header-finish"]

def headerControlTemplate : Atom :=
  .expression
    [.symbol "mm-compressed-header-control", .var "scope-owner",
      .var "proof-owner", .var "header-position"]

def machineTemplate : Atom :=
  .expression
    [.symbol "mm-compressed-machine", .var "scope-owner",
      .var "proof-owner", .var "heap-next", .var "node-next",
      .var "stack-position"]

def nextMachineTemplate : Atom :=
  .expression
    [.symbol "mm-compressed-machine", .var "scope-owner",
      .var "proof-owner", .var "next-heap", .var "next-node",
      .var "stack-position"]

def assertionNextMachineTemplate : Atom :=
  .expression
    [.symbol "mm-compressed-machine", .var "scope-owner",
      .var "proof-owner", .var "next-heap", .var "node-next",
      .var "stack-position"]

def nextHeaderControlTemplate : Atom :=
  .expression
    [.symbol "mm-compressed-header-control", .var "scope-owner",
      .var "proof-owner", .var "next-header-position"]

def mandatoryRowTemplate : Atom :=
  .expression
    [.symbol "mm-linked-row", stringAtom "compressed-header-item",
      .var "proof-owner", .var "header-position",
      .var "next-header-position",
      .expression
        [.symbol "mm-compressed-header-mandatory",
          .var "hypothesis-label", .var "hypothesis-formula"]]

def explicitRowTemplate : Atom :=
  .expression
    [.symbol "mm-linked-row", stringAtom "compressed-header-item",
      .var "proof-owner", .var "header-position",
      .var "next-header-position",
      .expression
        [.symbol "mm-compressed-header-explicit", .var "hypothesis-label"]]

def hypothesisLookupTemplate : Atom :=
  .expression
    [.symbol "mm-hypothesis-lookup", .var "scope-owner",
      .var "hypothesis-label", .var "hypothesis-formula"]

def assertionHeaderTemplate : Atom :=
  .expression
    [.symbol "mm-assertion-header", .var "scope-owner",
      .var "assertion-position", .var "hypothesis-label",
      .var "assertion-hypothesis-count"]

def heapSuccessorTemplate : Atom :=
  .expression
    [.symbol "mm-compressed-index-successor",
      .expression [.symbol "mm-compressed-heap-owner", .var "proof-owner"],
      .var "heap-next", .var "next-heap"]

def nodeSuccessorTemplate : Atom :=
  .expression
    [.symbol "mm-compressed-index-successor",
      .expression [.symbol "mm-compressed-node-owner", .var "proof-owner"],
      .var "node-next", .var "next-node"]

def headerOccurrenceTemplate : Atom :=
  compressedHeaderOccurrenceSurface (.var "proof-owner")
    (.var "header-position")

def proofNodeTemplate : Atom :=
  .expression
    [.symbol "mm-compressed-node", .var "proof-owner", .var "node-next",
      .var "hypothesis-formula", headerOccurrenceTemplate]

def heapProofTemplate : Atom :=
  .expression
    [.symbol "mm-compressed-heap-proof", .var "proof-owner",
      .var "heap-next", .var "node-next"]

def heapAssertionTemplate : Atom :=
  .expression
    [.symbol "mm-compressed-heap-assertion", .var "proof-owner",
      .var "heap-next", .var "assertion-position",
      .var "hypothesis-label"]

def mandatoryLabelTemplate : Atom :=
  .expression
    [.symbol "mm-compressed-mandatory-label", .var "proof-owner",
      .var "hypothesis-label"]

def duplicateFaultTemplate : Atom :=
  .expression
    [.symbol "mm-proof-fault", .var "scope-owner", .var "proof-owner",
      .var "header-position", .symbol "compressed-duplicate-mandatory-label",
      .var "hypothesis-label", .var "hypothesis-label",
      .var "hypothesis-label"]

def duplicateSelf : Atom :=
  .expression
    [.symbol "exec", duplicateLocation,
      .var "duplicate-input", .var "duplicate-output"]

def duplicatePatterns : List Atom :=
  [duplicateSelf, headerControlTemplate, explicitRowTemplate,
   mandatoryLabelTemplate]

def duplicateSinks : List Sink :=
  [.remove headerControlTemplate,
   .add duplicateFaultTemplate]

def compressedHeaderDuplicateRule : Atom :=
  .expression
    [.symbol "exec", duplicateLocation, MM2CompressedProofHeaderExecution.inputSurface duplicatePatterns,
      MM2CompressedProofHeaderExecution.outputSurface duplicateSinks]

def compressedHeaderDuplicateDirective : SourceExecFact where
  atom := compressedHeaderDuplicateRule
  loc := duplicateLocation
  rule :=
    { priority := 2
      name := "mm-compressed-header-duplicate"
      input := .compat (mkPattern duplicatePatterns)
      guards := []
      tmpl := mkTemplate duplicateSinks }

theorem extract_compressedHeaderDuplicateRule_exact :
    extractSupportedSourceExecFact compressedHeaderDuplicateRule =
      some compressedHeaderDuplicateDirective := by
  rfl

def mandatorySelf : Atom :=
  .expression
    [.symbol "exec", mandatoryLocation,
      .var "mandatory-input", .var "mandatory-output"]

def mandatoryPatterns : List Atom :=
  [mandatorySelf, headerControlTemplate, mandatoryRowTemplate,
   hypothesisLookupTemplate, machineTemplate, heapSuccessorTemplate,
   nodeSuccessorTemplate]

def mandatorySinks : List Sink :=
  [.add mandatorySelf,
   .remove headerControlTemplate,
   .remove mandatoryRowTemplate,
   .remove machineTemplate,
   .add nextHeaderControlTemplate,
   .add nextMachineTemplate,
   .add proofNodeTemplate,
   .add heapProofTemplate,
   .add mandatoryLabelTemplate]

def compressedHeaderMandatoryRule : Atom :=
  .expression
    [.symbol "exec", mandatoryLocation, MM2CompressedProofHeaderExecution.inputSurface mandatoryPatterns,
      MM2CompressedProofHeaderExecution.outputSurface mandatorySinks]

def compressedHeaderMandatoryDirective : SourceExecFact where
  atom := compressedHeaderMandatoryRule
  loc := mandatoryLocation
  rule :=
    { priority := 3
      name := "mm-compressed-header-mandatory"
      input := .compat (mkPattern mandatoryPatterns)
      guards := []
      tmpl := mkTemplate mandatorySinks }

theorem extract_compressedHeaderMandatoryRule_exact :
    extractSupportedSourceExecFact compressedHeaderMandatoryRule =
      some compressedHeaderMandatoryDirective := by
  rfl

def explicitHypothesisSelf : Atom :=
  .expression
    [.symbol "exec", explicitHypothesisLocation,
      .var "hypothesis-input", .var "hypothesis-output"]

def explicitHypothesisPatterns : List Atom :=
  [explicitHypothesisSelf, headerControlTemplate, explicitRowTemplate,
   hypothesisLookupTemplate, machineTemplate, heapSuccessorTemplate,
   nodeSuccessorTemplate]

def explicitHypothesisSinks : List Sink :=
  [.add explicitHypothesisSelf,
   .remove headerControlTemplate,
   .remove explicitRowTemplate,
   .remove machineTemplate,
   .add nextHeaderControlTemplate,
   .add nextMachineTemplate,
   .add proofNodeTemplate,
   .add heapProofTemplate]

def compressedHeaderExplicitHypothesisRule : Atom :=
  .expression
    [.symbol "exec", explicitHypothesisLocation,
      MM2CompressedProofHeaderExecution.inputSurface explicitHypothesisPatterns,
      MM2CompressedProofHeaderExecution.outputSurface explicitHypothesisSinks]

def compressedHeaderExplicitHypothesisDirective : SourceExecFact where
  atom := compressedHeaderExplicitHypothesisRule
  loc := explicitHypothesisLocation
  rule :=
    { priority := 3
      name := "mm-compressed-header-hypothesis"
      input := .compat (mkPattern explicitHypothesisPatterns)
      guards := []
      tmpl := mkTemplate explicitHypothesisSinks }

theorem extract_compressedHeaderExplicitHypothesisRule_exact :
    extractSupportedSourceExecFact compressedHeaderExplicitHypothesisRule =
      some compressedHeaderExplicitHypothesisDirective := by
  rfl

def explicitAssertionSelf : Atom :=
  .expression
    [.symbol "exec", explicitAssertionLocation,
      .var "assertion-input", .var "assertion-output"]

def explicitAssertionPatterns : List Atom :=
  [explicitAssertionSelf, headerControlTemplate, explicitRowTemplate,
   assertionHeaderTemplate, machineTemplate, heapSuccessorTemplate]

def explicitAssertionSinks : List Sink :=
  [.add explicitAssertionSelf,
   .remove headerControlTemplate,
   .remove explicitRowTemplate,
   .remove machineTemplate,
   .add nextHeaderControlTemplate,
   .add assertionNextMachineTemplate,
   .add heapAssertionTemplate]

def compressedHeaderExplicitAssertionRule : Atom :=
  .expression
    [.symbol "exec", explicitAssertionLocation,
      MM2CompressedProofHeaderExecution.inputSurface explicitAssertionPatterns,
      MM2CompressedProofHeaderExecution.outputSurface explicitAssertionSinks]

def compressedHeaderExplicitAssertionDirective : SourceExecFact where
  atom := compressedHeaderExplicitAssertionRule
  loc := explicitAssertionLocation
  rule :=
    { priority := 3
      name := "mm-compressed-header-assertion"
      input := .compat (mkPattern explicitAssertionPatterns)
      guards := []
      tmpl := mkTemplate explicitAssertionSinks }

theorem extract_compressedHeaderExplicitAssertionRule_exact :
    extractSupportedSourceExecFact compressedHeaderExplicitAssertionRule =
      some compressedHeaderExplicitAssertionDirective := by
  rfl

def headerEndTemplate : Atom :=
  .expression
    [.symbol "mm-compressed-header-end", .var "proof-owner",
      .var "header-position"]

def bodyControlTemplate : Atom :=
  .expression
    [.symbol "mm-compressed-control", .var "scope-owner",
      .var "proof-owner", natAtom 0, .var "stack-position"]

def finishSelf : Atom :=
  .expression
    [.symbol "exec", finishLocation,
      .var "finish-input", .var "finish-output"]

def finishPatterns : List Atom :=
  [finishSelf, headerControlTemplate, headerEndTemplate, machineTemplate]

def finishSinks : List Sink :=
  [.remove headerControlTemplate,
   .remove headerEndTemplate,
   .add bodyControlTemplate]

def compressedHeaderFinishRule : Atom :=
  .expression
    [.symbol "exec", finishLocation, MM2CompressedProofHeaderExecution.inputSurface finishPatterns,
      MM2CompressedProofHeaderExecution.outputSurface finishSinks]

def compressedHeaderFinishDirective : SourceExecFact where
  atom := compressedHeaderFinishRule
  loc := finishLocation
  rule :=
    { priority := 4
      name := "mm-compressed-header-finish"
      input := .compat (mkPattern finishPatterns)
      guards := []
      tmpl := mkTemplate finishSinks }

theorem extract_compressedHeaderFinishRule_exact :
    extractSupportedSourceExecFact compressedHeaderFinishRule =
      some compressedHeaderFinishDirective := by
  rfl

def compressedHeaderRules : List Atom :=
  [compressedHeaderDuplicateRule, compressedHeaderMandatoryRule,
   compressedHeaderExplicitHypothesisRule,
   compressedHeaderExplicitAssertionRule, compressedHeaderFinishRule]

def compressedHeaderDirectives : List SourceExecFact :=
  [compressedHeaderDuplicateDirective, compressedHeaderMandatoryDirective,
   compressedHeaderExplicitHypothesisDirective,
   compressedHeaderExplicitAssertionDirective,
   compressedHeaderFinishDirective]

theorem compressedHeaderRules_extract_exact :
    compressedHeaderRules.filterMap extractSupportedSourceExecFact =
      compressedHeaderDirectives := by
  rfl

/-- Header loading followed by the incremental compact-body microkernel.
This is an inventory composition, not yet a claim of whole-verifier
completeness. -/
def compressedVerifierRulesWithHeader : List Atom :=
  compressedHeaderRules ++ compressedVerifierRules

#print axioms extract_compressedHeaderDuplicateRule_exact
#print axioms extract_compressedHeaderMandatoryRule_exact
#print axioms extract_compressedHeaderExplicitHypothesisRule_exact
#print axioms extract_compressedHeaderExplicitAssertionRule_exact
#print axioms extract_compressedHeaderFinishRule_exact
#print axioms compressedHeaderRules_extract_exact

end Mettapedia.Languages.Metamath.MM2CompressedProofHeaderExecution
