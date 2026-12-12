module

public import Mettapedia.Languages.GF.HandCrafted.English.Examples
public meta import Mettapedia.Languages.GF.HandCrafted.English.Examples
public import Mettapedia.Languages.GF.HandCrafted.English.Pronouns
public meta import Mettapedia.Languages.GF.HandCrafted.English.Pronouns
public import Mettapedia.DocText.ReadmeGFHelpers
public meta import Mettapedia.DocText.ReadmeGFHelpers
public import Mettapedia.DocText.ReadmeTree
public meta import Mettapedia.DocText.ReadmeTree
public import Mettapedia.DocText.ReadmeStructuredParse
public meta import Mettapedia.DocText.ReadmeStructuredParse


@[expose] public section

namespace Mettapedia.DocText.LogicReadmeCompositional

open Mettapedia.Languages.GF.HandCrafted.English
open Mettapedia.Languages.GF.HandCrafted.English.Nouns
open Mettapedia.Languages.GF.HandCrafted.English.Verbs
open Mettapedia.Languages.GF.HandCrafted.English.Adjectives
open Mettapedia.Languages.GF.HandCrafted.English.Syntax
open Mettapedia.Languages.GF.HandCrafted.English.Pronouns
open Mettapedia.DocText.ReadmeGFHelpers hiding ensurePeriod
open Mettapedia.DocText.ReadmeTree
open Mettapedia.DocText.ReadmeStructuredParse

def module_N := regN "module"
private def network_N := regN "network"
private def bridge_N := regN "bridge"
def tree_N := regN "tree"
def regression_N := regN "regression"
def theorem_N := regN "theorem"
def proof_N := regN "proof"
def overview_N := regN "overview"
def thesis_N := regN "thesis"
def subdirectory_N := regN "subdirectory"
private def package_N := regN "package"
private def family_N := regN "family"
def index_N := regN "index"
def graph_N := regN "graph"
def insight_N := regN "insight"
def fix_N := regN "fix"
def build_N := regN "build"
def reference_N := regN "reference"
private def section_N := regN "section"
private def command_N := regN "command"
def canary_N := regN "canary"
def purpose_N := regN "purpose"

inductive LogicClaim where
  | moduleFormalizesPlnAndBridges
  | moduleConnectsProbabilityHeytingQuantaleAndSolomonoff
  | semanticsDecisionTreePath
  | quantifierRegressionHasOneCommand
  | quantifierRegressionHasBuildTargets
  | quantifierRegressionHasPrimaryModules
  | quantifierRegressionHasCanarySuite
  | intensionalInheritanceRegressionHasOneCommand
  | intensionalInheritanceRegressionHasWrappersAndCanaries
  | inferenceControlRegressionHasOneCommand
  | inferenceControlRegressionHasSelectorCoverageCanaries
  | unificationThesisStatesEvidenceUnifiesFrameworks
  | unificationThesisStatesExchangeableCollapse
  | criticalTheoremsSectionSummarizesAnchors
  | nbBridgeTheoremExists
  | knnBridgeTheoremExists
  | rankingTransferTheoremsExist
  | tierCompositionSpineExists
  | abductionCaveatIsFormalized
  | mettaParityAnchorsAreTracked
  | narsCorrespondencePackageExists
  | narsPackageHasFourFamilies
  | subdirectoriesAreCataloged
  | fileIndexIsGroupedByPurpose
  | dependencyGraphSectionExists
  | keyInsightDistinguishesEvidenceAndInterval
  | weightSpaceFixIsDocumented
  | buildSectionListsCommands
  | referencesSectionListsSources
  deriving Repr, DecidableEq, BEq

def renderLogicClaim : LogicClaim → String
  | .moduleFormalizesPlnAndBridges =>
      mkPresPos (properNameNP "Mettapedia Logic")
        (complV2 (mkV2 (regV "formalize"))
          (properNameNP "probabilistic logic networks with theorem-level bridges"))
  | .moduleConnectsProbabilityHeytingQuantaleAndSolomonoff =>
      mkPresPos (properNameNP "The module")
        (complV2 (mkV2 (regV "connect"))
          (properNameNP "probability theory, Heyting semantics, quantales, and Solomonoff-style prediction"))
  | .semanticsDecisionTreePath =>
      mkPresPos (properNameNP "The semantics decision tree")
        (copulaNP (properNameNP "`Mettapedia/PLN/Comparisons/SemanticsDecisionTree.lean`"))
  | .quantifierRegressionHasOneCommand =>
      mkPresPos (properNameNP "Quantifier regression")
        (copulaNP (properNameNP "a one-command build target"))
  | .quantifierRegressionHasBuildTargets =>
      mkPresPos (properNameNP "Quantifier regression")
        (complV2 (mkV2 (regV "include"))
          (properNameNP "quantifier and fuzzy-syllogism build targets"))
  | .quantifierRegressionHasPrimaryModules =>
      mkPresPos (properNameNP "Quantifier regression")
        (complV2 (mkV2 (regV "track"))
          (properNameNP "primary modules for quantifier, fuzzy, and ITV bridges"))
  | .quantifierRegressionHasCanarySuite =>
      mkPresPos (properNameNP "Quantifier regression")
        (complV2 (mkV2 (regV "track"))
          (linDetCN aIndefArt (linAdjCN (linPositA (regA "broad")) (linUseN canary_N))))
  | .intensionalInheritanceRegressionHasOneCommand =>
      mkPresPos (properNameNP "Intensional inheritance regression")
        (copulaNP (properNameNP "a one-command build target"))
  | .intensionalInheritanceRegressionHasWrappersAndCanaries =>
      mkPresPos (properNameNP "Intensional inheritance regression")
        (complV2 (mkV2 (regV "include"))
          (properNameNP "selector-specialized one-call final-bundle wrappers with mixed-policy non-equivalence canaries"))
  | .inferenceControlRegressionHasOneCommand =>
      mkPresPos (properNameNP "Inference-control regression")
        (copulaNP (properNameNP "a one-command build target"))
  | .inferenceControlRegressionHasSelectorCoverageCanaries =>
      mkPresPos (properNameNP "Inference-control regression")
        (complV2 (mkV2 (regV "include"))
          (properNameNP "selector, ranking, and coverage theorems with composed core modules and positive and negative canaries"))
  | .unificationThesisStatesEvidenceUnifiesFrameworks =>
      mkPresPos (properNameNP "The unification thesis")
        (complV2 (mkV2 (regV "state"))
          (properNameNP "PLN evidence unifies quantale, Heyting, and Bayesian views"))
  | .unificationThesisStatesExchangeableCollapse =>
      mkPresPos (properNameNP "The unification thesis")
        (complV2 (mkV2 (regV "state"))
          (properNameNP "exchangeable binary Solomonoff prediction collapses to evidence counts"))
  | .criticalTheoremsSectionSummarizesAnchors =>
      mkPresPos (properNameNP "The critical theorem section")
        (complV2 (mkV2 (regV "summarize"))
          (properNameNP "Frechet bounds, quantale transitivity, De Finetti, and Solomonoff collapse"))
  | .nbBridgeTheoremExists =>
      mkPresPos (properNameNP "`PLN_tensorStrength_eq_nbPosterior`")
        (copulaNP (properNameNP "the Naive Bayes bridge theorem"))
  | .knnBridgeTheoremExists =>
      mkPresPos (properNameNP "`PLN_hplusPos_eq_knnRelevance`")
        (copulaNP (properNameNP "the k-NN bridge theorem"))
  | .rankingTransferTheoremsExist =>
      mkPresPos (properNameNP "Premise-selection ranking transfer")
        (copulaNP (properNameNP "a theorem family in `Optimality.lean`"))
  | .tierCompositionSpineExists =>
      mkPresPos (properNameNP "Tier A-to-B composition")
        (copulaNP (properNameNP "a proven spine in `PLNXiDerivedBNRules.lean`"))
  | .abductionCaveatIsFormalized =>
      mkPresPos (properNameNP "Collider abduction caveat")
        (copulaNP (properNameNP "a formalized approximation warning"))
  | .mettaParityAnchorsAreTracked =>
      mkPresPos (properNameNP "MeTTa formula parity")
        (copulaNP (properNameNP "tracked with theorem anchors and a checklist"))
  | .narsCorrespondencePackageExists =>
      mkPresPos (properNameNP "`PLNNARSRuleCorrespondence.lean`")
        (copulaNP (properNameNP "the consolidated PLN↔NARS comparison package"))
  | .narsPackageHasFourFamilies =>
      mkPresPos (properNameNP "The PLN↔NARS package")
        (complV2 (mkV2 (regV "bundle"))
          (properNameNP "confidence transforms, rule correspondences, revision coherence, and informativeness adjunction"))
  | .subdirectoriesAreCataloged =>
      mkPresPos (properNameNP "Subdirectories" .AgP3Pl)
        (copulaNP (properNameNP "cataloged with scope and file counts"))
  | .fileIndexIsGroupedByPurpose =>
      mkPresPos (properNameNP "The file index")
        (copulaNP (properNameNP "grouped by purpose"))
  | .dependencyGraphSectionExists =>
      mkPresPos (properNameNP "The dependency graph section")
        (copulaNP (properNameNP "available with bridge and submodule highlights"))
  | .keyInsightDistinguishesEvidenceAndInterval =>
      mkPresPos (properNameNP "The key insight")
        (complV2 (mkV2 (regV "distinguish"))
          (properNameNP "evidence-valued PLN from interval probability semantics"))
  | .weightSpaceFixIsDocumented =>
      mkPresPos (properNameNP "The weight-space bug fix")
        (copulaNP (properNameNP "documented with corrected formulas"))
  | .buildSectionListsCommands =>
      mkPresPos (properNameNP "The build section")
        (complV2 (mkV2 (regV "list"))
          (properNameNP "core, quantifier, and full-build commands"))
  | .referencesSectionListsSources =>
      mkPresPos (properNameNP "The references section")
        (complV2 (mkV2 (regV "list"))
          (linMassPluralNP (linUseN reference_N)))

def allLogicClaims : List LogicClaim :=
  [ .moduleFormalizesPlnAndBridges
  , .moduleConnectsProbabilityHeytingQuantaleAndSolomonoff
  , .semanticsDecisionTreePath
  , .quantifierRegressionHasOneCommand
  , .quantifierRegressionHasBuildTargets
  , .quantifierRegressionHasPrimaryModules
  , .quantifierRegressionHasCanarySuite
  , .intensionalInheritanceRegressionHasOneCommand
  , .intensionalInheritanceRegressionHasWrappersAndCanaries
  , .inferenceControlRegressionHasOneCommand
  , .inferenceControlRegressionHasSelectorCoverageCanaries
  , .unificationThesisStatesEvidenceUnifiesFrameworks
  , .unificationThesisStatesExchangeableCollapse
  , .criticalTheoremsSectionSummarizesAnchors
  , .nbBridgeTheoremExists
  , .knnBridgeTheoremExists
  , .rankingTransferTheoremsExist
  , .tierCompositionSpineExists
  , .abductionCaveatIsFormalized
  , .mettaParityAnchorsAreTracked
  , .narsCorrespondencePackageExists
  , .narsPackageHasFourFamilies
  , .subdirectoriesAreCataloged
  , .fileIndexIsGroupedByPurpose
  , .dependencyGraphSectionExists
  , .keyInsightDistinguishesEvidenceAndInterval
  , .weightSpaceFixIsDocumented
  , .buildSectionListsCommands
  , .referencesSectionListsSources
  ]

private theorem find_rendered_isSome {Label : Type} (labels : List Label)
    (render : Label → String) (label : Label) (listed : label ∈ labels) :
    (labels.find? (fun candidate => render candidate = render label)).isSome = true := by
  exact List.find?_isSome.mpr ⟨label, listed, by simp⟩

private theorem claim_listed (claim : LogicClaim) : claim ∈ allLogicClaims := by
  cases claim <;> simp [allLogicClaims]

/-- Exact generated clauses are admitted directly; terminal punctuation is
also accepted by the fallback lookup. -/
def parseLogicClaimLine? (line : String) : Option LogicClaim :=
  match allLogicClaims.find? (fun claim => renderLogicClaim claim = line) with
  | some claim => some claim
  | none =>
      let normalized := stripTerminalPeriod line
      allLogicClaims.find? (fun claim => renderLogicClaim claim = normalized)

private theorem parse_render_claim_isSome (claim : LogicClaim) :
    (parseLogicClaimLine? (renderLogicClaim claim)).isSome = true := by
  have found := find_rendered_isSome allLogicClaims renderLogicClaim claim (claim_listed claim)
  unfold parseLogicClaimLine?
  cases equation : allLogicClaims.find? (fun candidate =>
      renderLogicClaim candidate = renderLogicClaim claim) with
  | none => simp [equation] at found
  | some value => rfl

inductive LogicHeading where
  | title
  | moduleOverview
  | semanticsDecisionTree
  | quantifierRegression
  | intensionalInheritanceRegression
  | inferenceControlRegression
  | unificationThesis
  | criticalProvenTheorems
  | proofsForNbAndKnn
  | proofsForNarsComparison
  | subdirectories
  | fileIndexByPurpose
  | dependencyGraph
  | keyInsight
  | weightSpaceBugFix
  | build
  | references
  deriving Repr, DecidableEq, BEq

protected def headingNP (cn : EnglishCN) : String :=
  capitalizeFirst <| (linMassNP cn).s (.NCase .Nom)

protected def headingPlNP (cn : EnglishCN) : String :=
  capitalizeFirst <| (linMassPluralNP cn).s (.NCase .Nom)

def renderLogicHeading : LogicHeading → String
  | .title =>
      LogicReadmeCompositional.headingNP (linAdjCN (linPositA (regA "Mettapedia")) (linAdjCN (linPositA (regA "logic")) (linUseN module_N)))
  | .moduleOverview =>
      LogicReadmeCompositional.headingNP (linUseN overview_N)
  | .semanticsDecisionTree =>
      LogicReadmeCompositional.headingNP (linAdjCN (linPositA (regA "semantics")) (linUseN tree_N))
  | .quantifierRegression =>
      LogicReadmeCompositional.headingNP (linAdjCN (linPositA (regA "quantifier")) (linUseN regression_N))
  | .intensionalInheritanceRegression =>
      LogicReadmeCompositional.headingNP (linAdjCN (linPositA (regA "intensional")) (linAdjCN (linPositA (regA "inheritance")) (linUseN regression_N)))
  | .inferenceControlRegression =>
      LogicReadmeCompositional.headingNP (linAdjCN (linPositA (compoundA "inference-control")) (linUseN regression_N))
  | .unificationThesis =>
      LogicReadmeCompositional.headingNP (linAdjCN (linPositA (regA "unification")) (linUseN thesis_N))
  | .criticalProvenTheorems =>
      LogicReadmeCompositional.headingNP (linAdjCN (linPositA (regA "critical")) (linAdjCN (linPositA (regA "proven")) (linUseN theorem_N)))
  | .proofsForNbAndKnn =>
      LogicReadmeCompositional.headingNP (linAdvCN (linUseN proof_N)
        (ppAdv for_Prep (properNameNP "PLN covering NB and k-NN")))
  | .proofsForNarsComparison =>
      LogicReadmeCompositional.headingNP (linAdvCN (linUseN proof_N)
        (ppAdv for_Prep (properNameNP "PLN↔NARS rule comparison")))
  | .subdirectories =>
      LogicReadmeCompositional.headingPlNP (linUseN subdirectory_N)
  | .fileIndexByPurpose =>
      LogicReadmeCompositional.headingNP (linAdvCN (linUseN index_N) (ppAdv by_Prep (linUseN purpose_N |> linMassNP)))
  | .dependencyGraph =>
      LogicReadmeCompositional.headingNP (linAdjCN (linPositA (regA "dependency")) (linUseN graph_N))
  | .keyInsight =>
      LogicReadmeCompositional.headingNP (linAdjCN (linPositA (regA "key")) (linUseN insight_N))
  | .weightSpaceBugFix =>
      LogicReadmeCompositional.headingNP (linAdjCN (linPositA (compoundA "weight-space")) (linUseN fix_N))
  | .build =>
      LogicReadmeCompositional.headingNP (linUseN build_N)
  | .references =>
      LogicReadmeCompositional.headingPlNP (linUseN reference_N)

def allLogicHeadings : List LogicHeading :=
  [ .title
  , .moduleOverview
  , .semanticsDecisionTree
  , .quantifierRegression
  , .intensionalInheritanceRegression
  , .inferenceControlRegression
  , .unificationThesis
  , .criticalProvenTheorems
  , .proofsForNbAndKnn
  , .proofsForNarsComparison
  , .subdirectories
  , .fileIndexByPurpose
  , .dependencyGraph
  , .keyInsight
  , .weightSpaceBugFix
  , .build
  , .references
  ]

def parseLogicHeadingLine? (line : String) : Option LogicHeading :=
  allLogicHeadings.find? (fun heading => renderLogicHeading heading = line)

private theorem heading_listed (heading : LogicHeading) : heading ∈ allLogicHeadings := by
  cases heading <;> simp [allLogicHeadings]

private theorem parse_render_heading_isSome (heading : LogicHeading) :
    (parseLogicHeadingLine? (renderLogicHeading heading)).isSome = true :=
  find_rendered_isSome allLogicHeadings renderLogicHeading heading (heading_listed heading)

private theorem parse_render_heading_image (heading : LogicHeading) :
    (match parseLogicHeadingLine? (renderLogicHeading heading) with
    | some found => decide (renderLogicHeading found = renderLogicHeading heading)
    | none => false) = true := by
  cases equation : parseLogicHeadingLine? (renderLogicHeading heading) with
  | none =>
      have found := parse_render_heading_isSome heading
      simp [equation] at found
  | some found =>
      change decide (renderLogicHeading found = renderLogicHeading heading) = true
      exact List.find?_some (p := fun candidate =>
        decide (renderLogicHeading candidate = renderLogicHeading heading))
        (a := found) (l := allLogicHeadings) equation

def claimBullet (c : LogicClaim) : ClaimBullet :=
  { text := renderLogicClaim c }

def logicReadmeBlocks : List ReadmeBlock :=
  [ .heading 1 (renderLogicHeading .title)
  , .paragraph
      [ renderLogicClaim .moduleFormalizesPlnAndBridges
      , renderLogicClaim .moduleConnectsProbabilityHeytingQuantaleAndSolomonoff
      ]
  , .heading 2 (renderLogicHeading .moduleOverview)
  , .codeBlock ""
      "| Category | Files | Status |\n|----------|-------|--------|\n| Core PLN Inference | 9 | Complete |\n| Weight/Confidence | 2 | Complete |\n| Bounds/Consistency | 2 | Complete |\n| Algebraic Structure | 8 | Complete |\n| Solomonoff/Exchangeability bridge | UniversalAI bridge | See `UniversalAI/` |\n| Convergence/ | 4 | Complete |\n| Comparison/ | 3 | Complete |\n| MeasureTheoreticPLN/ | 3 | Complete |\n| PLNQuantaleSemantics/ | 4 | Complete |\n| Foundations/ | 90+ | Embedded |\n| System Bridges | 4 | Complete |"
  , .heading 2 (renderLogicHeading .semanticsDecisionTree)
  , .claimBullets [claimBullet .semanticsDecisionTreePath]
  , .pathItems [{path := "Mettapedia/PLN/Comparisons/SemanticsDecisionTree.lean"}]
  , .heading 2 (renderLogicHeading .quantifierRegression)
  , .claimBullets
      [ claimBullet .quantifierRegressionHasOneCommand
      , claimBullet .quantifierRegressionHasBuildTargets
      , claimBullet .quantifierRegressionHasPrimaryModules
      , claimBullet .quantifierRegressionHasCanarySuite
      ]
  , .codeBlock "bash"
      "lake build Mettapedia.PLN.RuleFamilies.FirstOrder.Quantifiers.QuantifierRegression"
  , .pathItems
      [ {path := "Mettapedia/PLN/RuleFamilies/FirstOrder/Quantifiers/QuantifierSemantics.lean"}
      , {path := "Mettapedia/PLN/RuleFamilies/FirstOrder/Quantifiers/FuzzyQuantifierSemantics.lean"}
      , {path := "Mettapedia/PLN/RuleFamilies/FirstOrder/Quantifiers/FuzzyITVBridge.lean"}
      , {path := "Mettapedia/PLN/RuleFamilies/FirstOrder/Quantifiers/QuantifierCanary.lean"}
      , {path := "Mettapedia/PLN/RuleFamilies/FirstOrder/Quantifiers/QuantifierWorkedExamples.lean"}
      ]
  , .heading 2 (renderLogicHeading .intensionalInheritanceRegression)
  , .claimBullets
      [ claimBullet .intensionalInheritanceRegressionHasOneCommand
      , claimBullet .intensionalInheritanceRegressionHasWrappersAndCanaries
      ]
  , .codeBlock "bash"
      "lake build Mettapedia.PLN.ConceptGeometry.AssocPat.PLNIntensionalRegression"
  , .codeBlock "bash"
      "lake build Mettapedia.PLN.ConceptGeometry.AssocPat.PLNIntensionalWorldModel Mettapedia.PLN.ConceptGeometry.AssocPat.PLNIntensionalCanary"
  , .pathItems
      [ {path := "Mettapedia/PLN/ConceptGeometry/AssocPat/PLNIntensionalWorldModel.lean"}
      , {path := "Mettapedia/KR/ConceptGeometry/Bridges/UniversalAI/IntensionalInheritanceSolomonoffBridge.lean"}
      , {path := "Mettapedia/PLN/Core/PLNCanonicalAPI.lean"}
      , {path := "Mettapedia/PLN/ConceptGeometry/AssocPat/PLNIntensionalCanary.lean"}
      , {path := "Mettapedia/PLN/ConceptGeometry/AssocPat/PLNIntensionalRegression.lean"}
      ]
  , .heading 2 (renderLogicHeading .inferenceControlRegression)
  , .claimBullets
      [ claimBullet .inferenceControlRegressionHasOneCommand
      , claimBullet .inferenceControlRegressionHasSelectorCoverageCanaries
      ]
  , .codeBlock "bash"
      "lake build Mettapedia.PLN.InferenceControl.PremiseSelection.PLNInferenceControlRegression"
  , .codeBlock "bash"
      "lake build Mettapedia.PLN.InferenceControl.PremiseSelection.PLNInferenceControlCore Mettapedia.PLN.InferenceControl.PremiseSelection.PLNInferenceControlCanary"
  , .pathItems
      [ {path := "Mettapedia/PLN/InferenceControl/PremiseSelection/SelectorSpec.lean"}
      , {path := "Mettapedia/PLN/InferenceControl/PremiseSelection/Optimality.lean"}
      , {path := "Mettapedia/PLN/InferenceControl/PremiseSelection/RankingStability.lean"}
      , {path := "Mettapedia/PLN/InferenceControl/PremiseSelection/Coverage.lean"}
      , {path := "Mettapedia/PLN/InferenceControl/PremiseSelection/PLNInferenceControlCore.lean"}
      , {path := "Mettapedia/PLN/InferenceControl/PremiseSelection/PLNInferenceControlCanary.lean"}
      , {path := "Mettapedia/PLN/InferenceControl/PremiseSelection/PLNInferenceControlRegression.lean"}
      ]
  , .heading 2 (renderLogicHeading .unificationThesis)
  , .claimBullets
      [ claimBullet .unificationThesisStatesEvidenceUnifiesFrameworks
      , claimBullet .unificationThesisStatesExchangeableCollapse
      ]
  , .codeBlock ""
      "PLN BinaryEvidence (n+, n-)\n  -> Quantale (tensor)\n  -> Heyting frame\n  -> Beta statistic\n  -> Solomonoff exchangeable binary collapse"
  , .heading 2 (renderLogicHeading .criticalProvenTheorems)
  , .claimBullets [claimBullet .criticalTheoremsSectionSummarizesAnchors]
  , .codeBlock ""
      "| Theorem | File |\n|---------|------|\n| Frechet bounds | PLNFrechetBounds.lean |\n| PLN consistency | PLNFrechetBounds.lean |\n| Weight-space min | PLNConfidenceWeight.lean |\n| BinaryEvidence not boolean | HeytingValuationOnEvidence.lean |\n| Quantale transitivity | BinaryEvidence.lean |\n| Solomonoff collapse | ../UniversalAI/SolomonoffExchangeable.lean |\n| De Finetti | DeFinetti.lean |"
  , .heading 2 (renderLogicHeading .proofsForNbAndKnn)
  , .claimBullets
      [ claimBullet .nbBridgeTheoremExists
      , claimBullet .knnBridgeTheoremExists
      , claimBullet .rankingTransferTheoremsExist
      , claimBullet .tierCompositionSpineExists
      , claimBullet .abductionCaveatIsFormalized
      , claimBullet .mettaParityAnchorsAreTracked
      ]
  , .pathItems
      [ {path := "Mettapedia/PLN/WorldModel/BayesNet/PLNBayesNetInference.lean:296"}
      , {path := "Mettapedia/PLN/InferenceControl/PremiseSelection/KNN_PLNBridge.lean:111"}
      , {path := "Mettapedia/PLN/InferenceControl/PremiseSelection/Optimality.lean:333"}
      , {path := "Mettapedia/PLN/Bridges/ProbabilityTheory/BayesNet/PLNBNCompilation.lean:161"}
      , {path := "Mettapedia/PLN/RuleFamilies/FirstOrder/PLNXiDerivedBNRules.lean:464"}
      , {path := "Mettapedia/PLN/RuleFamilies/FirstOrder/PLNXiDerivedBNRules.lean:1172"}
      , {path := "Mettapedia/Implementation/MettaVerification.lean:77"}
      , {path := "Mettapedia/Implementation/PLNParityChecklist.lean:66"}
      ]
  , .heading 2 (renderLogicHeading .proofsForNarsComparison)
  , .claimBullets
      [ claimBullet .narsCorrespondencePackageExists
      , claimBullet .narsPackageHasFourFamilies
      ]
  , .pathItems [{path := "Mettapedia/NARS/Bridges/PLN/RuleCorrespondence.lean"}]
  , .heading 2 (renderLogicHeading .subdirectories)
  , .claimBullets [claimBullet .subdirectoriesAreCataloged]
  , .codeBlock ""
      "Comparison/ (3 files)\nConvergence/ (4 files)\nFoundations/ (90+ files)\nMeasureTheoreticPLN/ (3 files)\nPLNQuantaleSemantics/ (4 files)"
  , .heading 2 (renderLogicHeading .fileIndexByPurpose)
  , .claimBullets [claimBullet .fileIndexIsGroupedByPurpose]
  , .codeBlock ""
      "PLN core, inference rules, weight/confidence, bounds/consistency,\nalgebraic structure, UniversalAI exchangeability bridges, system bridges,\nanalysis/comparison, and other files are indexed by purpose."
  , .heading 2 (renderLogicHeading .dependencyGraph)
  , .claimBullets [claimBullet .dependencyGraphSectionExists]
  , .codeBlock ""
      "Foundations -> Core inference -> Algebraic semantics -> Bridges\n                      \\-> Quantifier regression -> Quantifier canaries\n                      \\-> Intensional regression -> Inheritance canaries\n                      \\-> Inference-control regression -> Selector canaries"
  , .heading 2 (renderLogicHeading .keyInsight)
  , .claimBullets [claimBullet .keyInsightDistinguishesEvidenceAndInterval]
  , .heading 3 (renderLogicHeading .weightSpaceBugFix)
  , .claimBullets [claimBullet .weightSpaceFixIsDocumented]
  , .heading 2 (renderLogicHeading .build)
  , .claimBullets [claimBullet .buildSectionListsCommands]
  , .codeBlock "bash"
      "# Quantifier regression\nlake build Mettapedia.PLN.RuleFamilies.FirstOrder.Quantifiers.QuantifierRegression\n# Intensional inheritance regression\nlake build Mettapedia.PLN.ConceptGeometry.AssocPat.PLNIntensionalRegression\n# Inference-control regression\nlake build Mettapedia.PLN.InferenceControl.PremiseSelection.PLNInferenceControlRegression\n# Core files\nlake build Mettapedia.PLN.WorldModel.BayesNet.PLNBayesNetInference Mettapedia.PLN.InferenceControl.PremiseSelection.KNN_PLNBridge\n# Build all (slow)\nlake build"
  , .heading 2 (renderLogicHeading .references)
  , .claimBullets [claimBullet .referencesSectionListsSources]
  , .codeBlock ""
      "Blanchette et al. (2016) Hammering towards QED\nGoertzel et al. Probabilistic Logic Networks\nJakubuv & Urban (2023) Mizar60"
  ]

def logicReadmeMarkdown : String :=
  renderDoc logicReadmeBlocks

#eval logicReadmeMarkdown

inductive ParsedLogicStructuredLine where
  | technical (line : ParsedTechnicalLine)
  | claimBullet (claim : LogicClaim)
  | claimLine (claim : LogicClaim)
  deriving Repr

def parseSelectedStructuredLogicLine? (line : String) : Option ParsedLogicStructuredLine :=
  match parseTechnicalLine? logicReadmeBlocks line with
  | some t => some (.technical t)
  | none =>
      if (claimBulletLines logicReadmeBlocks).contains line then
        match parseClaimBulletLine? parseLogicClaimLine? line with
        | some c => some (.claimBullet c)
        | none => none
      else
        match parseLogicClaimLine? line with
        | some c => some (.claimLine c)
        | none => none

def selectedStructuredLogicLines : List String :=
  technicalLines logicReadmeBlocks ++
  claimBulletLines logicReadmeBlocks ++
  [ ensurePeriod (renderLogicClaim .moduleFormalizesPlnAndBridges)
  , ensurePeriod (renderLogicClaim .moduleConnectsProbabilityHeytingQuantaleAndSolomonoff)
  ]

def logicHardAuditPasses : Bool :=
  logicReadmeBlocks.all (blockPassesHardAuditWith parseLogicClaimLine? parseLogicHeadingLine?)

theorem logic_hard_audit :
    logicHardAuditPasses = true := by
  simp [logicHardAuditPasses, logicReadmeBlocks, blockPassesHardAuditWith,
    claimBullet, parse_render_claim_isSome, parse_render_heading_isSome]

def logicHeadingImageCheck : Bool :=
  headingRenderImageCheck parseLogicHeadingLine? renderLogicHeading logicReadmeBlocks

theorem logic_heading_images :
    logicHeadingImageCheck = true := by
  simp [logicHeadingImageCheck, headingRenderImageCheck, logicReadmeBlocks,
    headingEntries]
  repeat' constructor
  all_goals exact parse_render_heading_image _

theorem logic_heading_image_witness
    {lvl : Nat} {txt : String}
    (hMem : (lvl, txt) ∈ headingEntries logicReadmeBlocks) :
    ∃ h, parseLogicHeadingLine? txt = some h ∧ renderLogicHeading h = txt := by
  exact headingRenderImageWitness
    parseLogicHeadingLine? renderLogicHeading logicReadmeBlocks
    logic_heading_images hMem

def insertRenderedBucket (acc : List (String × List LogicClaim)) (rendered : String) (c : LogicClaim) :
    List (String × List LogicClaim) :=
  match acc with
  | [] => [(rendered, [c])]
  | (k, cs) :: rest =>
      if k = rendered then
        (k, c :: cs) :: rest
      else
        (k, cs) :: insertRenderedBucket rest rendered c

def claimRenderedBuckets : List (String × List LogicClaim) :=
  allLogicClaims.foldl
    (fun acc c => insertRenderedBucket acc (renderLogicClaim c) c) []

def ambiguousClaimRenderings : List (String × List LogicClaim) :=
  claimRenderedBuckets.filter (fun p => p.snd.length > 1)

#eval
  let fails := allLogicClaims.filter (fun c =>
    parseLogicClaimLine? (renderLogicClaim c) != some c)
  if fails.isEmpty then
    "Logic parse-back check: all claim lines roundtrip"
  else
    s!"Logic parse-back failures: {repr fails}"

#eval
  if logicHardAuditPasses then
    "Logic hard audit: no prose-bearing bypass blocks detected"
  else
    "Logic hard audit: violation detected"

#eval
  let fails := selectedStructuredLogicLines.filter
    (fun line =>
      match parseSelectedStructuredLogicLine? line with
      | none => true
      | _ => false)
  if fails.isEmpty then
    "Logic parse-back check: selected headings + bullet families roundtrip"
  else
    s!"Logic structured parse failures: {repr fails}"

#eval
  if ambiguousClaimRenderings.isEmpty then
    "Logic ambiguity diagnostic: no duplicate renderings across distinct claims"
  else
    s!"Logic ambiguity diagnostic: duplicate renderings found: {repr ambiguousClaimRenderings}"

end Mettapedia.DocText.LogicReadmeCompositional
