module

public import Mettapedia.GSLT.LanguageDef.CertificateGSLTJudgmentEmbedding

/-!
# Judgment embeddings presented by rule images

A judgment embedding assigns a target derivation to every source rule
application.  When each source rule has one target rule as its image (a rule
of the target, or a derived rule added to it), the embedding is presented by
finite data: the claim map, the image rule of each source rule, and the
arguments the image is applied to.  The obligations are stated once per source
rule: the image rule exists, it admits the mapped arguments and side
conditions, and its instances are the mapped instances of the source rule.
Every application then translates to one application of its image, so a
translated derivation applies the image of each rule exactly where the source
derivation applies the rule.

Derived rules are eliminated afterwards by an interpretation that replaces
each derived rule by its proof.  The composite is again a judgment embedding,
and translating through it is translating by the images and then eliminating.

The instance obligation is the claim map's compatibility with schema
instantiation, and it cannot be dropped.  The conclusion of a rule
application is determined by the rule's arguments, so a claim map that does
not commute with instantiation leaves no image application with the mapped
conclusion in any target.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.CertificateGSLT

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.InferenceChecker

/-- A judgment embedding presented by one target rule per source rule. -/
structure RuleImages (source target : Object) where
  mapClaim : Pattern → Pattern
  mapClaim_injective : Function.Injective mapClaim
  imageRule : RuleId → RuleId
  imageArguments : RuleId → List Pattern → List Pattern
  image_admits :
    ∀ {ruleId : RuleId} {rule : RuleSchema},
      source.definition.1.lookupRule? ruleId = some rule →
        ∃ image : RuleSchema,
          target.definition.1.lookupRule? (imageRule ruleId) = some image ∧
          ∀ arguments : List Pattern,
            argumentsValidAt rule.metavariables arguments = true →
            RuleSchema.sideConditionsHold rule arguments = true →
              argumentsValidAt image.metavariables
                  (imageArguments ruleId arguments) = true ∧
              RuleSchema.sideConditionsHold image
                  (imageArguments ruleId arguments) = true ∧
              (∀ premises : List Pattern,
                InstantiatesList rule.metavariables arguments rule.premises
                    premises →
                  InstantiatesList image.metavariables
                    (imageArguments ruleId arguments) image.premises
                    (premises.map mapClaim)) ∧
              (∀ conclusion : Pattern,
                Instantiates rule.metavariables arguments rule.conclusion
                    conclusion →
                  Instantiates image.metavariables
                    (imageArguments ruleId arguments) image.conclusion
                    (mapClaim conclusion))

namespace RuleImages

variable {source target : Object}

/-- The image application of a source rule instance. -/
def imageInstance (images : RuleImages source target)
    (ruleInstance : RuleInstance) : RuleInstance :=
  ⟨images.imageRule ruleInstance.ruleId,
    images.imageArguments ruleInstance.ruleId ruleInstance.arguments⟩

/-- Every source rule application has its image application, with the mapped
premises and conclusion. -/
theorem image_application (images : RuleImages source target)
    {ruleInstance : RuleInstance} {premises : List Pattern}
    {conclusion : Pattern}
    (application :
      RuleApplication source.definition ruleInstance premises conclusion) :
    RuleApplication target.definition (images.imageInstance ruleInstance)
      (premises.map images.mapClaim) (images.mapClaim conclusion) := by
  cases application with
  | intro rule lookup argumentsValid sideConditionsValid premisesInstantiate
      conclusionInstantiates =>
      obtain ⟨image, imageLookup, obligations⟩ := images.image_admits lookup
      obtain ⟨imageArgumentsValid, imageSideConditions, premisesImage,
        conclusionImage⟩ :=
        obligations ruleInstance.arguments argumentsValid sideConditionsValid
      exact .intro image imageLookup imageArgumentsValid imageSideConditions
        (premisesImage premises premisesInstantiate)
        (conclusionImage conclusion conclusionInstantiates)

/-- The judgment embedding whose template for each rule is its one image
application. -/
@[reducible] def toEmbedding (images : RuleImages source target) :
    JudgmentEmbedding source target where
  mapClaim := images.mapClaim
  mapClaim_injective := images.mapClaim_injective
  onRule := by
    intro ruleInstance premises conclusion application
    exact .byRule (images.imageInstance ruleInstance)
      (images.image_application application)
      (assumptionEnvironment target.definition (premises.map images.mapClaim))

/-- A translated rule node is the image rule applied to the translated
children. -/
theorem mapOpen_byRule (images : RuleImages source target)
    {context premises : List Pattern} {conclusion : Pattern}
    (ruleInstance : RuleInstance)
    (application :
      RuleApplication source.definition ruleInstance premises conclusion)
    (children : OpenDerivationList source.definition context premises) :
    images.toEmbedding.mapOpen (.byRule ruleInstance application children) =
      .byRule (images.imageInstance ruleInstance)
        (images.image_application application)
        (images.toEmbedding.mapOpenList children) := by
  change (OpenDerivation.byRule (images.imageInstance ruleInstance)
      (images.image_application application)
      (assumptionEnvironment target.definition
        (premises.map images.mapClaim))).bind
      (images.toEmbedding.mapOpenList children) = _
  simp only [OpenDerivation.bind, OpenDerivationList.assumptionEnvironment_bind]

/-- Transporting the goal keeps the number of rule nodes. -/
theorem ruleCount_castGoal {definition : ValidatedCalculusLanguageDef}
    {context : List Pattern} {left right : Pattern} (equality : left = right)
    (derivation : OpenDerivation definition context left) :
    (JudgmentEmbedding.castGoal equality derivation).ruleCount =
      derivation.ruleCount := by
  cases equality
  rfl

mutual

/-- Translating by rule images keeps the number of rule nodes. -/
theorem ruleCount_mapOpen (images : RuleImages source target)
    {context : List Pattern} {goal : Pattern}
    (derivation : OpenDerivation source.definition context goal) :
    (images.toEmbedding.mapOpen derivation).ruleCount = derivation.ruleCount := by
  cases derivation with
  | assumption index =>
      simp only [JudgmentEmbedding.mapOpen, ruleCount_castGoal,
        OpenDerivation.ruleCount]
  | byRule ruleInstance application children =>
      rw [mapOpen_byRule]
      simp only [OpenDerivation.ruleCount]
      rw [ruleCount_mapOpenList images children]

/-- The same count for ordered vectors. -/
theorem ruleCount_mapOpenList (images : RuleImages source target)
    {context goals : List Pattern}
    (derivations : OpenDerivationList source.definition context goals) :
    (images.toEmbedding.mapOpenList derivations).ruleCount =
      derivations.ruleCount := by
  cases derivations with
  | nil => rfl
  | cons head tail =>
      simp only [JudgmentEmbedding.mapOpenList, OpenDerivationList.ruleCount]
      rw [ruleCount_mapOpen images head, ruleCount_mapOpenList images tail]

end

/-- Translating by rule images and then eliminating the derived rules is
translating by the composite embedding. -/
theorem eliminate_mapDerivation {lemmas base : Object}
    (images : RuleImages source lemmas)
    (elimination : Interpretation lemmas base) {goal : Pattern}
    (derivation : Derivation source.definition goal) :
    (JudgmentEmbedding.comp images.toEmbedding
        (JudgmentEmbedding.ofInterpretation elimination)).mapDerivation
        derivation =
      elimination.mapDerivation (images.toEmbedding.mapDerivation derivation) := by
  rw [JudgmentEmbedding.comp_mapDerivation,
    JudgmentEmbedding.ofInterpretation_mapDerivation]

end RuleImages

/-! ## The instance obligation cannot be dropped -/

/-- A rule application proves exactly the instance of its rule's conclusion. -/
theorem not_application_of_other_conclusion {target : Object}
    {image : RuleSchema} {ruleInstance : RuleInstance}
    (lookup : target.definition.1.lookupRule? ruleInstance.ruleId = some image)
    {instantiated claim : Pattern}
    (instance_ : Instantiates image.metavariables ruleInstance.arguments
      image.conclusion instantiated)
    (different : claim ≠ instantiated) {premises : List Pattern} :
    ¬ RuleApplication target.definition ruleInstance premises claim := by
  intro application
  cases application with
  | intro rule ruleLookup _ _ _ conclusionInstantiates =>
      rw [lookup] at ruleLookup
      cases ruleLookup
      exact different (InstantiatesAt.functional conclusionInstantiates instance_)

namespace RuleImagesControls

/-- The schema `P(x)`. -/
def schemaP : Pattern := .apply "rule-images-P" [.fvar "x"]

def claimA : Pattern := .apply "rule-images-a" []
def claimB : Pattern := .apply "rule-images-b" []

/-- `P(a)` and `P(b)`. -/
def instanceA : Pattern := .apply "rule-images-P" [claimA]
def instanceB : Pattern := .apply "rule-images-P" [claimB]

/-- A rule with no premises concluding `P(x)`. -/
def ruleP : RuleSchema :=
  { id := ⟨"rule-images-p"⟩
    metavariables := [("x", 0)]
    premises := []
    conclusion := schemaP }

theorem ruleP_at_a : Instantiates ruleP.metavariables [claimA] ruleP.conclusion
    instanceA :=
  .apply (.cons (.fvar rfl) (.nil 0))

/-- Positive: the image of `P(x)` at `a` proves `P(a)` in every target holding
the rule. -/
theorem image_proves_instance {target : Object}
    (lookup : target.definition.1.lookupRule? ruleP.id = some ruleP) :
    RuleApplication target.definition ⟨ruleP.id, [claimA]⟩ [] instanceA :=
  .intro ruleP lookup (by decide) (by decide) (.nil 0) ruleP_at_a

/-- Negative: a claim map sending `P(a)` to `P(b)` while keeping the rule and
its argument does not commute with instantiation, and in no target holding the
rule does the image application prove the mapped claim. -/
theorem swapped_claim_has_no_image {target : Object}
    (lookup : target.definition.1.lookupRule? ruleP.id = some ruleP)
    {premises : List Pattern} :
    ¬ RuleApplication target.definition ⟨ruleP.id, [claimA]⟩ premises
      instanceB :=
  not_application_of_other_conclusion lookup ruleP_at_a
    (by simp [instanceA, instanceB, claimA, claimB])

end RuleImagesControls

#print axioms RuleImages.image_application
#print axioms RuleImages.ruleCount_mapOpen
#print axioms RuleImages.eliminate_mapDerivation
#print axioms not_application_of_other_conclusion
#print axioms RuleImagesControls.image_proves_instance
#print axioms RuleImagesControls.swapped_claim_has_no_image

end Mettapedia.GSLT.LanguageDef.CertificateGSLT
