module

public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mettapedia.GSLT.LanguageDef.CertificateGSLTInterpretation

/-!
# Proof-relevant embeddings between ground CertificateGSLT judgments

`CertificateGSLT.Interpretation` changes derivations while retaining one
common ground-judgment representation.  This module adds the next exact
layer: a source judgment may be embedded into a different target judgment.
Every primitive source rule application is implemented by a target open
derivation from the pointwise embedded, ordered premise occurrences.

The judgment map is required to be injective.  This is not a convenience:
the generated native checker retains a certificate conclusion and compares it
with the submitted claim.  A non-injective map could make that comparison
succeed after translation when it failed at the source, so exact authority
replay would be impossible.

Embeddings form a category.  A derivation is translated against chosen
target derivations for its premise occurrences (`mapOpenWith`); composition
translates the earlier rule templates through the later embedding, and the
unit and associativity laws follow from the substitution laws of open
derivations.  Translating closed derivations is functorial.  A common-judgment
interpretation is the case whose judgment map is the identity: it induces a
faithful functor into this category and translates every derivation as the
interpretation does.

This is deliberately the ground action of a future binding-signature
translation.  It does not claim that an arbitrary embedding of closed
`Pattern` judgments preserves ABT constructors or substitution.  Those laws
belong to the upstream presentation morphism that induces this layer.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.CertificateGSLT

open CategoryTheory
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.InferenceChecker

/-- Preserve one ordered occurrence position under pointwise judgment
embedding. -/
def mapIndex (embedding : Pattern → Pattern) {judgments : List Pattern}
    (index : Fin judgments.length) :
    Fin (judgments.map embedding).length :=
  ⟨index.val, by simp only [List.length_map]; exact index.isLt⟩

@[simp] theorem mapIndex_val (embedding : Pattern → Pattern)
    {judgments : List Pattern} (index : Fin judgments.length) :
    (mapIndex embedding index).val = index.val :=
  rfl

@[simp] theorem get_mapIndex (embedding : Pattern → Pattern)
    {judgments : List Pattern} (index : Fin judgments.length) :
    (judgments.map embedding).get (mapIndex embedding index) =
      embedding (judgments.get index) := by
  simp [mapIndex]

/-! ## Families over the positions of a mapped context -/

section Positions

variable {Family : Pattern → Type}

/-- A family over the positions of `context`, read at the mapped judgments, is a
family over the positions of `context.map map`. -/
def mapPositions (map : Pattern → Pattern) :
    (context : List Pattern) →
      ((index : Fin context.length) → Family (map (context.get index))) →
        (index : Fin (context.map map).length) →
          Family ((context.map map).get index)
  | [], _, index => Fin.elim0 index
  | _ :: context, family, index =>
      Fin.cases (family ⟨0, Nat.zero_lt_succ _⟩)
        (fun tailIndex =>
          mapPositions map context (fun index => family index.succ) tailIndex)
        index

/-- A family over the positions of `context.map map` is a family over the
positions of `context`, read at the mapped judgments. -/
def unmapPositions (map : Pattern → Pattern) :
    (context : List Pattern) →
      ((index : Fin (context.map map).length) →
        Family ((context.map map).get index)) →
        (index : Fin context.length) → Family (map (context.get index))
  | [], _, index => Fin.elim0 index
  | _ :: context, family, index =>
      Fin.cases (family ⟨0, Nat.zero_lt_succ _⟩)
        (fun tailIndex =>
          unmapPositions map context (fun index => family index.succ) tailIndex)
        index

@[simp] theorem unmapPositions_mapPositions (map : Pattern → Pattern)
    (context : List Pattern)
    (family : (index : Fin context.length) → Family (map (context.get index))) :
    unmapPositions map context (mapPositions map context family) = family := by
  induction context with
  | nil => funext index; exact Fin.elim0 index
  | cons head context inductionHypothesis =>
      funext index
      refine Fin.cases ?_ (fun tailIndex => ?_) index
      · rfl
      · exact congrFun (inductionHypothesis fun index => family index.succ)
          tailIndex

@[simp] theorem mapPositions_unmapPositions (map : Pattern → Pattern)
    (context : List Pattern)
    (family : (index : Fin (context.map map).length) →
      Family ((context.map map).get index)) :
    mapPositions map context (unmapPositions map context family) = family := by
  induction context with
  | nil => funext index; exact Fin.elim0 index
  | cons head context inductionHypothesis =>
      funext index
      refine Fin.cases ?_ (fun tailIndex => ?_) index
      · rfl
      · exact congrFun (inductionHypothesis fun index => family index.succ)
          tailIndex

/-- A transformation applied pointwise commutes with reading a family at the
source positions. -/
theorem unmapPositions_natural {Other : Pattern → Type}
    (transform : ∀ {judgment : Pattern}, Family judgment → Other judgment)
    (map : Pattern → Pattern) (context : List Pattern)
    (family : (index : Fin (context.map map).length) →
      Family ((context.map map).get index))
    (index : Fin context.length) :
    transform (unmapPositions map context family index) =
      unmapPositions map context (fun index => transform (family index))
        index := by
  induction context with
  | nil => exact Fin.elim0 index
  | cons head context inductionHypothesis =>
      refine Fin.cases ?_ (fun tailIndex => ?_) index
      · rfl
      · exact inductionHypothesis (fun index => family index.succ) tailIndex

/-- A transformation applied pointwise commutes with reading a family at the
mapped positions. -/
theorem mapPositions_natural {Other : Pattern → Type}
    (transform : ∀ {judgment : Pattern}, Family judgment → Other judgment)
    (map : Pattern → Pattern) (context : List Pattern)
    (family : (index : Fin context.length) → Family (map (context.get index)))
    (index : Fin (context.map map).length) :
    transform (mapPositions map context family index) =
      mapPositions map context (fun index => transform (family index))
        index := by
  induction context with
  | nil => exact Fin.elim0 index
  | cons head context inductionHypothesis =>
      refine Fin.cases ?_ (fun tailIndex => ?_) index
      · rfl
      · exact inductionHypothesis (fun index => family index.succ) tailIndex

/-- Reading at a source position is the entry at the same mapped position,
transported along the mapped judgment. -/
theorem unmapPositions_eq_cast (map : Pattern → Pattern)
    (context : List Pattern)
    (family : (index : Fin (context.map map).length) →
      Family ((context.map map).get index))
    (index : Fin context.length) :
    unmapPositions map context family index =
      cast (congrArg Family (get_mapIndex map index))
        (family (mapIndex map index)) := by
  induction context with
  | nil => exact Fin.elim0 index
  | cons head context inductionHypothesis =>
      refine Fin.cases ?_ (fun tailIndex => ?_) index
      · rfl
      · exact inductionHypothesis (fun index => family index.succ) tailIndex

end Positions

/-- Each mapped premise occurrence as its own assumption, read at the source
position. -/
def mappedAssumptions (definition : ValidatedCalculusLanguageDef)
    (map : Pattern → Pattern) (context : List Pattern) :
    (index : Fin context.length) →
      OpenDerivation definition (context.map map) (map (context.get index)) :=
  unmapPositions (Family := OpenDerivation definition (context.map map)) map
    context (fun index => .assumption index)

/-- Plugging an environment into the mapped assumptions reads the environment
at the source positions. -/
theorem mappedAssumptions_bind {definition : ValidatedCalculusLanguageDef}
    (map : Pattern → Pattern) {context outer : List Pattern}
    (environment : OpenDerivationList definition outer (context.map map))
    (index : Fin context.length) :
    (mappedAssumptions definition map context index).bind environment =
      unmapPositions (Family := OpenDerivation definition outer) map context
        (fun index => environment.get index) index :=
  unmapPositions_natural (Family := OpenDerivation definition (context.map map))
    (Other := OpenDerivation definition outer)
    (fun derivation => derivation.bind environment) map context
    (fun index => .assumption index) index

/-- The mapped assumptions undo the identity map's reindexing. -/
theorem ofFn_mappedAssumptions_bind_ofFn (definition : ValidatedCalculusLanguageDef)
    (context : List Pattern) :
    (OpenDerivationList.ofFn context
        (mappedAssumptions definition (fun claim => claim) context)).bind
      (OpenDerivationList.ofFn (context.map fun claim => claim)
        (mapPositions (Family := OpenDerivation definition context)
          (fun claim => claim) context
          (fun index => .assumption index))) =
      assumptionEnvironment definition context := by
  rw [OpenDerivationList.ofFn_bind, assumptionEnvironment]
  congr 1
  funext index
  rw [mappedAssumptions_bind]
  simp only [OpenDerivationList.get_ofFn]
  exact congrFun (unmapPositions_mapPositions (fun claim => claim) context _) index

/-- A proof-relevant embedding changes ground judgments without collapsing
them and maps each source rule to a target derivation with exactly the mapped
premise occurrences. -/
structure JudgmentEmbedding (source target : Object) where
  mapClaim : Pattern → Pattern
  mapClaim_injective : Function.Injective mapClaim
  onRule :
    ∀ (ruleInstance : RuleInstance) {premises : List Pattern}
      {conclusion : Pattern},
      RuleApplication source.definition ruleInstance premises conclusion →
        OpenDerivation target.definition (premises.map mapClaim)
          (mapClaim conclusion)

namespace JudgmentEmbedding

/-- Transport only the goal index of an open derivation. -/
def castGoal {definition : ValidatedCalculusLanguageDef}
    {context : List Pattern} {left right : Pattern}
    (equality : left = right)
    (derivation : OpenDerivation definition context left) :
    OpenDerivation definition context right :=
  equality ▸ derivation

@[simp] theorem castGoal_rfl
    {definition : ValidatedCalculusLanguageDef}
    {context : List Pattern} {goal : Pattern}
    (derivation : OpenDerivation definition context goal) :
    castGoal rfl derivation = derivation :=
  rfl

/-- Goal transport commutes with plugging proof holes. -/
theorem castGoal_bind
    {definition : ValidatedCalculusLanguageDef}
    {sourceContext targetContext : List Pattern}
    {left right : Pattern} (equality : left = right)
    (derivation : OpenDerivation definition sourceContext left)
    (environment :
      OpenDerivationList definition targetContext sourceContext) :
    (castGoal equality derivation).bind environment =
      castGoal equality (derivation.bind environment) := by
  cases equality
  rfl

theorem castGoal_eq_cast {definition : ValidatedCalculusLanguageDef}
    {context : List Pattern} {left right : Pattern} (equality : left = right)
    (derivation : OpenDerivation definition context left) :
    castGoal equality derivation =
      cast (congrArg (OpenDerivation definition context) equality)
        derivation := by
  cases equality
  rfl

mutual

/-- Recursively translate an open derivation.  Assumption positions are
retained, while rule nodes are replaced by their authored target templates. -/
def mapOpen {source target : Object}
    (embedding : JudgmentEmbedding source target)
    {context : List Pattern} {goal : Pattern} :
    OpenDerivation source.definition context goal →
      OpenDerivation target.definition (context.map embedding.mapClaim)
        (embedding.mapClaim goal)
  | .assumption index => by
      exact castGoal (get_mapIndex embedding.mapClaim index)
        (OpenDerivation.assumption
          (definition := target.definition)
          (mapIndex embedding.mapClaim index))
  | .byRule ruleInstance application children =>
      (embedding.onRule ruleInstance application).bind
        (mapOpenList embedding children)

/-- Translate an ordered vector of open derivations pointwise. -/
def mapOpenList {source target : Object}
    (embedding : JudgmentEmbedding source target)
    {context goals : List Pattern} :
    OpenDerivationList source.definition context goals →
      OpenDerivationList target.definition
        (context.map embedding.mapClaim) (goals.map embedding.mapClaim)
  | .nil => .nil
  | .cons head tail =>
      .cons (mapOpen embedding head) (mapOpenList embedding tail)

end

/-- Position lookup commutes with pointwise derivation translation. -/
theorem mapOpenList_get {source target : Object}
    (embedding : JudgmentEmbedding source target)
    {context goals : List Pattern}
    (derivations : OpenDerivationList source.definition context goals)
    (index : Fin goals.length) :
    castGoal (get_mapIndex embedding.mapClaim index)
        ((embedding.mapOpenList derivations).get
          (mapIndex embedding.mapClaim index)) =
      embedding.mapOpen (derivations.get index) := by
  cases derivations with
  | nil => exact Fin.elim0 index
  | cons head tail =>
      refine Fin.cases ?_ (fun tailIndex => ?_) index
      · rfl
      · exact mapOpenList_get embedding tail tailIndex

mutual

/-- Ground-judgment translation is natural with respect to plugging premise
derivations into proof holes. -/
theorem mapOpen_bind {source target : Object}
    (embedding : JudgmentEmbedding source target)
    {sourceContext targetContext : List Pattern} {goal : Pattern}
    (derivation :
      OpenDerivation source.definition sourceContext goal)
    (environment :
      OpenDerivationList source.definition targetContext sourceContext) :
    embedding.mapOpen (derivation.bind environment) =
      (embedding.mapOpen derivation).bind
        (embedding.mapOpenList environment) := by
  cases derivation with
  | assumption index =>
      simp only [OpenDerivation.bind, mapOpen, castGoal_bind]
      exact (mapOpenList_get embedding environment index).symm
  | byRule ruleInstance application children =>
      simp only [OpenDerivation.bind, mapOpen]
      rw [OpenDerivation.bind_assoc]
      congr 1
      exact mapOpenList_bind embedding children environment

/-- Naturality under proof-hole substitution holds pointwise for ordered
derivation vectors. -/
theorem mapOpenList_bind {source target : Object}
    (embedding : JudgmentEmbedding source target)
    {sourceContext targetContext goals : List Pattern}
    (derivations :
      OpenDerivationList source.definition sourceContext goals)
    (environment :
      OpenDerivationList source.definition targetContext sourceContext) :
    embedding.mapOpenList (derivations.bind environment) =
      (embedding.mapOpenList derivations).bind
        (embedding.mapOpenList environment) := by
  cases derivations with
  | nil => rfl
  | cons head tail =>
      simp only [OpenDerivationList.bind, mapOpenList]
      rw [mapOpen_bind embedding head environment,
        mapOpenList_bind embedding tail environment]

end

/-! ## Translation against chosen proof holes -/

mutual

/-- Translate an open derivation, filling each translated premise occurrence
with a chosen target derivation. -/
def mapOpenWith {source target : Object}
    (embedding : JudgmentEmbedding source target)
    {context outer : List Pattern}
    (holes : (index : Fin context.length) →
      OpenDerivation target.definition outer
        (embedding.mapClaim (context.get index)))
    {goal : Pattern} :
    OpenDerivation source.definition context goal →
      OpenDerivation target.definition outer (embedding.mapClaim goal)
  | .assumption index => holes index
  | .byRule ruleInstance application children =>
      (embedding.onRule ruleInstance application).bind
        (mapOpenListWith embedding holes children)

/-- Translate an ordered vector against the same chosen proof holes. -/
def mapOpenListWith {source target : Object}
    (embedding : JudgmentEmbedding source target)
    {context outer : List Pattern}
    (holes : (index : Fin context.length) →
      OpenDerivation target.definition outer
        (embedding.mapClaim (context.get index)))
    {goals : List Pattern} :
    OpenDerivationList source.definition context goals →
      OpenDerivationList target.definition outer
        (goals.map embedding.mapClaim)
  | .nil => .nil
  | .cons head tail =>
      .cons (mapOpenWith embedding holes head)
        (mapOpenListWith embedding holes tail)

end

/-- The entries of a translated vector are the translated entries, read at the
mapped positions. -/
theorem get_mapOpenListWith {source target : Object}
    (embedding : JudgmentEmbedding source target)
    {context outer goals : List Pattern}
    (holes : (index : Fin context.length) →
      OpenDerivation target.definition outer
        (embedding.mapClaim (context.get index)))
    (derivations : OpenDerivationList source.definition context goals)
    (index : Fin (goals.map embedding.mapClaim).length) :
    (embedding.mapOpenListWith holes derivations).get index =
      mapPositions (Family := OpenDerivation target.definition outer)
        embedding.mapClaim goals
        (fun index => embedding.mapOpenWith holes (derivations.get index))
        index := by
  cases derivations with
  | nil => exact Fin.elim0 index
  | cons head tail =>
      refine Fin.cases ?_ (fun tailIndex => ?_) index
      · rfl
      · exact get_mapOpenListWith embedding holes tail tailIndex

/-- Plugging a translated vector into the mapped assumptions recovers the
translated entries. -/
theorem mappedAssumptions_bind_mapOpenListWith {source target : Object}
    (embedding : JudgmentEmbedding source target)
    {context outer goals : List Pattern}
    (holes : (index : Fin context.length) →
      OpenDerivation target.definition outer
        (embedding.mapClaim (context.get index)))
    (derivations : OpenDerivationList source.definition context goals)
    (index : Fin goals.length) :
    (mappedAssumptions target.definition embedding.mapClaim goals index).bind
        (embedding.mapOpenListWith holes derivations) =
      embedding.mapOpenWith holes (derivations.get index) := by
  rw [mappedAssumptions_bind]
  simp only [get_mapOpenListWith]
  exact congrFun (unmapPositions_mapPositions embedding.mapClaim goals _) index

/-- Translating a mapped assumption reads the chosen holes at the source
position. -/
theorem mapOpenWith_mappedAssumptions {source target : Object}
    (embedding : JudgmentEmbedding source target)
    {context outer : List Pattern} (map : Pattern → Pattern)
    (holes : (index : Fin (context.map map).length) →
      OpenDerivation target.definition outer
        (embedding.mapClaim ((context.map map).get index)))
    (index : Fin context.length) :
    embedding.mapOpenWith holes
        (mappedAssumptions source.definition map context index) =
      unmapPositions
        (Family := fun claim =>
          OpenDerivation target.definition outer (embedding.mapClaim claim))
        map context holes index :=
  unmapPositions_natural
    (Family := OpenDerivation source.definition (context.map map))
    (Other := fun claim =>
      OpenDerivation target.definition outer (embedding.mapClaim claim))
    (fun derivation => embedding.mapOpenWith holes derivation) map context
    (fun index => .assumption index) index

mutual

/-- Translation against holes is natural in the source derivation: plugging a
source environment first is translating against the translated environment. -/
theorem mapOpenWith_bind {source target : Object}
    (embedding : JudgmentEmbedding source target)
    {context middle outer : List Pattern}
    (holes : (index : Fin context.length) →
      OpenDerivation target.definition outer
        (embedding.mapClaim (context.get index)))
    {goal : Pattern}
    (derivation : OpenDerivation source.definition middle goal)
    (environment : OpenDerivationList source.definition context middle) :
    embedding.mapOpenWith holes (derivation.bind environment) =
      embedding.mapOpenWith
        (fun index => embedding.mapOpenWith holes (environment.get index))
        derivation := by
  cases derivation with
  | assumption index => rfl
  | byRule ruleInstance application children =>
      simp only [OpenDerivation.bind, mapOpenWith]
      rw [mapOpenListWith_bind embedding holes children environment]

/-- Source naturality for ordered vectors. -/
theorem mapOpenListWith_bind {source target : Object}
    (embedding : JudgmentEmbedding source target)
    {context middle outer goals : List Pattern}
    (holes : (index : Fin context.length) →
      OpenDerivation target.definition outer
        (embedding.mapClaim (context.get index)))
    (derivations : OpenDerivationList source.definition middle goals)
    (environment : OpenDerivationList source.definition context middle) :
    embedding.mapOpenListWith holes (derivations.bind environment) =
      embedding.mapOpenListWith
        (fun index => embedding.mapOpenWith holes (environment.get index))
        derivations := by
  cases derivations with
  | nil => rfl
  | cons head tail =>
      simp only [OpenDerivationList.bind, mapOpenListWith]
      rw [mapOpenWith_bind embedding holes head environment,
        mapOpenListWith_bind embedding holes tail environment]

end

mutual

/-- Plugging a target environment into a translation plugs it into every
chosen hole. -/
theorem bind_mapOpenWith {source target : Object}
    (embedding : JudgmentEmbedding source target)
    {context outer final : List Pattern}
    (holes : (index : Fin context.length) →
      OpenDerivation target.definition outer
        (embedding.mapClaim (context.get index)))
    {goal : Pattern}
    (derivation : OpenDerivation source.definition context goal)
    (environment : OpenDerivationList target.definition final outer) :
    (embedding.mapOpenWith holes derivation).bind environment =
      embedding.mapOpenWith (fun index => (holes index).bind environment)
        derivation := by
  cases derivation with
  | assumption index => rfl
  | byRule ruleInstance application children =>
      simp only [mapOpenWith]
      rw [OpenDerivation.bind_assoc,
        bind_mapOpenListWith embedding holes children environment]

/-- Target substitution for ordered vectors. -/
theorem bind_mapOpenListWith {source target : Object}
    (embedding : JudgmentEmbedding source target)
    {context outer final goals : List Pattern}
    (holes : (index : Fin context.length) →
      OpenDerivation target.definition outer
        (embedding.mapClaim (context.get index)))
    (derivations : OpenDerivationList source.definition context goals)
    (environment : OpenDerivationList target.definition final outer) :
    (embedding.mapOpenListWith holes derivations).bind environment =
      embedding.mapOpenListWith (fun index => (holes index).bind environment)
        derivations := by
  cases derivations with
  | nil => rfl
  | cons head tail =>
      simp only [mapOpenListWith, OpenDerivationList.bind]
      rw [bind_mapOpenWith embedding holes head environment,
        bind_mapOpenListWith embedding holes tail environment]

end

mutual

/-- The recursive translation is translation against the mapped assumptions. -/
theorem mapOpen_eq_mapOpenWith {source target : Object}
    (embedding : JudgmentEmbedding source target)
    {context : List Pattern} {goal : Pattern}
    (derivation : OpenDerivation source.definition context goal) :
    embedding.mapOpen derivation =
      embedding.mapOpenWith
        (mappedAssumptions target.definition embedding.mapClaim context)
        derivation := by
  cases derivation with
  | assumption index =>
      simp only [mapOpen, mapOpenWith, mappedAssumptions]
      rw [unmapPositions_eq_cast, castGoal_eq_cast]
  | byRule ruleInstance application children =>
      simp only [mapOpen, mapOpenWith]
      rw [mapOpenList_eq_mapOpenListWith embedding children]

/-- Pointwise agreement for ordered vectors. -/
theorem mapOpenList_eq_mapOpenListWith {source target : Object}
    (embedding : JudgmentEmbedding source target)
    {context goals : List Pattern}
    (derivations : OpenDerivationList source.definition context goals) :
    embedding.mapOpenList derivations =
      embedding.mapOpenListWith
        (mappedAssumptions target.definition embedding.mapClaim context)
        derivations := by
  cases derivations with
  | nil => rfl
  | cons head tail =>
      simp only [mapOpenList, mapOpenListWith]
      rw [mapOpen_eq_mapOpenWith embedding head,
        mapOpenList_eq_mapOpenListWith embedding tail]

end

/-! ## Identity, composition, and common-judgment interpretations -/

/-- Identity embeds every judgment and realizes each rule by one target rule
node with a distinct hole for every ordered premise occurrence. -/
@[reducible] def identity (object : Object) : JudgmentEmbedding object object where
  mapClaim := fun claim => claim
  mapClaim_injective := fun _ _ equality => equality
  onRule := by
    intro ruleInstance premises conclusion application
    exact OpenDerivation.byRule ruleInstance application
      (OpenDerivationList.ofFn premises
        (mappedAssumptions object.definition (fun claim => claim) premises))

theorem identity_onRule (object : Object) (ruleInstance : RuleInstance)
    {premises : List Pattern} {conclusion : Pattern}
    (application :
      RuleApplication object.definition ruleInstance premises conclusion) :
    (identity object).onRule ruleInstance application =
      OpenDerivation.byRule ruleInstance application
        (OpenDerivationList.ofFn premises
          (mappedAssumptions object.definition (fun claim => claim) premises)) :=
  rfl

/-- The proof holes through which a composite translates an earlier rule
template: every translated premise occurrence is its own assumption. -/
def compHoles {first middle last : Object}
    (earlier : JudgmentEmbedding first middle)
    (later : JudgmentEmbedding middle last) (premises : List Pattern) :
    (index : Fin (premises.map earlier.mapClaim).length) →
      OpenDerivation last.definition
        (premises.map fun claim => later.mapClaim (earlier.mapClaim claim))
        (later.mapClaim ((premises.map earlier.mapClaim).get index)) :=
  mapPositions
    (Family := fun claim =>
      OpenDerivation last.definition
        (premises.map fun claim => later.mapClaim (earlier.mapClaim claim))
        (later.mapClaim claim))
    earlier.mapClaim premises
    (mappedAssumptions last.definition
      (fun claim => later.mapClaim (earlier.mapClaim claim)) premises)

/-- Compose ground-judgment embeddings and recursively translate the earlier
rule implementation through the later one. -/
@[reducible] def comp {first middle last : Object}
    (earlier : JudgmentEmbedding first middle)
    (later : JudgmentEmbedding middle last) :
    JudgmentEmbedding first last where
  mapClaim := fun claim => later.mapClaim (earlier.mapClaim claim)
  mapClaim_injective :=
    later.mapClaim_injective.comp earlier.mapClaim_injective
  onRule := by
    intro ruleInstance premises conclusion application
    exact later.mapOpenWith (compHoles earlier later premises)
      (earlier.onRule ruleInstance application)

theorem comp_onRule {first middle last : Object}
    (earlier : JudgmentEmbedding first middle)
    (later : JudgmentEmbedding middle last) (ruleInstance : RuleInstance)
    {premises : List Pattern} {conclusion : Pattern}
    (application :
      RuleApplication first.definition ruleInstance premises conclusion) :
    (comp earlier later).onRule ruleInstance application =
      later.mapOpenWith (compHoles earlier later premises)
        (earlier.onRule ruleInstance application) :=
  rfl

/-- A common-judgment interpretation is the identity-claim special case. -/
@[reducible] def ofInterpretation {source target : Object}
    (interpretation : Interpretation source target) :
    JudgmentEmbedding source target where
  mapClaim := fun claim => claim
  mapClaim_injective := fun _ _ equality => equality
  onRule := by
    intro ruleInstance premises conclusion application
    exact (interpretation.onRule ruleInstance application).bind
      (OpenDerivationList.ofFn premises
        (mappedAssumptions target.definition (fun claim => claim) premises))

theorem ofInterpretation_onRule {source target : Object}
    (interpretation : Interpretation source target)
    (ruleInstance : RuleInstance)
    {premises : List Pattern} {conclusion : Pattern}
    (application :
      RuleApplication source.definition ruleInstance premises conclusion) :
    (ofInterpretation interpretation).onRule ruleInstance application =
      (interpretation.onRule ruleInstance application).bind
        (OpenDerivationList.ofFn premises
          (mappedAssumptions target.definition (fun claim => claim) premises)) :=
  rfl

mutual

/-- The identity embedding plugs the chosen holes into the derivation itself. -/
theorem identity_mapOpenWith (object : Object)
    {context outer : List Pattern}
    (holes : (index : Fin context.length) →
      OpenDerivation object.definition outer (context.get index))
    {goal : Pattern}
    (derivation : OpenDerivation object.definition context goal) :
    (identity object).mapOpenWith holes derivation =
      derivation.bind (OpenDerivationList.ofFn context holes) := by
  cases derivation with
  | assumption index =>
      exact (OpenDerivationList.get_ofFn holes index).symm
  | byRule ruleInstance application children =>
      simp only [mapOpenWith, OpenDerivation.bind]
      congr 1
      rw [OpenDerivationList.ofFn_bind,
        ← OpenDerivationList.ofFn_get
          (children.bind (OpenDerivationList.ofFn context holes))]
      congr 1
      funext index
      rw [OpenDerivationList.get_bind,
        ← identity_mapOpenListWith object holes children index]
      exact mappedAssumptions_bind_mapOpenListWith (identity object) holes
        children index

/-- Pointwise identity law for the entries of an ordered vector. -/
theorem identity_mapOpenListWith (object : Object)
    {context outer goals : List Pattern}
    (holes : (index : Fin context.length) →
      OpenDerivation object.definition outer (context.get index))
    (derivations : OpenDerivationList object.definition context goals) :
    ∀ index : Fin goals.length,
      (identity object).mapOpenWith holes (derivations.get index) =
        (derivations.get index).bind (OpenDerivationList.ofFn context holes) := by
  cases derivations with
  | nil => intro index; exact Fin.elim0 index
  | cons head tail =>
      intro index
      refine Fin.cases ?_ (fun tailIndex => ?_) index
      · exact identity_mapOpenWith object holes head
      · exact identity_mapOpenListWith object holes tail tailIndex

end

mutual

/-- Translating through a composite is translating through the earlier
embedding and then the later one, whenever the later embedding carries the
earlier holes to the composite's holes. -/
theorem comp_mapOpenWith {first middle last : Object}
    (earlier : JudgmentEmbedding first middle)
    (later : JudgmentEmbedding middle last)
    {context inner outer : List Pattern}
    (holes : (index : Fin context.length) →
      OpenDerivation last.definition outer
        (later.mapClaim (earlier.mapClaim (context.get index))))
    (earlierHoles : (index : Fin context.length) →
      OpenDerivation middle.definition inner
        (earlier.mapClaim (context.get index)))
    (laterHoles : (index : Fin inner.length) →
      OpenDerivation last.definition outer (later.mapClaim (inner.get index)))
    (agree : ∀ index,
      later.mapOpenWith laterHoles (earlierHoles index) = holes index)
    {goal : Pattern}
    (derivation : OpenDerivation first.definition context goal) :
    (comp earlier later).mapOpenWith holes derivation =
      later.mapOpenWith laterHoles
        (earlier.mapOpenWith earlierHoles derivation) := by
  cases derivation with
  | assumption index => exact (agree index).symm
  | byRule ruleInstance application children =>
      simp only [mapOpenWith]
      rw [bind_mapOpenWith, mapOpenWith_bind]
      congr 1
      funext index
      calc (compHoles earlier later _ index).bind
            ((comp earlier later).mapOpenListWith holes children)
          = mapPositions
              (Family := fun claim =>
                OpenDerivation last.definition outer (later.mapClaim claim))
              earlier.mapClaim _
              (fun index =>
                (mappedAssumptions last.definition
                    (comp earlier later).mapClaim _ index).bind
                  ((comp earlier later).mapOpenListWith holes children))
              index :=
            mapPositions_natural
              (Family := fun claim =>
                OpenDerivation last.definition
                  (_ : List Pattern) (later.mapClaim claim))
              (Other := fun claim =>
                OpenDerivation last.definition outer (later.mapClaim claim))
              (fun derivation => derivation.bind
                ((comp earlier later).mapOpenListWith holes children))
              earlier.mapClaim _ _ index
        _ = mapPositions
              (Family := fun claim =>
                OpenDerivation last.definition outer (later.mapClaim claim))
              earlier.mapClaim _
              (fun index => (comp earlier later).mapOpenWith holes
                (children.get index))
              index := by
            congr 1
            funext index
            exact mappedAssumptions_bind_mapOpenListWith (comp earlier later)
              holes children index
        _ = mapPositions
              (Family := fun claim =>
                OpenDerivation last.definition outer (later.mapClaim claim))
              earlier.mapClaim _
              (fun index => later.mapOpenWith laterHoles
                (earlier.mapOpenWith earlierHoles (children.get index)))
              index := by
            congr 1
            funext index
            exact comp_mapOpenListWith earlier later holes earlierHoles
              laterHoles agree children index
        _ = later.mapOpenWith laterHoles
              (mapPositions
                (Family := OpenDerivation middle.definition inner)
                earlier.mapClaim _
                (fun index => earlier.mapOpenWith earlierHoles
                  (children.get index))
                index) :=
            (mapPositions_natural
              (Family := OpenDerivation middle.definition inner)
              (Other := fun claim =>
                OpenDerivation last.definition outer (later.mapClaim claim))
              (fun derivation => later.mapOpenWith laterHoles derivation)
              earlier.mapClaim _ _ index).symm
        _ = later.mapOpenWith laterHoles
              ((earlier.mapOpenListWith earlierHoles children).get index) := by
            rw [get_mapOpenListWith]

/-- Pointwise composition law for the entries of an ordered vector. -/
theorem comp_mapOpenListWith {first middle last : Object}
    (earlier : JudgmentEmbedding first middle)
    (later : JudgmentEmbedding middle last)
    {context inner outer goals : List Pattern}
    (holes : (index : Fin context.length) →
      OpenDerivation last.definition outer
        (later.mapClaim (earlier.mapClaim (context.get index))))
    (earlierHoles : (index : Fin context.length) →
      OpenDerivation middle.definition inner
        (earlier.mapClaim (context.get index)))
    (laterHoles : (index : Fin inner.length) →
      OpenDerivation last.definition outer (later.mapClaim (inner.get index)))
    (agree : ∀ index,
      later.mapOpenWith laterHoles (earlierHoles index) = holes index)
    (derivations : OpenDerivationList first.definition context goals) :
    ∀ index : Fin goals.length,
      (comp earlier later).mapOpenWith holes (derivations.get index) =
        later.mapOpenWith laterHoles
          (earlier.mapOpenWith earlierHoles (derivations.get index)) := by
  cases derivations with
  | nil => intro index; exact Fin.elim0 index
  | cons head tail =>
      intro index
      refine Fin.cases ?_ (fun tailIndex => ?_) index
      · exact comp_mapOpenWith earlier later holes earlierHoles laterHoles
          agree head
      · exact comp_mapOpenListWith earlier later holes earlierHoles laterHoles
          agree tail tailIndex

end

mutual

/-- The embedding induced by an interpretation translates as the
interpretation does, then plugs the chosen holes. -/
theorem ofInterpretation_mapOpenWith {source target : Object}
    (interpretation : Interpretation source target)
    {context outer : List Pattern}
    (holes : (index : Fin context.length) →
      OpenDerivation target.definition outer (context.get index))
    {goal : Pattern}
    (derivation : OpenDerivation source.definition context goal) :
    (ofInterpretation interpretation).mapOpenWith holes derivation =
      (interpretation.mapOpen derivation).bind
        (OpenDerivationList.ofFn context holes) := by
  cases derivation with
  | assumption index =>
      exact (OpenDerivationList.get_ofFn holes index).symm
  | byRule ruleInstance application children =>
      simp only [mapOpenWith, Interpretation.mapOpen]
      rw [OpenDerivation.bind_assoc, OpenDerivation.bind_assoc]
      congr 1
      rw [OpenDerivationList.ofFn_bind,
        ← OpenDerivationList.ofFn_get
          ((interpretation.mapOpenList children).bind
            (OpenDerivationList.ofFn context holes))]
      congr 1
      funext index
      rw [OpenDerivationList.get_bind, Interpretation.mapOpenList_get,
        ← ofInterpretation_mapOpenListWith interpretation holes children index]
      exact mappedAssumptions_bind_mapOpenListWith
        (ofInterpretation interpretation) holes children index

/-- Pointwise interpretation law for the entries of an ordered vector. -/
theorem ofInterpretation_mapOpenListWith {source target : Object}
    (interpretation : Interpretation source target)
    {context outer goals : List Pattern}
    (holes : (index : Fin context.length) →
      OpenDerivation target.definition outer (context.get index))
    (derivations : OpenDerivationList source.definition context goals) :
    ∀ index : Fin goals.length,
      (ofInterpretation interpretation).mapOpenWith holes
          (derivations.get index) =
        (interpretation.mapOpen (derivations.get index)).bind
          (OpenDerivationList.ofFn context holes) := by
  cases derivations with
  | nil => intro index; exact Fin.elim0 index
  | cons head tail =>
      intro index
      refine Fin.cases ?_ (fun tailIndex => ?_) index
      · exact ofInterpretation_mapOpenWith interpretation holes head
      · exact ofInterpretation_mapOpenListWith interpretation holes tail
          tailIndex

end

/-- An interpretation's embedding translates an open derivation as the
interpretation does, read in the identity-mapped context. -/
theorem ofInterpretation_mapOpen {source target : Object}
    (interpretation : Interpretation source target)
    {context : List Pattern} {goal : Pattern}
    (derivation : OpenDerivation source.definition context goal) :
    (ofInterpretation interpretation).mapOpen derivation =
      (interpretation.mapOpen derivation).bind
        (OpenDerivationList.ofFn context
          (mappedAssumptions target.definition (fun claim => claim) context)) := by
  rw [mapOpen_eq_mapOpenWith]
  exact ofInterpretation_mapOpenWith interpretation _ derivation

/-! ## Closed derivations -/

/-- Translate a closed derivation and its conclusion. -/
def mapDerivation {source target : Object}
    (embedding : JudgmentEmbedding source target) {goal : Pattern}
    (derivation : Derivation source.definition goal) :
    Derivation target.definition (embedding.mapClaim goal) :=
  (embedding.mapOpen
    (OpenDerivation.ofClosed (context := []) derivation)).close

@[simp] theorem identity_mapDerivation (object : Object) {goal : Pattern}
    (derivation : Derivation object.definition goal) :
    (identity object).mapDerivation derivation = derivation := by
  unfold mapDerivation
  rw [mapOpen_eq_mapOpenWith, identity_mapOpenWith]
  exact (congrArg OpenDerivation.close
    (OpenDerivation.bind_assumptionEnvironment _)).trans
    (OpenDerivation.close_ofClosed derivation)

theorem comp_mapDerivation {first middle last : Object}
    (earlier : JudgmentEmbedding first middle)
    (later : JudgmentEmbedding middle last)
    {goal : Pattern} (derivation : Derivation first.definition goal) :
    (comp earlier later).mapDerivation derivation =
      later.mapDerivation (earlier.mapDerivation derivation) := by
  unfold mapDerivation
  rw [OpenDerivation.ofClosed_close, mapOpen_eq_mapOpenWith,
    mapOpen_eq_mapOpenWith, mapOpen_eq_mapOpenWith]
  exact congrArg OpenDerivation.close
    (comp_mapOpenWith earlier later _ _ _
      (by intro index; exact Fin.elim0 index) _)

/-- A common-judgment interpretation and its embedding translate every closed
derivation alike. -/
theorem ofInterpretation_mapDerivation {source target : Object}
    (interpretation : Interpretation source target) {goal : Pattern}
    (derivation : Derivation source.definition goal) :
    (ofInterpretation interpretation).mapDerivation derivation =
      interpretation.mapDerivation derivation := by
  unfold mapDerivation Interpretation.mapDerivation
  rw [ofInterpretation_mapOpen]
  exact congrArg OpenDerivation.close
    (OpenDerivation.bind_assumptionEnvironment _)

/-! ## The category of judgment embeddings -/

theorem ext {source target : Object}
    {first second : JudgmentEmbedding source target}
    (claims : first.mapClaim = second.mapClaim)
    (rules : ∀ (ruleInstance : RuleInstance) {premises : List Pattern}
      {conclusion : Pattern}
      (application :
        RuleApplication source.definition ruleInstance premises conclusion),
      HEq (first.onRule ruleInstance application)
        (second.onRule ruleInstance application)) :
    first = second := by
  cases first with
  | mk firstClaim firstInjective firstRule =>
      cases second with
      | mk secondClaim secondInjective secondRule =>
          cases claims
          congr
          funext ruleInstance premises conclusion application
          exact eq_of_heq (rules ruleInstance application)

theorem identity_comp {source target : Object}
    (embedding : JudgmentEmbedding source target) :
    comp (identity source) embedding = embedding := by
  refine ext rfl ?_
  intro ruleInstance premises conclusion application
  apply heq_of_eq
  rw [comp_onRule, identity_onRule]
  simp only [mapOpenWith]
  conv_rhs => rw [← OpenDerivation.bind_assumptionEnvironment
    (embedding.onRule ruleInstance application)]
  congr 1
  rw [← OpenDerivationList.ofFn_get
    (embedding.mapOpenListWith (compHoles (identity source) embedding premises)
      (OpenDerivationList.ofFn premises
        (mappedAssumptions source.definition (fun claim => claim) premises)))]
  unfold assumptionEnvironment
  congr 1
  funext index
  rw [get_mapOpenListWith]
  simp only [OpenDerivationList.get_ofFn, mapOpenWith_mappedAssumptions,
    compHoles, unmapPositions_mapPositions]
  exact congrFun
    (mapPositions_unmapPositions embedding.mapClaim premises _) index

theorem comp_identity {source target : Object}
    (embedding : JudgmentEmbedding source target) :
    comp embedding (identity target) = embedding := by
  refine ext rfl ?_
  intro ruleInstance premises conclusion application
  apply heq_of_eq
  rw [comp_onRule, identity_mapOpenWith]
  conv_rhs => rw [← OpenDerivation.bind_assumptionEnvironment
    (embedding.onRule ruleInstance application)]
  congr 1
  unfold assumptionEnvironment compHoles
  congr 1
  exact mapPositions_unmapPositions embedding.mapClaim premises _

theorem comp_assoc {first second third fourth : Object}
    (earlier : JudgmentEmbedding first second)
    (middle : JudgmentEmbedding second third)
    (later : JudgmentEmbedding third fourth) :
    comp (comp earlier middle) later = comp earlier (comp middle later) := by
  refine ext rfl ?_
  intro ruleInstance premises conclusion application
  apply heq_of_eq
  rw [comp_onRule, comp_onRule, comp_onRule]
  refine (comp_mapOpenWith middle later _ _ _ (fun index => ?_) _).symm
  refine (mapPositions_natural
      (Family := fun claim => OpenDerivation third.definition
        (premises.map fun claim => middle.mapClaim (earlier.mapClaim claim))
        (middle.mapClaim claim))
      (Other := fun claim => OpenDerivation fourth.definition
        (premises.map fun claim =>
          later.mapClaim (middle.mapClaim (earlier.mapClaim claim)))
        (later.mapClaim (middle.mapClaim claim)))
      (fun derivation =>
        later.mapOpenWith (compHoles (comp earlier middle) later premises)
          derivation)
      earlier.mapClaim premises
      (mappedAssumptions third.definition
        (fun claim => middle.mapClaim (earlier.mapClaim claim)) premises)
      index).trans ?_
  unfold compHoles
  congr 1
  funext index
  rw [mapOpenWith_mappedAssumptions]
  exact congrFun (unmapPositions_mapPositions _ premises _) index

/-- The embedding of the identity interpretation is the identity embedding. -/
theorem ofInterpretation_id (object : Object) :
    ofInterpretation (Interpretation.id object) = identity object := by
  refine ext rfl ?_
  intro ruleInstance premises conclusion application
  apply heq_of_eq
  rw [ofInterpretation_onRule, identity_onRule]
  simp only [Interpretation.id, OpenDerivation.bind,
    OpenDerivationList.assumptionEnvironment_bind]

/-- The embedding of a composite interpretation is the composite embedding. -/
theorem ofInterpretation_comp {first middle last : Object}
    (earlier : Interpretation first middle)
    (later : Interpretation middle last) :
    ofInterpretation (Interpretation.comp earlier later) =
      comp (ofInterpretation earlier) (ofInterpretation later) := by
  refine ext rfl ?_
  intro ruleInstance premises conclusion application
  apply heq_of_eq
  rw [ofInterpretation_onRule, comp_onRule, ofInterpretation_onRule,
    mapOpenWith_bind, ofInterpretation_mapOpenWith]
  simp only [Interpretation.comp]
  congr 1
  congr 1
  funext index
  rw [OpenDerivationList.get_ofFn, mapOpenWith_mappedAssumptions]
  simp only [compHoles, unmapPositions_mapPositions]

/-- Distinct interpretations induce distinct embeddings. -/
theorem ofInterpretation_injective {source target : Object} :
    Function.Injective
      (ofInterpretation : Interpretation source target →
        JudgmentEmbedding source target) := by
  intro first second equality
  apply Interpretation.ext
  intro ruleInstance premises conclusion application
  have templates :
      (ofInterpretation first).onRule ruleInstance application =
        (ofInterpretation second).onRule ruleInstance application := by
    have sameRule : ∀ (left right : JudgmentEmbedding source target),
        left = right →
          HEq (left.onRule ruleInstance application)
            (right.onRule ruleInstance application) := by
      intro left right same
      subst same
      rfl
    exact eq_of_heq (sameRule _ _ equality)
  rw [ofInterpretation_onRule, ofInterpretation_onRule] at templates
  have restored := congrArg (fun derivation =>
    derivation.bind (OpenDerivationList.ofFn (premises.map fun claim => claim)
      (mapPositions (Family := OpenDerivation target.definition premises)
        (fun claim => claim) premises (fun index => .assumption index))))
    templates
  simpa only [OpenDerivation.bind_assoc, ofFn_mappedAssumptions_bind_ofFn,
    OpenDerivation.bind_assumptionEnvironment] using restored

/-! ## Positive and negative structural facts -/

/-- Exact claim equality is both preserved and reflected by a judgment
embedding. -/
theorem mapClaim_eq_iff {source target : Object}
    (embedding : JudgmentEmbedding source target)
    (left right : Pattern) :
    embedding.mapClaim left = embedding.mapClaim right ↔ left = right := by
  constructor
  · intro equality
    exact embedding.mapClaim_injective equality
  · intro equality
    exact congrArg embedding.mapClaim equality

/-- A constant claim map cannot underlie an exact judgment embedding when the
source has two distinguishable judgments. -/
theorem no_constant_embedding {source target : Object}
    (embedding : JudgmentEmbedding source target)
    {left right : Pattern} (different : left ≠ right)
    (constant : embedding.mapClaim left = embedding.mapClaim right) : False :=
  different (embedding.mapClaim_injective constant)

end JudgmentEmbedding

/-- Validated definitions with judgment embeddings as arrows. -/
structure EmbeddingObject where
  object : Object

instance : Category EmbeddingObject where
  Hom source target := JudgmentEmbedding source.object target.object
  id object := JudgmentEmbedding.identity object.object
  comp earlier later := JudgmentEmbedding.comp earlier later
  id_comp embedding := JudgmentEmbedding.identity_comp embedding
  comp_id embedding := JudgmentEmbedding.comp_identity embedding
  assoc earlier middle later := JudgmentEmbedding.comp_assoc earlier middle later

/-- Common-judgment interpretations are the judgment embeddings whose claim map
is the identity. -/
def interpretationEmbedding : Object ⥤ EmbeddingObject where
  obj object := ⟨object⟩
  map interpretation := JudgmentEmbedding.ofInterpretation interpretation
  map_id object := JudgmentEmbedding.ofInterpretation_id object
  map_comp earlier later := JudgmentEmbedding.ofInterpretation_comp earlier later

instance : interpretationEmbedding.Faithful where
  map_injective equality := JudgmentEmbedding.ofInterpretation_injective equality

#print axioms JudgmentEmbedding.mapOpen_bind
#print axioms JudgmentEmbedding.mapOpenList_bind
#print axioms JudgmentEmbedding.mapClaim_eq_iff
#print axioms JudgmentEmbedding.no_constant_embedding
#print axioms JudgmentEmbedding.comp_mapDerivation
#print axioms JudgmentEmbedding.ofInterpretation_mapDerivation
#print axioms JudgmentEmbedding.comp_assoc
#print axioms interpretationEmbedding
#print axioms JudgmentEmbedding.ofInterpretation_injective
#print axioms JudgmentEmbedding.identity_comp
#print axioms JudgmentEmbedding.comp_identity
#print axioms JudgmentEmbedding.identity_mapDerivation

end Mettapedia.GSLT.LanguageDef.CertificateGSLT
