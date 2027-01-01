module

public import Mettapedia.GSLT.LanguageDef.RestrictionBlocks.ReplicationObjects
public import Mettapedia.GSLT.LanguageDef.RestrictionBlocks.ReplicationSimulation
public import Mettapedia.GSLT.LanguageDef.RestrictionBlocks.Erasure

/-!
# Erasing display names along a chain of the laws of replication

The replication analogue of `Erasure`. Typing and matching read no binder display name, so a chain of laws through
object terms between two terms without display names may pass through terms with display names: `0 = (νx) 0` is an
instance of `(νx) 0 = 0` read backwards.

- Each shape of a law of a calculus with replication keeps its shape with the binder display names erased
  (`LawShape.erase`), and a shape between typed object terms without display names is a chain through such terms
  (`shape_canonicalObjectChain`).
- So erasing the display names of every term on a chain through object terms gives a chain through object terms
  without display names (`objectChain_erase`): two terms without display names related through object terms are
  related through object terms without display names alone (`canonicalObjectChain_of_objectChain`).
- The canonical form with replication introduces no display name (`canonR_canonical`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.RestrictionBlocks

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.DerivedContexts (OneHoleContext)
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (engineBasePremises)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.WellSorted (isObjectPattern isObjectPatternList HasType FreeTypeContext
  lambda_canonical_iff multiLambda_canonical_iff)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (EquationInstance DerivedInstance equationContextStep_fill
  readsRaw_of_none declaredInstanceAt_of_applyEquationAt)
open Mettapedia.GSLT.LanguageDef.BagNormalForm (hasCanonicalBinderMetadataList_iff)

section Shapes

variable {block : ReplicationBlock}

theorem erase_replicate (process : Pattern) :
    (Pattern.apply block.replicate [process]).eraseBinderMetadata =
      .apply block.replicate [process.eraseBinderMetadata] := by
  simp [Pattern.eraseBinderMetadata]

/-- Erasing display names keeps a term that is no abstraction one that is no abstraction. -/
theorem erase_notLambda {pattern : Pattern} (notLambda : ∀ binder body, pattern ≠ .lambda binder body) :
    ∀ binder body, pattern.eraseBinderMetadata ≠ .lambda binder body := by
  intro binder body equal
  cases pattern with
  | lambda binder' body' => exact notLambda binder' body' rfl
  | _ => simp [Pattern.eraseBinderMetadata] at equal

/-- **Erasing display names keeps each shape of a law of replication.** -/
theorem LawShape.erase {source target : Pattern} (shape : LawShape block source target) :
    LawShape block source.eraseBinderMetadata target.eraseBinderMetadata := by
  cases shape with
  | restrictionNil binder =>
      simp only [erase_restriction, erase_inaction]
      exact .restrictionNil none
  | exchange outerBinder innerBinder body =>
      rw [erase_restriction, erase_restriction, erase_restriction, erase_restriction, eraseBinderMetadata_rename]
      exact .exchange none none _
  | @extrusion members selected inside binder body chosen =>
      rw [erase_bag, erase_restriction, erase_bag, List.map_cons, List.map_map]
      have inside' : selected < (members.map Pattern.eraseBinderMetadata).length := by simpa using inside
      have chosen' : (members.map Pattern.eraseBinderMetadata)[selected] =
          .apply block.restrict [.lambda none body.eraseBinderMetadata] := by
        rw [List.getElem_map, chosen, erase_restriction]
      have shape := LawShape.extrusion (block := block) inside' chosen'
      rw [map_eraseIdx, List.map_map] at shape
      have commute : Pattern.eraseBinderMetadata ∘ liftBVars 0 1 = liftBVars 0 1 ∘ Pattern.eraseBinderMetadata :=
        funext fun pattern => eraseBinderMetadata_liftBVars 0 1 pattern
      rw [commute]
      exact shape
  | @extrusionReverse binder members selected inside originals erased =>
      rw [erase_restriction, erase_bag, erase_bag, List.map_cons, erase_restriction]
      have inside' : selected < (members.map Pattern.eraseBinderMetadata).length := by simpa using inside
      have erased' : (members.map Pattern.eraseBinderMetadata).eraseIdx selected =
          (originals.map Pattern.eraseBinderMetadata).map (liftBVars 0 1) := by
        rw [map_eraseIdx, erased, List.map_map, List.map_map]
        exact List.map_congr_left fun original _ => eraseBinderMetadata_liftBVars 0 1 original
      have shape := LawShape.extrusionReverse (block := block) (binder := none) inside' erased'
      simpa only [List.getElem_map] using shape
  | @emptyUnit label listed binder =>
      rw [erase_emptyMultiset, erase_restriction, erase_inaction]
      exact .emptyUnit listed none
  | unfold process rest =>
      simp only [erase_bag, List.map_cons, List.map_nil, erase_replicate]
      exact .unfold _ rest
  | unfoldSwap process rest =>
      simp only [erase_bag, List.map_cons, List.map_nil, erase_replicate]
      exact .unfoldSwap _ rest
  | replicationNil =>
      simp only [erase_replicate, erase_inaction]
      exact .replicationNil
  | twice process =>
      simp only [erase_replicate]
      exact .twice _
  | par first second rest swapped =>
      cases swapped <;>
        simp only [erase_replicate, erase_bag, List.map_cons, List.map_nil, Bool.false_eq_true, ite_false,
          ite_true] <;>
        first
          | exact .par first.eraseBinderMetadata second.eraseBinderMetadata rest false
          | exact .par first.eraseBinderMetadata second.eraseBinderMetadata rest true
  | parReverse first second rest swapped =>
      cases swapped <;>
        simp only [erase_replicate, erase_bag, List.map_cons, List.map_nil, Bool.false_eq_true, ite_false,
          ite_true] <;>
        first
          | exact .parReverse first.eraseBinderMetadata second.eraseBinderMetadata rest false
          | exact .parReverse first.eraseBinderMetadata second.eraseBinderMetadata rest true
  | idempotent process rest =>
      simp only [erase_bag, List.map_cons, List.map_nil, erase_replicate]
      exact .idempotent _ rest
  | bagPerm permutation =>
      simp only [erase_bag]
      exact .bagPerm (permutation.map _)
  | flatten pre inner post =>
      simp only [erase_bag, List.map_append, List.map_cons]
      exact .flatten _ _ _
  | singleton notLambda =>
      simp only [erase_bag, List.map_cons, List.map_nil]
      exact .singleton (erase_notLambda notLambda)
  | unitElim pre post =>
      simp only [erase_bag, List.map_append, List.map_cons, erase_inaction]
      exact .unitElim _ _
  | emptyBag =>
      simp only [erase_bag, erase_inaction, List.map_nil]
      exact .emptyBag

end Shapes

/-! ## Chains through object terms without display names -/

/-- **A chain of laws through object terms of a type without display names.** -/
def CanonicalObjectChain (language : LanguageDef.Source) (free : FreeTypeContext) (bound : List TypeExpr) (type : TypeExpr) :
    Pattern → Pattern → Prop :=
  Relation.EqvGen fun first second =>
    (SortedStep language free bound type first second ∧ isObjectPattern first = true ∧
      isObjectPattern second = true) ∧
    first.hasCanonicalBinderMetadata = true ∧ second.hasCanonicalBinderMetadata = true

namespace CanonicalObjectChain

variable {language : LanguageDef.Source} {free : FreeTypeContext} {bound : List TypeExpr} {type : TypeExpr}

theorem toObjectChain {first second : Pattern}
    (chain : CanonicalObjectChain language free bound type first second) :
    ObjectChain language free bound type first second :=
  Relation.EqvGen.mono (fun _ _ step => step.1) _ _ chain

/-- **Both ends are without display names, or neither.** -/
theorem canonical_iff {first second : Pattern}
    (chain : CanonicalObjectChain language free bound type first second) :
    first.hasCanonicalBinderMetadata = true ↔ second.hasCanonicalBinderMetadata = true := by
  induction chain with
  | rel _ _ step => exact iff_of_true step.2.1 step.2.2
  | refl => exact Iff.rfl
  | symm _ _ _ same => exact same.symm
  | trans _ _ _ _ _ left right => exact left.trans right

theorem ofInstance {first second : Pattern}
    (witness : EquationInstance (engineBasePremises RelationEnv.empty) language first second)
    (firstTyped : HasType language free bound first type) (secondTyped : HasType language free bound second type)
    (firstObject : isObjectPattern first = true) (secondObject : isObjectPattern second = true)
    (firstCanonical : first.hasCanonicalBinderMetadata = true)
    (secondCanonical : second.hasCanonicalBinderMetadata = true) :
    CanonicalObjectChain language free bound type first second :=
  .rel _ _ ⟨⟨⟨.inContext .hole (.inl witness), firstTyped, secondTyped⟩, firstObject, secondObject⟩,
    firstCanonical, secondCanonical⟩

theorem ofDerived {first second : Pattern} (witness : DerivedInstance language first second)
    (firstTyped : HasType language free bound first type) (secondTyped : HasType language free bound second type)
    (firstObject : isObjectPattern first = true) (secondObject : isObjectPattern second = true)
    (firstCanonical : first.hasCanonicalBinderMetadata = true)
    (secondCanonical : second.hasCanonicalBinderMetadata = true) :
    CanonicalObjectChain language free bound type first second :=
  .rel _ _ ⟨⟨⟨.inContext .hole (.inr witness), firstTyped, secondTyped⟩, firstObject, secondObject⟩,
    firstCanonical, secondCanonical⟩

/-- **A context of the right type that keeps object terms object terms and adds no display name carries such a
chain.** -/
theorem fill {holeBound : List TypeExpr} {holeType : TypeExpr} (context : OneHoleContext)
    (rebuild : ∀ filling, HasType language free holeBound filling holeType →
      HasType language free bound (context.fill filling) type)
    (objects : ∀ filling, isObjectPattern filling = true → isObjectPattern (context.fill filling) = true)
    (canonicalFill : ∀ filling, filling.hasCanonicalBinderMetadata = true →
      (context.fill filling).hasCanonicalBinderMetadata = true)
    {first second : Pattern} (chain : CanonicalObjectChain language free holeBound holeType first second) :
    CanonicalObjectChain language free bound type (context.fill first) (context.fill second) := by
  induction chain with
  | rel _ _ step =>
      exact .rel _ _ ⟨⟨⟨equationContextStep_fill context step.1.1.step, rebuild _ step.1.1.firstTyped,
        rebuild _ step.1.1.secondTyped⟩, objects _ step.1.2.1, objects _ step.1.2.2⟩,
        canonicalFill _ step.2.1, canonicalFill _ step.2.2⟩
  | refl => exact .refl _
  | symm _ _ _ recurse => exact .symm _ _ recurse
  | trans _ _ _ _ _ left right => exact .trans _ _ _ left right

end CanonicalObjectChain

/-! ## A shape between object terms without display names is a chain through such terms -/

section Language

variable {language : LanguageDef.Source} {block : ReplicationBlock}

open Mettapedia.OSLF.MeTTaIL.Match (matchPattern matchArgs mergeBindings matchBag applyBindings)
open Mettapedia.GSLT.LanguageDef.BagNormalForm (elementsHaveType_iff)

section Signature

variable [replication : ReplicationSignature language block]

include replication in
/-- **A shape between typed object terms of a base sort without display names is a chain through such terms**: one
instance of a law, or a reordering and an instance. Without display names, no relabelling step is needed. -/
theorem shape_canonicalObjectChain_base {free : FreeTypeContext} {bound : List TypeExpr} {sort : String}
    {source target : Pattern} (shape : LawShape block source target)
    (sourceTyped : HasType language free bound source (.base sort))
    (targetTyped : HasType language free bound target (.base sort))
    (sourceObject : isObjectPattern source = true) (targetObject : isObjectPattern target = true)
    (sourceCanonical : source.hasCanonicalBinderMetadata = true)
    (targetCanonical : target.hasCanonicalBinderMetadata = true) :
    CanonicalObjectChain language free bound (.base sort) source target := by
  have signature := replication.toBlockSignature
  cases shape with
  | restrictionNil binder =>
      exact .ofInstance ⟨0, .forward (initialBindings := []) (finalBindings := []) signature.nil_mem
        (readsRaw_of_none rfl) (by simp [restrictionNilOf, matchPattern, matchArgs, mergeBindings]) (.nil _)
        (by simp [restrictionNilOf, applyBindings]) (nil_keepsPlace _)⟩ sourceTyped targetTyped sourceObject
        targetObject sourceCanonical targetCanonical
  | exchange outerBinder innerBinder body =>
      obtain ⟨outerBody, -⟩ := signature.restriction_typed sourceTyped
      obtain ⟨bodyTyped, -⟩ := signature.restriction_typed outerBody
      obtain ⟨swappedOuter, -⟩ := signature.restriction_typed targetTyped
      obtain ⟨swappedTyped, -⟩ := signature.restriction_typed swappedOuter
      have wellScoped : body.isWellScopedAt (2 + bound.length) = true := by
        have := bodyTyped.isWellScopedAt
        simp only [List.length_cons] at this
        rwa [show 2 + bound.length = bound.length + 1 + 1 by omega]
      have swappedScoped : (rename swapInner body).isWellScopedAt (2 + bound.length) = true := by
        have := swappedTyped.isWellScopedAt
        simp only [List.length_cons] at this
        rwa [show 2 + bound.length = bound.length + 1 + 1 by omega]
      exact .ofInstance ⟨0, .declared (orientation := .forward) (ambient := bound.length) signature.exchange_mem rfl
        (declaredInstanceAt_of_applyEquationAt
          (exchange_instance wellScoped swappedScoped outerBinder innerBinder))⟩
        sourceTyped targetTyped sourceObject targetObject sourceCanonical targetCanonical
  | @extrusion members selected inside binder body chosen =>
      obtain ⟨-, -, membersTyped⟩ := signature.bag_members sourceTyped
      have chosenTyped := elementsHaveType_iff.mp membersTyped _ (List.getElem_mem inside)
      rw [chosen] at chosenTyped
      obtain ⟨bodyTyped, -⟩ := signature.restriction_typed chosenTyped
      have bodyScoped : body.isWellScopedAt (1 + bound.length) = true := by
        simpa [Nat.add_comm] using bodyTyped.isWellScopedAt
      have membersScoped := sourceTyped.isWellScopedAt
      have othersScoped : (Pattern.collection .hashBag (members.eraseIdx selected) none).isWellScopedAt
          bound.length = true := by
        simp only [Pattern.isWellScopedAt,
          Mettapedia.OSLF.MeTTaIL.ScopedPattern.isWellScopedListAt_eq_true_iff] at membersScoped ⊢
        exact fun member inside' => membersScoped member (List.mem_of_mem_eraseIdx inside')
      exact .ofInstance ⟨0, .declared (orientation := .forward) (ambient := bound.length) signature.extrusion_mem rfl
        (declaredInstanceAt_of_applyEquationAt
          (extrusion_instance_at inside chosen bodyScoped othersScoped membersScoped))⟩
        sourceTyped targetTyped sourceObject targetObject sourceCanonical targetCanonical
  | @extrusionReverse binder members selected inside originals erased =>
      obtain rfl := binder_none_of_canonical (block := block.toBlock) sourceCanonical
      have membersCanonical := restriction_canonical (block := block.toBlock) sourceCanonical
      obtain ⟨bagTyped, -⟩ := signature.restriction_typed sourceTyped
      obtain ⟨-, -, membersTyped⟩ := signature.bag_members bagTyped
      have permutation := perm_getElem_eraseIdx members selected inside
      rw [erased] at permutation
      have middleMembers : ∀ member ∈ members[selected] :: originals.map (liftBVars 0 1),
          HasType language free (.base block.name :: bound) member (.base block.proc) := fun member inside' =>
        elementsHaveType_iff.mp membersTyped member (permutation.symm.subset inside')
      have middleBag := signature.bag_typed (rest := none) (elementsHaveType_iff.mpr middleMembers)
      have middleTyped := signature.restrict_typed (binder := none) middleBag
      obtain ⟨-, sortIs⟩ := signature.restriction_typed sourceTyped
      cases sortIs
      have bagObject : isObjectPattern (.collection .hashBag members none) = true := by
        simpa [isObjectPattern, isObjectPatternList] using sourceObject
      have middleBagObject : isObjectPattern
          (.collection .hashBag (members[selected] :: originals.map (liftBVars 0 1)) none) = true := by
        simp only [isObjectPattern, Bool.and_eq_true, Option.isNone_none, true_and] at bagObject ⊢
        rw [Mettapedia.GSLT.LanguageDef.BagNormalForm.isObjectPatternList_iff] at bagObject ⊢
        exact fun member inside' => bagObject member (permutation.symm.subset inside')
      have middleObject : isObjectPattern (.apply block.restrict [.lambda none
          (.collection .hashBag (members[selected] :: originals.map (liftBVars 0 1)) none)]) = true := by
        simpa [isObjectPattern, isObjectPatternList] using middleBagObject
      have middleBagCanonical : (Pattern.collection .hashBag (members[selected] :: originals.map (liftBVars 0 1))
          none).hasCanonicalBinderMetadata = true := by
        simp only [Pattern.hasCanonicalBinderMetadata, hasCanonicalBinderMetadataList_iff]
        exact fun member inside' => canonical_member membersCanonical (permutation.symm.subset inside')
      have middleCanonical : (Pattern.apply block.restrict [.lambda none
          (.collection .hashBag (members[selected] :: originals.map (liftBVars 0 1)) none)]).hasCanonicalBinderMetadata =
            true := by
        simpa [Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList] using middleBagCanonical
      -- reorder inside the restriction
      have reordered : CanonicalObjectChain language free bound (.base block.proc) (.apply block.restrict [.lambda none
          (.collection .hashBag members none)]) (.apply block.restrict [.lambda none
            (.collection .hashBag (members[selected] :: originals.map (liftBVars 0 1)) none)]) := by
        have inside' := CanonicalObjectChain.ofDerived (language := language) (free := free)
          (bound := .base block.name :: bound) (type := .base block.proc)
          (Mettapedia.GSLT.LanguageDef.EquationSemantics.DerivedInstance.bagPerm_of_sorted ⟨free, _, bagTyped⟩
            permutation) bagTyped middleBag bagObject middleBagObject membersCanonical middleBagCanonical
        have filled := CanonicalObjectChain.fill (bound := bound) (type := .base block.proc)
          (.apply block.restrict [] (.lambda none .hole) []) (fun _ typed => signature.restrict_typed typed)
          (fun _ object => by simpa [OneHoleContext.fill, isObjectPattern, isObjectPatternList] using object)
          (fun _ canonical => by
            simpa [OneHoleContext.fill, Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList]
              using canonical) inside'
        simpa [OneHoleContext.fill] using filled
      -- the extrusion, read backward
      have selectedRestricted := elementsHaveType_iff.mp (signature.bag_members targetTyped).2.2 _ List.mem_cons_self
      obtain ⟨selectedBody, -⟩ := signature.restriction_typed selectedRestricted
      have selectedScoped : members[selected].isWellScopedAt (1 + bound.length) = true := by
        simpa [Nat.add_comm] using selectedBody.isWellScopedAt
      have originalsScoped : (Pattern.collection .hashBag originals none).isWellScopedAt bound.length = true := by
        have targetScoped := targetTyped.isWellScopedAt
        simp only [Pattern.isWellScopedAt,
          Mettapedia.OSLF.MeTTaIL.ScopedPattern.isWellScopedListAt_eq_true_iff] at targetScoped ⊢
        exact fun member inside' => targetScoped member (List.mem_cons_of_mem _ inside')
      have extruded := CanonicalObjectChain.ofInstance (language := language) (free := free) (bound := bound)
        (type := .base block.proc)
        ⟨0, .declared (orientation := .forward) (ambient := bound.length) signature.extrusion_mem rfl
          (declaredInstanceAt_of_applyEquationAt (extrusion_instance selectedScoped originalsScoped))⟩
        targetTyped middleTyped targetObject middleObject targetCanonical middleCanonical
      exact .trans _ _ _ reordered (.symm _ _ extruded)
  | @emptyUnit label listed binder =>
      obtain rfl := binder_none_of_canonical (block := block.toBlock) targetCanonical
      exact .ofInstance ⟨0, .declared (orientation := .forward) (ambient := bound.length)
        (signature.emptyUnit_mem listed) rfl (declaredInstanceAt_of_applyEquationAt emptyUnit_instance)⟩
        sourceTyped targetTyped sourceObject targetObject sourceCanonical targetCanonical
  | unfold process rest =>
      cases collection_tail_none sourceObject
      exact .symm _ _ (CanonicalObjectChain.ofInstance ⟨0, .forward (initialBindings := [("P", process)])
        (finalBindings := [("P", process)]) (ReplicationSignature.unfold_mem (block := block)) (readsRaw_of_none rfl)
        (by simp [replicationUnfoldOf, matchPattern, matchArgs, mergeBindings]) (.nil _)
        (by simp [replicationUnfoldOf, applyBindings])
        (replicationLaws_keepPlace block _ (by simp [replicationLaws]))⟩ targetTyped sourceTyped targetObject
        sourceObject targetCanonical sourceCanonical)
  | unfoldSwap process rest =>
      cases collection_tail_none sourceObject
      obtain ⟨-, sortIs, membersTyped⟩ := signature.bag_members sourceTyped
      subst sortIs
      have swapped : [Pattern.apply block.replicate [process], process].Perm [process, .apply block.replicate [process]] :=
        List.Perm.swap _ _ []
      have middleTyped := signature.bag_typed (rest := none) (elementsHaveType_iff.mpr fun member inside' =>
        elementsHaveType_iff.mp membersTyped member (swapped.symm.subset inside'))
      have middleObject : isObjectPattern (.collection .hashBag [process, .apply block.replicate [process]] none) =
          true := by
        simp only [isObjectPattern, isObjectPatternList, Bool.and_true, Bool.and_eq_true] at sourceObject ⊢
        exact ⟨sourceObject.1, sourceObject.2.2, sourceObject.2.1⟩
      have middleCanonical : (Pattern.collection .hashBag [process, .apply block.replicate [process]]
          none).hasCanonicalBinderMetadata = true := by
        simpa [Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList] using sourceCanonical
      have reordered := CanonicalObjectChain.ofDerived (language := language) (free := free) (bound := bound)
        (Mettapedia.GSLT.LanguageDef.EquationSemantics.DerivedInstance.bagPerm_of_sorted ⟨free, bound, sourceTyped⟩
          swapped) sourceTyped middleTyped sourceObject middleObject sourceCanonical middleCanonical
      exact .trans _ _ _ reordered (.symm _ _ (CanonicalObjectChain.ofInstance ⟨0,
        .forward (initialBindings := [("P", process)])
        (finalBindings := [("P", process)]) (ReplicationSignature.unfold_mem (block := block)) (readsRaw_of_none rfl)
        (by simp [replicationUnfoldOf, matchPattern, matchArgs, mergeBindings]) (.nil _)
        (by simp [replicationUnfoldOf, applyBindings])
        (replicationLaws_keepPlace block _ (by simp [replicationLaws]))⟩ targetTyped middleTyped targetObject
        middleObject targetCanonical middleCanonical))
  | replicationNil =>
      exact .ofInstance ⟨0, .forward (initialBindings := []) (finalBindings := [])
        (ReplicationSignature.nil_mem (block := block)) (readsRaw_of_none rfl)
        (by simp [replicationNilOf, matchPattern, matchArgs, mergeBindings]) (.nil _)
        (by simp [replicationNilOf, applyBindings])
        (replicationLaws_keepPlace block _ (by simp [replicationLaws]))⟩ sourceTyped targetTyped sourceObject
        targetObject sourceCanonical targetCanonical
  | twice process =>
      exact .ofInstance ⟨0, .forward (initialBindings := [("P", process)]) (finalBindings := [("P", process)])
        (ReplicationSignature.twice_mem (block := block)) (readsRaw_of_none rfl)
        (by simp [replicationTwiceOf, matchPattern, matchArgs, mergeBindings]) (.nil _)
        (by simp [replicationTwiceOf, applyBindings])
        (replicationLaws_keepPlace block _ (by simp [replicationLaws]))⟩ sourceTyped targetTyped sourceObject
        targetObject sourceCanonical targetCanonical
  | par first second rest swapped =>
      have tailNone : rest = none := by
        simp only [isObjectPattern, isObjectPatternList, Bool.and_true, Bool.and_eq_true] at sourceObject
        exact Option.isNone_iff_eq_none.mp sourceObject.1
      subst tailNone
      cases swapped <;>
      exact .ofInstance ⟨0, .forward (initialBindings := [("Q", second), ("P", first)])
        (finalBindings := [("Q", second), ("P", first)]) (ReplicationSignature.par_mem (block := block))
        (readsRaw_of_none rfl)
        (by simp [replicationParOf, matchPattern, matchArgs, mergeBindings, matchBag]) (.nil _)
        (by simp [replicationParOf, applyBindings])
        (replicationLaws_keepPlace block _ (by simp [replicationLaws]))⟩ sourceTyped targetTyped sourceObject
        targetObject sourceCanonical targetCanonical
  | parReverse first second rest swapped =>
      cases collection_tail_none sourceObject
      cases swapped <;>
      exact .ofInstance ⟨0, .reverse (initialBindings := [("Q", second), ("P", first)])
        (finalBindings := [("Q", second), ("P", first)]) (ReplicationSignature.par_mem (block := block))
        (readsRaw_of_none rfl)
        (by simp [replicationParOf, matchPattern, matchArgs, mergeBindings, matchBag]) (.nil _)
        (by simp [replicationParOf, applyBindings])
        (replicationLaws_keepPlace block _ (by simp [replicationLaws]))⟩ sourceTyped targetTyped sourceObject
        targetObject sourceCanonical targetCanonical
  | idempotent process rest =>
      cases collection_tail_none sourceObject
      exact .ofInstance ⟨0, .forward (initialBindings := [("P", process)]) (finalBindings := [("P", process)])
        (ReplicationSignature.idempotent_mem (block := block)) (readsRaw_of_none rfl)
        (by simp [replicationIdempotentOf, matchPattern, matchArgs, mergeBindings, matchBag]) (.nil _)
        (by simp [replicationIdempotentOf, applyBindings])
        (replicationLaws_keepPlace block _ (by simp [replicationLaws]))⟩ sourceTyped targetTyped sourceObject
        targetObject sourceCanonical targetCanonical
  | bagPerm permutation =>
      exact .ofDerived (Mettapedia.GSLT.LanguageDef.EquationSemantics.DerivedInstance.bagPerm_of_sorted
        ⟨free, bound, sourceTyped⟩ permutation) sourceTyped targetTyped sourceObject targetObject sourceCanonical
        targetCanonical
  | flatten pre inner post =>
      obtain ⟨-, sortIs, -⟩ := signature.bag_members sourceTyped
      subst sortIs
      exact .ofDerived (signature.flatten sourceTyped) sourceTyped targetTyped sourceObject targetObject
        sourceCanonical targetCanonical
  | singleton notLambda =>
      obtain ⟨-, sortIs, membersTyped⟩ := signature.bag_members sourceTyped
      subst sortIs
      exact .ofDerived (signature.singleton (elementsHaveType_iff.mp membersTyped _ List.mem_cons_self))
        sourceTyped targetTyped sourceObject targetObject sourceCanonical targetCanonical
  | unitElim pre post =>
      obtain ⟨-, sortIs, -⟩ := signature.bag_members sourceTyped
      subst sortIs
      exact .ofDerived (signature.unitElim sourceTyped) sourceTyped targetTyped sourceObject targetObject
        sourceCanonical targetCanonical
  | emptyBag =>
      exact .ofDerived signature.emptyUnit sourceTyped targetTyped sourceObject targetObject sourceCanonical
        targetCanonical

include replication in
/-- **At the argument of a named multiset only a reordering of the bag stands**, between terms without display names
as between any. -/
theorem shape_canonicalObjectChain_multiset {free : FreeTypeContext} {bound : List TypeExpr}
    (context : BaseContext free bound) {type : TypeExpr} (multiset : MultisetType language block.toBlock type)
    {source target : Pattern} (shape : LawShape block source target)
    (sourceTyped : HasType language free bound source type) (targetTyped : HasType language free bound target type)
    (sourceObject : isObjectPattern source = true) (targetObject : isObjectPattern target = true)
    (sourceCanonical : source.hasCanonicalBinderMetadata = true)
    (targetCanonical : target.hasCanonicalBinderMetadata = true) :
    CanonicalObjectChain language free bound type source target := by
  have signature := replication.toBlockSignature
  obtain ⟨sort, other, rfl, rule, member, parameter, parameterMember, occurs⟩ := multiset
  have membersTyped : ∀ {elements : List Pattern},
      HasType language free bound (.collection .hashBag elements none) (.collection .hashBag (.base sort)) →
      ∀ element ∈ elements, HasType language free bound element (.base sort) := by
    intro elements typed element inside
    rcases Mettapedia.GSLT.LanguageDef.WellSorted.hasType_collection_inversion typed with
      ⟨elementType, typeIs, elementsTyped⟩ | ⟨_, _, _, _, _, typeIs, _⟩
    · simp only [TypeExpr.collection.injEq, true_and] at typeIs
      subst typeIs
      exact elementsHaveType_iff.mp elementsTyped element inside
    · cases typeIs
  have notProcess : ∀ {label : String} {arguments : List Pattern},
      HasType language free bound (.apply label arguments) (.base sort) →
      (label = block.restrict ∨ label = block.unit) → False := by
    intro label arguments typed isBlock
    obtain ⟨rule', member', labelIs, -, typeIs, -⟩ :=
      Mettapedia.GSLT.LanguageDef.WellSorted.hasType_apply_inversion typed
    simp only [TypeExpr.base.injEq] at typeIs
    rcases isBlock with rfl | rfl
    · exact other (typeIs.trans (signature.restrictShape rule' member' labelIs.symm).1)
    · exact other (typeIs.trans (signature.unitShape rule' member' labelIs.symm))
  cases shape with
  | restrictionNil => exact (apply_not_collection sourceTyped).elim
  | exchange => exact (apply_not_collection sourceTyped).elim
  | @extrusion members selected inside binder body chosen =>
      have selectedTyped := membersTyped sourceTyped _ (List.getElem_mem inside)
      rw [chosen] at selectedTyped
      exact (notProcess selectedTyped (.inl rfl)).elim
  | extrusionReverse => exact (apply_not_collection sourceTyped).elim
  | emptyUnit => exact (apply_not_collection sourceTyped).elim
  | unfold => exact (apply_not_collection targetTyped).elim
  | unfoldSwap => exact (apply_not_collection targetTyped).elim
  | replicationNil => exact (apply_not_collection sourceTyped).elim
  | twice => exact (apply_not_collection sourceTyped).elim
  | par => exact (apply_not_collection sourceTyped).elim
  | parReverse => exact (apply_not_collection targetTyped).elim
  | idempotent => exact (apply_not_collection targetTyped).elim
  | bagPerm permutation =>
      exact .ofDerived (.bagPerm member ⟨parameter, parameterMember, .base sort, occurs, free, bound, sourceTyped⟩
        permutation) sourceTyped targetTyped sourceObject targetObject sourceCanonical targetCanonical
  | flatten pre inner post =>
      have innerTyped := membersTyped sourceTyped (.collection .hashBag inner none) (by simp)
      exact absurd (signature.bag_members innerTyped).2.1 other
  | singleton notLambda =>
      obtain ⟨kind', elements, rest, rfl⟩ := collection_of_typed context targetTyped targetObject
      have elementTyped := membersTyped sourceTyped _ (List.mem_singleton_self _)
      exact absurd (signature.bag_members elementTyped).2.1 other
  | unitElim pre post =>
      have unitTyped := membersTyped sourceTyped (.apply block.unit []) (by simp)
      exact (notProcess unitTyped (.inr rfl)).elim
  | emptyBag => exact (apply_not_collection targetTyped).elim

include replication in
/-- **A shape between typed object terms without display names at a hole is a chain through such terms.** -/
theorem shape_canonicalObjectChain {free : FreeTypeContext} {bound : List TypeExpr} (context : BaseContext free bound)
    {type : TypeExpr} (hole : HoleType language block.toBlock type) {source target : Pattern}
    (shape : LawShape block source target) (sourceTyped : HasType language free bound source type)
    (targetTyped : HasType language free bound target type) (sourceObject : isObjectPattern source = true)
    (targetObject : isObjectPattern target = true) (sourceCanonical : source.hasCanonicalBinderMetadata = true)
    (targetCanonical : target.hasCanonicalBinderMetadata = true) :
    CanonicalObjectChain language free bound type source target := by
  rcases hole with ⟨sort, rfl⟩ | multiset
  · exact shape_canonicalObjectChain_base shape sourceTyped targetTyped sourceObject targetObject sourceCanonical
      targetCanonical
  · exact shape_canonicalObjectChain_multiset context multiset shape sourceTyped targetTyped sourceObject targetObject
      sourceCanonical targetCanonical

end Signature

/-! ## Erasing display names along a chain through object terms -/

variable [laws : ReplicationLanguage language block]

include laws in
/-- **Erasing display names along a chain through object terms**: a chain through object terms of a base sort erases
to a chain through object terms without display names. Each step is a law's shape in a context; with the names erased
it is the erased shape in the erased context, which adds no display name. -/
theorem objectChain_erase {free : FreeTypeContext} {bound : List TypeExpr} (context : BaseContext free bound)
    {sort : String} {first second : Pattern} (chain : ObjectChain language free bound (.base sort) first second) :
    CanonicalObjectChain language free bound (.base sort) first.eraseBinderMetadata second.eraseBinderMetadata := by
  induction chain with
  | rel _ _ step =>
      obtain ⟨⟨stepped, firstTyped, secondTyped⟩, firstObject, secondObject⟩ := step
      cases stepped with
      | @inContext stepContext redex contractum generator =>
          have shape := (lawShapes (block := block)).generator generator
          have firstErased := firstTyped.eraseBinderMetadata
          have secondErased := secondTyped.eraseBinderMetadata
          have firstErasedObject : isObjectPattern (stepContext.fill redex).eraseBinderMetadata = true := by
            rw [isObject_eraseBinderMetadata]; exact firstObject
          have secondErasedObject : isObjectPattern (stepContext.fill contractum).eraseBinderMetadata = true := by
            rw [isObject_eraseBinderMetadata]; exact secondObject
          rw [OneHoleContext.eraseBinderMetadata_fill] at firstErased secondErased firstErasedObject secondErasedObject
          rw [OneHoleContext.eraseBinderMetadata_fill, OneHoleContext.eraseBinderMetadata_fill]
          have oneNotLambda : (∀ binder body, redex.eraseBinderMetadata ≠ .lambda binder body) ∨
              ∀ binder body, contractum.eraseBinderMetadata ≠ .lambda binder body := by
            rcases shape with shape | shape
            · exact .inl (erase_notLambda (shape.keeps_of (language := language)).sourceNotLambda)
            · exact .inr (erase_notLambda (shape.keeps_of (language := language)).sourceNotLambda)
          obtain ⟨holeBound, holeType, holeContext, holeKind, redexTyped, contractumTyped, rebuild⟩ :
              ∃ holeBound holeType, BaseContext free holeBound ∧ HoleType language block.toBlock holeType ∧
                HasType language free holeBound redex.eraseBinderMetadata holeType ∧
                HasType language free holeBound contractum.eraseBinderMetadata holeType ∧
                ∀ replacement, HasType language free holeBound replacement holeType →
                  HasType language free bound (stepContext.eraseBinderMetadata.fill replacement) (.base sort) := by
            rcases oneNotLambda with notLambda | notLambda
            · exact fill_typed_pair (block := block.toBlock) _ context firstErased secondErased (.inl ⟨sort, rfl⟩)
                firstErasedObject secondErasedObject notLambda
            · obtain ⟨holeBound, holeType, holeContext, holeKind, contractumTyped, redexTyped, rebuild⟩ :=
                fill_typed_pair (block := block.toBlock) _ context secondErased firstErased (.inl ⟨sort, rfl⟩)
                  secondErasedObject firstErasedObject notLambda
              exact ⟨holeBound, holeType, holeContext, holeKind, redexTyped, contractumTyped, rebuild⟩
          have redexObject := isObject_of_fill _ firstErasedObject
          have contractumObject := isObject_of_fill _ secondErasedObject
          have objects : ∀ filling, isObjectPattern filling = true →
              isObjectPattern (stepContext.eraseBinderMetadata.fill filling) = true := fun filling object => by
            rw [isObject_fill_congr (object.trans redexObject.symm) stepContext.eraseBinderMetadata]
            exact firstErasedObject
          have canonicalFill := fun (filling : Pattern) (canonical : filling.hasCanonicalBinderMetadata = true) =>
            OneHoleContext.eraseBinderMetadata_fill_canonical stepContext canonical
          have redexCanonical := Pattern.eraseBinderMetadata_hasCanonicalBinderMetadata redex
          have contractumCanonical := Pattern.eraseBinderMetadata_hasCanonicalBinderMetadata contractum
          rcases shape with shape | shape
          · exact CanonicalObjectChain.fill _ rebuild objects canonicalFill
              (shape_canonicalObjectChain holeContext holeKind shape.erase redexTyped contractumTyped redexObject
                contractumObject redexCanonical contractumCanonical)
          · exact CanonicalObjectChain.fill _ rebuild objects canonicalFill
              (.symm _ _ (shape_canonicalObjectChain holeContext holeKind shape.erase contractumTyped redexTyped
                contractumObject redexObject contractumCanonical redexCanonical))
  | refl => exact .refl _
  | symm _ _ _ recurse => exact .symm _ _ recurse
  | trans _ _ _ _ _ left right => exact .trans _ _ _ left right

include laws in
/-- **Two terms without display names related by a chain through object terms of a base sort are related through
object terms without display names alone.** -/
theorem canonicalObjectChain_of_objectChain {free : FreeTypeContext} {bound : List TypeExpr}
    (context : BaseContext free bound) {sort : String} {first second : Pattern}
    (firstCanonical : first.hasCanonicalBinderMetadata = true)
    (secondCanonical : second.hasCanonicalBinderMetadata = true)
    (chain : ObjectChain language free bound (.base sort) first second) :
    CanonicalObjectChain language free bound (.base sort) first second := by
  have erased := objectChain_erase (block := block) context chain
  rwa [Pattern.eraseBinderMetadata_eq_self_of_canonical firstCanonical,
    Pattern.eraseBinderMetadata_eq_self_of_canonical secondCanonical] at erased

end Language

/-! ## The canonical form with replication introduces no display name -/

section Canonical

variable {block : ReplicationBlock}

theorem canonical_atom {component : Pattern} (canonical : component.hasCanonicalBinderMetadata = true) :
    ∀ other ∈ (Prenex.atom component).components, other.hasCanonicalBinderMetadata = true := by
  intro other member
  simp only [Prenex.atom, List.mem_singleton] at member
  subst member
  exact canonical

/-- **Canonical forms within a fuel introduce no display name**: reading a component again, normalizing a block and
reading a multiset again. -/
theorem canonical_canonicalWith : ∀ fuel : Nat,
    (∀ component : Pattern, component.hasCanonicalBinderMetadata = true →
      (recanonWith block fuel component).hasCanonicalBinderMetadata = true) ∧
    (∀ form : Prenex, (∀ component ∈ form.components, component.hasCanonicalBinderMetadata = true) →
      ∀ component ∈ (normalizeWith block fuel form).components, component.hasCanonicalBinderMetadata = true) ∧
    (∀ argument : Pattern, argument.hasCanonicalBinderMetadata = true →
      (recanonMultisetWith block fuel argument).hasCanonicalBinderMetadata = true)
  | 0 => ⟨fun _ canonical => by simpa [recanonWith] using canonical,
      fun _ canonicals => by simpa [normalizeWith] using canonicals,
      fun _ canonical => by simpa [recanonMultisetWith] using canonical⟩
  | fuel + 1 => by
      obtain ⟨recanonCanonical, normalCanonical, multisetCanonical⟩ := canonical_canonicalWith fuel
      have blockCanonical : ∀ pattern : Pattern, pattern.hasCanonicalBinderMetadata = true →
          (Prenex.toPattern block.toBlock (normalizeWith block fuel
            (decompose block.toBlock pattern))).hasCanonicalBinderMetadata = true := fun pattern canonical =>
        toPattern_canonical (normalCanonical _ (decompose_canonical (block := block.toBlock) pattern canonical))
      refine ⟨fun component canonical => ?_, fun form canonicals => ?_, fun argument canonical => ?_⟩
      · cases component with
        | apply constructor arguments =>
            have argumentsCanonical : ∀ argument ∈ arguments, argument.hasCanonicalBinderMetadata = true := by
              simpa only [Pattern.hasCanonicalBinderMetadata, hasCanonicalBinderMetadataList_iff] using canonical
            simp only [recanonWith]
            split_ifs with isRestrict isMultiset
            · exact canonical
            · simp only [Pattern.hasCanonicalBinderMetadata, hasCanonicalBinderMetadataList_iff, List.mem_map]
              rintro _ ⟨argument, member, rfl⟩
              exact multisetCanonical argument (argumentsCanonical argument member)
            · simp only [Pattern.hasCanonicalBinderMetadata, hasCanonicalBinderMetadataList_iff, List.mem_map]
              rintro _ ⟨argument, member, rfl⟩
              have argumentCanonical := argumentsCanonical argument member
              cases argument with
              | lambda binder body =>
                  rw [lambda_canonical_iff] at argumentCanonical
                  obtain ⟨rfl, bodyCanonical⟩ := argumentCanonical
                  simp [canonArgument, Pattern.hasCanonicalBinderMetadata, blockCanonical body bodyCanonical]
              | bvar => simpa [canonArgument] using argumentCanonical
              | fvar => simpa [canonArgument] using argumentCanonical
              | subst => simpa [canonArgument] using argumentCanonical
              | apply => exact blockCanonical _ argumentCanonical
              | multiLambda => exact blockCanonical _ argumentCanonical
              | collection => exact blockCanonical _ argumentCanonical
        | lambda binder body =>
            rw [lambda_canonical_iff] at canonical
            obtain ⟨rfl, bodyCanonical⟩ := canonical
            simp [recanonWith, Pattern.hasCanonicalBinderMetadata, blockCanonical body bodyCanonical]
        | multiLambda arity binders body =>
            rw [multiLambda_canonical_iff] at canonical
            obtain ⟨rfl, bodyCanonical⟩ := canonical
            simp [recanonWith, Pattern.hasCanonicalBinderMetadata, blockCanonical body bodyCanonical]
        | collection kind elements rest =>
            simp only [recanonWith, Pattern.hasCanonicalBinderMetadata, hasCanonicalBinderMetadataList_iff,
              List.mem_map]
            rintro _ ⟨element, member, rfl⟩
            exact blockCanonical element (canonical_member canonical member)
        | bvar => simpa [recanonWith] using canonical
        | fvar => simpa [recanonWith] using canonical
        | subst => simpa [recanonWith] using canonical
      · intro component member
        simp only [normalizeWith] at member
        set absorbed := absorb block (fun pattern =>
          Prenex.toPattern block.toBlock (normalizeWith block fuel (decompose block.toBlock pattern))) form
          with absorbedIs
        have readingsNonempty : ((readingOrders block absorbed).map fun order =>
            dedupReplicated block (sortComponents (absorbed.components.map fun component =>
              recanonWith block fuel (rename (Prenex.permute absorbed.count order) component)))) ≠ [] := by
          simpa using readingOrders_ne_nil (block := block) absorbed
        obtain ⟨order, _, leastIs⟩ := List.mem_map.mp (least_mem readingsNonempty)
        rw [← leastIs] at member
        have inSorted := (List.perm_insertionSort _ _).subset (mem_dedupReplicated.mp member)
        obtain ⟨original, inAbsorbed, rfl⟩ := List.mem_map.mp inSorted
        refine recanonCanonical _ (canonical_rename ?_ _)
        have inPruned : original ∈ (absorbRounds block _ form.components.length form).prune.components := inAbsorbed
        rw [prune_eq] at inPruned
        obtain ⟨kept, inKept, rfl⟩ := List.mem_map.mp inPruned
        exact canonical_rename (canonicals kept (absorbRounds_components _ _ kept inKept)) _
      · cases argument with
        | collection kind elements rest =>
            cases rest with
            | some rest =>
                simp only [recanonMultisetWith, Pattern.hasCanonicalBinderMetadata,
                  hasCanonicalBinderMetadataList_iff, List.mem_map]
                rintro _ ⟨element, member, rfl⟩
                exact blockCanonical element (canonical_member canonical member)
            | none =>
                simp only [recanonMultisetWith]
                exact multisetOf_canonical (normalCanonical _ (decompose_canonical (block := block.toBlock) _ canonical))
        | subst => simpa [recanonMultisetWith] using canonical
        | _ =>
            simp only [recanonMultisetWith]
            exact multisetOf_canonical (normalCanonical _ (decompose_canonical (block := block.toBlock) _ canonical))

/-- **The canonical form of a block without display names has none.** -/
theorem normal_canonical {form : Prenex}
    (canonicals : ∀ component ∈ form.components, component.hasCanonicalBinderMetadata = true) :
    ∀ component ∈ (normal block form).components, component.hasCanonicalBinderMetadata = true :=
  (canonical_canonicalWith _).2.1 form canonicals

theorem canonicalOf_canonical {pattern : Pattern} (canonical : pattern.hasCanonicalBinderMetadata = true) :
    (canonicalOf block pattern).hasCanonicalBinderMetadata = true :=
  toPattern_canonical (normal_canonical (decompose_canonical (block := block.toBlock) pattern canonical))

/-- **The replicated entry of a block without display names has none.** -/
theorem moleculeEntry_canonical {form : Prenex}
    (canonicals : ∀ component ∈ form.components, component.hasCanonicalBinderMetadata = true) :
    (moleculeEntry block form).hasCanonicalBinderMetadata = true := by
  obtain ⟨count, components⟩ := form
  unfold moleculeEntry
  split
  · rename_i _ _ label argument countIs componentsIs
    simp only at countIs componentsIs
    subst componentsIs
    have entry := canonicals _ (List.mem_singleton_self _)
    simp only [Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList, Bool.and_true] at entry
    split_ifs
    · simp only [Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList, Bool.and_true]
      exact canonicalOf_canonical entry
    · simp only [Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList, Bool.and_true]
      exact canonicalOf_canonical (toPattern_canonical canonicals)
  · simp only [Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList, Bool.and_true]
    exact canonicalOf_canonical (toPattern_canonical canonicals)

/-- **The replicated molecules of a block without display names have none.** -/
theorem replicatedOf_canonical {inner : Prenex}
    (canonicals : ∀ component ∈ inner.components, component.hasCanonicalBinderMetadata = true) :
    ∀ entry ∈ replicatedOf block (canonicalOf block) inner, entry.hasCanonicalBinderMetadata = true := by
  obtain ⟨-, permutation⟩ := groups_partition inner
  intro entry member
  rw [replicatedOf_eq] at member
  obtain ⟨group, inGroups, rfl⟩ := List.mem_map.mp member
  refine moleculeEntry_canonical fun component inMolecule => ?_
  simp only [Prenex.molecule, List.mem_map] at inMolecule
  obtain ⟨original, inGroup, rfl⟩ := inMolecule
  exact canonical_rename (canonicals original (permutation.subset (List.mem_flatMap.mpr ⟨group, inGroups, inGroup⟩))) _

/-- An argument read from a block without display names has none. -/
theorem argumentOf_canonical {label : String} {argument : Pattern} {form : Prenex}
    (canonicals : ∀ component ∈ form.components, component.hasCanonicalBinderMetadata = true) :
    (argumentOf block label argument form).hasCanonicalBinderMetadata = true := by
  unfold argumentOf
  split_ifs
  · split
    · exact toPattern_canonical canonicals
    · exact toPattern_canonical canonicals
    · exact multisetOf_canonical canonicals
  · exact toPattern_canonical canonicals

/-- **Blocks without display names side by side are a block without display names.** -/
theorem foldr_par_canonical : ∀ forms : List Prenex,
    (∀ form ∈ forms, ∀ component ∈ form.components, component.hasCanonicalBinderMetadata = true) →
    ∀ component ∈ (forms.foldr Prenex.par Prenex.nil).components, component.hasCanonicalBinderMetadata = true
  | [], _ => fun _ member => by simp [Prenex.nil] at member
  | form :: forms, canonicals => by
      rw [List.foldr_cons]
      exact par_canonical (canonicals form List.mem_cons_self)
        (foldr_par_canonical forms fun other member => canonicals other (List.mem_cons_of_mem _ member))

/-- **The canonical block of a pattern without display names has none**, and so has that of an abstraction's
body. -/
theorem canonical_canonP_and (pattern : Pattern) :
    (pattern.hasCanonicalBinderMetadata = true →
      ∀ component ∈ (canonP block pattern).components, component.hasCanonicalBinderMetadata = true) ∧
    ∀ binder body, pattern = .lambda binder body → body.hasCanonicalBinderMetadata = true →
      ∀ component ∈ (canonP block body).components, component.hasCanonicalBinderMetadata = true := by
  induction pattern using Pattern.inductionOn with
  | hbvar other =>
      exact ⟨fun canonical => by simpa [canonP] using canonical_atom canonical, fun _ _ equal => by cases equal⟩
  | hfvar name =>
      exact ⟨fun canonical => by simpa [canonP] using canonical_atom canonical, fun _ _ equal => by cases equal⟩
  | hsubst body replacement _ _ =>
      exact ⟨fun canonical => by simpa [canonP] using canonical_atom canonical, fun _ _ equal => by cases equal⟩
  | hlambda binder body recurse =>
      refine ⟨fun canonical => ?_, fun binder' body' equal => by cases equal; exact recurse.1⟩
      rw [lambda_canonical_iff] at canonical
      obtain ⟨rfl, bodyCanonical⟩ := canonical
      rw [canonP_lambda]
      refine canonical_atom ?_
      simp only [Pattern.hasCanonicalBinderMetadata, Option.isNone_none, Bool.true_and]
      exact toPattern_canonical (recurse.1 bodyCanonical)
  | hmultiLambda arity binders body recurse =>
      refine ⟨fun canonical => ?_, fun _ _ equal => by cases equal⟩
      rw [multiLambda_canonical_iff] at canonical
      obtain ⟨rfl, bodyCanonical⟩ := canonical
      have isAtom : canonP block (.multiLambda arity [] body) =
          Prenex.atom (.multiLambda arity [] (Prenex.toPattern block.toBlock (canonP block body))) := by
        simp [canonP]
      rw [isAtom]
      refine canonical_atom ?_
      simp only [Pattern.hasCanonicalBinderMetadata, List.isEmpty_nil, Bool.true_and]
      exact toPattern_canonical (recurse.1 bodyCanonical)
  | hcollection kind elements rest recurse =>
      refine ⟨fun canonical => ?_, fun _ _ equal => by cases equal⟩
      have elementsCanonical : ∀ element ∈ elements, ∀ component ∈ (canonP block element).components,
          component.hasCanonicalBinderMetadata = true := fun element member =>
        (recurse element member).1 (canonical_member canonical member)
      have mappedCanonical : ∀ element ∈ (canonsP block elements).map (Prenex.toPattern block.toBlock),
          element.hasCanonicalBinderMetadata = true := by
        rintro _ member
        rw [canonsP_eq_map, List.map_map] at member
        obtain ⟨element, inElements, rfl⟩ := List.mem_map.mp member
        exact toPattern_canonical (elementsCanonical element inElements)
      cases rest with
      | some name =>
          cases kind <;>
          · simp only [canonP]
            refine canonical_atom ?_
            simpa only [Pattern.hasCanonicalBinderMetadata, hasCanonicalBinderMetadataList_iff] using mappedCanonical
      | none =>
          cases kind with
          | hashBag =>
              rw [canonP_bag]
              refine normal_canonical ?_
              rw [canonsP_eq_map]
              exact foldr_par_canonical _ fun form member => by
                obtain ⟨element, inElements, rfl⟩ := List.mem_map.mp member
                exact elementsCanonical element inElements
          | hashSet | vec =>
              simp only [canonP]
              refine canonical_atom ?_
              simpa only [Pattern.hasCanonicalBinderMetadata, hasCanonicalBinderMetadataList_iff] using mappedCanonical
  | happly label arguments recurse =>
      refine ⟨fun canonical => ?_, fun _ _ equal => by cases equal⟩
      have argumentsCanonical : ∀ argument ∈ arguments, argument.hasCanonicalBinderMetadata = true := by
        simpa only [Pattern.hasCanonicalBinderMetadata, hasCanonicalBinderMetadataList_iff] using canonical
      have argumentsCanonicals : ∀ argument ∈ arguments, ∀ component ∈ (canonP block argument).components,
          component.hasCanonicalBinderMetadata = true := fun argument member =>
        (recurse argument member).1 (argumentsCanonical argument member)
      rcases arguments with _ | ⟨argument, _ | ⟨second, others⟩⟩
      · by_cases isUnit : label = block.unit
        · subst isUnit
          rw [canonP_unit]
          intro component member
          simp [Prenex.nil] at member
        · have isAtom : canonP block (.apply label []) = Prenex.atom (.apply label []) := by simp [canonP, isUnit]
          rw [isAtom]
          exact canonical_atom canonical
      · by_cases isLambda : ∃ binder body, argument = .lambda binder body
        · obtain ⟨binder, body, rfl⟩ := isLambda
          have lambdaCanonical := argumentsCanonical _ List.mem_cons_self
          rw [lambda_canonical_iff] at lambdaCanonical
          obtain ⟨rfl, bodyCanonical⟩ := lambdaCanonical
          have bodyCanonicals := (recurse _ List.mem_cons_self).2 none body rfl bodyCanonical
          by_cases isRestrict : label = block.restrict
          · subst isRestrict
            rw [canonP_restrict]
            exact normal_canonical (close_canonical bodyCanonicals)
          · have isAtom : canonP block (.apply label [.lambda none body]) =
                Prenex.atom (.apply label [argumentOf block label (.lambda none body)
                  (Prenex.atom (.lambda none (Prenex.toPattern block.toBlock (canonP block body))))]) := by
              simp [canonP, isRestrict]
            rw [isAtom]
            refine canonical_atom ?_
            simp only [Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList, Bool.and_true]
            refine argumentOf_canonical (canonical_atom ?_)
            simp only [Pattern.hasCanonicalBinderMetadata, Option.isNone_none, Bool.true_and]
            exact toPattern_canonical bodyCanonicals
        · push Not at isLambda
          have argumentCanonicals := argumentsCanonicals argument List.mem_cons_self
          by_cases isReplicate : label = block.replicate
          · subst isReplicate
            rw [canonP_replicate isLambda]
            exact normal_canonical (replicatedOf_canonical argumentCanonicals)
          by_cases empty : label ∈ block.emptyUnits ∧ canonP block argument = Prenex.nil
          · rw [canonP_empty empty.1 isReplicate isLambda empty.2]
            intro component member
            simp [Prenex.nil] at member
          · have isAtom : canonP block (.apply label [argument]) =
                Prenex.atom (.apply label [argumentOf block label argument (canonP block argument)]) := by
              rw [canonP_apply (by simp) (fun binder body equal => by
                  simp only [List.cons.injEq, and_true] at equal
                  exact isLambda binder body equal.2)
                (fun other _ equal => isReplicate equal.1)
                (fun other _ equal listed nil => by
                  simp only [List.cons.injEq, and_true] at equal
                  subst equal
                  exact empty ⟨listed, nil⟩)]
              simp [canonsP]
            rw [isAtom]
            refine canonical_atom ?_
            simp only [Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList, Bool.and_true]
            exact argumentOf_canonical argumentCanonicals
      · have isAtom : canonP block (.apply label (argument :: second :: others)) =
            Prenex.atom (.apply label ((argument :: second :: others).map fun other =>
              argumentOf block label other (canonP block other))) := by
          rw [canonP_apply (by simp) (by simp) (by simp) (by simp), canonsP_eq_map,
            zipWith_map_self _ _ _ _ fun _ _ => rfl]
        rw [isAtom]
        refine canonical_atom ?_
        simp only [Pattern.hasCanonicalBinderMetadata, hasCanonicalBinderMetadataList_iff, List.mem_map]
        rintro _ ⟨other, member, rfl⟩
        exact argumentOf_canonical (argumentsCanonicals other member)

/-- **The canonical form with replication of a term without display names has none.** -/
theorem canonR_canonical {pattern : Pattern} (canonical : pattern.hasCanonicalBinderMetadata = true) :
    (canonR block pattern).hasCanonicalBinderMetadata = true :=
  toPattern_canonical ((canonical_canonP_and pattern).1 canonical)

end Canonical

end Mettapedia.GSLT.LanguageDef.RestrictionBlocks
