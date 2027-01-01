module

public import Mettapedia.GSLT.LanguageDef.RestrictionBlocks.Substitution

/-!
# Erasing display names along a chain of laws

Typing and matching read no binder display name, so a chain of laws between two terms without display names may
pass through terms with display names: `0 = (νx) 0` is an instance of `(νx) 0 = 0` read backwards. Over any calculus
with restriction, erasing the display names of every term on a chain of laws through terms of a base sort, from an
object, gives a chain through terms without display names (`sortedEquiv_erase`): each law keeps its shape with the
names erased (`generator_erase`), and a law between terms without display names is a chain through such terms
(`generator_canonicalEquiv`). So two terms without display names related by a chain of laws are related through
terms without display names alone (`canonicalEquiv_of_sorted`). The canonical form introduces no display name
(`canon_canonical`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.DerivedContexts.OneHoleContext

open Mettapedia.OSLF.MeTTaIL.Syntax

/-- Erase the display names of a context: of its own binders and of the siblings of its hole. -/
def eraseBinderMetadata : OneHoleContext → OneHoleContext
  | .hole => .hole
  | .apply constructor before inner after =>
      .apply constructor (before.map Pattern.eraseBinderMetadata) inner.eraseBinderMetadata
        (after.map Pattern.eraseBinderMetadata)
  | .lambda _ inner => .lambda none inner.eraseBinderMetadata
  | .multiLambda arity _ inner => .multiLambda arity [] inner.eraseBinderMetadata
  | .substBody inner replacement => .substBody inner.eraseBinderMetadata replacement.eraseBinderMetadata
  | .substReplacement body inner => .substReplacement body.eraseBinderMetadata inner.eraseBinderMetadata
  | .collection kind before inner after rest =>
      .collection kind (before.map Pattern.eraseBinderMetadata) inner.eraseBinderMetadata
        (after.map Pattern.eraseBinderMetadata) rest

/-- **Erasing the display names of a plugged context** erases them in the context and in what is plugged. -/
theorem eraseBinderMetadata_fill :
    ∀ (context : OneHoleContext) (pattern : Pattern),
      (context.fill pattern).eraseBinderMetadata = context.eraseBinderMetadata.fill pattern.eraseBinderMetadata
  | .hole, _ => rfl
  | .apply _ _ inner _, pattern => by
      simp only [fill, eraseBinderMetadata, Pattern.eraseBinderMetadata, Pattern.eraseBinderMetadataList_eq_map,
        List.map_append, List.map_cons, eraseBinderMetadata_fill inner pattern]
  | .lambda _ inner, pattern => by
      simp only [fill, eraseBinderMetadata, Pattern.eraseBinderMetadata, eraseBinderMetadata_fill inner pattern]
  | .multiLambda _ _ inner, pattern => by
      simp only [fill, eraseBinderMetadata, Pattern.eraseBinderMetadata, eraseBinderMetadata_fill inner pattern]
  | .substBody inner _, pattern => by
      simp only [fill, eraseBinderMetadata, Pattern.eraseBinderMetadata, eraseBinderMetadata_fill inner pattern]
  | .substReplacement _ inner, pattern => by
      simp only [fill, eraseBinderMetadata, Pattern.eraseBinderMetadata, eraseBinderMetadata_fill inner pattern]
  | .collection _ _ inner _ _, pattern => by
      simp only [fill, eraseBinderMetadata, Pattern.eraseBinderMetadata, Pattern.eraseBinderMetadataList_eq_map,
        List.map_append, List.map_cons, eraseBinderMetadata_fill inner pattern]

/-- **A context with its display names erased adds none**: plugging a term without display names into it gives one. -/
theorem eraseBinderMetadata_fill_canonical (context : OneHoleContext) {pattern : Pattern}
    (canonical : pattern.hasCanonicalBinderMetadata = true) :
    (context.eraseBinderMetadata.fill pattern).hasCanonicalBinderMetadata = true := by
  rw [← Pattern.eraseBinderMetadata_eq_self_of_canonical canonical, ← eraseBinderMetadata_fill]
  exact Pattern.eraseBinderMetadata_hasCanonicalBinderMetadata _

end Mettapedia.OSLF.MeTTaIL.DerivedContexts.OneHoleContext

namespace Mettapedia.GSLT.LanguageDef.RestrictionBlocks

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.DerivedContexts (OneHoleContext)
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars)
open Mettapedia.OSLF.MeTTaIL.ContextSubstitution (substitute)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (engineBasePremises)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.BagNormalForm (hasCanonicalBinderMetadataList_iff)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (EquationContextStep EquationInstance DerivedInstance
  declaredInstanceAt_of_applyEquationAt readsRaw_of_none)
open Prenex

variable {language : LanguageDef.Source} {block : Block}

/-! ## Erasure and the operations of the laws -/

/-- A pattern without display names is one that erasing them leaves unchanged. -/
theorem canonical_of_erase_eq {pattern : Pattern} (same : pattern.eraseBinderMetadata = pattern) :
    pattern.hasCanonicalBinderMetadata = true := by
  rw [← same]
  exact Pattern.eraseBinderMetadata_hasCanonicalBinderMetadata pattern

/-- Erasing display names keeps object patterns object patterns, and the others not. -/
theorem isObject_eraseBinderMetadata (pattern : Pattern) :
    isObjectPattern pattern.eraseBinderMetadata = isObjectPattern pattern := by
  induction pattern using Pattern.inductionOn with
  | hbvar => simp [Pattern.eraseBinderMetadata, isObjectPattern]
  | hfvar => simp [Pattern.eraseBinderMetadata, isObjectPattern]
  | happly constructor arguments recurse =>
      simp only [Pattern.eraseBinderMetadata, Pattern.eraseBinderMetadataList_eq_map, isObjectPattern,
        isObjectPatternList_eq_all, List.all_map]
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      exact forall₂_congr fun argument member => by rw [Function.comp_apply, recurse argument member]
  | hlambda binder body recurse => simp [Pattern.eraseBinderMetadata, isObjectPattern, recurse]
  | hmultiLambda arity binders body recurse => simp [Pattern.eraseBinderMetadata, isObjectPattern, recurse]
  | hsubst => simp [Pattern.eraseBinderMetadata, isObjectPattern]
  | hcollection kind elements rest recurse =>
      simp only [Pattern.eraseBinderMetadata, Pattern.eraseBinderMetadataList_eq_map, isObjectPattern,
        isObjectPatternList_eq_all, List.all_map]
      congr 1
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      exact forall₂_congr fun element member => by rw [Function.comp_apply, recurse element member]

/-- Erasing display names commutes with renaming bound variables. -/
theorem eraseBinderMetadata_rename (relabel : Nat → Nat) (pattern : Pattern) :
    (rename relabel pattern).eraseBinderMetadata = rename relabel pattern.eraseBinderMetadata := by
  simp only [rename, eraseBinderMetadata_substitute, Pattern.eraseBinderMetadata]

theorem canonical_rename {pattern : Pattern} (canonical : pattern.hasCanonicalBinderMetadata = true)
    (relabel : Nat → Nat) : (rename relabel pattern).hasCanonicalBinderMetadata = true :=
  canonical_of_erase_eq (by
    rw [eraseBinderMetadata_rename, Pattern.eraseBinderMetadata_eq_self_of_canonical canonical])

theorem canonical_liftBVars {pattern : Pattern} (canonical : pattern.hasCanonicalBinderMetadata = true)
    (cutoff shift : Nat) : (liftBVars cutoff shift pattern).hasCanonicalBinderMetadata = true :=
  canonical_of_erase_eq (by
    rw [eraseBinderMetadata_liftBVars, Pattern.eraseBinderMetadata_eq_self_of_canonical canonical])

theorem erase_restriction (binder : Option String) (body : Pattern) :
    (Pattern.apply block.restrict [.lambda binder body]).eraseBinderMetadata =
      .apply block.restrict [.lambda none body.eraseBinderMetadata] := by
  simp [Pattern.eraseBinderMetadata]

theorem erase_inaction : (Pattern.apply block.unit []).eraseBinderMetadata = .apply block.unit [] := by
  simp [Pattern.eraseBinderMetadata]

theorem erase_bag (kind : CollType) (elements : List Pattern) (rest : Option String) :
    (Pattern.collection kind elements rest).eraseBinderMetadata =
      .collection kind (elements.map Pattern.eraseBinderMetadata) rest := by
  simp [Pattern.eraseBinderMetadata]

theorem erase_emptyMultiset (label : String) :
    (Pattern.apply label [.collection .hashBag [] none]).eraseBinderMetadata =
      .apply label [.collection .hashBag [] none] := by
  simp [Pattern.eraseBinderMetadata]

theorem erase_structural : Structural block Pattern.eraseBinderMetadata :=
  ⟨erase_bag, erase_inaction⟩

/-- Erasing display names keeps applications applications. -/
theorem erase_applies (constructor : String) (arguments : List Pattern) :
    ∃ arguments', (Pattern.apply constructor arguments).eraseBinderMetadata = .apply constructor arguments' :=
  ⟨arguments.map Pattern.eraseBinderMetadata, by simp [Pattern.eraseBinderMetadata]⟩

/-! ## The laws keep their shape -/

variable [laws : BlockLanguage language block]

/-- **Erasing display names keeps the shape of a law**, once the erased source is a process. -/
theorem generator_erase {free : FreeTypeContext} {bound : List TypeExpr} {source target : Pattern}
    (generator : BlockGenerator language block source target)
    (typed : HasType language free bound source.eraseBinderMetadata (.base block.proc)) :
    BlockGenerator language block source.eraseBinderMetadata target.eraseBinderMetadata := by
  cases generator with
  | nil binder =>
      simp only [erase_restriction, erase_inaction]
      exact .nil none
  | nilReverse =>
      simp only [erase_restriction, erase_inaction]
      exact .nilReverse
  | extrusion members selected binder body inside chosen =>
      rw [erase_bag, erase_restriction, erase_bag, List.map_cons, List.map_map]
      have inside' : selected < (members.map Pattern.eraseBinderMetadata).length := by simpa using inside
      have chosen' : (members.map Pattern.eraseBinderMetadata)[selected] =
          .apply block.restrict [.lambda none body.eraseBinderMetadata] := by
        rw [List.getElem_map]
        simp only [chosen, erase_restriction]
      have shape := BlockGenerator.extrusion (language := language) _ selected none _ inside' chosen'
      rw [map_eraseIdx, List.map_map] at shape
      have commute : Pattern.eraseBinderMetadata ∘ liftBVars 0 1 = liftBVars 0 1 ∘ Pattern.eraseBinderMetadata :=
        funext fun pattern => eraseBinderMetadata_liftBVars 0 1 pattern
      rw [commute]
      exact shape
  | extrusionReverse binder members selected originals inside othersEq =>
      rw [erase_restriction, erase_bag, erase_bag, List.map_cons, erase_restriction]
      have inside' : selected < (members.map Pattern.eraseBinderMetadata).length := by simpa using inside
      have othersEq' : (members.map Pattern.eraseBinderMetadata).eraseIdx selected =
          (originals.map Pattern.eraseBinderMetadata).map (liftBVars 0 1) := by
        rw [map_eraseIdx, othersEq, List.map_map, List.map_map]
        exact List.map_congr_left fun original _ => eraseBinderMetadata_liftBVars 0 1 original
      have shape := BlockGenerator.extrusionReverse (language := language) (block := block) none _ selected _
        inside' othersEq'
      simpa only [List.getElem_map] using shape
  | exchange outerBinder innerBinder body =>
      rw [erase_restriction, erase_restriction, erase_restriction, erase_restriction, eraseBinderMetadata_rename]
      exact .exchange none none _
  | emptyUnit label listed =>
      rw [erase_emptyMultiset, erase_restriction, erase_inaction]
      exact .emptyUnit label listed
  | emptyUnitReverse label listed binder =>
      rw [erase_emptyMultiset, erase_restriction, erase_inaction]
      exact .emptyUnitReverse label listed none
  | derived derivedInstance =>
      exact .derived (derived_map erase_structural derivedInstance (.inl typed)).1

/-- **The source of a law is a process**, if it has a base sort at all. -/
theorem generator_source_sort {source target : Pattern} (generator : BlockGenerator language block source target)
    {free : FreeTypeContext} {bound : List TypeExpr} {sort : String}
    (typed : HasType language free bound source (.base sort)) : sort = block.proc := by
  cases generator with
  | nil => simpa using (laws.restriction_typed typed).2
  | nilReverse =>
      obtain ⟨rule, member, labelIs, -, typeIs, -⟩ := hasType_apply_inversion typed
      simp only [TypeExpr.base.injEq] at typeIs
      exact typeIs.trans (laws.unitShape rule member labelIs.symm)
  | extrusion => exact (laws.bag_members typed).2.1
  | extrusionReverse => simpa using (laws.restriction_typed typed).2
  | exchange => simpa using (laws.restriction_typed typed).2
  | emptyUnit label listed =>
      obtain ⟨rule, member, labelIs, -, typeIs, -⟩ := hasType_apply_inversion typed
      simp only [TypeExpr.base.injEq] at typeIs
      exact typeIs.trans ((laws.emptyUnitShape label listed).2 rule member labelIs.symm)
  | emptyUnitReverse => simpa using (laws.restriction_typed typed).2
  | @derived source target derivedInstance =>
      cases source, target, derivedInstance using DerivedInstance.casesBare laws.algebra_bare <;> exact (laws.bag_members typed).2.1

omit laws in
theorem erase_source_notLambda {source target : Pattern} (generator : BlockGenerator language block source target) :
    ∀ binder body, source.eraseBinderMetadata ≠ .lambda binder body := by
  intro binder body equal
  rcases generator_source_head generator with ⟨constructor, arguments, rfl⟩ | ⟨kind, elements, rest, rfl⟩ <;>
    simp [Pattern.eraseBinderMetadata] at equal

/-! ## Chains through terms without display names -/

/-- **A chain of laws through terms of one sort without display names.** -/
def CanonicalEquiv (language : LanguageDef.Source) (free : FreeTypeContext) (bound : List TypeExpr) (sort : TypeExpr) :
    Pattern → Pattern → Prop :=
  Relation.EqvGen fun first second => SortedStep language free bound sort first second ∧
    first.hasCanonicalBinderMetadata = true ∧ second.hasCanonicalBinderMetadata = true

namespace CanonicalEquiv

variable {free : FreeTypeContext} {bound : List TypeExpr} {sort : TypeExpr}

omit laws in
theorem toSortedEquiv {first second : Pattern} (chain : CanonicalEquiv language free bound sort first second) :
    SortedEquiv language free bound sort first second :=
  Relation.EqvGen.mono (fun _ _ step => step.1) _ _ chain

omit laws in
/-- **Both ends are without display names, or neither.** -/
theorem canonical_iff {first second : Pattern} (chain : CanonicalEquiv language free bound sort first second) :
    first.hasCanonicalBinderMetadata = true ↔ second.hasCanonicalBinderMetadata = true := by
  induction chain with
  | rel _ _ step => exact iff_of_true step.2.1 step.2.2
  | refl => exact Iff.rfl
  | symm _ _ _ same => exact same.symm
  | trans _ _ _ _ _ left right => exact left.trans right

omit laws in
theorem ofInstance {first second : Pattern}
    (witness : EquationInstance (engineBasePremises RelationEnv.empty) language first second)
    (firstTyped : HasType language free bound first sort) (secondTyped : HasType language free bound second sort)
    (firstCanonical : first.hasCanonicalBinderMetadata = true)
    (secondCanonical : second.hasCanonicalBinderMetadata = true) :
    CanonicalEquiv language free bound sort first second :=
  .rel _ _ ⟨⟨.inContext .hole (.inl witness), firstTyped, secondTyped⟩, firstCanonical, secondCanonical⟩

omit laws in
theorem ofDerived {first second : Pattern} (witness : DerivedInstance language first second)
    (firstTyped : HasType language free bound first sort) (secondTyped : HasType language free bound second sort)
    (firstCanonical : first.hasCanonicalBinderMetadata = true)
    (secondCanonical : second.hasCanonicalBinderMetadata = true) :
    CanonicalEquiv language free bound sort first second :=
  .rel _ _ ⟨⟨.inContext .hole (.inr witness), firstTyped, secondTyped⟩, firstCanonical, secondCanonical⟩

omit laws in
/-- **A context of the right sort that adds no display name carries such a chain.** -/
theorem fill {holeBound : List TypeExpr} {holeSort : TypeExpr} (context : OneHoleContext)
    (rebuild : ∀ filling, HasType language free holeBound filling holeSort →
      HasType language free bound (context.fill filling) sort)
    (canonicalFill : ∀ filling, filling.hasCanonicalBinderMetadata = true →
      (context.fill filling).hasCanonicalBinderMetadata = true)
    {first second : Pattern} (chain : CanonicalEquiv language free holeBound holeSort first second) :
    CanonicalEquiv language free bound sort (context.fill first) (context.fill second) := by
  induction chain with
  | rel _ _ step =>
      exact .rel _ _ ⟨⟨Mettapedia.GSLT.LanguageDef.EquationSemantics.equationContextStep_fill context step.1.step,
        rebuild _ step.1.firstTyped, rebuild _ step.1.secondTyped⟩, canonicalFill _ step.2.1,
        canonicalFill _ step.2.2⟩
  | refl => exact .refl _
  | symm _ _ _ recurse => exact .symm _ _ recurse
  | trans _ _ _ _ _ left right => exact .trans _ _ _ left right

end CanonicalEquiv

/-- `(νx) 0 = 0`, read raw. -/
theorem nil_instance :
    EquationInstance (engineBasePremises RelationEnv.empty) language
      (.apply block.restrict [.lambda none (.apply block.unit [])]) (.apply block.unit []) :=
  ⟨0, .forward (initialBindings := []) (finalBindings := []) laws.nil_mem
    (readsRaw_of_none rfl) (by simp [restrictionNilOf, Mettapedia.OSLF.MeTTaIL.Match.matchPattern,
      Mettapedia.OSLF.MeTTaIL.Match.matchArgs, Mettapedia.OSLF.MeTTaIL.Match.mergeBindings]) (.nil _)
    (by simp [restrictionNilOf, Mettapedia.OSLF.MeTTaIL.Match.applyBindings]) (nil_keepsPlace block)⟩

/-- **A law between processes without display names is a chain through processes without display names.** -/
theorem generator_canonicalEquiv {free : FreeTypeContext} {bound : List TypeExpr} {source target : Pattern}
    (generator : BlockGenerator language block source target)
    (sourceTyped : HasType language free bound source (.base block.proc))
    (sourceCanonical : source.hasCanonicalBinderMetadata = true)
    (targetCanonical : target.hasCanonicalBinderMetadata = true) :
    CanonicalEquiv language free bound (.base block.proc) source target := by
  have targetTyped := (generator_typed generator).mp sourceTyped
  cases generator with
  | nil binder =>
      obtain rfl := binder_none_of_canonical sourceCanonical
      exact CanonicalEquiv.ofInstance nil_instance sourceTyped targetTyped sourceCanonical targetCanonical
  | nilReverse =>
      exact .symm _ _ (CanonicalEquiv.ofInstance nil_instance targetTyped sourceTyped targetCanonical sourceCanonical)
  | extrusion members selected binder body inside chosen =>
      obtain ⟨chosenTyped, others⟩ := (members_iff_selected inside).mp (members_of_bag sourceTyped)
      rw [chosen] at chosenTyped
      have bodyScoped := HasType.isWellScopedAt (restriction_body chosenTyped)
      have othersScoped := HasType.isWellScopedAt (bag_typed (rest := none) others)
      have membersScoped := HasType.isWellScopedAt sourceTyped
      simp only [List.length_cons] at bodyScoped
      rw [Nat.add_comm] at bodyScoped
      exact CanonicalEquiv.ofInstance ⟨0, .declared (orientation := .forward) (ambient := bound.length)
        laws.extrusion_mem rfl
        (declaredInstanceAt_of_applyEquationAt
          (extrusion_instance_at inside chosen bodyScoped othersScoped membersScoped))⟩
        sourceTyped targetTyped sourceCanonical targetCanonical
  | extrusionReverse binder members selected originals inside othersEq =>
      obtain rfl := binder_none_of_canonical sourceCanonical
      have membersCanonical := restriction_canonical sourceCanonical
      have inner := restriction_body sourceTyped
      obtain ⟨chosenTyped, others⟩ := (members_iff_selected inside).mp (members_of_bag inner)
      have permutation := perm_getElem_eraseIdx members selected inside
      have middleMembers : Members language block free (.base block.name :: bound)
          (members[selected] :: members.eraseIdx selected) := Members.cons chosenTyped others
      have middleBagTyped := bag_typed (rest := none) middleMembers
      have middleTyped := restrict_typed (binder := none) middleBagTyped
      have middleBagCanonical : (Pattern.collection .hashBag (members[selected] :: members.eraseIdx selected)
          none).hasCanonicalBinderMetadata = true := by
        simp only [Pattern.hasCanonicalBinderMetadata, hasCanonicalBinderMetadataList_iff]
        intro element member
        rcases List.mem_cons.mp member with rfl | other
        · exact canonical_member membersCanonical (List.getElem_mem inside)
        · exact canonical_member membersCanonical (List.mem_of_mem_eraseIdx other)
      have middleCanonical : (Pattern.apply block.restrict [.lambda none
          (.collection .hashBag (members[selected] :: members.eraseIdx selected) none)]).hasCanonicalBinderMetadata =
            true := by
        simpa [Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList] using middleBagCanonical
      have reorder := CanonicalEquiv.fill (.apply block.restrict [] (.lambda none .hole) [])
        (fun _ typed => restrict_typed typed)
        (fun _ canonical => by
          simpa [OneHoleContext.fill, Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList]
            using canonical)
        (CanonicalEquiv.ofDerived
          (DerivedInstance.bagPerm_of_sorted ⟨free, .base block.name :: bound, bag_typed (members_of_bag inner)⟩
            permutation) (bag_typed (members_of_bag inner)) middleBagTyped membersCanonical middleBagCanonical)
      have outer := members_of_bag targetTyped
      have bodyScoped := HasType.isWellScopedAt (restriction_body (outer _ List.mem_cons_self))
      simp only [List.length_cons] at bodyScoped
      rw [Nat.add_comm] at bodyScoped
      have extruded := extrusion_instance (language := language) (block := block) (ambient := bound.length) bodyScoped
        (HasType.isWellScopedAt (bag_typed (rest := none) outer.tail))
      rw [← othersEq] at extruded
      have extrude := CanonicalEquiv.ofInstance (sort := .base block.proc) ⟨0, .declared (orientation := .forward)
        (ambient := bound.length) laws.extrusion_mem rfl (declaredInstanceAt_of_applyEquationAt extruded)⟩
        targetTyped middleTyped targetCanonical middleCanonical
      exact .trans _ _ _ reorder (.symm _ _ extrude)
  | exchange outerBinder innerBinder body =>
      obtain rfl := binder_none_of_canonical sourceCanonical
      obtain rfl := binder_none_of_canonical (restriction_canonical sourceCanonical)
      have bodyTyped := restriction_body (restriction_body sourceTyped)
      have swappedTyped := swapped_typed bodyTyped
      have wellScoped : body.isWellScopedAt (2 + bound.length) = true := by
        have := HasType.isWellScopedAt bodyTyped
        simp only [List.length_cons] at this
        rwa [show 2 + bound.length = bound.length + 1 + 1 by omega]
      have swappedScoped : (rename swapInner body).isWellScopedAt (2 + bound.length) = true := by
        have := HasType.isWellScopedAt swappedTyped
        simp only [List.length_cons] at this
        rwa [show 2 + bound.length = bound.length + 1 + 1 by omega]
      exact CanonicalEquiv.ofInstance ⟨0, .declared (orientation := .forward) (ambient := bound.length)
        laws.exchange_mem rfl
        (declaredInstanceAt_of_applyEquationAt (exchange_instance wellScoped swappedScoped))⟩
        sourceTyped targetTyped sourceCanonical targetCanonical
  | emptyUnit label listed =>
      exact CanonicalEquiv.ofInstance ⟨0, .declared (orientation := .forward) (ambient := bound.length)
        (laws.emptyUnit_mem listed) rfl (declaredInstanceAt_of_applyEquationAt emptyUnit_instance)⟩
        sourceTyped targetTyped sourceCanonical targetCanonical
  | emptyUnitReverse label listed binder =>
      obtain rfl := binder_none_of_canonical sourceCanonical
      exact .symm _ _ (CanonicalEquiv.ofInstance ⟨0, .declared (orientation := .forward) (ambient := bound.length)
        (laws.emptyUnit_mem listed) rfl (declaredInstanceAt_of_applyEquationAt emptyUnit_instance)⟩
        targetTyped sourceTyped targetCanonical sourceCanonical)
  | derived derivedInstance =>
      exact CanonicalEquiv.ofDerived derivedInstance sourceTyped targetTyped sourceCanonical targetCanonical

include laws in
/-- **Erasing display names along a chain of laws**: a chain through terms of a base sort, from an object, erases to
a chain through terms without display names. -/
theorem sortedEquiv_erase {free : FreeTypeContext} {bound : List TypeExpr} (baseContext : BaseContext free bound)
    {sort : String} {first second : Pattern} (equivalent : SortedEquiv language free bound (.base sort) first second) :
    isObjectPattern first = true →
      CanonicalEquiv language free bound (.base sort) first.eraseBinderMetadata second.eraseBinderMetadata := by
  induction equivalent with
  | rel source target step =>
      intro sourceObject
      have targetObject : isObjectPattern target = true := by
        rw [← step_isObject (block := block) step.step]; exact sourceObject
      have firstTyped := step.firstTyped.eraseBinderMetadata
      have secondTyped := step.secondTyped.eraseBinderMetadata
      have firstObject : isObjectPattern source.eraseBinderMetadata = true := by
        rw [isObject_eraseBinderMetadata]; exact sourceObject
      have secondObject : isObjectPattern target.eraseBinderMetadata = true := by
        rw [isObject_eraseBinderMetadata]; exact targetObject
      have stepped := step.step
      cases stepped with
      | @inContext context redex contractum generator =>
          have shape := generator_shape (block := block) generator
          rw [OneHoleContext.eraseBinderMetadata_fill] at firstTyped firstObject secondTyped secondObject
          rw [OneHoleContext.eraseBinderMetadata_fill, OneHoleContext.eraseBinderMetadata_fill]
          obtain ⟨holeBound, holeType, holeContext, holeKind, redexTyped, contractumTyped, rebuild⟩ :=
            fill_typed_pair (block := block) _ baseContext firstTyped secondTyped
              (.inl ⟨sort, rfl⟩) firstObject secondObject (erase_source_notLambda shape)
          have canonicalFill := fun filling (canonical : Pattern.hasCanonicalBinderMetadata filling = true) =>
            OneHoleContext.eraseBinderMetadata_fill_canonical context canonical
          have redexCanonical := Pattern.eraseBinderMetadata_hasCanonicalBinderMetadata redex
          have contractumCanonical := Pattern.eraseBinderMetadata_hasCanonicalBinderMetadata contractum
          rcases holeKind with ⟨holeSort, rfl⟩ | multiset
          · obtain rfl := generator_source_sort shape (hasType_eraseBinderMetadata_iff.mp redexTyped)
            exact CanonicalEquiv.fill _ rebuild canonicalFill
              (generator_canonicalEquiv (generator_erase shape redexTyped) redexTyped redexCanonical
                contractumCanonical)
          · have derived := generator_at_multiset erase_structural erase_applies holeContext shape multiset
              redexTyped contractumTyped (isObject_of_fill _ secondObject)
            exact CanonicalEquiv.fill _ rebuild canonicalFill
              (CanonicalEquiv.ofDerived derived redexTyped contractumTyped redexCanonical contractumCanonical)
  | refl => intro _; exact .refl _
  | symm first second chain recurse =>
      intro object
      exact .symm _ _ (recurse (by
        rw [equationEquiv_isObject (block := block) (SortedEquiv.toEquationEquiv chain)]; exact object))
  | trans first middle third left _ leftRecurse rightRecurse =>
      intro object
      exact .trans _ _ _ (leftRecurse object)
        (rightRecurse (by rw [← equationEquiv_isObject (block := block) (SortedEquiv.toEquationEquiv left)]; exact object))

include laws in
/-- **Two terms without display names related by a chain of laws through terms of a base sort**, from an object, are
related through terms without display names alone. -/
theorem canonicalEquiv_of_sorted {free : FreeTypeContext} {bound : List TypeExpr} (baseContext : BaseContext free bound)
    {sort : String} {first second : Pattern} (firstCanonical : first.hasCanonicalBinderMetadata = true)
    (secondCanonical : second.hasCanonicalBinderMetadata = true)
    (equivalent : SortedEquiv language free bound (.base sort) first second) (object : isObjectPattern first = true) :
    CanonicalEquiv language free bound (.base sort) first second := by
  have erased := sortedEquiv_erase (block := block) baseContext equivalent object
  rwa [Pattern.eraseBinderMetadata_eq_self_of_canonical firstCanonical,
    Pattern.eraseBinderMetadata_eq_self_of_canonical secondCanonical] at erased

/-! ## The canonical form introduces no display name -/

omit laws in
theorem par_canonical {first second : Prenex}
    (firstCanonical : ∀ component ∈ first.components, component.hasCanonicalBinderMetadata = true)
    (secondCanonical : ∀ component ∈ second.components, component.hasCanonicalBinderMetadata = true) :
    ∀ component ∈ (first.par second).components, component.hasCanonicalBinderMetadata = true := by
  intro component member
  simp only [Prenex.par, List.mem_append, List.mem_map] at member
  rcases member with ⟨original, originalMember, rfl⟩ | ⟨original, originalMember, rfl⟩
  · exact canonical_liftBVars (firstCanonical original originalMember) _ _
  · exact canonical_liftBVars (secondCanonical original originalMember) _ _

omit laws in
theorem close_canonical {form : Prenex}
    (canonical : ∀ component ∈ form.components, component.hasCanonicalBinderMetadata = true) :
    ∀ component ∈ form.close.components, component.hasCanonicalBinderMetadata = true := by
  obtain ⟨count, components⟩ := form
  simp only [Prenex.close]
  split_ifs
  · exact canonical
  · intro component member
    simp only [List.mem_map] at member
    obtain ⟨original, originalMember, rfl⟩ := member
    exact canonical_rename (canonical original originalMember) _

omit laws in
mutual
  /-- **The components of the block of a term without display names have none.** -/
  theorem decompose_canonical (pattern : Pattern) (canonical : pattern.hasCanonicalBinderMetadata = true) :
      ∀ component ∈ (decompose block pattern).components, component.hasCanonicalBinderMetadata = true := by
    by_cases isNil : pattern = .apply block.unit []
    · subst isNil
      rw [decompose_unit]
      simp [Prenex.nil]
    by_cases isRestriction : ∃ binder body, pattern = .apply block.restrict [.lambda binder body]
    · obtain ⟨binder, body, rfl⟩ := isRestriction
      rw [decompose_restrict]
      exact close_canonical (decompose_canonical body (restriction_canonical canonical))
    by_cases isBag : ∃ elements, pattern = .collection .hashBag elements none
    · obtain ⟨elements, rfl⟩ := isBag
      rw [decompose_bag]
      exact decomposeList_canonical elements (fun element member => canonical_member canonical member)
    by_cases isEmptyCandidate : ∃ label argument, pattern = .apply label [argument] ∧ label ∈ block.emptyUnits
    · obtain ⟨label, argument, rfl, listed⟩ := isEmptyCandidate
      rw [decompose_multiset (fun binder body equal => isRestriction ⟨binder, body, equal⟩)]
      split_ifs with empty
      · simp [Prenex.nil]
      · intro component member
        simp only [Prenex.atom, List.mem_singleton] at member
        subst member
        exact canonical
    rw [decompose_atom isNil (fun binder body equal => isRestriction ⟨binder, body, equal⟩)
      (fun elements equal => isBag ⟨elements, equal⟩)
      (fun label argument equal listed => isEmptyCandidate ⟨label, argument, equal, listed⟩)]
    intro component member
    simp only [Prenex.atom, List.mem_singleton] at member
    subst member
    exact canonical
  termination_by sizeOf pattern
  decreasing_by all_goals sizeOf_pattern_dec

  theorem decomposeList_canonical (elements : List Pattern)
      (canonical : ∀ element ∈ elements, element.hasCanonicalBinderMetadata = true) :
      ∀ component ∈ (decomposeList block elements).components, component.hasCanonicalBinderMetadata = true := by
    match elements with
    | [] => simp [decomposeList, Prenex.nil]
    | element :: elements =>
        rw [decomposeList]
        exact par_canonical (decompose_canonical element (canonical element List.mem_cons_self))
          (decomposeList_canonical elements (fun other member => canonical other (List.mem_cons_of_mem _ member)))
  termination_by sizeOf elements
  decreasing_by all_goals sizeOf_pattern_dec
end

omit laws in
theorem restricts_canonical : ∀ (count : Nat) {process : Pattern}, process.hasCanonicalBinderMetadata = true →
    (Prenex.restricts block count process).hasCanonicalBinderMetadata = true
  | 0, _, canonical => canonical
  | count + 1, _, canonical => by
      simp [Prenex.restricts, Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList,
        restricts_canonical count canonical]

omit laws in
theorem body_canonical : ∀ {components : List Pattern},
    (∀ component ∈ components, component.hasCanonicalBinderMetadata = true) →
      (Prenex.body block components).hasCanonicalBinderMetadata = true
  | [], _ => by simp [Prenex.body, Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList]
  | [component], canonical => by simpa [Prenex.body] using canonical component (List.mem_singleton_self component)
  | first :: second :: rest, canonical => by
      simp only [Prenex.body, Pattern.hasCanonicalBinderMetadata, hasCanonicalBinderMetadataList_iff]
      exact canonical

omit laws in
theorem toPattern_canonical {form : Prenex}
    (canonical : ∀ component ∈ form.components, component.hasCanonicalBinderMetadata = true) :
    (Prenex.toPattern block form).hasCanonicalBinderMetadata = true :=
  restricts_canonical form.count (body_canonical canonical)

omit laws in
theorem multisetOf_canonical {form : Prenex}
    (canonical : ∀ component ∈ form.components, component.hasCanonicalBinderMetadata = true) :
    (multisetOf block form).hasCanonicalBinderMetadata = true := by
  unfold multisetOf
  split_ifs
  · simpa only [Pattern.hasCanonicalBinderMetadata, hasCanonicalBinderMetadataList_iff] using canonical
  · simp [Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList, toPattern_canonical canonical]

omit laws in
/-- The least candidate for a block of components without display names has none. -/
theorem least_canonical (fuel : Nat) {count : Nat} {components : List Pattern}
    (canonical : ∀ component ∈ components, component.hasCanonicalBinderMetadata = true)
    (canonComponent : ∀ component : Pattern, component.hasCanonicalBinderMetadata = true →
      (canonComponentWith block fuel component).hasCanonicalBinderMetadata = true) :
    ∀ component ∈ least ((orders (List.range count)).map fun order => sortComponents (components.map
        fun component => canonComponentWith block fuel (rename (Prenex.permute count order) component))),
      component.hasCanonicalBinderMetadata = true := by
  intro component member
  have nonempty : ((orders (List.range count)).map fun order => sortComponents (components.map
      fun component => canonComponentWith block fuel (rename (Prenex.permute count order) component))) ≠ [] := by
    simpa using orders_ne_nil (List.range count)
  obtain ⟨order, -, chosen⟩ := List.mem_map.mp (least_mem nonempty)
  rw [← chosen] at member
  have unsorted := (List.perm_insertionSort _ _).subset member
  obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp unsorted
  exact canonComponent _ (canonical_rename (canonical original originalMember) _)

omit laws in
/-- **The canonical form, its components and its multisets introduce no display name**, within any fuel. -/
theorem canonWith_canonical : ∀ fuel : Nat,
    (∀ process : Pattern, process.hasCanonicalBinderMetadata = true →
      (canonWith block fuel process).hasCanonicalBinderMetadata = true) ∧
    (∀ component : Pattern, component.hasCanonicalBinderMetadata = true →
      (canonComponentWith block fuel component).hasCanonicalBinderMetadata = true) ∧
    (∀ argument : Pattern, argument.hasCanonicalBinderMetadata = true →
      (canonMultisetWith block fuel argument).hasCanonicalBinderMetadata = true)
  | 0 => ⟨fun _ canonical => by simpa [canonWith] using canonical,
      fun _ canonical => by simpa [canonComponentWith] using canonical,
      fun _ canonical => by simpa [canonMultisetWith] using canonical⟩
  | fuel + 1 => by
      obtain ⟨withCanonical, componentCanonical, multisetCanonical⟩ := canonWith_canonical fuel
      refine ⟨fun process canonical => ?_, fun component canonical => ?_, fun argument canonical => ?_⟩
      · simp only [canonWith]
        exact toPattern_canonical (least_canonical fuel (decompose_canonical process canonical) componentCanonical)
      · cases component with
        | bvar => simpa [canonComponentWith] using canonical
        | fvar => simpa [canonComponentWith] using canonical
        | subst => simpa [canonComponentWith] using canonical
        | lambda binder body =>
            rw [lambda_canonical_iff] at canonical
            obtain ⟨rfl, bodyCanonical⟩ := canonical
            simp [canonComponentWith, Pattern.hasCanonicalBinderMetadata, withCanonical body bodyCanonical]
        | multiLambda arity binders body =>
            simp only [Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true] at canonical
            simp [canonComponentWith, Pattern.hasCanonicalBinderMetadata, canonical.1,
              withCanonical body canonical.2]
        | collection kind elements rest =>
            simp only [canonComponentWith, Pattern.hasCanonicalBinderMetadata, hasCanonicalBinderMetadataList_iff,
              List.mem_map]
            rintro _ ⟨element, member, rfl⟩
            exact withCanonical element (canonical_member canonical member)
        | apply constructor arguments =>
            have argumentsCanonical : ∀ argument ∈ arguments, argument.hasCanonicalBinderMetadata = true := by
              simpa only [Pattern.hasCanonicalBinderMetadata, hasCanonicalBinderMetadataList_iff] using canonical
            simp only [canonComponentWith]
            split_ifs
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
                  simp [canonArgument, Pattern.hasCanonicalBinderMetadata, withCanonical body bodyCanonical]
              | bvar => simpa [canonArgument] using argumentCanonical
              | fvar => simpa [canonArgument] using argumentCanonical
              | subst => simpa [canonArgument] using argumentCanonical
              | apply => exact withCanonical _ argumentCanonical
              | multiLambda => exact withCanonical _ argumentCanonical
              | collection => exact withCanonical _ argumentCanonical
      · cases argument with
        | collection kind elements rest =>
            cases rest with
            | some name =>
                simp only [canonMultisetWith, Pattern.hasCanonicalBinderMetadata, hasCanonicalBinderMetadataList_iff,
                  List.mem_map]
                rintro _ ⟨element, member, rfl⟩
                exact withCanonical element (canonical_member canonical member)
            | none =>
                simp only [canonMultisetWith]
                exact multisetOf_canonical
                  (least_canonical fuel (decompose_canonical _ canonical) componentCanonical)
        | subst => simpa [canonMultisetWith] using canonical
        | bvar index =>
            simp only [canonMultisetWith]
            exact multisetOf_canonical (least_canonical (block := block)
              (count := (decompose block (.bvar index)).count) fuel (decompose_canonical _ canonical)
              componentCanonical)
        | fvar name =>
            simp only [canonMultisetWith]
            exact multisetOf_canonical (least_canonical (block := block)
              (count := (decompose block (.fvar name)).count) fuel (decompose_canonical _ canonical)
              componentCanonical)
        | apply constructor arguments =>
            simp only [canonMultisetWith]
            exact multisetOf_canonical (least_canonical (block := block)
              (count := (decompose block (.apply constructor arguments)).count) fuel (decompose_canonical _ canonical)
              componentCanonical)
        | lambda binder body =>
            simp only [canonMultisetWith]
            exact multisetOf_canonical (least_canonical (block := block)
              (count := (decompose block (.lambda binder body)).count) fuel (decompose_canonical _ canonical)
              componentCanonical)
        | multiLambda arity binders body =>
            simp only [canonMultisetWith]
            exact multisetOf_canonical (least_canonical (block := block)
              (count := (decompose block (.multiLambda arity binders body)).count) fuel
              (decompose_canonical _ canonical) componentCanonical)

omit laws in
/-- **The canonical form of a term without display names has none.** -/
theorem canon_canonical {process : Pattern} (canonical : process.hasCanonicalBinderMetadata = true) :
    (canon block process).hasCanonicalBinderMetadata = true :=
  (canonWith_canonical (block := block) _).1 process canonical

end Mettapedia.GSLT.LanguageDef.RestrictionBlocks
