import Mettapedia.GSLT.LanguageDef.RestrictionBlocks.ReplicationPresentations
import Mettapedia.GSLT.LanguageDef.RestrictionBlocks.ReplicationMultisets
import Mettapedia.GSLT.LanguageDef.RestrictionBlocks.Substitution

/-!
# Guarded sums and canonical step infrastructure for restriction blocks with replication

This module collects the shared canonical-reading, inversion, substitution, and guarded-sum
normal-form infrastructure for process calculi presented as `ReplicationLanguage`s in the
restriction-block framework:

1. **General `ReplicationLanguage` canonical-reading & step infrastructure**:
   - `Prenex` extensionality (`prenex_ext`), alike-reading congruence (`recanon_eq_of_alike`),
     and uniform `canonP` evaluation on unary, binary, and ternary constructor applications.
   - Generic inversion of `recanon` on non-restriction, non-multiset constructor applications
     (`recanon_apply_inversion` and its arity-1/2/3 specializations), unifying component
     recovery across input, output, action, co-action, and silent prefixes.
   - Generic variable-only sort inversion (`var_of_typed_no_ctor`) for name sorts with no
     object constructors.
   - Generic equivalence transport through `canonArgument (canonicalOf block)` and
     `canonicalOf block` (`canonArgument_canonicalOf_equivalent`, `continuation_equivalent`,
     `canonicalOf_canonR_equivalent`).
   - Single-binder instantiation preservation (`hasType_instantiateBVar`,
     `isObject_instantiateBVar`), canonical binder metadata (`binder_of_typed_pair`), and
     parallel/restriction preservation helpers (`raw_par_typed_object`, `raw_res_typed_object`,
     `step_block_par`, `step_block_res`).
2. **Guarded-sum normal forms (`GuardedSumSpec`)**:
   For any calculus whose unique named multiset constructor `sumLabel` forms a process from a
   hash-bag of guards of sort `guardSort` (e.g., CCS with guarded summation and replication,
   or the π-calculus with guarded sums), every typed guard is atomic and plain
   (`guard_facts`), every nonempty typed sum canonicalizes to the sum of its normalized
   canonical summands (`canonR_sum`), `recanon` reflects sums (`sum_of_recanon`), and any
   component read alike to a sum's canonical form is itself a sum exposing a matching summand
   for each original summand (`matched_summand`).

## References

- R. Milner, *Communication and Concurrency*, Prentice Hall International, 1989
  (guarded summation, restriction, and structural congruence in CCS).
- R. Milner, J. Parrow, and D. Walker, *A Calculus of Mobile Processes, I & II*,
  Information and Computation 100(1):1–77, 1992 (guarded sums, replication, and reduction).
- R. Milner, *Functions as Processes*, Mathematical Structures in Computer Science
  2(2):119–141, 1992 (structural congruence and replication unfolding).
- D. Sangiorgi and D. Walker, *The π-calculus: A Theory of Mobile Processes*,
  Cambridge University Press, 2001, Ch. 1–2 (prenex normal forms and guarded choice).
- L. G. Meredith and M. Stay, *Operational Semantics in Logical Form*, 2020–2023
  (generalized rewrite theories over multiset collections).
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.RestrictionBlocks.GuardedSums

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.ContextSubstitution (substitute_single_eq_instantiateBVar)
open Mettapedia.OSLF.MeTTaIL.Substitution (instantiateBVar)
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (FreeIn freeIn_apply freeIn_collection)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (engineBasePremises)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.EquationSemantics (EquationEquiv DerivedInstance derivedInstance_equivalent)
open Mettapedia.GSLT.LanguageDef.BagNormalForm (elementsHaveType_iff isObjectPatternList_iff)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks.Prenex

/-! ## List and Prenex utilities -/

/-- A list split around its member at an index. -/
theorem split_at {α : Type} (elements : List α) (index : Nat) (inside : index < elements.length) :
    elements = elements.take index ++ elements[index] :: elements.drop (index + 1) := by
  rw [List.getElem_cons_drop inside, List.take_append_drop]

theorem getElem_split {α : Type} (before after : List α) (element : α) :
    (before ++ element :: after)[before.length]'(by simp) = element := by
  simp

/-- The two selected members of a bag moved to the front. -/
theorem perm_two {α : Type} (elements : List α) (first : Nat) (firstInside : first < elements.length)
    (second : Nat) (secondInside : second < (elements.eraseIdx first).length) :
    elements.Perm (elements[first] :: (elements.eraseIdx first)[second] ::
      (elements.eraseIdx first).eraseIdx second) :=
  (perm_getElem_eraseIdx elements first firstInside).trans
    ((perm_getElem_eraseIdx (elements.eraseIdx first) second secondInside).cons _)

theorem prenex_ext {first second : Prenex} (count : first.count = second.count)
    (components : first.components = second.components) : first = second := by
  cases first
  cases second
  simp_all

/-- Alike components read again alike. -/
theorem recanon_eq_of_alike {block : ReplicationBlock} {first second : Pattern}
    (alike : AlikeR block first second) :
    recanon block first = recanon block second := by
  have read := alike.2.2.1 id Function.injective_id
  rwa [rename_id, rename_id] at read

/-! ## Variables, arities, and canonical readings -/

theorem canonP_var (block : ReplicationBlock) {name : Pattern}
    (isVar : (∃ index, name = .bvar index) ∨ ∃ name', name = .fvar name') :
    canonP block name = Prenex.atom name := by
  rcases isVar with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl

theorem canonArgument_var (block : ReplicationBlock) {name : Pattern}
    (isVar : (∃ index, name = .bvar index) ∨ ∃ name', name = .fvar name') :
    canonArgument (canonicalOf block) name = name := by
  rcases isVar with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl

/-- An application of one argument other than restriction, replication, and empty-unit multisets
reads canonically as one component. -/
theorem canonP_single (block : ReplicationBlock) (label : String) (argument : Pattern)
    (notRestrict : label ≠ block.restrict) (notReplicate : label ≠ block.replicate)
    (notEmpty : label ∉ block.emptyUnits) :
    canonP block (.apply label [argument]) =
      Prenex.atom (.apply label [argumentOf block label argument (canonP block argument)]) := by
  rw [canonP_apply (by simp) (fun _ _ same => notRestrict same.1) (fun _ _ same => notReplicate same.1)
    (fun _ _ _ listed => absurd listed notEmpty)]
  rw [canonsP, canonsP]
  rfl

/-- An application of two arguments reads canonically as one component with canonical arguments. -/
theorem canonP_pair (block : ReplicationBlock) (label : String) (first second : Pattern) :
    canonP block (.apply label [first, second]) =
      Prenex.atom (.apply label (List.zipWith (argumentOf block label) [first, second]
        (canonsP block [first, second]))) :=
  canonP_apply (by simp) (by simp) (by simp) (by simp)

/-- An application of three arguments reads canonically as one component with canonical arguments. -/
theorem canonP_triple (block : ReplicationBlock) (label : String) (first second third : Pattern) :
    canonP block (.apply label [first, second, third]) =
      Prenex.atom (.apply label (List.zipWith (argumentOf block label) [first, second, third]
        (canonsP block [first, second, third]))) :=
  canonP_apply (by simp) (by simp) (by simp) (by simp)

theorem canonP_single_ne_nil (block : ReplicationBlock) (label : String) (argument : Pattern)
    (notRestrict : label ≠ block.restrict) (notReplicate : label ≠ block.replicate)
    (notEmpty : label ∉ block.emptyUnits) :
    canonP block (.apply label [argument]) ≠ Prenex.nil := by
  rw [canonP_single block label argument notRestrict notReplicate notEmpty]
  simp [Prenex.atom, Prenex.nil]

theorem canonP_pair_ne_nil (block : ReplicationBlock) (label : String) (first second : Pattern) :
    canonP block (.apply label [first, second]) ≠ Prenex.nil := by
  rw [canonP_pair]
  simp [Prenex.atom, Prenex.nil]

theorem canonP_triple_ne_nil (block : ReplicationBlock) (label : String) (first second third : Pattern) :
    canonP block (.apply label [first, second, third]) ≠ Prenex.nil := by
  rw [canonP_triple]
  simp [Prenex.atom, Prenex.nil]

/-- A typed object of a collection type in a base-sort context is a closed collection of that kind. -/
theorem collection_none_of_typed {language : LanguageDef} {free : FreeTypeContext} {bound : List TypeExpr}
    (context : BaseContext free bound) {argument : Pattern} {kind : CollType} {elementType : TypeExpr}
    (typed : HasType language free bound argument (.collection kind elementType))
    (object : isObjectPattern argument = true) :
    ∃ elements, argument = .collection kind elements none := by
  obtain ⟨kind', elements, rest, rfl⟩ := RestrictionBlocks.collection_of_typed context typed object
  rcases hasType_collection_inversion typed with ⟨elementType', typeIs, -⟩ | ⟨rule, -, -, -, -, typeIs, -⟩
  · simp only [TypeExpr.collection.injEq] at typeIs
    obtain ⟨rfl, -⟩ := typeIs
    have restNone : rest = none := by
      simp only [isObjectPattern, Bool.and_eq_true, Option.isNone_iff_eq_none] at object
      exact object.1
    subst restNone
    exact ⟨elements, rfl⟩
  · cases typeIs

/-- A typed object term of a sort with no constructors (and distinct from the process sort) is a
bound or free variable. -/
theorem var_of_typed_no_ctor {language : LanguageDef} {block : Block} [sig : BlockSignature language block]
    {free : FreeTypeContext} {bound : List TypeExpr} {sort : String} {term : Pattern}
    (notProc : sort ≠ block.proc)
    (noCtor : ∀ rule ∈ language.terms, rule.category ≠ sort)
    (typed : HasType language free bound term (.base sort))
    (object : isObjectPattern term = true) :
    (∃ index, term = .bvar index) ∨ ∃ name', term = .fvar name' := by
  cases term with
  | bvar index => exact .inl ⟨index, rfl⟩
  | fvar name' => exact .inr ⟨name', rfl⟩
  | lambda => cases typed
  | multiLambda => cases typed
  | subst => simp [isObjectPattern] at object
  | apply =>
      obtain ⟨rule, member, -, -, typeIs, -⟩ := hasType_apply_inversion typed
      simp only [TypeExpr.base.injEq] at typeIs
      exact absurd typeIs.symm (noCtor rule member)
  | collection =>
      have sortIs := (sig.bag_members typed).2.1
      exact absurd sortIs notProc

/-- A typed argument read canonically is equivalent to itself. -/
theorem canonArgument_canonicalOf_equivalent {language : LanguageDef} {block : ReplicationBlock}
    [ReplicationLanguage language block] {free : FreeTypeContext} {bound : List TypeExpr}
    (context : BaseContext free bound) {argument : Pattern} {sort : String}
    (typed : HasType language free bound argument (.base sort)) :
    EquationEquiv (engineBasePremises RelationEnv.empty) language
      (canonArgument (canonicalOf block) argument) argument := by
  cases argument with
  | lambda => cases typed
  | multiLambda => cases typed
  | bvar => exact .refl _
  | fvar => exact .refl _
  | subst => exact .refl _
  | apply => exact .symm _ _ (canonicalOf_sound (block := block) context typed).2.toEquationEquiv
  | collection => exact .symm _ _ (canonicalOf_sound (block := block) context typed).2.toEquationEquiv

/-- Terms of a base sort whose canonical arguments match the canonical argument of `canonR` are
equivalent. -/
theorem continuation_equivalent {language : LanguageDef} {block : ReplicationBlock}
    [ReplicationLanguage language block] {free : FreeTypeContext} {bound : List TypeExpr}
    (context : BaseContext free bound) {sort : String} {shown original : Pattern}
    (shownTyped : HasType language free bound shown (.base sort))
    (originalTyped : HasType language free bound original (.base sort))
    (read : canonArgument (canonicalOf block) shown =
      canonArgument (canonicalOf block) (canonR block original)) :
    EquationEquiv (engineBasePremises RelationEnv.empty) language shown original := by
  obtain ⟨canonTyped, toCanon⟩ := canonR_sound (block := block) context originalTyped
  have shownSide := canonArgument_canonicalOf_equivalent (block := block) context shownTyped
  have originalSide := canonArgument_canonicalOf_equivalent (block := block) context canonTyped
  rw [read] at shownSide
  exact .trans _ _ _ (.symm _ _ shownSide) (.trans _ _ _ originalSide (.symm _ _ toCanon.toEquationEquiv))

/-- Terms whose `canonicalOf` readings match `canonicalOf (canonR _)` are equivalent. -/
theorem canonicalOf_canonR_equivalent {language : LanguageDef} {block : ReplicationBlock}
    [ReplicationLanguage language block] {free : FreeTypeContext} {bound : List TypeExpr}
    (context : BaseContext free bound) {sort : String} {shown original : Pattern}
    (shownTyped : HasType language free bound shown (.base sort))
    (originalTyped : HasType language free bound original (.base sort))
    (read : canonicalOf block shown = canonicalOf block (canonR block original)) :
    EquationEquiv (engineBasePremises RelationEnv.empty) language shown original := by
  have toCanonical := (canonicalOf_sound (block := block) context shownTyped).2.toEquationEquiv
  obtain ⟨canonRTyped, toCanonR⟩ := canonR_sound (block := block) context originalTyped
  have canonRCanonical := (canonicalOf_sound (block := block) context canonRTyped).2.toEquationEquiv
  rw [read] at toCanonical
  exact .trans _ _ _ toCanonical (.trans _ _ _ (.symm _ _ canonRCanonical) (.symm _ _ toCanonR.toEquationEquiv))

/-- Generic inversion of `recanon` when the result is an application of a non-restriction,
non-multiset constructor label. -/
theorem recanon_apply_inversion {language : LanguageDef} {block : ReplicationBlock}
    {free : FreeTypeContext} {bound : List TypeExpr} {shown : Pattern} {sort label : String}
    {outArgs : List Pattern}
    (typed : HasType language free bound shown (.base sort))
    (notRestrict : label ≠ block.restrict)
    (notMultiset : label ∉ block.multisets)
    (read : recanon block shown = .apply label outArgs) :
    ∃ args, shown = .apply label args ∧ args.map (canonArgument (canonicalOf block)) = outArgs := by
  cases shown with
  | apply label' args =>
      by_cases isRestrict : label' = block.restrict
      · subst isRestrict
        rw [recanon_apply_restrict] at read
        simp only [Pattern.apply.injEq] at read
        exact absurd read.1.symm notRestrict
      by_cases listed : label' ∈ block.multisets
      · rw [recanon_apply_multiset isRestrict listed] at read
        simp only [Pattern.apply.injEq] at read
        exact absurd (read.1 ▸ listed) notMultiset
      · rw [recanon_apply_other isRestrict listed] at read
        simp only [Pattern.apply.injEq] at read
        obtain ⟨rfl, mapped⟩ := read
        exact ⟨args, rfl, mapped⟩
  | collection _ _ _ => rw [recanon_collection] at read; cases read
  | lambda _ _ => rw [recanon_lambda] at read; cases read
  | bvar _ => rw [recanon_bvar] at read; cases read
  | fvar _ => rw [recanon_fvar] at read; cases read
  | subst _ _ => rw [recanon_subst] at read; cases read
  | multiLambda => cases typed

theorem recanon_apply_inversion₁ {language : LanguageDef} {block : ReplicationBlock}
    {free : FreeTypeContext} {bound : List TypeExpr} {shown : Pattern} {sort label : String}
    {r₁ : Pattern}
    (typed : HasType language free bound shown (.base sort))
    (notRestrict : label ≠ block.restrict) (notMultiset : label ∉ block.multisets)
    (read : recanon block shown = .apply label [r₁]) :
    ∃ a₁, shown = .apply label [a₁] ∧ canonArgument (canonicalOf block) a₁ = r₁ := by
  obtain ⟨args, rfl, mapped⟩ := recanon_apply_inversion typed notRestrict notMultiset read
  have hlen : args.length = 1 := by simpa using congrArg List.length mapped
  obtain ⟨a₁, rfl⟩ := List.length_eq_one_iff.mp hlen
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at mapped
  exact ⟨a₁, rfl, mapped⟩

theorem recanon_apply_inversion₂ {language : LanguageDef} {block : ReplicationBlock}
    {free : FreeTypeContext} {bound : List TypeExpr} {shown : Pattern} {sort label : String}
    {r₁ r₂ : Pattern}
    (typed : HasType language free bound shown (.base sort))
    (notRestrict : label ≠ block.restrict) (notMultiset : label ∉ block.multisets)
    (read : recanon block shown = .apply label [r₁, r₂]) :
    ∃ a₁ a₂, shown = .apply label [a₁, a₂] ∧
      canonArgument (canonicalOf block) a₁ = r₁ ∧ canonArgument (canonicalOf block) a₂ = r₂ := by
  obtain ⟨args, rfl, mapped⟩ := recanon_apply_inversion typed notRestrict notMultiset read
  have hlen : args.length = 2 := by simpa using congrArg List.length mapped
  obtain ⟨a₁, a₂, rfl⟩ := List.length_eq_two.mp hlen
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at mapped
  exact ⟨a₁, a₂, rfl, mapped.1, mapped.2⟩

theorem recanon_apply_inversion₃ {language : LanguageDef} {block : ReplicationBlock}
    {free : FreeTypeContext} {bound : List TypeExpr} {shown : Pattern} {sort label : String}
    {r₁ r₂ r₃ : Pattern}
    (typed : HasType language free bound shown (.base sort))
    (notRestrict : label ≠ block.restrict) (notMultiset : label ∉ block.multisets)
    (read : recanon block shown = .apply label [r₁, r₂, r₃]) :
    ∃ a₁ a₂ a₃, shown = .apply label [a₁, a₂, a₃] ∧
      canonArgument (canonicalOf block) a₁ = r₁ ∧
      canonArgument (canonicalOf block) a₂ = r₂ ∧
      canonArgument (canonicalOf block) a₃ = r₃ := by
  obtain ⟨args, rfl, mapped⟩ := recanon_apply_inversion typed notRestrict notMultiset read
  have hlen : args.length = 3 := by simpa using congrArg List.length mapped
  obtain ⟨a₁, a₂, a₃, rfl⟩ := List.length_eq_three.mp hlen
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at mapped
  exact ⟨a₁, a₂, a₃, rfl, mapped.1, mapped.2.1, mapped.2.2⟩

/-! ## Single-binder instantiation and bag/step preservation helpers -/

theorem hasType_instantiateBVar {language : LanguageDef} {free : FreeTypeContext} {bound : List TypeExpr}
    {argTy bodyTy : TypeExpr} {datum body : Pattern}
    (bodyTyped : HasType language free (argTy :: bound) body bodyTy)
    (datumTyped : HasType language free bound datum argTy) :
    HasType language free bound (instantiateBVar datum body) bodyTy := by
  rw [← substitute_single_eq_instantiateBVar]
  refine HasType.substituteBoundOnSupport bodyTyped _ fun index type _ lookup => ?_
  cases index with
  | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at lookup
      subst lookup
      exact datumTyped
  | succ index => exact HasType.bvar (by simpa using lookup)

theorem isObject_instantiateBVar {datum body : Pattern}
    (bodyObject : isObjectPattern body = true) (datumObject : isObjectPattern datum = true) :
    isObjectPattern (instantiateBVar datum body) = true := by
  rw [← substitute_single_eq_instantiateBVar]
  refine isObject_substitute _ (fun index => ?_) bodyObject
  cases index with
  | zero => exact datumObject
  | succ => rfl

/-- Canonical binder metadata forces the binder annotation on a typed binary constructor whose
second argument is a lambda to be `none`. -/
theorem binder_of_typed_pair {language : LanguageDef} {block : Block} [BlockSignature language block]
    {free : FreeTypeContext} {bound : List TypeExpr} {sort label : String}
    {first body : Pattern} {binder : Option String}
    (typed : HasType language free bound (.apply label [first, .lambda binder body]) (.base sort))
    (object : isObjectPattern (.apply label [first, .lambda binder body]) = true) :
    binder = none := by
  have canonical := (metadata_of_typed (block := block) _ typed object).1 ⟨_, rfl⟩
  simp only [Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList, Bool.and_true,
    Bool.and_eq_true, Option.isNone_iff_eq_none] at canonical
  exact canonical.2.1

/-- Updating a typed object bag by replacing two elements at erased indices `i`, `j` with `a`, `b`
preserves typing and objectness. -/
theorem raw_cons2_bag_typed_object {language : LanguageDef} {block : Block} [BlockSignature language block]
    {free : FreeTypeContext} {bound : List TypeExpr} {elements : List Pattern} {tail : Option String}
    {i j : Nat} {a b : Pattern}
    (typed : HasType language free bound (.collection .hashBag elements tail) (.base block.proc))
    (object : isObjectPattern (.collection .hashBag elements tail) = true)
    (aTyped : HasType language free bound a (.base block.proc))
    (bTyped : HasType language free bound b (.base block.proc))
    (aObj : isObjectPattern a = true) (bObj : isObjectPattern b = true) :
    HasType language free bound (.collection .hashBag (a :: b :: (elements.eraseIdx i).eraseIdx j) none)
        (.base block.proc) ∧
      isObjectPattern (.collection .hashBag (a :: b :: (elements.eraseIdx i).eraseIdx j) none) = true := by
  have members := members_of_bag (block := block) typed
  have objects := bag_objects object
  refine ⟨bag_typed (block := block) (rest := none) fun element member => ?_,
    isObject_bag.mpr fun element member => ?_⟩
  · simp only [List.mem_cons] at member
    rcases member with rfl | rfl | inRest
    · exact aTyped
    · exact bTyped
    · exact members element (List.mem_of_mem_eraseIdx (List.mem_of_mem_eraseIdx inRest))
  · simp only [List.mem_cons] at member
    rcases member with rfl | rfl | inRest
    · exact aObj
    · exact bObj
    · exact objects element (List.mem_of_mem_eraseIdx (List.mem_of_mem_eraseIdx inRest))

/-- Equivalence of a bag obtained by replacing two elements at `i`, `j` with `a`, `b` against
`a :: b :: rest` under a permutation of the remaining elements. -/
theorem bagPerm_cons2_equiv {language : LanguageDef} {block : Block} [BlockSignature language block]
    {free : FreeTypeContext} {bound : List TypeExpr} {components rest : List Pattern} {i j : Nat} {a b : Pattern}
    (members : Members language block free bound components)
    (aTyped : HasType language free bound a (.base block.proc))
    (bTyped : HasType language free bound b (.base block.proc))
    (restPerm : ((components.eraseIdx i).eraseIdx j).Perm rest) :
    EquationEquiv (engineBasePremises RelationEnv.empty) language
      (.collection .hashBag (a :: b :: (components.eraseIdx i).eraseIdx j) none)
      (.collection .hashBag (a :: b :: rest) none) := by
  have contractumMembers : Members language block free bound (a :: b :: (components.eraseIdx i).eraseIdx j) := by
    intro element member
    simp only [List.mem_cons] at member
    rcases member with rfl | rfl | inRest
    · exact aTyped
    · exact bTyped
    · exact members element (List.mem_of_mem_eraseIdx (List.mem_of_mem_eraseIdx inRest))
  exact derivedInstance_equivalent (DerivedInstance.bagPerm_of_sorted
    ⟨free, bound, bag_typed (block := block) (rest := none) contractumMembers⟩ ((restPerm.cons _).cons _))

/-- Equivalence of a bag obtained by replacing one element at `i` with `a` against `a :: rest`. -/
theorem bagPerm_cons1_equiv {language : LanguageDef} {block : Block} [BlockSignature language block]
    {free : FreeTypeContext} {bound : List TypeExpr} {components rest : List Pattern} {i : Nat} {a : Pattern}
    (members : Members language block free bound components)
    (aTyped : HasType language free bound a (.base block.proc))
    (restPerm : (components.eraseIdx i).Perm rest) :
    EquationEquiv (engineBasePremises RelationEnv.empty) language
      (.collection .hashBag (a :: components.eraseIdx i) none)
      (.collection .hashBag (a :: rest) none) := by
  have contractumMembers : Members language block free bound (a :: components.eraseIdx i) := by
    intro element member
    rcases List.mem_cons.mp member with rfl | inRest
    · exact aTyped
    · exact members element (List.mem_of_mem_eraseIdx inRest)
  exact derivedInstance_equivalent (DerivedInstance.bagPerm_of_sorted
    ⟨free, bound, bag_typed (block := block) (rest := none) contractumMembers⟩ (restPerm.cons _))

/-- Equivalence of a bag `res ++ (components.eraseIdx i).eraseIdx j` against `res ++ rest`. -/
theorem bagPerm_append_erase2_equiv {language : LanguageDef} {block : Block} [BlockSignature language block]
    {free : FreeTypeContext} {bound : List TypeExpr} {components res rest : List Pattern} {i j : Nat}
    (members : Members language block free bound components)
    (resMembers : Members language block free bound res)
    (restPerm : ((components.eraseIdx i).eraseIdx j).Perm rest) :
    EquationEquiv (engineBasePremises RelationEnv.empty) language
      (.collection .hashBag (res ++ (components.eraseIdx i).eraseIdx j) none)
      (.collection .hashBag (res ++ rest) none) := by
  have contractumMembers : Members language block free bound (res ++ (components.eraseIdx i).eraseIdx j) := by
    intro element member
    rcases List.mem_append.mp member with inRes | inRest
    · exact resMembers element inRes
    · exact members element (List.mem_of_mem_eraseIdx (List.mem_of_mem_eraseIdx inRest))
  exact derivedInstance_equivalent (DerivedInstance.bagPerm_of_sorted
    ⟨free, bound, bag_typed (block := block) (rest := none) contractumMembers⟩ (restPerm.append_left res))

/-- Updating a typed object bag at one index preserves typing and objectness. -/
theorem raw_par_typed_object {language : LanguageDef} {block : Block} [BlockSignature language block]
    {free : FreeTypeContext} {bound : List TypeExpr} {elements : List Pattern} {tail : Option String}
    {i : Nat} (hi : i < elements.length) {target : Pattern}
    (typed : HasType language free bound (.collection .hashBag elements tail) (.base block.proc))
    (object : isObjectPattern (.collection .hashBag elements tail) = true)
    (inner : HasType language free bound elements[i] (.base block.proc) →
      isObjectPattern elements[i] = true →
      HasType language free bound target (.base block.proc) ∧ isObjectPattern target = true) :
    HasType language free bound (.collection .hashBag (target :: elements.eraseIdx i) none) (.base block.proc) ∧
      isObjectPattern (.collection .hashBag (target :: elements.eraseIdx i) none) = true := by
  have members := members_of_bag (block := block) typed
  have objects := bag_objects object
  obtain ⟨targetTyped, targetObject⟩ := inner (members _ (List.getElem_mem hi)) (objects _ (List.getElem_mem hi))
  refine ⟨bag_typed (block := block) (rest := none) fun element member => ?_, isObject_bag.mpr fun element member => ?_⟩
  · rcases List.mem_cons.mp member with rfl | inRest
    · exact targetTyped
    · exact members element (List.mem_of_mem_eraseIdx inRest)
  · rcases List.mem_cons.mp member with rfl | inRest
    · exact targetObject
    · exact objects element (List.mem_of_mem_eraseIdx inRest)

/-- Stepping under a restriction preserves typing and objectness. -/
theorem raw_res_typed_object {language : LanguageDef} {block : Block} [sig : BlockSignature language block]
    {free : FreeTypeContext} {bound : List TypeExpr} {binder : Option String} {source target : Pattern}
    (typed : HasType language free bound (.apply block.restrict [.lambda binder source]) (.base block.proc))
    (object : isObjectPattern (.apply block.restrict [.lambda binder source]) = true)
    (inner : HasType language free (.base block.name :: bound) source (.base block.proc) →
      isObjectPattern source = true →
      HasType language free (.base block.name :: bound) target (.base block.proc) ∧ isObjectPattern target = true) :
    HasType language free bound (.apply block.restrict [.lambda none target]) (.base block.proc) ∧
      isObjectPattern (.apply block.restrict [.lambda none target]) = true := by
  have bodyTyped := (sig.restriction_typed typed).1
  have bodyObject : isObjectPattern source = true := by rwa [isObject_restriction] at object
  obtain ⟨targetTyped, targetObject⟩ := inner bodyTyped bodyObject
  exact ⟨restricts_typed (block := block) 1 (by simpa [Prenex.restricts] using targetTyped),
    by rw [isObject_restriction]; exact targetObject⟩

/-- Lifting a `ReplicationStepAt` inside a parallel bag. -/
theorem step_block_par {language : LanguageDef} {block : ReplicationBlock} [ReplicationLanguage language block]
    {RawStep : Pattern → Pattern → Prop} (reactions : ReplicationReactions language block RawStep)
    {free : FreeTypeContext} {bound : List TypeExpr} (context : BaseContext free bound)
    {elements : List Pattern} {tail : Option String} {i : Nat} (hi : i < elements.length) {target : Pattern}
    (typed : HasType language free bound (.collection .hashBag elements tail) (.base block.proc))
    (object : isObjectPattern (.collection .hashBag elements tail) = true)
    (inner : BaseContext free bound →
      HasType language free bound elements[i] (.base block.proc) →
      isObjectPattern elements[i] = true →
      ∃ count redex rest, ReplicationStepAt reactions free bound elements[i] target count redex rest) :
    ∃ count redex rest,
      ReplicationStepAt reactions free bound (.collection .hashBag elements tail)
        (.collection .hashBag (target :: elements.eraseIdx i) none) count redex rest := by
  cases bag_tail_none object
  have members := members_of_bag (block := block.toBlock) typed
  have objects := bag_objects object
  obtain ⟨count, redex, rest, stepBlock⟩ :=
    inner context (members _ (List.getElem_mem hi)) (objects _ (List.getElem_mem hi))
  exact ⟨count, redex, _, ReactsAt.inBag i hi (reactions.result_members redex) typed objects stepBlock⟩

/-- Lifting a `ReplicationStepAt` under a restriction. -/
theorem step_block_res {language : LanguageDef} {block : ReplicationBlock} [lang : ReplicationLanguage language block]
    {RawStep : Pattern → Pattern → Prop} (reactions : ReplicationReactions language block RawStep)
    {free : FreeTypeContext} {bound : List TypeExpr} (context : BaseContext free bound)
    {binder : Option String} {source target : Pattern}
    (typed : HasType language free bound (.apply block.restrict [.lambda binder source]) (.base block.proc))
    (object : isObjectPattern (.apply block.restrict [.lambda binder source]) = true)
    (inner : BaseContext free (.base block.name :: bound) →
      HasType language free (.base block.name :: bound) source (.base block.proc) →
      isObjectPattern source = true →
      ∃ count redex rest, ReplicationStepAt reactions free (.base block.name :: bound) source target count redex rest) :
    ∃ count redex rest,
      ReplicationStepAt reactions free bound (.apply block.restrict [.lambda binder source])
        (.apply block.restrict [.lambda none target]) count redex rest := by
  cases restriction_binder (block := block.toBlock) typed
  have bodyTyped := (lang.toBlockSignature.restriction_typed typed).1
  have bodyObject : isObjectPattern source = true := by rwa [isObject_restriction] at object
  obtain ⟨count, redex, rest, stepBlock⟩ := inner (context.cons block.name) bodyTyped bodyObject
  exact ⟨count + 1, redex, rest, ReactsAt.restrict stepBlock⟩

/-! ## Guarded-sum restriction-block calculi -/

/-- Specification of a guarded-sum constructor in a `ReplicationLanguage`: a unique named multiset
`sumLabel` whose empty instance is inaction and whose summands are plain, atomic guards of sort
`guardSort`. -/
structure GuardedSumSpec (language : LanguageDef) (block : ReplicationBlock)
    [ReplicationLanguage language block] where
  sumLabel : String
  guardSort : String
  multisets_eq : block.multisets = [sumLabel]
  emptyUnits_eq : block.emptyUnits = [sumLabel]
  guard_ne_proc : guardSort ≠ block.proc
  sum_ne_restrict : sumLabel ≠ block.restrict
  sum_ne_unit : sumLabel ≠ block.unit
  sum_elementSort : ∀ {rule : GrammarRule} {parameterName elementSort : String},
    rule ∈ language.terms → rule.label = sumLabel →
    rule.params = [.simple parameterName (.collection .hashBag (.base elementSort))] →
    elementSort = guardSort
  guard_label_not_special : ∀ {free : FreeTypeContext} {bound : List TypeExpr}
    {label : String} {arguments : List Pattern},
    HasType language free bound (.apply label arguments) (.base guardSort) →
    label ≠ block.unit ∧ label ≠ block.restrict ∧ label ≠ block.replicate ∧ label ≠ sumLabel

namespace GuardedSumSpec

variable {language : LanguageDef} {block : ReplicationBlock} [lang : ReplicationLanguage language block]
variable (spec : GuardedSumSpec language block)

/-- A sum of guards built with `spec.sumLabel`. -/
def sumPat (guards : List Pattern) : Pattern :=
  .apply spec.sumLabel [.collection .hashBag guards none]

theorem sumFresh (spec : GuardedSumSpec language block) : block.replicate ∉ block.emptyUnits :=
  let _ := spec; replicate_not_emptyUnit (block := block) (language := language)

theorem sumRestrictFresh (spec : GuardedSumSpec language block) : block.replicate ≠ block.restrict :=
  let _ := spec; replicate_ne_restrict (block := block) (language := language)

theorem sum_ne_replicate : spec.sumLabel ≠ block.replicate := by
  intro same
  have h := spec.sumFresh
  rw [spec.emptyUnits_eq, same] at h
  exact h List.mem_cons_self

/-- **The summands of a typed sum are guards.** -/
theorem sum_guards {free : FreeTypeContext} {bound : List TypeExpr} {guards : List Pattern}
    (typed : HasType language free bound (spec.sumPat guards) (.base block.proc)) :
    ∀ guard ∈ guards, HasType language free bound guard (.base spec.guardSort) := by
  have listed : spec.sumLabel ∈ block.multisets := by rw [spec.multisets_eq]; simp
  obtain ⟨rule, member, labelIs, -, -, parameterName, elementSort, argument, params, -, argumentsIs, argumentTyped⟩ :=
    multiset_argument (block := block.toBlock) typed listed
  have sortIs : elementSort = spec.guardSort := spec.sum_elementSort member labelIs params
  subst sortIs
  simp only [List.cons.injEq, and_true] at argumentsIs
  subst argumentsIs
  rcases hasType_collection_inversion argumentTyped with ⟨elementType, typeIs, elementsTyped⟩ |
    ⟨rule', -, -, -, -, typeIs, -⟩
  · simp only [TypeExpr.collection.injEq, true_and] at typeIs
    subst typeIs
    exact elementsHaveType_iff.mp elementsTyped
  · cases typeIs

theorem object_of_sum {guards : List Pattern} (object : isObjectPattern (spec.sumPat guards) = true) :
    ∀ guard ∈ guards, isObjectPattern guard = true := by
  simp only [sumPat, isObjectPattern, isObjectPatternList, Bool.and_true, Option.isNone_none,
    Bool.true_and] at object
  exact isObjectPatternList_iff.mp object

theorem binds_of_sum {guards : List Pattern} (binds : restrictionsBind block.toBlock (spec.sumPat guards) = true) :
    ∀ guard ∈ guards, restrictionsBind block.toBlock guard = true := by
  simp only [sumPat, restrictionsBind, restrictionsBindList, Bool.and_true, Bool.and_eq_true] at binds
  rw [restrictionsBindList_eq_all, List.all_eq_true] at binds
  exact binds.2

theorem freeIn_sum {index : Nat} {guard : Pattern} {guards : List Pattern} (member : guard ∈ guards)
    (free : FreeIn index guard) : FreeIn index (spec.sumPat guards) :=
  freeIn_apply.mpr ⟨.collection .hashBag guards none, by simp, freeIn_collection.mpr ⟨guard, member, free⟩⟩

/-- **A typed guard is its own block, not replicated, and reads canonically as one component.** -/
theorem guard_facts {free : FreeTypeContext} {bound : List TypeExpr} {guard : Pattern}
    (typed : HasType language free bound guard (.base spec.guardSort))
    (object : isObjectPattern guard = true) :
    decompose block.toBlock guard = Prenex.atom guard ∧ isReplicated block guard = false ∧
      canonP block guard = Prenex.atom (canonR block guard) := by
  refine ⟨decompose_other typed spec.guard_ne_proc, ?_, ?_⟩
  · cases replicated : isReplicated block guard
    · rfl
    · obtain ⟨argument, rfl⟩ := isReplicated_shape replicated
      exact absurd rfl (spec.guard_label_not_special typed).2.2.1
  · cases guard with
    | bvar => rfl
    | fvar => rfl
    | apply label arguments =>
        obtain ⟨hUnit, hRestrict, hReplicate, hSum⟩ := spec.guard_label_not_special typed
        unfold canonR
        rw [canonP_apply (fun same => hUnit same.1) (fun _ _ same => hRestrict same.1)
          (fun _ _ same => hReplicate same.1)
          (fun _ _ _ listed => absurd (by rw [spec.emptyUnits_eq, List.mem_singleton] at listed; exact listed) hSum)]
        rfl
    | lambda => cases typed
    | multiLambda => cases typed
    | subst => simp [isObjectPattern] at object
    | collection =>
        have sortIs := (lang.toBlockSignature.bag_members typed).2.1
        exact absurd sortIs spec.guard_ne_proc

theorem canonsP_guards {free : FreeTypeContext} {bound : List TypeExpr} : ∀ {guards : List Pattern},
    (∀ guard ∈ guards, HasType language free bound guard (.base spec.guardSort)) →
    (∀ guard ∈ guards, isObjectPattern guard = true) →
    canonsP block guards = (guards.map (canonR block)).map Prenex.atom
  | [], _, _ => rfl
  | guard :: guards, typed, objects => by
      rw [canonsP, (spec.guard_facts (typed guard List.mem_cons_self) (objects guard List.mem_cons_self)).2.2,
        canonsP_guards (fun other member => typed other (List.mem_cons_of_mem _ member))
          (fun other member => objects other (List.mem_cons_of_mem _ member))]
      rfl

/-- **A typed nonempty sum reads canonically as the sum of the canonical block of its canonical
summands.** -/
theorem canonR_sum {free : FreeTypeContext} {bound : List TypeExpr} {guards : List Pattern}
    (typed : HasType language free bound (spec.sumPat guards) (.base block.proc))
    (object : isObjectPattern (spec.sumPat guards) = true) (nonempty : guards ≠ []) :
    canonR block (spec.sumPat guards) =
      spec.sumPat (normal block ⟨0, guards.map (canonR block)⟩).components := by
  have guardsTyped := spec.sum_guards typed
  have guardsObject := spec.object_of_sum object
  have guardsBind := spec.binds_of_sum (restrictionsBind_of_typed (block := block) _ typed)
  have bagIs : canonP block (.collection .hashBag guards none) =
      normal block ⟨0, guards.map (canonR block)⟩ := by
    simp only [canonP]
    rw [spec.canonsP_guards guardsTyped guardsObject, foldr_par_atoms]
  obtain ⟨guard, member⟩ := List.exists_mem_of_ne_nil guards nonempty
  have bagNotNil : canonP block (.collection .hashBag guards none) ≠ Prenex.nil :=
    canonP_bag_ne_nil spec.sumFresh spec.sumRestrictFresh guardsObject guardsBind
      ⟨guard, member, by
        rw [(spec.guard_facts (guardsTyped guard member) (guardsObject guard member)).2.2]
        simp [Prenex.atom, Prenex.nil]⟩
  unfold canonR
  rw [sumPat, canonP_apply (fun same => spec.sum_ne_unit same.1) (fun _ _ same => spec.sum_ne_restrict same.1)
    (fun _ _ same => spec.sum_ne_replicate same.1)
    (fun argument _ same _ => by
      simp only [List.cons.injEq, and_true] at same
      subst same
      exact bagNotNil)]
  have inMultisets : spec.sumLabel ∈ block.multisets := by rw [spec.multisets_eq]; simp
  simp only [canonsP, List.zipWith_cons_cons, List.zipWith_nil_right, argumentOf, bagIs, inMultisets,
    ite_true, multisetOf, normal_count_zero]
  rfl

/-- **A sum of atoms read again** is the sum of their canonical block. -/
theorem recanon_sum {guards : List Pattern}
    (atomic : ∀ guard ∈ guards, decompose block.toBlock guard = Prenex.atom guard) :
    recanon block (spec.sumPat guards) = spec.sumPat (normal block ⟨0, guards⟩).components := by
  have inMultisets : spec.sumLabel ∈ block.multisets := by rw [spec.multisets_eq]; simp
  rw [sumPat, recanon_apply_multiset spec.sum_ne_restrict inMultisets]
  simp only [List.map_cons, List.map_nil]
  rw [multisetPart_other (by simp) (by simp), decompose_bag, decomposeList_atoms atomic]
  simp [multisetOf, normal_count_zero, sumPat]

/-- **A typed process whose reading again is a sum is a sum.** -/
theorem sum_of_recanon {free : FreeTypeContext} {bound : List TypeExpr} (context : BaseContext free bound)
    {shown : Pattern} {guards : List Pattern}
    (typed : HasType language free bound shown (.base block.proc))
    (object : isObjectPattern shown = true) (read : recanon block shown = spec.sumPat guards) :
    ∃ shownGuards, shown = spec.sumPat shownGuards := by
  cases shown with
  | apply label arguments =>
      by_cases isRestrict : label = block.restrict
      · subst isRestrict
        rw [recanon_apply_restrict] at read
        simp only [sumPat, Pattern.apply.injEq] at read
        exact absurd read.1.symm spec.sum_ne_restrict
      by_cases listed : label ∈ block.multisets
      · have labelIs : label = spec.sumLabel := by
          rw [spec.multisets_eq, List.mem_singleton] at listed
          exact listed
        subst labelIs
        obtain ⟨rule, -, -, -, -, parameterName, elementSort, argument, -, -, argumentsIs, argumentTyped⟩ :=
          multiset_argument (block := block.toBlock) typed listed
        subst argumentsIs
        have argumentObject : isObjectPattern argument = true := by
          simpa [isObjectPattern, isObjectPatternList] using object
        obtain ⟨elements, rfl⟩ := collection_none_of_typed context argumentTyped argumentObject
        exact ⟨elements, rfl⟩
      · rw [recanon_apply_other isRestrict listed] at read
        simp only [sumPat, Pattern.apply.injEq] at read
        exact absurd (by rw [read.1, spec.multisets_eq]; simp) listed
  | collection _ _ _ => rw [recanon_collection] at read; cases read
  | lambda _ _ => rw [recanon_lambda] at read; cases read
  | bvar _ => rw [recanon_bvar] at read; cases read
  | fvar _ => rw [recanon_fvar] at read; cases read
  | subst _ _ => rw [recanon_subst] at read; cases read
  | multiLambda => cases typed

/-- **A component read alike to a typed sum's canonical form is a sum with a summand read again as
each summand of the sum read canonically.** -/
theorem matched_summand {free : FreeTypeContext} {bound : List TypeExpr} (context : BaseContext free bound)
    {shown : Pattern} {guards : List Pattern} {guard : Pattern}
    (shownTyped : HasType language free bound shown (.base block.proc))
    (shownObject : isObjectPattern shown = true)
    (sumTyped : HasType language free bound (spec.sumPat guards) (.base block.proc))
    (sumObject : isObjectPattern (spec.sumPat guards) = true) (member : guard ∈ guards)
    (alike : AlikeR block shown (canonR block (spec.sumPat guards))) :
    ∃ shownGuards, shown = spec.sumPat shownGuards ∧ ∃ shownGuard ∈ shownGuards,
      recanon block shownGuard = recanon block (canonR block guard) := by
  have guardsTyped := spec.sum_guards sumTyped
  have guardsObject := spec.object_of_sum sumObject
  have canonIs := spec.canonR_sum sumTyped sumObject (List.ne_nil_of_mem member)
  set canonical := (normal block ⟨0, guards.map (canonR block)⟩).components with canonicalIs
  have mappedFacts : ∀ component ∈ guards.map (canonR block),
      decompose block.toBlock component = Prenex.atom component ∧ isReplicated block component = false := by
    intro component inMapped
    obtain ⟨original, inGuards, rfl⟩ := List.mem_map.mp inMapped
    obtain ⟨atomic, plain, -⟩ := spec.guard_facts
      (canonR_sound (block := block) context (guardsTyped original inGuards)).1
      (isObject_canonR (block := block) (guardsObject original inGuards))
    exact ⟨atomic, plain⟩
  have mappedAtomic : (Prenex.mk 0 (guards.map (canonR block))).Atomic block.toBlock :=
    fun component inMapped => (mappedFacts component inMapped).1
  have canonicalPerm : canonical.Perm ((guards.map (canonR block)).map (recanon block)) :=
    normal_plain_perm spec.sumFresh spec.sumRestrictFresh mappedAtomic
      fun component inMapped => (mappedFacts component inMapped).2
  have canonicalAtomic : (Prenex.mk 0 canonical).Atomic block.toBlock :=
    normal_atomic spec.sumFresh spec.sumRestrictFresh mappedAtomic
  have canonicalPlain : ∀ component ∈ canonical, isReplicated block component = false := by
    intro component inCanonical
    obtain ⟨original, inMapped, rfl⟩ := List.mem_map.mp (canonicalPerm.subset inCanonical)
    rw [isReplicated_recanon]
    exact (mappedFacts original inMapped).2
  have readSame := recanon_eq_of_alike alike
  rw [canonIs, spec.recanon_sum canonicalAtomic] at readSame
  obtain ⟨shownGuards, rfl⟩ := spec.sum_of_recanon context shownTyped shownObject readSame
  have shownGuardsTyped := spec.sum_guards shownTyped
  have shownGuardsObject := spec.object_of_sum shownObject
  have shownAtomic : (Prenex.mk 0 shownGuards).Atomic block.toBlock := fun component inShown =>
    (spec.guard_facts (shownGuardsTyped component inShown) (shownGuardsObject component inShown)).1
  have shownPlain : ∀ component ∈ shownGuards, isReplicated block component = false :=
    fun component inShown =>
      (spec.guard_facts (shownGuardsTyped component inShown) (shownGuardsObject component inShown)).2.1
  rw [spec.recanon_sum shownAtomic] at readSame
  have sameNormal : normal block ⟨0, shownGuards⟩ = normal block ⟨0, canonical⟩ :=
    prenex_ext (by rw [normal_count_zero, normal_count_zero]) (by simpa [sumPat] using readSame)
  have readPerm := plain_reads_alike spec.sumFresh spec.sumRestrictFresh shownAtomic canonicalAtomic
    shownPlain canonicalPlain sameNormal
  have inCanonical : recanon block (canonR block guard) ∈ canonical :=
    canonicalPerm.symm.subset (List.mem_map_of_mem (List.mem_map_of_mem member))
  obtain ⟨shownGuard, inShownGuards, readIs⟩ :=
    List.mem_map.mp (readPerm.symm.subset (List.mem_map_of_mem inCanonical))
  refine ⟨shownGuards, rfl, shownGuard, inShownGuards, ?_⟩
  rw [readIs, recanon_recanon spec.sumFresh spec.sumRestrictFresh (idemUpTo_all spec.sumFresh spec.sumRestrictFresh _)]

/-- The label of a guard read again is its own. -/
theorem recanon_guard {free : FreeTypeContext} {bound : List TypeExpr} {label : String}
    {arguments : List Pattern}
    (typed : HasType language free bound (.apply label arguments) (.base spec.guardSort)) :
    recanon block (.apply label arguments) =
      .apply label (arguments.map (canonArgument (canonicalOf block))) := by
  obtain ⟨-, hRestrict, -, hSum⟩ := spec.guard_label_not_special typed
  exact recanon_apply_other hRestrict (by rw [spec.multisets_eq, List.mem_singleton]; exact hSum)

/-- **A sum with a guard reading as one component is one component**, read canonically as itself. -/
theorem canonP_sum_atom {guards : List Pattern} {guard : Pattern} (member : guard ∈ guards)
    (guardNotNil : canonP block guard ≠ Prenex.nil)
    (object : isObjectPattern (spec.sumPat guards) = true)
    (binds : restrictionsBind block.toBlock (spec.sumPat guards) = true) :
    canonP block (spec.sumPat guards) = Prenex.atom (canonR block (spec.sumPat guards)) ∧
      isReplicated block (canonR block (spec.sumPat guards)) = false := by
  have bagNotNil := canonP_bag_ne_nil spec.sumFresh spec.sumRestrictFresh
    (spec.object_of_sum object) (spec.binds_of_sum binds) ⟨guard, member, guardNotNil⟩
  unfold canonR
  rw [sumPat, canonP_apply (fun same => spec.sum_ne_unit same.1) (fun _ _ same => spec.sum_ne_restrict same.1)
    (fun _ _ same => spec.sum_ne_replicate same.1)
    (fun argument _ same _ => by
      simp only [List.cons.injEq, and_true] at same
      subst same
      exact bagNotNil)]
  refine ⟨rfl, ?_⟩
  simp [canonsP, Prenex.toPattern, Prenex.atom, Prenex.restricts, Prenex.body, isReplicated, spec.sum_ne_replicate]

/-- Extract closed-bag tail and guard typing/objectness for a summand at index `k` of a sum. -/
theorem sum_guard_at {free : FreeTypeContext} {bound : List TypeExpr} {guards : List Pattern} {sumTail : Option String}
    {k : Nat} (hk : k < guards.length)
    (typed : HasType language free bound (.apply spec.sumLabel [.collection .hashBag guards sumTail]) (.base block.proc))
    (object : isObjectPattern (.apply spec.sumLabel [.collection .hashBag guards sumTail]) = true) :
    sumTail = none ∧
      HasType language free bound guards[k] (.base spec.guardSort) ∧
      isObjectPattern guards[k] = true := by
  obtain rfl := bag_tail_none (kind := .hashBag) (elements := guards) (tail := sumTail)
    (by simpa [isObjectPattern, isObjectPatternList] using object)
  exact ⟨rfl, spec.sum_guards typed _ (List.getElem_mem hk), spec.object_of_sum object _ (List.getElem_mem hk)⟩

end GuardedSumSpec

end Mettapedia.GSLT.LanguageDef.RestrictionBlocks.GuardedSums
