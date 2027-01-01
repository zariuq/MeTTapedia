module

public import Mettapedia.OSLF.Framework.ObserverDeclaredReconstruction
public import Mettapedia.OSLF.Framework.ObserverMixedHeadCheck

/-!
# Removing the term-level coverage premise for unary signatures

If every ordinary declaration exposes object sorts or ordinary binding
telescopes, and every bare collection is a parallel bag, then object
typing already implies membership in the instrument fragment. Schema
nodes such as pending substitutions and collection tails are excluded
by the source theory's existing object-language predicate.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.ObserverExtension.Scoped

open Mettapedia.OSLF.MeTTaIL
open Syntax Match MatchSpec Engine ContextualStep ReflectiveCanonical ReflectiveSubstitution
open ObserverReconstruction

open Substitution

namespace Mixed

variable {base : BasePremiseEvaluator} {lang : LanguageDef.Source} {cut : CollType}
  {p q : Pattern} {xs ys : List Pattern}

namespace Declared

open DerivedContexts
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.EquationSemantics (DerivedInstance AlgebraRule SortedAt)

variable {source : LanguageDef.Source} {env : RelationEnv}

def ordinarySort : TypeExpr → Bool
  | .base _ => true
  | .arrow (.base _) c => ordinarySort c
  | _ => false

def ordinaryFields (r : GrammarRule) :=
  r.params.all fun d => ((parameterType? d).map ordinarySort).getD false

theorem ordinary_object {ty : TypeExpr} (h : ordinarySort ty = true) :
    objectSort ty = true := by
  induction ty with
  | base => rfl
  | arrow d c _ ih =>
    cases d <;> try cases h
    exact ih h
  | _ => cases h

structure Unary (source : LanguageDef.Source) : Prop extends Signature source where
  ordinary : ∀ r ∈ source.terms, ¬ UsesBareCollection r → ordinaryFields r = true
  collections : ∀ r ∈ source.terms, ∀ n k e,
    r.bareParams = [.simple n (.collection k e)] → k = .hashBag

theorem member_object (h : isObjectPatternList xs = true) (m : p ∈ xs) :
    isObjectPattern p = true := by
  induction xs with
  | nil => cases m
  | cons a xs ih =>
    have both := Bool.and_eq_true_iff.mp h
    rcases List.mem_cons.mp m with rfl|tail
    · exact both.1
    · exact ih both.2 tail

variable {free : FreeTypeContext} {Γ : List TypeExpr} {ty : TypeExpr}

theorem Unary.fragment (s : Unary source) (typed : HasType source free Γ p ty)
    (obj : isObjectPattern p = true) (regular : ordinarySort ty = true) :
    Fragment [] p := by
  induction p using Pattern.inductionOn generalizing Γ ty with
  | hbvar => exact .bound _
  | hfvar => exact .parameter _
  | happly c xs ih =>
    cases typed with
    | @constructor _ r _ member ordinary args =>
      refine .constructor ?_
      intro p hp
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hp
      have valid : i < r.params.length := args.length_eq ▸ hi
      obtain ⟨a,t,h,_,decl,ht⟩ := argument_at args (List.getElem?_eq_getElem valid)
      have e := Option.some.inj (h.symm.trans (List.getElem?_eq_getElem hi))
      subst a
      have field := List.all_eq_true.mp (s.ordinary r member ordinary) _ (List.getElem_mem valid)
      exact ih _ hp ht (member_object obj hp)
        (by simpa only [decl,Option.map_some,Option.getD_some] using field)
  | hlambda _ _ ih =>
    cases typed with
    | @lambda _ _ _ dom cod body =>
      cases dom <;> try cases regular
      exact .abstraction (ih body obj regular)
  | hmultiLambda =>
    cases typed with
    | multiLambda => cases regular
  | hsubst => cases obj
  | hcollection k xs rest ih =>
    have closed : rest = none := by cases rest <;> simp [isObjectPattern] at obj ⊢
    subst rest
    cases typed with
    | collection => cases regular
    | collectionConstructor member args typed =>
      obtain rfl := s.collections _ member _ _ _ args
      obtain ⟨rfl,_⟩ := s.carriers _ member _ _ args
      exact .collection fun p hp =>
        ih _ hp (Sorted.elements_iff.mp typed p hp) (member_object obj hp) rfl

theorem Unary.all_objects (s : Unary source) (cov : Covers source lang cut [])
    {i : Sorted.Context} {x y : State (At source free) i}
    (ordinary : ordinarySort i.2 = true) (obj : isObjectPattern x.val = true) :
    ((model base lang cut env source free).Bisimilar i x y ↔
      ReferenceStep.Equivalent env source x.val.eraseBinderMetadata y.val.eraseBinderMetadata) ∧
    (GSLT.HigherOrderModal.Equivalent (model base lang cut env source free) i x y ↔
      ReferenceStep.Equivalent env source x.val.eraseBinderMetadata y.val.eraseBinderMetadata) :=
  reconstruction s.toSignature cov (s.fragment x.property.1 obj ordinary)

end Declared

end Mixed

end Mettapedia.OSLF.Framework.ObserverExtension.Scoped

