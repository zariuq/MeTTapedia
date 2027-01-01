module

public import Mettapedia.OSLF.Framework.ObserverMixedEquations
public import Mettapedia.OSLF.MeTTaIL.EquationalScopedMatchingInstances
public import Mettapedia.OSLF.MeTTaIL.ScopedInstantiationAlpha

/-!
# The structural equation profile for mixed experiments

This is the equality used by the scoped matching instances. It admits
renaming display binders and presenting an unordered collection differently
at arbitrary depth. It retains de Bruijn indices, bag multiplicities, vector
order and every constructor. No collection unit, flattening or process
reduction is included. We give both a generators theorem and stability of
the actual scoped eliminations.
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

open CanonicalBags EquationalScopedMatching

def structural : Setoid Pattern where
  r := Alike
  iseqv := ⟨Alike.refl,fun h => Eq.symm h,fun h g => Eq.trans h g⟩

def normal (p : Pattern) := canon p.eraseBinderMetadata

theorem structural_normal : structural.r p q ↔ normal p = normal q := Iff.rfl

def rearrange (p q : Pattern) : Prop := Pattern.AlphaEquiv p q ∨ BagStep p q

theorem structural_iff : structural.r p q ↔ Relation.EqvGen rearrange p q := by
  constructor
  · intro h
    have chain := (canon_iff _ _).mp (structural_normal.mp h)
    have lift {x y : Pattern} (r : Relation.EqvGen BagStep x y) :
        Relation.EqvGen rearrange x y := by
      induction r with
      | rel _ _ step => exact .rel _ _ (.inr step)
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih jh => exact .trans _ _ _ ih jh
    have erase (x : Pattern) : Relation.EqvGen rearrange x x.eraseBinderMetadata :=
      .rel _ _ (.inl (Pattern.eraseBinderMetadata_idempotent x).symm)
    exact .trans _ _ _ (erase _) (.trans _ _ _ (lift chain) (.symm _ _ (erase _)))
  · intro chain
    induction chain with
    | rel _ _ step =>
      cases step with
      | inl a => exact congrArg canon a
      | inr b => exact alike_of_same (same_of_bagStep b)
    | refl => exact structural.refl _
    | symm _ _ _ ih => exact structural.symm ih
    | trans _ _ _ _ _ ih jh => exact structural.trans ih jh

theorem normal_bag (xs : List Pattern) :
    normal (bag xs) = bag (arrange .hashBag (xs.map normal)) := by
  simp only [normal,bag,Pattern.eraseBinderMetadata,Pattern.eraseBinderMetadataList_eq_map,
    canon_collection,List.map_map]
  rfl

theorem structural_bag : structural.r (bag xs) (bag ys) ↔
    (xs.map normal).Perm (ys.map normal) := by
  rw [structural_normal,normal_bag,normal_bag]
  simp only [bag,Pattern.collection.injEq,true_and,and_true]
  exact ⟨fun h => presents_of_arrange_eq h,arrange_perm rfl⟩

theorem structural_laws : Respects structural where
  constructor_congr c xs ys rel := by
    change Same _ _
    simp only [Pattern.eraseBinderMetadata,Pattern.eraseBinderMetadataList_eq_map]
    exact same_apply_congr _ (List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr rel))
  abstraction_congr a b _ _ h := same_lambda_congr none h
  multiple_congr n as bs _ _ h := same_multiLambda_congr n [] h
  member_congr h t := by
    apply structural_bag.mpr
    simp only [List.map_cons,structural_normal.mp h]
    exact .cons _ (structural_bag.mp t)
  permutation h := structural_bag.mpr (h.map _)

theorem structural_lift (offset amount : ℕ) (e : structural.r p q) :
    structural.r (liftBVars offset amount p) (liftBVars offset amount q) := by
  change Same (Pattern.eraseBinderMetadata _) (Pattern.eraseBinderMetadata _)
  rw [eraseBinderMetadata_liftBVars,eraseBinderMetadata_liftBVars]
  exact same_map (fun step => same_of_bagStep (step.liftBVars _ _)) e

theorem structural_instantiate {v w : Pattern} (arg : structural.r v w) (body : structural.r p q) :
    structural.r (instantiateBVar v p) (instantiateBVar w q) := by
  change Same (Pattern.eraseBinderMetadata _) (Pattern.eraseBinderMetadata _)
  rw [ScopedRuleMatching.erase_instantiateBVar,ScopedRuleMatching.erase_instantiateBVar]
  exact instantiateBVar_same arg body

theorem structural_instantiateMany (args : List.Forall₂ structural.r xs ys)
    (body : structural.r p q) (offset : ℕ) :
    structural.r (Many.instantiate p offset xs) (Many.instantiate q offset ys) := by
  induction args generalizing offset with
  | nil => exact body
  | cons h _ ih => exact structural_instantiate (structural_lift 0 offset h) (ih (offset+1))

end Mixed

end Mettapedia.OSLF.Framework.ObserverExtension.Scoped

