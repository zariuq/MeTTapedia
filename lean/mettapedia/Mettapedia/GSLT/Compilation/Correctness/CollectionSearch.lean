module

public import Mettapedia.GSLT.Compilation.Correctness.OpenTypingSearch

/-!
# Structural equations from the grammar

A collection law requires a concrete typing. Permutation and contraction
use a declared element type. Flattening and units use the result category
and the algebra attached to the declaration. No law applies merely because
a term looks like a collection.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CollectionSearch

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef WellSorted EquationSemantics
open Mettapedia.OSLF.MeTTaIL.PatternEnumeration EquationSearch OpenTypingSearch OpenTypingSearch.Test

variable (lang : LanguageDef.Source)

def declaredKind (k : CollType) (xs : List Pattern) :
    Test (∃ r ∈ lang.terms, CollectionTypedAt lang r k xs) :=
  among lang.terms fun r => collection lang r k xs

def carrier (r : GrammarRule) (k : CollType) :
    Test (∃ name, r.params = [.simple name (.collection k (.base r.category))]) := by
  cases r.params with
  | nil => exact impossible (by simp)
  | cons p tail =>
    cases p with
    | simple name t =>
      exact (exactTest (t = .collection k (.base r.category) ∧ tail = [])).via (by simp)
    | _ => exact impossible (by simp)

def declaredUnit (r : GrammarRule) (a : CollectionAlgebra) :
    Test (∀ u, a.unit = some u → ∃ d ∈ lang.terms,
      d.label = u ∧ d.category = r.category ∧ d.params = []) := by
  cases h : a.unit with
  | none => exact known (by simp)
  | some u =>
    exact (among lang.terms fun d => exactTest
      (d.label = u ∧ d.category = r.category ∧ d.params = [])).via (by simp)

abbrev Operation := {r : GrammarRule // r ∈ lang.terms}

/-- An algebra law acts at one declaration. Its sort and head are fixed
before the contents and the law's other conditions are checked. -/
def enabled (r : Operation lang) (k : CollType) (xs : List Pattern)
    (P : CollectionAlgebra → Prop) (check : ∀ a, Test (P a)) :
    Test (∃ a, AlgebraRule lang r.val k a ∧ P a ∧
      SortedAt lang (collectionValue r.val k xs) r.val.category) := by
  cases h : r.val.algebra? with
  | none =>
    apply impossible
    rintro ⟨a,law,_⟩
    cases h.symm.trans law.declared
  | some a =>
    refine ((carrier r.val k).both ((declaredUnit lang r.val a).both
      ((check a).both (someTyping lang (collectionValue r.val k xs) (.base r.val.category))))).via ?_
    constructor
    · rintro ⟨shape,unit,p,t⟩
      exact ⟨a,⟨r.property,h,shape,unit⟩,p,t⟩
    · rintro ⟨b,law,p,t⟩
      obtain rfl := Option.some.inj (h.symm.trans law.declared)
      exact ⟨law.selfSorted,law.unitAuthored,p,t⟩

def flatten (r : Operation lang) (k : CollType) (xs : List Pattern) :=
  enabled lang r k xs (fun a => a.flatten = true) (fun a => exactTest (a.flatten = true))

def unit (r : Operation lang) (k : CollType) (xs : List Pattern) (u : String) :=
  enabled lang r k xs (fun a => a.unit = some u) (fun a => exactTest (a.unit = some u))

structure Offer where
  left : Pattern
  right : Pattern
  guard : Prop
  tryAt : Test guard
  law : guard → DerivedInstance lang left right

variable {lang}

def offer (x y : Pattern) {P : Prop} (guard : Test P) (h : P → DerivedInstance lang x y) :
    Offer lang := ⟨x,y,P,guard,h⟩

variable (lang)

def bagPerm (xs ys : List Pattern) :=
  offer (.collection .hashBag xs none) (.collection .hashBag ys none)
    ((declaredKind lang .hashBag xs).both (exactTest (xs.Perm ys)))
    (fun ⟨⟨_,m,h⟩,p⟩ => .bagPerm m h p)

def setPerm (xs ys : List Pattern) :=
  offer (.collection .hashSet xs none) (.collection .hashSet ys none)
    ((declaredKind lang .hashSet xs).both (exactTest (xs.Perm ys)))
    (fun ⟨⟨_,m,h⟩,p⟩ => .setPerm m h p)

def dedup (x : Pattern) (xs : List Pattern) :=
  offer (.collection .hashSet (x :: x :: xs) none) (.collection .hashSet (x :: xs) none)
    (declaredKind lang .hashSet (x :: x :: xs)) (fun ⟨_,m,h⟩ => .setDedup m h)

def splice (r : Operation lang) (k : CollType) (pre inner post : List Pattern) :=
  let xs := pre ++ collectionValue r.val k inner :: post
  offer (collectionValue r.val k xs) (collectionValue r.val k (pre ++ inner ++ post))
    (flatten lang r k xs) (fun ⟨_,a,f,t⟩ => .flatten a f t)

def singleton (r : Operation lang) (k : CollType) (x : Pattern) :=
  offer (collectionValue r.val k [x]) x
    (flatten lang r k [x]) (fun ⟨_,a,f,t⟩ => .singleton a f t)

def dropUnit (r : Operation lang) (k : CollType) (pre post : List Pattern) (u : String) :=
  let xs := pre ++ .apply u [] :: post
  offer (collectionValue r.val k xs) (collectionValue r.val k (pre ++ post))
    (unit lang r k xs u) (fun ⟨_,a,f,t⟩ => .unitElim a f t)

def emptyUnit (r : Operation lang) (k : CollType) (u : String) :=
  offer (collectionValue r.val k []) (.apply u []) (unit lang r k [] u)
    (fun ⟨_,a,f,t⟩ => .emptyUnit a f t)

abbrev Pairs := List Pattern × List Pattern
abbrev Splits := CollType × List Pattern × List Pattern × List Pattern
abbrev UnitSites := CollType × List Pattern × List Pattern × String

def algebraOffers (n : Nat) (r : Operation lang) : List (Offer lang) :=
  (initial Splits n).map (fun (k,xs,ys,zs) => splice lang r k xs ys zs) ++
  (initial (CollType × Pattern) n).map (fun (k,x) => singleton lang r k x) ++
  (initial UnitSites n).map (fun (k,xs,zs,u) => dropUnit lang r k xs zs u) ++
  (initial (CollType × String) n).map (fun (k,u) => emptyUnit lang r k u)

def offers (n : Nat) : List (Offer lang) :=
  (initial Pairs n).map (fun (xs,ys) => bagPerm lang xs ys) ++
  (initial Pairs n).map (fun (xs,ys) => setPerm lang xs ys) ++
  (initial (Pattern × List Pattern) n).map (fun (x,xs) => dedup lang x xs) ++
  lang.terms.attach.flatMap (algebraOffers lang n)

theorem algebra_visible (r : Operation lang) (n : Nat) (o : Offer lang)
    (h : o ∈ algebraOffers lang n r) : o ∈ offers lang n :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨r,List.mem_attach _ r,h⟩)

def instances (n : Nat) : List (Pattern × Pattern) :=
  (offers lang n).filterMap fun o =>
    if o.tryAt.run n then some (o.left,o.right) else none

theorem offer_hits {α : Type} [Encodable α] (f : α → Offer lang) (x : α)
    (visible : ∀ n o, o ∈ (initial α n).map f → o ∈ offers lang n)
    (ok : (f x).guard) :
    ∃ n, ∀ b ≥ n, ((f x).left,(f x).right) ∈ instances lang b := by
  obtain ⟨i,h⟩ := (f x).tryAt.complete ok
  refine ⟨max i (Encodable.encode x),fun b le => List.mem_filterMap.mpr ?_⟩
  exact ⟨f x,visible b _ (List.mem_map.mpr ⟨x,covered x (by omega),rfl⟩),ite_eq_left (h b (by omega))⟩

theorem covers : Covers (instances lang) (DerivedInstance lang) := by
  constructor
  · intro n p mem
    obtain ⟨o,_,out⟩ := List.mem_filterMap.mp mem
    split at out
    · cases out
      exact o.law (o.tryAt.sound n (by assumption))
    · cases out
  · rintro ⟨x,y⟩ h
    change DerivedInstance lang x y at h
    cases h
    case' bagPerm r xs ys m t p =>
      refine offer_hits lang (fun z : Pairs => bagPerm lang z.1 z.2) (xs,ys) ?_ ⟨⟨r,m,t⟩,p⟩
    case' setPerm r xs ys m t p =>
      refine offer_hits lang (fun z : Pairs => setPerm lang z.1 z.2) (xs,ys) ?_ ⟨⟨r,m,t⟩,p⟩
    case' setDedup r x xs m t =>
      refine offer_hits lang (fun z : Pattern × List Pattern => dedup lang z.1 z.2) (x,xs) ?_ ⟨r,m,t⟩
    case' flatten r k a xs ys zs adm f t =>
      let site : Operation lang := ⟨r,adm.authored⟩
      refine offer_hits lang (fun z : Splits => splice lang site z.1 z.2.1 z.2.2.1 z.2.2.2)
        (k,xs,ys,zs) ?_ ⟨a,adm,f,t⟩
    case' singleton r k a adm f t =>
      let site : Operation lang := ⟨r,adm.authored⟩
      refine offer_hits lang (fun z : CollType × Pattern => singleton lang site z.1 z.2)
        (k,y) ?_ ⟨a,adm,f,t⟩
    case' unitElim r k a u xs zs adm f t =>
      let site : Operation lang := ⟨r,adm.authored⟩
      refine offer_hits lang (fun z : UnitSites => dropUnit lang site z.1 z.2.1 z.2.2.1 z.2.2.2)
        (k,xs,zs,u) ?_ ⟨a,adm,f,t⟩
    case' emptyUnit r k a u adm f t =>
      let site : Operation lang := ⟨r,adm.authored⟩
      refine offer_hits lang (fun z : CollType × String => emptyUnit lang site z.1 z.2)
        (k,u) ?_ ⟨a,adm,f,t⟩
    all_goals
      intro n o mem
      first
      | apply algebra_visible lang ‹Operation lang›
        simp only [algebraOffers,List.mem_append]
      | simp only [offers,List.mem_append]
      repeat' first | exact mem | exact .inr mem | apply Or.inl

#print axioms covers

end Mettapedia.GSLT.Compilation.Correctness.CollectionSearch
