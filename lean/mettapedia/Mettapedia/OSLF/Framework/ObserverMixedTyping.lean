module

public import Mettapedia.OSLF.Framework.ObserverMixedVisibility
public import Mettapedia.OSLF.Framework.ObserverStructuralProfile
public import Mettapedia.OSLF.Framework.ObserverScopedTyping

/-!
# Mixed reconstruction at the declared types and binding scopes

Here an interface is a typing judgement with a hole for the term. In
particular, under a binder we check the returned, reclosed body in the
extended bound-variable context. A constructor exposes the exact ordered
parameter types of one declaration. For a bare collection constructor
the tail keeps the original constructor sort.

These restrictions type the observations on object terms. They do not
assert that an arbitrary administrative site has a matching declaration
in an arbitrary source language. Typing the command itself also requires
the site and sort hypotheses of the scoped administrative typing lemmas.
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

open Mettapedia.GSLT.LanguageDef.WellSorted

namespace Sorted

abbrev Context := List TypeExpr × TypeExpr

def At (source : LanguageDef.Source) (free : FreeTypeContext) (i : Context) (p : Pattern) :=
  HasType source free i.1 p i.2

inductive BagType (source : LanguageDef.Source) : TypeExpr → TypeExpr → Prop where
  | collection (e : TypeExpr) : BagType source (.collection .hashBag e) e
  | bare {r : GrammarRule} {key : String} {e : TypeExpr} (member : r ∈ source.terms)
      (arg : r.bareParams = [.simple key (.collection .hashBag e)]) :
    BagType source (.base r.category) e

inductive Leaf (source : LanguageDef.Source) (free : FreeTypeContext) : Context → Atom → Prop where
  | bound {Γ : List TypeExpr} {ty : TypeExpr} {n : ℕ} (decl : Γ[n]? = some ty) :
    Leaf source free (Γ,ty) (.bound n)
  | parameter {Γ : List TypeExpr} {ty : TypeExpr} {x : String} (decl : free x = some ty) :
    Leaf source free (Γ,ty) (.parameter x)
  | empty {Γ : List TypeExpr} {ty e : TypeExpr} {sort : String} (member : BagType source ty e) :
    Leaf source free (Γ,ty) (.emptyBag sort)

inductive Ports (source : LanguageDef.Source) : Context → Question Context → Prop where
  | constructor {r : GrammarRule} {Γ : List TypeExpr} {n : ℕ} {tys : Fin n → TypeExpr}
      (member : r ∈ source.terms) (ordinary : ¬ UsesBareCollection r)
      (arity : n = r.params.length)
      (decl : ∀ j, ∃ d, r.params[j.val]? = some d ∧ parameterType? d = some (tys j)) :
    Ports source (Γ,.base r.category)
      ⟨.constructor r.label n,n,fun j => (Γ,tys j)⟩
  | abstraction {Γ : List TypeExpr} {d c : TypeExpr} {s : Site} {key : String} :
    Ports source (Γ,.arrow d c) ⟨.abstraction s key,1,fun _ => (d :: Γ,c)⟩
  | multiple {Γ : List TypeExpr} {d c : TypeExpr} {f : Many.Field} {keys : List String} :
    Ports source (Γ,.arrow (.multiBinder d) c)
      ⟨.multiple f keys,1,fun _ => (List.replicate keys.length d ++ Γ,c)⟩
  | peel {Γ : List TypeExpr} {ty e : TypeExpr} {sort : String} (member : BagType source ty e) :
    Ports source (Γ,ty) ⟨.peel sort,2,[(Γ,e),(Γ,ty)].get⟩

def access (source : LanguageDef.Source) (free : FreeTypeContext) : Access Context :=
  ⟨Leaf source free, Ports source⟩

variable {source : LanguageDef.Source} {free : FreeTypeContext} {Γ : List TypeExpr} {ty : TypeExpr}

theorem elements_iff : ElementsHaveType source free Γ xs ty ↔
    ∀ x ∈ xs, HasType source free Γ x ty := by
  induction xs with
  | nil => exact ⟨fun _ _ h => (nomatch h), fun _ => .nil _ _⟩
  | cons p xs ih =>
    rw [List.forall_mem_cons]
    constructor
    · intro h
      cases h with
      | cons head tail => exact ⟨head,ih.mp tail⟩
    · exact fun h => .cons h.1 (ih.mpr h.2)

theorem bag_typed_iff : HasType source free Γ (bag xs) ty ↔
    ∃ e, BagType source ty e ∧ ElementsHaveType source free Γ xs e := by
  constructor
  · intro h
    cases h with
    | collection typed => exact ⟨_,.collection _,typed⟩
    | collectionConstructor member arg typed => exact ⟨_,.bare member arg,typed⟩
  · rintro ⟨_,decl,typed⟩
    cases decl with
    | collection => exact .collection typed
    | bare member arg => exact .collectionConstructor member arg typed

theorem charts (source : LanguageDef.Source) (free : FreeTypeContext) :
    Charts (At source free) (access source free) where
  atoms := by
    rintro ⟨Γ,ty⟩ p base lang a typed seen
    change Leaf source free _ _
    change HasType source free Γ p ty at typed
    cases seen with
    | bound => cases typed with | bvar h => exact .bound h
    | parameter => cases typed with | fvar h => exact .parameter h
    | empty =>
      obtain ⟨e,decl,_⟩ := bag_typed_iff.mp typed
      exact .empty decl
  ports := by
    rintro ⟨Γ,ty⟩ p k ys typed shape
    change HasType source free Γ p ty at typed
    cases shape with
    | @constructor c _ n size =>
      subst n
      cases typed with
      | @constructor _ r _ member ordinary args =>
        have select (j : Fin ys.length) :
            ∃ t, (∃ d, r.params[j.val]? = some d ∧ parameterType? d = some t) ∧
              HasType source free Γ (ys.get j) t := by
          have bound : j.val < r.params.length := args.length_eq ▸ j.isLt
          have h := List.getElem?_eq_getElem bound
          obtain ⟨x,t,hx,_,decl,ok⟩ := argument_at args h
          have eq := Option.some.inj (hx.symm.trans (List.getElem?_eq_getElem j.isLt))
          subst x
          exact ⟨t,⟨_,h,decl⟩,ok⟩
        choose tys decl ok using select
        exact ⟨fun j => (Γ,tys j),Ports.constructor member ordinary args.length_eq decl,ok⟩
    | abstraction =>
      cases typed with
      | @lambda _ _ _ dom cod body =>
        exact ⟨fun _ => (dom :: Γ,cod),Ports.abstraction,fun | ⟨0,_⟩ => body⟩
    | @multiple f keys display body =>
      cases typed with
      | @multiLambda _ _ _ _ dom cod b =>
        exact ⟨fun _ => (List.replicate keys.length dom ++ Γ,cod),Ports.multiple,fun | ⟨0,_⟩ => b⟩
    | @peel sort xs ys p perm =>
      obtain ⟨e,decl,typed⟩ := bag_typed_iff.mp typed
      have all : ElementsHaveType source free Γ (p :: ys) e :=
        elements_iff.mpr fun x h => elements_iff.mp typed x (perm.mem_iff.mp h)
      cases all with
      | cons head tail =>
        refine ⟨[(Γ,e),(Γ,_ )].get,Ports.peel decl,?_⟩
        intro j
        match j with
        | ⟨0,_⟩ => exact head
        | ⟨1,_⟩ => exact bag_typed_iff.mpr ⟨_,decl,tail⟩

/-- This specializes to every free context, every telescope of bound
variables, all the generated instruments in use and every supported width. -/
theorem reconstruction {i : Context} {x y : State (At source free) i}
    (visible : Visible lang cut x.val) :
    (system base lang cut structural (At source free) (access source free)).Bisimilar i x y ↔
      normal x.val = normal y.val := by
  exact (visible.tree (charts source free) x.property).bisimilar_iff structural_laws.atInterfaces

end Sorted

end Mixed

end Mettapedia.OSLF.Framework.ObserverExtension.Scoped

