module

public import Mettapedia.OSLF.Framework.ObserverMixedTyping

/-!
# A presentation-level coverage criterion

To use reconstruction on a whole language, inspect each declared ordinary
constructor and each binder width once. At the term level one then needs
only ordinary typing and the grammar fragment. In particular no per-term
proof of an instrumental run or bisimulation is required.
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

/-- Only the syntax covered by the chosen family of instruments. The
ordinary constructor nodes do not impose an extra list of head names. -/
inductive Fragment (widths : List ℕ) : Pattern → Prop where
  | bound (n) : Fragment widths (.bvar n)
  | parameter (x) : Fragment widths (.fvar x)
  | constructor {c : String} {xs : List Pattern} (more : ∀ p ∈ xs, Fragment widths p) :
    Fragment widths (.apply c xs)
  | abstraction {name : Option String} {p : Pattern} (more : Fragment widths p) :
    Fragment widths (.lambda name p)
  | multiple {n : ℕ} {names : List String} {p : Pattern} (width : n ∈ widths)
      (more : Fragment widths p) : Fragment widths (.multiLambda n names p)
  | collection {xs : List Pattern} (more : ∀ p ∈ xs, Fragment widths p) :
    Fragment widths (bag xs)

/-- Every ordinary declaration is opened at its exact arity, every one
of its positions is retrievable, and each required elimination protocol
has an isolated corresponding rule. -/
structure Covers (source lang : LanguageDef.Source) (cut : CollType) (widths : List ℕ) : Prop where
  heads : ∀ r ∈ source.terms, ¬ UsesBareCollection r →
    Opening lang cut r.label r.params.length ∧
    ∀ i, i < r.params.length → Projectable lang r.label r.params.length i
  unary : ∃ s : Site, Isolated lang s.use s.application
  many : ∀ n ∈ widths, ∃ f : Many.Field, Isolated lang (Many.label f n) (Many.application f n)
  bags : ∃ sort, Isolated lang (Bag.select sort) (Bag.rule sort)

variable {source : LanguageDef.Source} {widths : List ℕ} {free : FreeTypeContext}
  {Γ : List TypeExpr} {ty : TypeExpr}

theorem Covers.visible (cov : Covers source lang cut widths) (frag : Fragment widths p)
    (typed : HasType source free Γ p ty) : Visible lang cut p := by
  induction frag generalizing Γ ty with
  | bound => exact .bound _
  | parameter => exact .parameter _
  | @constructor _ xs _ ih =>
    cases typed with
    | @constructor _ r _ member ordinary args =>
      have avail := cov.heads r member ordinary
      rw [← args.length_eq] at avail
      refine .constructor avail.1 avail.2 ?_
      intro p hp
      obtain ⟨n,h,rfl⟩ := List.getElem_of_mem hp
      have valid : n < r.params.length := args.length_eq ▸ h
      obtain ⟨x,t,hx,_,_,ok⟩ := argument_at args (List.getElem?_eq_getElem valid)
      have same := Option.some.inj (hx.symm.trans (List.getElem?_eq_getElem h))
      exact ih _ hp (same ▸ ok)
  | abstraction _ ih =>
    cases typed with
    | lambda body => exact .abstraction cov.unary.choose_spec (ih body)
  | multiple width _ ih =>
    cases typed with
    | multiLambda body => exact .multiple (cov.many _ width).choose_spec (ih body)
  | collection _ ih =>
    obtain ⟨e,_,members⟩ := Sorted.bag_typed_iff.mp typed
    exact Visible.of_members cov.bags.choose_spec (fun p h =>
      ih p h (Sorted.elements_iff.mp members p h))

theorem Covers.characteristic {i : Sorted.Context} {x : State (Sorted.At source free) i}
    (cov : Covers source lang cut widths) (frag : Fragment widths x.val) :
    ∃ φ : GSLT.HigherOrderModal.Formula (vocabulary Sorted.Context) (fun _ => Atom) i,
      ∀ y : State (Sorted.At source free) i,
        GSLT.HigherOrderModal.Holds (system base lang cut structural
          (Sorted.At source free) (Sorted.access source free)) φ y ↔
          Relation.EqvGen rearrange x.val y.val := by
  obtain ⟨φ,h⟩ := ((cov.visible frag x.property).tree (base := base)
    (Sorted.charts source free) x.property).characteristic structural_laws.atInterfaces
  exact ⟨φ,fun y => (h y).trans structural_iff⟩

end Mixed

end Mettapedia.OSLF.Framework.ObserverExtension.Scoped

