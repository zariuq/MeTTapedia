module

public import Mettapedia.OSLF.Framework.ObserverMixedReconstruction

/-!
# Coverage by the instruments of a raw presentation

Visibility is a predicate on the source syntax and the generated rule
list. It does not mention a bisimulation, an equation relation or a
winning observation. A separate condition assigns the correct interface
to each result position.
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

open Mettapedia.GSLT
open HigherOrderBisimulation
open HigherOrderModal (Formula Holds Equivalent responds agree)

variable {I : Type} {At : I → Pattern → Prop} {E : Setoid Pattern}
  {i : I} {x y : State At i}

variable {access : Access I}

inductive Visible (lang : LanguageDef.Source) (cut : CollType) : Pattern → Prop where
  | bound (n : ℕ) : Visible lang cut (.bvar n)
  | parameter (x : String) : Visible lang cut (.fvar x)
  | constructor {c : String} {xs : List Pattern}
      (ok : Opening lang cut c xs.length)
      (clear : ∀ i, i < xs.length → Projectable lang c xs.length i)
      (more : ∀ p ∈ xs, Visible lang cut p) :
    Visible lang cut (.apply c xs)
  | abstraction {s : Site} {display : Option String} {body : Pattern}
      (clear : Isolated lang s.use s.application) (more : Visible lang cut body) :
    Visible lang cut (.lambda display body)
  | multiple {f : Many.Field} {n : ℕ} {display : List String} {body : Pattern}
      (clear : Isolated lang (Many.label f n) (Many.application f n))
      (more : Visible lang cut body) :
    Visible lang cut (.multiLambda n display body)
  | empty {sort : String} (clear : Isolated lang (Bag.select sort) (Bag.rule sort)) :
    Visible lang cut (bag [])
  | cons {sort : String} {x : Pattern} {xs : List Pattern}
      (clear : Isolated lang (Bag.select sort) (Bag.rule sort))
      (head : Visible lang cut x) (rest : Visible lang cut (bag xs)) :
    Visible lang cut (bag (x :: xs))

theorem Visible.of_members {sort : String} (clear : Isolated lang (Bag.select sort) (Bag.rule sort))
    (h : ∀ p ∈ xs, Visible lang cut p) : Visible lang cut (bag xs) := by
  induction xs with
  | nil => exact .empty clear
  | cons x xs ih =>
    exact .cons clear (h x (.head _)) (ih fun p hp => h _ (.tail _ hp))

/-- The interface condition only concerns a single constructor, binder or
peel. No observability of its children is required. -/
structure Charts (At : I → Pattern → Prop) (access : Access I) : Prop where
  atoms {i : I} {p : Pattern} {base : BasePremiseEvaluator} {lang : LanguageDef.Source} {a : Atom} :
    At i p → Seen base lang a p → access.atom i a
  ports {i : I} {p : Pattern} {k : Tag} {xs : List Pattern} :
    At i p → Shape k p xs → ∃ port : Fin xs.length → I,
      access.ask i ⟨k,xs.length,port⟩ ∧ ∀ j, At (port j) (xs.get j)

theorem Charts.leaf (charts : Charts At access) {a : Atom}
    (seen : Seen base lang a x.val) : Tree base lang cut E At access x :=
  .leaf ⟨charts.atoms x.property seen,x,E.refl _,seen⟩

theorem Charts.branch (charts : Charts At access) {k : Tag}
    (read : Reply base lang cut k x.val xs)
    (more : ∀ p ∈ xs, ∀ {i} (ok : At i p), Tree base lang cut E At access ⟨p,ok⟩) :
    Tree base lang cut E At access x := by
  obtain ⟨port,perm,typed⟩ := charts.ports x.property read.shape
  let q : Question I := ⟨k,xs.length,port⟩
  let a : Fields At q := fun j => ⟨xs.get j,typed j⟩
  have exactRow : row a = xs := List.ofFn_get _
  refine Tree.branch (q := q) (a := a)
    ⟨perm,x,a,E.refl _,?_,fun _ => E.refl _⟩ ?_
  · rwa [exactRow]
  · exact fun j => more _ (List.get_mem _ _) _

theorem Visible.tree (charts : Charts At access) (visible : Visible lang cut p)
    (ok : At i p) : Tree base lang cut E At access ⟨p,ok⟩ := by
  induction visible generalizing i with
  | bound => exact charts.leaf (.bound _)
  | parameter => exact charts.leaf (.parameter _)
  | constructor opened clear _ ih =>
    exact charts.branch (read_all opened clear) fun p hp _ t => ih p hp t
  | abstraction clear _ ih =>
    refine charts.branch (fresh_one clear _ _) ?_
    intro p hp j t
    obtain rfl := List.mem_singleton.mp hp
    exact ih t
  | multiple clear _ ih =>
    refine charts.branch (fresh_many clear _ _) ?_
    intro p hp j t
    obtain rfl := List.mem_singleton.mp hp
    exact ih t
  | empty clear => exact charts.leaf ((empty_iff clear).mpr rfl)
  | @cons sort a xs clear _ _ head tail =>
    refine charts.branch (Reply.peel (p := a) (ys := xs) clear
      ((Bag.peel_iff clear).mpr ⟨0,by simp,rfl,rfl⟩)) ?_
    intro p hp j t
    rcases List.mem_cons.mp hp with rfl | inTail
    · exact head t
    · obtain rfl := List.mem_singleton.mp inTail
      exact tail t

/-- Only one visible well-formed representative of the left class is
needed. The right term need not admit any reading a priori. -/
theorem reconstruction (charts : Charts At access) (law : Respects E)
    (visible : Visible lang cut p) (ok : At i p) (e : E.r p x.val) :
    ((system base lang cut E At access).Bisimilar i x y ↔ E.r x.val y.val) ∧
    (Equivalent (system base lang cut E At access) i x y ↔ E.r x.val y.val) := by
  have t := ((visible.tree (base := base) (E := E) charts ok).change (y := x) e)
  exact ⟨t.bisimilar_iff law.atInterfaces,t.modal_iff law.atInterfaces⟩

end Mixed

end Mettapedia.OSLF.Framework.ObserverExtension.Scoped

