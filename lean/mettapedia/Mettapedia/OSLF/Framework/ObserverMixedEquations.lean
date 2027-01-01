module

public import Mettapedia.OSLF.Framework.ObserverMixedReplies

/-!
# When the results of a joint experiment determine the source class

These are laws of the chosen equations, independent of any accessibility
claim about the language. In particular a selector returns a *flat*
residual bag. Replacing a subterm in a tree does not, by itself, justify
replacing this residual. We need compatibility with adjoining a member.

The five laws are also necessary for the uniform inversion principle
over these shapes. A particular presentation may need fewer laws when
it supports fewer instruments.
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

variable {a : Atom} {k : Tag} {E : Setoid Pattern}

theorem Seen.faithful (x : Seen base lang a p) (y : Seen base lang a q) : p = q := by
  cases x with
  | bound => cases y; rfl
  | parameter => cases y; rfl
  | empty s xs clear none =>
    exact ((empty_iff clear).mp (.empty _ _ clear none)).trans ((empty_iff clear).mp y).symm

/-- Shapes forget how an answer was obtained. They are used to state a
uniform criterion, never in place of operational evidence. -/
inductive Shape : Tag → Pattern → List Pattern → Prop where
  | constructor (c : String) (xs : List Pattern) {n : ℕ} (size : xs.length = n) :
    Shape (.constructor c n) (.apply c xs) xs
  | abstraction (s : Site) (key : String) (display : Option String) (body : Pattern) :
    Shape (.abstraction s key) (.lambda display body) [body]
  | multiple (f : Many.Field) (keys display : List String) (body : Pattern) :
    Shape (.multiple f keys) (.multiLambda keys.length display body) [body]
  | peel (sort : String) {xs ys : List Pattern} {p : Pattern}
      (perm : (p :: ys).Perm xs) :
    Shape (.peel sort) (bag xs) [p,bag ys]

theorem Reply.shape (read : Reply base lang cut k p ys) : Shape k p ys := by
  cases read with
  | @constructor c n p xs ys ok head len read =>
    obtain ⟨rfl,rfl⟩ := (opening_iff ok _ _).mp head
    have e : ys = xs := List.ext_getElem len fun i h h' => (read i h).value h'
    subst ys
    exact .constructor _ _ rfl
  | abstraction clear key step =>
    rw [(Site.application_iff clear _ _ _ _).mp step, rebind_fresh key]
    exact .abstraction _ _ _ _
  | multiple clear ks step =>
    rw [(Many.application_iff clear _ _ _ (by simp [arguments]) _).mp step, restore_iff ks]
    exact .multiple _ _ _ _
  | peel clear step => exact .peel _ (Bag.peel_perm clear step)

structure Respects (E : Setoid Pattern) : Prop where
  constructor_congr (c : String) {xs ys : List Pattern} :
    List.Forall₂ E.r xs ys → E.r (.apply c xs) (.apply c ys)
  abstraction_congr (a b : Option String) {p q : Pattern} :
    E.r p q → E.r (.lambda a p) (.lambda b q)
  multiple_congr (n : ℕ) (as bs : List String) {p q : Pattern} :
    E.r p q → E.r (.multiLambda n as p) (.multiLambda n bs q)
  member_congr {p q : Pattern} {xs ys : List Pattern} :
    E.r p q → E.r (bag xs) (bag ys) → E.r (bag (p :: xs)) (bag (q :: ys))
  permutation {xs ys : List Pattern} : xs.Perm ys → E.r (bag xs) (bag ys)

/-- Equal results, in order, of the same experiment determine the root
class. The outcome of a peel includes the residual with multiplicity. -/
def Inverts (E : Setoid Pattern) : Prop :=
  ∀ {k p q xs ys}, Shape k p xs → Shape k q ys → List.Forall₂ E.r xs ys → E.r p q

theorem Respects.inverts (law : Respects E) : Inverts E := by
  intro k p q xs ys left right pairs
  cases left with
  | constructor =>
    cases right
    exact law.constructor_congr _ pairs
  | abstraction =>
    cases right
    cases pairs with
    | cons h => exact law.abstraction_congr _ _ h
  | multiple =>
    cases right
    cases pairs with
    | cons h => exact law.multiple_congr _ _ _ h
  | peel _ perm =>
    cases right with
    | peel _ perm' =>
      cases pairs with
      | cons h rest =>
        cases rest with
        | cons h' =>
          exact E.trans (E.symm (law.permutation perm))
            (E.trans (law.member_congr h h') (law.permutation perm'))

/-- The site and field are arbitrary witnesses of an instrument shape.
No availability in a particular extension is assumed in this converse. -/
theorem inverts_iff (field : Many.Field) : Inverts E ↔ Respects E := by
  refine ⟨fun h => ?_, Respects.inverts⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro c xs ys pairs
    exact h (.constructor _ _ rfl) (.constructor _ _ pairs.length_eq.symm) pairs
  · intro a b p q e
    exact h (.abstraction field.site "" _ _) (.abstraction _ _ _ _) (.cons e .nil)
  · intro n as bs p q e
    have claim := h (.multiple field (List.replicate n "") as p)
      (.multiple _ _ bs q) (.cons e .nil)
    simpa using claim
  · intro p q xs ys e d
    exact h (.peel "" (.refl _)) (.peel _ (.refl _)) (.cons e (.cons d .nil))
  · intro xs ys perm
    cases xs with
    | nil =>
      obtain rfl := List.Perm.nil_eq perm
      exact E.refl _
    | cons p xs =>
      exact h (.peel "" (.refl _)) (.peel _ perm)
        (.cons (E.refl _) (.cons (E.refl _) .nil))

theorem Reply.faithful (law : Respects E) (x : Reply base lang cut k p xs)
    (y : Reply base lang cut k q ys) (pairs : List.Forall₂ E.r xs ys) : E.r p q :=
  law.inverts x.shape y.shape pairs

end Mixed

end Mettapedia.OSLF.Framework.ObserverExtension.Scoped

