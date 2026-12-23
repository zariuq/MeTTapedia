module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Completion

/-!
# Disjoint equation patterns

An easily checked sufficient condition separates some argument position
using literal symbols or constructor heads. The list-view pattern
`(cons $x $xs)` has no such head. No inference here depends on a
particular substitution, ordering of equations, or absence of duplicate
inputs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open SpaceSemantics (Program)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)
open EagerDFS (World Control Frame Branch pending closed controlImage LocalTransition)

open SpaceSemantics (Equation ValueMatch ValueMatches)

inductive Tag where
  | symbol (name : String)
  | constructor (name : String)
  deriving DecidableEq

def tag : Atom → Option Tag
  | .symbol a => some (.symbol a)
  | .expression (.symbol a :: _) => if a = "cons" then none else some (.constructor a)
  | _ => none

def different (a b : Atom) : Bool :=
  match tag a, tag b with
  | some l, some r => decide (l ≠ r)
  | _, _ => false

def apart : List Atom → List Atom → Bool
  | [], [] => false
  | a :: as, b :: bs => different a b || apart as bs
  | _, _ => true

private theorem match_symbol {b after : Subst} {v : Atom} {n : String}
    (h : ValueMatch b (.symbol n) v after) : v = .symbol n := by
  cases h with
  | atomic _ h => cases h; rfl

theorem tag_match {b after : Subst} {a v : Atom} {l : Tag}
    (h : ValueMatch b a v after) (key : tag a = some l) : tag v = some l := by
  cases h with
  | cons => simp [tag] at key
  | @expression _ _ patterns values _ matched =>
    cases matched with
    | nil => contradiction
    | @cons _ _ _ a v _ _ first _ =>
      cases a with
      | symbol n => rw [match_symbol first]; exact key
      | _ => contradiction
  | atomic plain matched =>
    cases a with
    | symbol n => cases matched; exact key
    | expression es => exact (plain es rfl).elim
    | _ => contradiction

theorem different_false {b b' after after' : Subst} {a a' v : Atom}
    (left : ValueMatch b a v after) (right : ValueMatch b' a' v after') :
    different a a' = false := by
  unfold different
  split
  · rename_i l r lhs rhs
    have same := Option.some.inj ((tag_match left lhs).symm.trans (tag_match right rhs))
    simp [same]
  · rfl

theorem apart_false {b b' after after' : Subst} {as as' vs : List Atom}
    (left : ValueMatches b as vs after) (right : ValueMatches b' as' vs after') :
    apart as as' = false := by
  induction as generalizing b b' as' vs with
  | nil => cases left; cases right; rfl
  | cons a as ih =>
    cases left with
    | cons l ls =>
      cases right with
      | cons r rs => rw [apart, different_false l r, ih ls rs]; rfl

def separate (a b : Equation) : Bool := a.head != b.head || apart a.arguments b.arguments

def separated : List Equation → Bool
  | [] => true
  | a :: rest => rest.all (separate a) && separated rest

private def pick (head : String) (values : List Atom) (eq : Equation) : Option Eval.Control :=
  if eq.head = head then
    (SpaceSemantics.matchValue.matchValues [] eq.arguments values).map
      fun b => .evaluate b eq.body
  else none

private theorem pick_apart {head : String} {vs : List Atom} {a b : Equation}
    {x : Eval.Control} (diff : separate a b = true) (lhs : pick head vs a = some x) :
    pick head vs b = none := by
  unfold pick at *
  split at lhs
  · rename_i ha
    split
    · rename_i hb
      obtain ⟨env, ma, _⟩ := Option.map_eq_some_iff.mp lhs
      cases mb : SpaceSemantics.matchValue.matchValues [] b.arguments vs with
      | none => rfl
      | some vars =>
        have same := apart_false (SpaceSemantics.matchValues_sound ma)
          (SpaceSemantics.matchValues_sound mb)
        simp [separate, ha, hb, same] at diff
    · rfl
  · contradiction

private theorem picks_unique (head : String) (values : List Atom) {eqs : List Equation}
    (ok : separated eqs = true) : (eqs.filterMap (pick head values)).length ≤ 1 := by
  induction eqs with
  | nil => simp
  | cons a rest ih =>
    simp only [separated, Bool.and_eq_true, List.all_eq_true] at ok
    rw [List.filterMap_cons]
    cases first : pick head values a with
    | none => exact ih ok.2
    | some x =>
      have empty : rest.filterMap (pick head values) = [] := by
        apply List.filterMap_eq_nil_iff.mpr
        exact fun b h => pick_apart (ok.1 b h) first
      simp [empty]

theorem equations_unique {p : Program} (ok : separated p.equations = true)
    (head : String) (values : List Atom) : (equations p head values).length ≤ 1 := by
  rw [← List.length_map (f := controlImage), equations_image]
  exact picks_unique head values ok

/-- Only these primitive calls can emit multiple values. The surface
three-argument match receives its own treatment as control syntax. -/
def scalarPrimitive (name : String) : Bool :=
  name != "get-atoms" && name != "match" && name != "is-member" && name != "superpose"

theorem primitive_bound {s t : State} {head : String} {values xs : List Atom}
    (single : scalarPrimitive head = true) (run : StdLib.apply s head values = .ok (t, xs)) :
    xs.length ≤ 1 := by
  simp only [scalarPrimitive, Bool.and_eq_true, bne_iff_ne] at single
  obtain ⟨⟨⟨noGet, noMatch⟩, noMember⟩, noSuperpose⟩ := single
  exact StdLib.successful_apply_length noGet noMatch noMember noSuperpose run

end Mettapedia.Languages.MeTTa.PeTTa.Serial
