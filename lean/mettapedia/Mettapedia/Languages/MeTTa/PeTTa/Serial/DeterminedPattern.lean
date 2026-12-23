module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Constructors

/-!
# Patterns whose value is already determined

A repeated variable reads its previous binding. A successful match
can add unrelated bindings along the way. A cons pattern reads an
expression as a list, so ordinary substitution of variables in the
surface pattern alone would give the wrong observation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open SpaceSemantics (Program Cases selectCase)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)

open SpaceSemantics (ValueMatches matchValue)

def Determines (base : Subst) (pattern value : Atom) : Prop :=
  ∀ {initial final : Subst} {actual : Atom}, initial.lookupExtends base →
    matchValue initial pattern actual = some final → actual = value

namespace Determines

variable {b initial final : Subst} {x y a v pat : Atom} {xs ys vs : List Atom} {name : String}

theorem read (known : b.lookup name = some v) : Determines b (.var name) v := by
  intro initial final actual keep found
  exact Option.some.inj ((matched_variable found).symm.trans
    (SpaceSemantics.matchValue_lookup_extends found _ _ (keep _ _ known)))

theorem literal (known : SpaceSemantics.Literal pat) : Determines b pat pat :=
  fun _ found => (match_literal known found).1

theorem cons (head : Determines b x a) (tail : Determines b y (.expression vs)) :
    Determines b (form "cons" [x,y]) (.expression (a::vs)) := by
  intro initial final actual keep matchAt
  obtain ⟨_,_,_,rfl,first,more⟩ := matched_cons matchAt
  cases head keep first
  cases tail (Subst.lookupExtends_trans keep
    (SpaceSemantics.matchValue_lookup_extends first)) more
  rfl

theorem columns (known : List.Forall₂ (Determines b) xs vs)
    (keep : initial.lookupExtends b) (matched : ValueMatches initial xs ys final) : ys = vs := by
  induction known generalizing initial ys with
  | nil => cases matched; rfl
  | cons first _ ih =>
    cases matched with
    | cons left right =>
      have hit := SpaceSemantics.matchValue_complete left
      exact congrArg₂ List.cons (first keep hit)
        (ih (Subst.lookupExtends_trans keep (SpaceSemantics.matchValue_lookup_extends hit)) right)

theorem formAt (ordinary : name ≠ "cons") (known : List.Forall₂ (Determines b) xs vs) :
    Determines b (form name xs) (form name vs) := by
  intro initial final actual keep matchAt
  obtain ⟨_,rfl,fields⟩ := match_fields ordinary matchAt
  cases columns known keep (SpaceSemantics.matchValues_sound fields)
  rfl

theorem distinct_positions (x y : Atom) :
    Determines [("x",x),("tail",.expression [y])]
      (form "cons" [.var "x",.var "tail"]) (.expression [x,y]) :=
  cons (read rfl) (read rfl)

theorem open_variable (name : String) (v : Atom) : ¬ Determines [] (.var name) v := by
  intro any
  have one := any (initial := []) (fun _ _ h => h)
    (match_fresh (by rfl) (.symbol "a"))
  have two := any (initial := []) (fun _ _ h => h)
    (match_fresh (by rfl) (.symbol "b"))
  exact (by decide : ("a" : String) ≠ "b") (Atom.symbol.inj (one.trans two.symm))

end Determines

end Mettapedia.Languages.MeTTa.PeTTa.Serial
