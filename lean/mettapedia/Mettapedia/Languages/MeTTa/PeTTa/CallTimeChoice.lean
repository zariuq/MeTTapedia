module

public import Mettapedia.Data.List.SharedChoice
public import Mettapedia.Languages.MeTTa.PeTTa.ValueOccurrences

/-!
# Choosing a function once or at each use

In the finite, effect-free occurrence semantics we can test the
transformation which replaces a binding of a function by a fresh
evaluation of its producer at each call. The observation here is
the ordered list of answer pairs before any surrounding consumer
filters or projects them. No claim is made about moving effects.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.ValueOccurrences

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.SubstitutionAlgebra (Subst Var vars)
open List.SharedChoice

variable (P : Program) (σ : Subst) (x : Var)

/-- Observe the calls made with one value held at x. This also covers
an argument that produces several answers or no answers at all. -/
def invoke (a value : Atom) : List Atom :=
  evalIn P (bindAt σ x value) (.expression [.var x,a])

/-- One use can be factored out of a computed function position.
The binding must leave the argument's variables alone. -/
theorem application_flatMap (producer a : Atom) (fresh : x ∉ vars a) :
    evalIn P σ (.expression [producer,a]) =
      (evalIn P σ producer).flatMap (invoke P σ x a) := by
  have invariant (c : Atom) : evalIn P (bindAt σ x c) a = evalIn P σ a := by
    refine evalIn_congr_on_vars P _ _ _ (fun y hy => ?_)
    have ne : y ≠ x := fun e => fresh (e ▸ hy)
    simp [bindAt,ne]
  simp only [evalIn,evalIn.evalList,choices,List.flatMap_assoc]
  apply congrArg (fun k : Atom → List Atom => (evalIn P σ producer).flatMap k)
  funext c
  simp [invoke,evalIn,evalIn.evalList,choices,invariant,bindAt]

/-- Every pair from one shared function choice survives duplication.
Extra pairs appear exactly when two different occurrences can supply
one successful call each, in either order. -/
theorem share_pair_iff (producer a b : Atom) (ha : x ∉ vars a) (hb : x ∉ vars b) :
    (evalIn P σ producer).flatMap (fun c =>
      invoke P σ x a c ×ˢ invoke P σ x b c) =
      (evalIn P σ (.expression [producer,a]) ×ˢ evalIn P σ (.expression [producer,b])) ↔
    (evalIn P σ producer).Pairwise (fun i j =>
      (invoke P σ x a i = [] ∨ invoke P σ x b j = []) ∧
      (invoke P σ x a j = [] ∨ invoke P σ x b i = [])) := by
  rw [application_flatMap P σ x producer a ha,application_flatMap P σ x producer b hb]
  exact eq_iff _ _ _

/-- Under total application, equality even up to permutation forces
a unique producer occurrence whenever the producer succeeds. -/
theorem share_pair_perm_iff (producer a b : Atom) (ha : x ∉ vars a) (hb : x ∉ vars b)
    (total : ∀ c ∈ evalIn P σ producer,
      invoke P σ x a c ≠ [] ∧ invoke P σ x b c ≠ []) :
    ((evalIn P σ producer).flatMap (fun c =>
      invoke P σ x a c ×ˢ invoke P σ x b c)).Perm
      (evalIn P σ (.expression [producer,a]) ×ˢ evalIn P σ (.expression [producer,b])) ↔
    (evalIn P σ producer).length ≤ 1 := by
  rw [application_flatMap P σ x producer a ha,application_flatMap P σ x producer b hb]
  exact (perm_iff _ _ _).trans (eq_iff_length_le_one _ _ _ total)

namespace ChoiceControls

open SubstitutionAlgebra (empty)

def pick := Atom.expression [.symbol "pick"]
def inside := Atom.expression [.symbol "inside"]
def input1 := Atom.symbol "first"
def input2 := Atom.symbol "second"

def alternatives : Program where
  isCall
    | [.symbol "pick"] | [.symbol "inside"] | [.symbol "each",_] => true
    | _ => false
  answers
    | [.symbol "pick"] => [.symbol "L",.symbol "R"]
    | [.symbol "inside"] => [.symbol "each"]
    | [.symbol "each",arg] => [.expression [.symbol "L",arg],.expression [.symbol "R",arg]]
    | _ => []

def pairs (source : Atom) :=
  (evalCode alternatives source).flatMap fun c =>
    invoke alternatives empty "f" input1 c ×ˢ invoke alternatives empty "f" input2 c

def rerun (source : Atom) :=
  evalCode alternatives (.expression [source,input1]) ×ˢ evalCode alternatives (.expression [source,input2])

/-- A producer that selects L or R once gives only the two diagonal pairs. -/
theorem chosen_once :
    (pairs pick).length = 2 ∧ (rerun pick).length = 4 ∧ pairs pick ≠ rerun pick := by
  decide +kernel

/-- The selected function itself can make a new choice on each call. -/
theorem choices_in_body :
    (pairs inside).length = 4 ∧ pairs inside = rerun inside ∧ pairs inside = rerun pick := by
  decide +kernel

/-- If the argument mentions the binding, introducing it can change even
a single use. -/
theorem capture_changes_call :
    evalCode alternatives (.expression [pick,.var "f"]) ≠
      (evalCode alternatives pick).flatMap (invoke alternatives empty "f" (.var "f")) := by
  decide +kernel

end ChoiceControls

end Mettapedia.Languages.MeTTa.PeTTa.ValueOccurrences
