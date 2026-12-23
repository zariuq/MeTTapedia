module

public import Mettapedia.GSLT.Compilation.Correctness.SortDisplays
public import Mettapedia.GSLT.Compilation.Correctness.Observations.PathsAtSorts

/-!
# A test for the composition of paths

A path question is answered by a chain of steps if values can be retyped
at the sorts of the chain. Without collections every sort has this
property. With collections, sorts made of names have it when the laws
concern declared names, and a chain stays at such sorts when each rule
and each position does. All this is read from the installed theory and
from the sort of the first state.

The sort of processes with a parallel composition passes. A sort indexed
by such processes does not: an index can be written as the bag that
contains only it, and the result is another sort with other values.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Program

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open DependentJudgments
open Motion (observe Endpoint AtPoint)
open Motion.Display (Related plainTerms lawful namedSort fixedSort fixed_instance sort_displays)
open Observations.CollectionRetypes (RetypesOn atPoint_retype_of_conv)
open FormationSensitive (Judgment)
open FamilyReading.Receiving (scalarFields scalar_heads fixedResults)

variable {P : Program} {x y z : P.State} {q : P.Claim}

/-- The displays of a sort made of names share their values. -/
theorem retypes_named (yes : lawful P.root) : RetypesOn P fun T => namedSort P.root 0 T := by
  intro n Γ hs ks a b fuel side one two same
  obtain ⟨⟨shown⟩,_⟩ := Option.isSome_iff_exists.mp same
  have formed {e : Endpoint n} {ks : List (Call P.root.judgments n)}
      (h : AtPoint P.root ⟨n,Γ,ks,e⟩) :
      ∃ u, Judgment (rules P.root.entry) Γ e.type (.head u) := by
    obtain ⟨_,_,term⟩ := formed_iff.mp h
    obtain ⟨u,_,sort⟩ := term.regularity (DependentFormation.regular P.root.entry.registration)
    exact ⟨u,sort⟩
  refine atPoint_retype_of_conv one two ?_
  rcases side with left | right
  · exact sort_displays yes left shown (formed two).choose_spec
  · exact .symm _ _ (sort_displays yes right (.symm shown) (formed one).choose_spec)

/-- Terms of the theory contain neither bags nor sets, and no operator
has a law. -/
def scalar (P : Program) : Bool := plainTerms P.root && scalarFields P.root

theorem retypes_of_scalar (yes : P.scalar) : P.Retypes := by
  obtain ⟨plain,heads⟩ := Bool.and_eq_true_iff.mp yes
  exact retypes_of_plain plain (scalar_heads heads)

/-- Each declared step ends at the sort where it starts, or at a fixed
sort made of names. -/
def keepsNames (P : Program) : Bool :=
  (List.finRange P.root.source.sites.length).all fun i => match (P.root.atIndex i).conclusion with
    | .step l r => decide (l.type = r.type) || fixedSort P.root r.type
    | _ => true

theorem keeps_named (yes : P.keepsNames) : P.KeepsSorts fun T => namedSort P.root 0 T := by
  intro i l r rule
  have test := List.all_eq_true.mp yes i (List.mem_finRange _)
  rw [rule] at test
  rcases Bool.or_eq_true_iff.mp test with same | fixed
  · exact .inl (of_decide_eq_true same)
  · exact .inr fun σ => (Bool.and_eq_true_iff.mp (fixed_instance fixed σ)).1

/-- The laws of collections concern declared names, and no step leaves
the sorts made of names. -/
def orderly (P : Program) : Bool := lawful P.root && P.keepsNames && fixedResults P

theorem named_sorts (formed : P.root.Formed) (yes : P.orderly) :
    P.PathSorts fun T => namedSort P.root 0 T := by
  obtain ⟨both,places⟩ := Bool.and_eq_true_iff.mp yes
  obtain ⟨laws,rules⟩ := Bool.and_eq_true_iff.mp both
  exact .of_rules formed (keeps_named rules) places (retypes_named laws)

/-- A computed condition on the sort at which a path question starts. -/
def composesAt (P : Program) {n : Nat} (T : Term n) : Bool :=
  P.scalar || P.orderly && namedSort P.root 0 T

theorem composes_of_test (formed : P.root.Formed)
    (yes : P.composesAt x.val.endpoint.type) : P.Composes x := by
  rcases Bool.or_eq_true_iff.mp yes with plain | both
  · exact Retypes.composes (retypes_of_scalar plain) x
  · obtain ⟨good,named⟩ := Bool.and_eq_true_iff.mp both
    exact ⟨fun T => namedSort P.root 0 T,named_sorts formed good,
      atSort_of (S := fun T => namedSort P.root 0 T) named⟩

/-- The condition on a question. Only a question about a path has a sort
to be tested. -/
def composable (P : Program) (q : P.Claim) : Bool :=
  match observe q.val with
  | .path x _ => P.composesAt x.endpoint.type
  | _ => true

theorem composable_of_test (formed : P.root.Formed) (yes : P.composable q) : P.Composable q := by
  intro x y seen
  rw [composable,seen] at yes
  exact composes_of_test formed yes

/-- A question for a path that starts at a tested sort is provable
exactly when steps lead from one state to the other. -/
theorem path_answer_of_test (formed : P.root.Formed) (yes : P.composable q)
    (asked : observe q.val = .path x.val y.val) : P.Reaches x y ↔ P.closed q :=
  (composable_of_test formed yes x y asked).path_answer asked

#print axioms named_sorts
#print axioms path_answer_of_test

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Program
