module

public import Mettapedia.Machines.TIsa.Derivation.Conditions.Evaluator
public import Mettapedia.GSLT.Core.PolicyFamilyContextClosure

/-!
# What a count observer can ask after resumption

A caller that asks only for a count now may later refine the pending matches by further goals.
Such a refinement runs from each match's own bindings. It is therefore compatible with permutation
of the pending occurrences, but not in general with forgetting the matches and keeping a count.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions.PendingObservation

open Mettapedia.GSLT.Core (PolicyFamily)
open Mettapedia.GSLT.Core.PolicyFamily.ContextClosure (family greatest)

inductive Scope where
  | openSearch
  | closedSearch

/-- Extend the current conjunction at a selected store, or give up the right to extend it. Neither
operation commits any take or make. -/
inductive Action (F T V : Type) : Scope → Scope → Type where
  | refine (s : Store V) (goals : List (Goal F T)) : Action F T V .openSearch .openSearch
  | closeSearch : Action F T V .openSearch .closedSearch

variable {F T V B : Type} [DecidableEq V]

def execute (M : Matcher T V B) (A : Answers F T V B) {before after : Scope}
    (op : Action F T V before after) (frontier : List (PointedMatch V B)) : List (PointedMatch V B) :=
  match op with
  | .refine s goals => frontier.flatMap (solve M A s goals)
  | .closeSearch => frontier

def immediate (_s : Scope) : PolicyFamily (List (PointedMatch V B)) where
  Policy := Unit
  Result := fun _ => Nat
  decide := fun _ => List.length

/-- Counts after any permitted sequence of extensions, including the empty sequence. -/
def contextual (M : Matcher T V B) (A : Answers F T V B) (atScope : Scope) :
    PolicyFamily (List (PointedMatch V B)) :=
  let _ : Quiver Scope := ⟨Action F T V⟩
  family (execute M A) immediate atScope

theorem perm_contextual (M : Matcher T V B) (A : Answers F T V B) (atScope : Scope)
    {left right : List (PointedMatch V B)} (same : left.Perm right) :
    (contextual M A atScope).PolicyEquivalent left right := by
  let _ : Quiver Scope := ⟨Action F T V⟩
  refine greatest (execute M A) immediate (fun _ l r => l.Perm r)
    (fun _ _ _ agrees _ => agrees.length_eq) ?_ same
  intro _ _ op _ _ related
  cases op with
  | refine s goals => exact related.flatMap_right (solve M A s goals)
  | closeSearch => exact related

/-- The unordered bag is an executable readout for this family of count observers. The statement
does not license forgetting individual bindings or using the bag for an ordered observer. -/
def bagReadout (M : Matcher T V B) (A : Answers F T V B) (atScope : Scope) :
    (contextual M A atScope).ReadoutRealization
      (fun frontier : List (PointedMatch V B) => (frontier : Multiset (PointedMatch V B))) where
  run := fun policy => Quotient.lift ((contextual M A atScope).decide policy)
    (fun _ _ same => perm_contextual M A atScope same policy)
  agrees := fun _ _ => rfl

end Mettapedia.Machines.TIsa.Derivation.Conditions.PendingObservation
