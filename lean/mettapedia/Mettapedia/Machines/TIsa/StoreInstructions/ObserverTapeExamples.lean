module

public import Mettapedia.Machines.TIsa.StoreInstructions.ObserverTape

/-! # Exact observations of duplicated and unknown atoms -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.ObserverTape.Examples

open Mettapedia.Logic.LP

abbrev signature : LPSignature where
  vars := ℕ
  constants := Bool
  relationSymbols := Empty
  relationArity := fun _ => 0
  functionSymbols := Empty
  functionArity := fun _ => 0

private instance : DecidableEq signature.vars := inferInstanceAs (DecidableEq ℕ)
private instance : DecidableEq signature.constants := inferInstanceAs (DecidableEq Bool)
private instance : DecidableEq signature.functionSymbols := inferInstanceAs (DecidableEq Empty)

def duplicateAtoms : List (SymbolicExecution.Atom signature) := [(7, .const true), (9, .const true)]

def run (tasks : List (Task (Term signature))) (atoms : List (SymbolicExecution.Atom signature)) :
    Option (List Claim) :=
  let tape := compile tasks
  observe (patterns := tape.roots) (Subst.id signature) atoms tape.operations

theorem equality_adds_no_claim_but_an_empty_collection_does :
    run [.collect (.const true), .check (.equal (.const true) (.const true)), .collect (.const false)] duplicateAtoms =
      some [{7, 9}, ∅] := by decide +kernel

theorem a_later_failure_does_not_return_an_earlier_claim :
    run [.collect (.const true), .check (.equal (.var 0) (.const true))] duplicateAtoms = none := by decide +kernel

theorem possible_occurrences_do_not_prove_an_exact_count :
    run [.check (.count (.const true) 2), .collect (.const true)] (duplicateAtoms ++ [(10, .var 0)]) = none := by
  decide +kernel

end Mettapedia.Machines.TIsa.StoreInstructions.ObserverTape.Examples
