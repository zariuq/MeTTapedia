module

public import Mettapedia.Machines.TIsa.Derivation.Conditions.ClosedSelection
public import Mettapedia.Machines.TIsa.Derivation.Conditions.FiringCursorExamples

/-!
Closing the singleton ask is exact. Discarding the untried values of
the other ask changes the publication requested by a later selection.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSequence.ClosedSelection.Examples

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open FiringCursorExamples (initial rule service)
open Rows (Bindings matcher)
open FiringSchedule (Publication)

local notation "RTm" =>
  Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Presentation.Schematic.Tm

def pruned : Answers Nat RTm Expr Bindings :=
  { service with list := fun query bindings => (service.list query bindings).take 1 }

def closed (answers : Answers Nat RTm Expr Bindings) :
    Option (ClosedSelection matcher answers [rule] initial) :=
  prepare (P := [rule]) (EnteredAsks.compile matcher answers (fun _ => true) [rule] initial) 32 initial

def selected (grant : Publication Expr → Bool) : Option (List Expr) := do
  let one ← closed pruned
  let written ← one.select 32 grant 0
  return written.made

theorem closed_selects_one_without_granting_publication :
    selected (fun _ => true) = some [.sym 4] ∧ selected (fun _ => false) = none := by
  decide +kernel

theorem dropping_the_remaining_candidates_changes_the_publication :
    (closed service).isNone = true ∧
      (selectPublication matcher service [rule] 32 (fun _ => true) 2 initial).map Publication.made =
        some [.sym 9] ∧
      (selectPublication matcher pruned [rule] 32 (fun _ => true) 2 initial).map Publication.made = none := by
  decide +kernel

end Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSequence.ClosedSelection.Examples
