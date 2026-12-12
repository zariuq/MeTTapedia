module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEAddressedEquationBranch
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEStoredEquationReceipts

/-! # Checked lookup declines, duplicate alternatives and changed frames -/

@[expose] public section

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEAddressedEquationControls
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE
open Spec.Eval Spec.Eval.Completed Spec.Eval.Steps
open HEAddressedEquationBranch

def call : Call := ⟨[],[],Entry.Value.ofAtom (.symbol "a"),.symbol "T",Frame.empty,[]⟩
def target : Nat × List Nat := (99,[1,0])
def claimed := [FrontierControls.work 0,FrontierControls.work 3]
def check (s : Space) (fuel : Nat) (ws : List EquationWork) :=
  compareWord s call [] 0 fuel id target (tickets id target ws)

/-- For one bounded invocation, two accepted words agree on every raw
work record. This does not decree the allocator's spelling to be HE's semantics. -/
theorem one_word {s : Space} {fuel : Nat} {xs ys : List EquationWork}
    (x : check s fuel xs = some true) (y : check s fuel ys = some true) : xs=ys := by
  obtain ⟨a,atA,_,ea⟩ := compared x
  obtain ⟨b,atB,_,eb⟩ := compared y
  obtain rfl := Option.some.inj (atA.symm.trans atB)
  exact tickets_injective id target (ea.symm.trans eb)

theorem duplicate_cannot_be_dropped (s : Space) (fuel : Nat) :
    ¬(check s fuel claimed = some true ∧ check s fuel [FrontierControls.work 0] = some true) := by
  rintro ⟨x,y⟩
  have wrong := congrArg List.length (one_word x y)
  contradiction

theorem order_cannot_be_reversed (s : Space) (fuel : Nat) :
    ¬(check s fuel claimed = some true ∧ check s fuel claimed.reverse = some true) := by
  rintro ⟨x,y⟩
  have wrong := congrArg (List.map EquationWork.position) (one_word x y)
  change [0,3] = [3,0] at wrong
  contradiction

def forged : EquationWork := {FrontierControls.work 0 with bindings := ⟨[("caller",.symbol "other")],[]⟩}
theorem body_and_ordinal_are_insufficient (s : Space) (fuel : Nat) :
    forged.body = (FrontierControls.work 0).body ∧ forged.position = 0 ∧
    ¬(check s fuel claimed = some true ∧ check s fuel [forged,FrontierControls.work 3] = some true) := by
  refine ⟨rfl,rfl,?_⟩
  rintro ⟨x,y⟩
  have wrong := congrArg (fun ws : List EquationWork => ws.map (fun v => v.bindings.assignments.length))
    (one_word x y)
  change [0,0] = [1,0] at wrong
  contradiction

theorem declined_is_not_empty {s : Space} {fuel : Nat}
    (decline : CheckedEquationFrontier.query s [] [call.expected] call.original.erase
      call.activation.bindings 0 fuel = none) : check s fuel [] = none := by
  simp [check,compareWord,call] at decline ⊢
  simp [decline]

end Mettapedia.Languages.MeTTa.SpaceTheory.HEAddressedEquationControls
