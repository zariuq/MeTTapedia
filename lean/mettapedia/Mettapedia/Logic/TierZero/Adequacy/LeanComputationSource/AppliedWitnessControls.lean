module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.AppliedWitness
public import Mettapedia.Languages.Lean.Spec.InstanceExamples

/-!
# Changing the function's instance, its argument's instance, or both

The earlier declarations are admitted, including the body of the
opaque function. The successful cases exhibit a typing of the actual
reflexivity proof. The negative cases exclude every such derivation
in this same environment. They do not assume consistency of the file.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EqualityObservation.Controls

open Mettapedia.Languages.Lean.Spec
open InstanceObservation (Equivalent)
open InstanceObservation.Examples (full third domain function datum applied)
open Lean4Lean (VLevel)

abbrev carrier := InstanceObservation.ground `A

theorem instances {ls ms xs ys : List VLevel} (U : Nat)
    (left : ∀ l ∈ ls, l.WF U) (right : ∀ l ∈ ms, l.WF U) (len : ls.length = 2)
    (leftArg : ∀ l ∈ xs, l.WF U) (rightArg : ∀ l ∈ ys, l.WF U) (num : xs.length = 2) :
    HasWitness full U [] carrier (applied ls xs) (applied ms ys) ↔
      Equivalent ls ms ∧ Equivalent xs ys :=
  call_witness (P := fun _ => False) third.1 rfl .nil .initial domain function datum rfl
    left right len leftArg rightArg num

def original : List VLevel := [one,.zero]

def edited (change : Bool) : List VLevel :=
  [.max .zero (if change then .zero else one),.imax one .zero]

theorem same : Equivalent original (edited false) :=
  .cons rfl (.cons (Eq.symm (VLevel.imax_zero (a := one))) .nil)

theorem different : ¬ Equivalent original (edited true) := by
  intro h
  cases h with
  | cons eq _ =>
    have falseEq : 1 = (0 : Nat) := congrFun eq []
    contradiction

theorem right (f x : Bool) :
    HasWitness full 0 [] carrier (applied original original) (applied (edited f) (edited x)) ↔
      f = false ∧ x = false := by
  have wf (b : Bool) : ∀ l ∈ edited b, l.WF 0 := by cases b <;> decide +kernel
  have old : ∀ l ∈ original, l.WF 0 := by decide +kernel
  rw [instances 0 old (wf _) rfl old (wf _) rfl]
  cases f <;> cases x <;> simp only [same,different,Bool.true_eq_false,and_self,and_false,false_and]

theorem left (f x : Bool) :
    HasWitness full 0 [] carrier (applied (edited f) (edited x)) (applied original original) ↔
      f = false ∧ x = false := by
  have wf (b : Bool) : ∀ l ∈ edited b, l.WF 0 := by cases b <;> decide +kernel
  have old : ∀ l ∈ original, l.WF 0 := by decide +kernel
  rw [instances 0 (wf _) old rfl (wf _) old rfl, ← right f x,
    instances 0 old (wf _) rfl old (wf _) rfl]
  exact and_congr ⟨InstanceObservation.symmetric,InstanceObservation.symmetric⟩
    ⟨InstanceObservation.symmetric,InstanceObservation.symmetric⟩

/-- At the zero assignment the two terms specialize to the same one.
The submitted proof must still work at every assignment. -/
theorem parameter :
    ¬ HasWitness full 1 [] carrier (.const `K [.zero,.param 0]) (.const `K [.zero,.zero]) := by
  intro proof
  have eq := (data_witness (U := 1) (P := fun _ => False) (ls := [.zero,.param 0])
    (ms := [.zero,.zero]) third.1 rfl .nil .initial domain rfl datum
    (by decide +kernel) (by decide +kernel) rfl).mp proof
  cases eq with
  | cons _ rest =>
    cases rest with
    | cons h _ =>
      have falseEq : 1 = (0 : Nat) := congrFun h [1]
      contradiction

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EqualityObservation.Controls
