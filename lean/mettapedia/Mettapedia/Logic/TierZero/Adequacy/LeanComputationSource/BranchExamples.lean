module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BranchComposition
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicExamples

/-!
# An interleaved file with indexed recursive declarations

The first graph has two mutually recursive families and a repeated
edge. The second has one family with three recursive function fields.
Both follow a polymorphic definition, a query and an opaque value.
Changing the second graph to reuse the first key invalidates the file
even though the family counts and the constructor domains differ.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open BranchSchedule
open _root_.Lean (Name)
open MutualBranches (Graph)
open PublicExamples (Label refer labels address input late)
open OrderedParameters (declarations)
open SelectedSpine (Host)
open Execution (Checks)

namespace BranchExamples

noncomputable section

def cycle : Graph where
  key := 0
  size := 2
  edges i := if i = 0 then [1,1] else [0]
  positive := by decide
  bounded := by
    intro i _ j m
    split at m <;> simp at m <;> omega

def fork (key : Nat) : Graph where
  key := key
  size := 1
  edges _ := [0,0,0]
  positive := by decide
  bounded := by
    intro i _ j m
    simp at m
    omega

def route : Key → Label
  | .inl i => address i
  | .inr n => if n = 0 then 10 else 11

def limit : Key → Bool
  | .inl _ => true
  | .inr n => decide (n < 2)

def program (k : Nat) : List Command :=
  [.publish (.standard .natural),.publish (.family cycle),.publish (.standard .existence),
   .ask .choice (by decide),.publish (.standard .equality),.publish (.standard .quotient),
   .publish (.family (fork k)),.ask .classes (by decide),.publish (.standard .classes),
   .publish (.standard .choice),.publish (.standard .equivalence),.ask .propositions (by decide),
   .publish (.standard .propositions)]

theorem reserved : BranchPrefix.Reserved declarations := by
  refine ⟨PublicExamples.apart,?_⟩
  intro c mem
  rcases List.mem_cons.mp mem with rfl | m
  · rfl
  obtain rfl := List.mem_singleton.mp m
  rfl

theorem injective : Function.Injective owner := by
  intro a b eq
  cases b with
  | inl i =>
    apply exclusive (a := .standard i)
    rw [eq]
    exact included (.standard i)
  | inr k =>
    cases a with
    | inl i =>
      have bad := MutualBranches.no_key (CanonicalSchedule.included i)
      change MutualBranches.keyOf (owner (.inl i)) = none at bad
      rw [eq] at bad
      cases bad
    | inr j => exact congrArg Sum.inr (Name.num.inj (Name.num.inj eq).1).2

variable {xs : List Command} (fit : (keys xs).all limit = true)
include fit

theorem names (k : Key) (m : k ∈ keys xs) : refer (route k) = owner k := by
  cases k with
  | inl i => exact PublicExamples.names i
  | inr k =>
    have bound : k < 2 := of_decide_eq_true (List.all_eq_true.mp fit _ m)
    interval_cases k <;> rfl

theorem distinct : Distinct route xs := by
  intro i left j right same
  exact injective ((names fit i left).symm.trans ((congrArg refer same).trans (names fit j right)))

theorem reads (large : Bool) (F : Host Label) :
    Checks F .open [] (input ++ article route large xs) ↔ ordered [] xs = true := by
  have earlier := (PrintedNames.agreement late labels F).mpr (OrderedParameters.checks _)
  exact (BranchPrefix.criterion late labels reserved (distinct fit) (names fit) large F).trans
    (and_iff_right earlier)

omit fit

theorem confirmed (large : Bool) (F : Host Label) :
    Checks F .open [] (input ++ article route large (program 1)) ∧
    BranchPrefix.Verifies declarations large (program 1) := by
  have fit : (keys (program 1)).all limit = true := by decide
  have selected := (reads fit large F).mpr (by decide)
  exact ⟨selected,(BranchPrefix.agreement late labels reserved (distinct fit) (names fit) large F).mp selected⟩

theorem clash (large : Bool) (F : Host Label) :
    ¬ Checks F .open [] (input ++ article route large (program 0)) ∧
    ¬ BranchPrefix.Verifies declarations large (program 0) := by
  have fit : (keys (program 0)).all limit = true := by decide
  have no : ¬ Checks F .open [] (input ++ article route large (program 0)) := by
    rw [reads fit]
    decide
  exact ⟨no,fun yes => no ((BranchPrefix.agreement late labels reserved
    (distinct fit) (names fit) large F).mpr yes)⟩

end
end BranchExamples
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
