module

public import Mettapedia.GSLT.Examples.CheckedChoice
public import Mettapedia.GSLT.Core.GSLTConstructions

/-!
# Reduction choices at the same checked calls

Two policies agree about every normal form. One reaches a normal form
from zero and the other keeps returning to zero. A third policy blocks
all calls and thereby introduces a new normal form.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Examples.CheckedChoice

open Mettapedia.GSLT.Compilation.Hosting.Premises
open BranchReplay ReturnReplay
open Mettapedia.GSLT.Compilation.Correctness.SelectedObservations

def selection (policy : List (Move Nat Nat Nat) → Bool) : (theory raw).StepFilter where
  keep := accepted (X := Nat) (Y := Nat) (reader calls) #[] (fun _ _ => 1) (fun _ => policy)
  keep_sound := included (reader calls) #[] (fun _ _ => 1) (fun _ => policy) (empty calls) _ _
  resp_left := by rintro x y z rfl h; exact ⟨z,h,rfl⟩
  resp_right := by rintro x y z h rfl; exact h

theorem progress_iff (policy : List (Move Nat Nat Nat) → Bool) :
    (selection policy).SameNormalForms ↔
      (∃ y, (selection policy).keep (0 : Nat) y) ∧ (∃ y, (selection policy).keep (3 : Nat) y) := by
  rw [GSLT.StepFilter.sameNormalForms_iff]
  constructor
  · intro step
    exact ⟨step (0 : Nat) ⟨(1 : Nat),(fact_iff menu 0 1).mpr (by simp [menu])⟩,
      step (3 : Nat) ⟨(4 : Nat),(fact_iff menu 3 4).mpr (by simp [menu])⟩⟩
  · rintro ⟨start,other⟩ x ⟨y,h⟩
    change Nat at x y
    by_cases zero : x = 0
    · exact zero.symm ▸ start
    by_cases three : x = 3
    · exact three.symm ▸ other
    have mem := (fact_iff menu x y).mp h
    simp [menu,zero,three] at mem

theorem first_normalizes :
    (selection firstOnly).SameNormalForms ∧
      ∃ y, ((theory raw).restrict (selection firstOnly)).MultiStep (0 : Nat) y ∧
        (theory raw).MultiStep (0 : Nat) y ∧ (theory raw).IsNormalForm y := by
  have enough := (progress_iff firstOnly).mpr
    ⟨⟨(1 : Nat),universal_successors.1⟩,⟨(4 : Nat),(kept_iff 3 4).mpr (.inr ⟨rfl,rfl⟩)⟩⟩
  exact ⟨enough,enough.normalize _ removed_loop.1⟩

def repeatAtZero (ms : List (Move Nat Nat Nat)) : Bool :=
  (ms.filterMap Move.entry?).all (fun i => decide (i = 2 ∨ i = 0))

theorem same_forms_can_diverge :
    (selection repeatAtZero).SameNormalForms ∧
      ¬Acc (flip (selection repeatAtZero).keep) (0 : Nat) := by
  have loops : (selection repeatAtZero).keep (0 : Nat) (0 : Nat) := by
    exact ⟨[.enter 2,.yield 0],2,by decide +kernel⟩
  have moves : (selection repeatAtZero).keep (3 : Nat) (4 : Nat) := by
    exact ⟨[.enter 0,.yield 4],2,by decide +kernel⟩
  exact ⟨(progress_iff _).mpr ⟨⟨(0 : Nat),loops⟩,⟨(4 : Nat),moves⟩⟩,
    not_acc_iff_exists_descending_chain.mpr ⟨fun _ => (0 : Nat),rfl,fun _ => loops⟩⟩

theorem no_moves :
    ¬ (selection (fun _ => false)).SameNormalForms := by
  intro same
  obtain ⟨_,ms,paid,published⟩ := ((progress_iff _).mp same).1
  exact Bool.false_ne_true ((checked_iff ..).mp published).2.1

#print axioms first_normalizes
#print axioms same_forms_can_diverge
#print axioms no_moves

end Mettapedia.GSLT.Examples.CheckedChoice
