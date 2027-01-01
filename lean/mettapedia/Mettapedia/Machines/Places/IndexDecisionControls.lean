module

public import Mettapedia.Machines.Places.IndexWorkers
public import Mettapedia.Machines.Places.CanonicalIndexControls

/-!
# Distinguishing an observed difference from a stopped comparison
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SortSpelling.Canonical.Examples

open Delayed.BindingTrees ImageAgreement
open Controls (plain applied atIndex closedCall spend)
open Index (Question)

def absent : Question Nat := ⟨[],0,[],plain⟩
def active : Question Nat := ⟨[plain],0,[closedCall],.idx 0⟩
def shared : Question Nat := ⟨[wrapped plain],0,[wrapped applied],.idx 0⟩

theorem three_cases :
    Question.trial cache 6 4 atSort = some (true,3) ∧
    Question.trial cache 6 4 atData = some (false,3) ∧
    Question.trial cache 1 4 atData = none ∧
    Question.trial cache 6 0 atData = none ∧
    Question.trial cache 0 4 absent = some (false,3) ∧
    Question.trial cache 6 4 active = none := by decide +kernel

theorem missing (call : Apply Nat Nat) (test : Tree Nat → Tree Nat → Bool)
    (refl : ∀ t, test t t = true) :
    absent.usual call test 4 = some (false,3) :=
  Question.common_no.mpr ⟨rfl,rfl,rfl⟩ call test refl

theorem different_services :
    active.usual spend Images.same 2 = some (true,0) ∧
    active.usual stop Images.same 2 = none ∧
    active.usual spend Images.same 1 = none := by decide +kernel

theorem different_tests (call : Apply Nat Nat) :
    atData.usual call Images.same 4 = some (false,3) ∧
    atData.usual call (fun _ _ => true) 4 = some (true,3) := by
  refine ⟨Question.refused cache three_cases.2.1 call,?_⟩
  exact (Question.common _).mpr ⟨rfl,rfl,rfl⟩ call

theorem cannot_forget :
    Question.trial ignoreMode 8 4 shared = some (true,3) ∧
    Question.trial cache 8 4 shared = some (false,3) ∧
    (∀ call, shared.usual call Images.same 4 = some (false,3)) := by
  have wrong : Question.trial ignoreMode 8 4 shared = some (true,3) := by decide +kernel
  have no : Question.trial cache 8 4 shared = some (false,3) := by decide +kernel
  exact ⟨wrong,no,Question.refused cache no⟩

end Mettapedia.Machines.SortSpelling.Canonical.Examples
