module

public import Mettapedia.Machines.Places.CanonicalIndexRegion
public import Mettapedia.Machines.Places.SortControls

/-!
# The same terms at a sort and an index

The last field of the arrow is visited first. The ordinary name and
the application with no fields agree there. The first field of the
arrow contains the very same two terms as indices. A table forgetting
their roles incorrectly reports success for the whole arrow.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SortSpelling.Canonical.Examples

open Delayed.BindingTrees ImageAgreement
open Controls (plain applied atIndex closedCall)
open Index (Question)

def keep (_ : Item Nat) (_ : List (Item Nat)) := true
def cache := History.window keep 4 reuse

theorem safe : cache.hits ⊆ machine.earlyRegion := sound_window ..

def atSort : Question Nat := ⟨[plain],0,[applied],.idx 0⟩
def atData : Question Nat := ⟨[atIndex plain],0,[applied],atIndex (.idx 0)⟩

theorem shorthand :
    Question.attempt cache 1 4 atSort = some 3 ∧
    Question.attempt cache 1 0 atSort = none ∧
    Question.attempt cache 0 4 atSort = none ∧
    Question.attempt cache 8 4 atData = none := by decide +kernel

theorem one_visit (call : Apply Nat Nat) (cmp : Tree Nat → Tree Nat → Bool)
    (refl : ∀ t, cmp t t = true) :
    atSort.usual call cmp 4 = some (true,3) :=
  Question.succeeds cache safe 1 shorthand.1 call cmp refl

theorem strictly_larger :
    ¬ ∃ limit, Index.direct Controls.table limit atSort.context atSort.index
      atSort.args atSort.template 4 = some 3 := by
  rintro ⟨limit,yes⟩
  obtain ⟨_,_,raw,bound,eq⟩ := Index.admitted Controls.table Controls.legal_table yes
  have found : raw = plain := Option.some.inj bound.symm
  subst raw
  cases eq

theorem data_never (limit : Nat) :
    Question.attempt cache limit 4 atData ≠ some 3 := by
  intro hit
  obtain ⟨_,_,raw,bound,same⟩ := Question.necessary (Question.succeeds cache safe limit hit)
  have found : raw = atIndex plain := Option.some.inj bound.symm
  subst raw
  exact Controls.index_is_data.2 same.symm

def wrapped (x : Tree Nat) : Tree Nat :=
  .node .arrow (.cons 0 (atIndex x) (.cons 0 x .nil))

def viewAt (x : Tree Nat) : Request Nat := (true,⟨.lift 0,0,x⟩)

def ignoreMode := History.window keep 4 fun p q =>
  Images.machine.shared p.1.2 q.1.2 && Images.machine.shared p.2.2 q.2.2

theorem collision :
    machine.attempt ignoreMode 8 8 (viewAt (wrapped plain)) (viewAt (wrapped applied)) = true ∧
    machine.attempt cache 8 8 (viewAt (wrapped plain)) (viewAt (wrapped applied)) = false ∧
    machine.read (viewAt (wrapped plain)) ≠ machine.read (viewAt (wrapped applied)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro wrong
  cases wrong

theorem not_safe : ¬ ignoreMode.hits ⊆ machine.earlyRegion :=
  fun ok => collision.2.2 (machine.attempt_sound ignoreMode ok collision.1)

/-- A substituted application is harmless when the template never
uses its slot. A visibly equal but active image does not qualify. -/
theorem skipped_argument :
    Question.attempt cache 3 2 ⟨[plain],0,[applied,closedCall],.idx 0⟩ = some 1 ∧
    Question.attempt cache 3 2 ⟨[closedCall],0,[closedCall],.idx 0⟩ = none := by
  decide +kernel

end Mettapedia.Machines.SortSpelling.Canonical.Examples
