module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedIndependentDeclarations
public import Mettapedia.GSLT.Compilation.Correctness.OrderedSplitTransport
public import Mettapedia.GSLT.Compilation.Correctness.OrderedCopyEmbedding

/-!
# Four declared options with identical submitted endpoints

The genuine SplitRequests root acts under a binder. Its child uses
a freshness check and two guard occurrences in addition to the
rewriting premise. Only positions zero and two pass. They have
different guard assignments but the very same receiving history.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Online (Output RelationAt)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace Split

open Ordered
open Ordered.Split (earlier later chosen swapped reused wrong p visible alternatives)
open Ordered.Native (Schedule)
open Ordered.Native.Copying.Interpretation
  (ofSchedule of_sends of_steps back accepts_iff block)
open Declarations (Phases Listed)
open Mettapedia.GSLT.Control (SyntaxAction)

def input : Firing earlier := ⟨p.event,visible.1⟩
def phases (s : Schedule) := (ofSchedule s).phases

def proposed (_ : Event) : List Phases :=
  [phases chosen,phases reused,phases swapped,phases wrong]

abbrev offers : Menu (A := earlier) (B := later) chosen.term :=
  Declarations.book earlier later .rows chosen.term chosen.natural proposed

abbrev permitted :=
  Listed earlier later .rows chosen.term chosen.natural input.val

theorem actual (s : Schedule) (bound : s.term = chosen.term) :
    permitted (phases s) ↔ Schedule.Related .rows s earlier later Ordered.Split.original := by
  rcases s with ⟨term,law,rows⟩
  change term = chosen.term at bound
  subst term
  constructor
  · intro h
    exact back h.2 rfl
  · intro h
    exact ⟨rfl,of_sends h⟩

theorem accepted :
    permitted (phases chosen) ∧ ¬permitted (phases reused) ∧
    permitted (phases swapped) ∧ ¬permitted (phases wrong) := by
  obtain ⟨ok,second,_,_⟩ := alternatives
  obtain ⟨_,_,_,_,bad,also⟩ := Ordered.Split.endpoints_fail
  exact ⟨(actual chosen rfl).mpr ok.2.1,fun h => bad ((actual reused rfl).mp h),
    (actual swapped rfl).mpr second.2.1,fun h => also ((actual wrong rfl).mp h)⟩

theorem index (i : ℕ) :
    i ∈ Menu.indices offers input ↔ i = 0 ∨ i = 2 := by
  have step := Declarations.at_index earlier later .rows chosen.term chosen.natural proposed input i
  refine step.trans ?_
  have h := accepted
  change (∃ s, [phases chosen,phases reused,phases swapped,phases wrong][i]? =
    some s ∧ permitted s) ↔ _
  rcases i with _|_|_|_|i <;> simp [h.2.1,h.2.2.2]
  · exact h.1
  · exact h.2.2.1

theorem positions : Menu.indices offers input = [0,2] := by
  let ok := fun i => (Menu.atIndex offers input i).isSome
  have h (i : ℕ) : ok i = true ↔ i = 0 ∨ i = 2 :=
    Option.isSome_iff_exists.trans (((Menu.index_iff ..).symm).trans (index i))
  have a := (h 0).mpr (.inl rfl)
  have b := (h 2).mpr (.inr rfl)
  have c : ok 1 = false := Bool.eq_false_iff.mpr (by simp [h])
  have d : ok 3 = false := Bool.eq_false_iff.mpr (by simp [h])
  change (List.range (offers input).length).filter ok = _
  have four : (offers input).length = 4 := by rfl
  rw [four,show List.range 4 = [0,1,2,3] from rfl]
  simp [a,b,c,d]

def incoming := Exchange.unit input

def output : History later := ⟨_,_,block accepted.1.2⟩

theorem received :
    word output.block.val = [Ordered.Split.first.event,Ordered.Split.last.event] := by
  have display := (Ordered.Native.Copying.Interpretation.issued accepted.1.2.fits
    accepted.1.2.sound (B := later)).1
  refine display.trans ?_
  change ((ofSchedule chosen).steps Ordered.Split.original).map Call.event = _
  rw [of_steps,Ordered.Split.same_events.1]
  rfl

theorem same_block :
    block accepted.2.2.1.2 = block accepted.1.2 := by
  apply Subtype.ext
  apply Live.injective
  refine Eq.trans (Ordered.Native.Copying.Interpretation.issued
    accepted.2.2.1.2.fits accepted.2.2.1.2.sound (B := later)).1 ?_
  change ((ofSchedule swapped).steps Ordered.Split.original).map Call.event = word output.block.val
  rw [of_steps,Ordered.Split.same_events.2.1,received]
  rfl

theorem both_choices :
    Menu.atIndex offers input 0 = some (block accepted.1.2) ∧
    Menu.atIndex offers input 2 = some (block accepted.1.2) := by
  have a := Declarations.sent earlier later .rows chosen.term chosen.natural
      proposed input 0 (phases chosen) rfl accepted.1
  have b := Declarations.sent earlier later .rows chosen.term chosen.natural
      proposed input 2 (phases swapped) rfl accepted.2.2.1
  exact ⟨a,b.trans (congrArg some same_block)⟩

end Split

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent
