module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlineExecution
public import Mettapedia.GSLT.Compilation.Correctness.DerivedExchangeBinder

/-!
# Two policy closures and one irreversible decision

The first action reduces the left box. The next input chooses between
two genuine proof routes in the right box. A policy which insists
that the target use the same route at both boxes requires advance
knowledge of the second input. Every complete history is translatable.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace TwoBoxes

open Exchange.Box (installed before after direct opened atPort)
open Mettapedia.GSLT.Control (Selected)

def pair (x y : Pattern) := Pattern.apply "Pair" [x,y]

/-- At each of the two occurrences one can use the authored Body rule
or enter the port and fire Leaf with a named opening. -/
inductive Mode
  | body
  | port (name : String)

def proof : Mode → Event
  | .body => direct.val
  | .port n => opened n

theorem selected (m : Mode) :
    Selected installed.places (Event.declared installed) before (proof m).place after
      (proof m).focus := by
  cases m with
  | body => exact ((Event.check_iff _ _).mp direct.property).2.1
  | port n => exact ((Event.check_iff _ _).mp (atPort n).property).2.1

def side (m : Mode) (i : Nat) (x y : Pattern) : Event :=
  ⟨x,x,.argument i :: (proof m).place,(proof m).focus,y,y,0,0⟩

abbrev start := pair before before
abbrev middle := pair after before
abbrev finish := pair after after

def left (m : Mode) : Firing installed :=
  ⟨side m 0 start middle,by
    refine (Event.check_iff ..).mpr ⟨rfl,?_,rfl⟩
    exact Selected.argument (c := "Pair") (xs := [before,before]) (i := 0)
      rfl rfl (selected m)⟩

def right (m : Mode) : Firing installed :=
  ⟨side m 1 middle finish,by
    refine (Event.check_iff ..).mpr ⟨rfl,?_,rfl⟩
    exact Selected.argument (c := "Pair") (xs := [after,before]) (i := 1)
      rfl rfl (selected m)⟩

def firstBox (m : Mode) : History installed := Exchange.unit (left m)

def both (m n : Mode) : History installed :=
  ⟨start,finish,join (single (left m) rfl) (single (right n) rfl)⟩

def demand : Table installed installed := [
  (firstBox .body,firstBox .body),
  (firstBox .body,firstBox (.port "x")),
  (both .body .body,both .body .body),
  (both .body (.port "y"),both (.port "x") (.port "y"))]

def flexible : Table installed installed :=
  (both .body (.port "y"),both .body (.port "y")) :: demand

abbrev identity : State installed → State installed := id

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8192 in
theorem controls :
    verify identity demand = true ∧ decideTable identity demand = false ∧
    decideTable identity flexible = true := by
  decide +kernel

theorem family_only :
    (∃ U : Set (Controller installed installed identity),
      ∀ p q, allows demand p q ↔ ∃ u ∈ U, u.image p = some q) ∧
    ¬ ∃ u : Controller installed installed identity, Selects (allows demand) u := by
  refine ⟨(decides ..).mp ((agrees ..).mp controls.1),fun h => ?_⟩
  have good := (decision ..).mpr h
  rw [controls.2.1] at good
  contradiction

theorem repaired : Selects (allows flexible) (translator identity flexible) :=
  selects _ _ controls.2.2

end TwoBoxes

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online
