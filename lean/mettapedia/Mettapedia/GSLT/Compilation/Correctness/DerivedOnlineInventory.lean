module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlineControls

/-!
# Six independent permissions on the same pair of boxes

The readback names the actual source and receiving histories. It
distinguishes all sustainable choices from those made by one computed
controller.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace TwoBoxes

open Exchange.Box (installed)
abbrev Case := History installed × History installed

/-- Stable reference numbers for six permissions, independent of the
list order used by the similarity tests. -/
def permissions : List (ℕ × Case) := [
  (5,both .body .body,both (.port "x") .body),
  (4,both .body (.port "y"),both .body (.port "y")),
  (0,firstBox .body,firstBox .body),
  (1,firstBox .body,firstBox (.port "x")),
  (2,both .body .body,both .body .body),
  (3,both .body (.port "y"),both (.port "x") (.port "y"))]

theorem agreement : permissions.map Prod.snd = unrestrictedSecond := rfl

def selectedTable (mask : ℕ) : Table installed installed :=
  (permissions.filter fun z => mask.testBit z.1).map Prod.snd

theorem selected_iff (mask : ℕ) (c : Case) :
    c ∈ selectedTable mask ↔ ∃ i, (i,c) ∈ permissions ∧ mask.testBit i = true := by
  simp only [selectedTable,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨⟨i,c'⟩,m,h⟩;subst c; exact ⟨i,m⟩
  · rintro ⟨i,m⟩;exact ⟨(i,c),m,rfl⟩

/-- Return the reference numbers of all sustainable permissions. -/
def retained (t : Table installed installed) :=
  permissions.filterMap fun z =>
    if (plansFor identity t z.2.1 z.2.2).isEmpty then none else some z.1

theorem retained_iff (t : Table installed installed) (i : ℕ) :
    i ∈ retained t ↔
      ∃ c, (i,c) ∈ permissions ∧ admitted (allows t) identity c.1 c.2 := by
  rw [retained,List.mem_filterMap]
  constructor
  · rintro ⟨⟨j,c⟩,mem,selected⟩
    split at selected
    · contradiction
    · rename_i h
      cases selected
      exact ⟨c,mem,(available ..).mp
        (List.exists_mem_of_ne_nil _ (fun no => h (by rw [no];rfl)))⟩
  · rintro ⟨c,mem,admitted⟩
    obtain ⟨rs,yes⟩ := (available ..).mpr admitted
    refine ⟨(i,c),mem,?_⟩
    split
    · rename_i h
      have empty := List.isEmpty_iff.mp h
      rw [empty] at yes
      cases yes
    rfl

/-- A direct reading of the finite program returned by the backward pass. -/
def chosen (u : Controller installed installed identity) :=
  permissions.filterMap fun z =>
    if (u.image z.2.1).map (same z.2.2) == some true then some z.1 else none

theorem chosen_iff (u : Controller installed installed identity) (i : ℕ) :
    i ∈ chosen u ↔ ∃ c, (i,c) ∈ permissions ∧ u.image c.1 = some c.2 := by
  rw [chosen,List.mem_filterMap]
  constructor
  · rintro ⟨⟨j,c⟩,mem,hit⟩
    split at hit
    · rename_i pair
      cases hit
      have eq := eq_of_beq pair
      obtain ⟨z,ok,same⟩ := Option.map_eq_some_iff.mp eq
      exact ⟨_,mem,ok.trans (congrArg some ((same_iff ..).mp same).symm)⟩
    · contradiction
  · rintro ⟨c,m,h⟩
    refine ⟨(i,c),m,?_⟩
    split
    · rfl
    · rename_i no
      exact False.elim (no (beq_iff_eq.mpr (Option.map_eq_some_iff.mpr ⟨c.2,h,(same_iff ..).mpr rfl⟩)))

theorem chosen_subset (t : Table installed installed)
    (u : Controller installed installed identity)
    (found : (Backward.prepare identity t).1 = some u) : chosen u ⊆ retained t := by
  intro i hit
  obtain ⟨c,m,h⟩ := (chosen_iff ..).mp hit
  exact (retained_iff ..).mpr ⟨c,m,u,(Backward.decision ..).2.1 _ found,h⟩

end TwoBoxes

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online
