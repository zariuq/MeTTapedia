module

public import Mettapedia.Logic.Relation.Normalization

/-!
# Placement on minimal reachable sites

A request can be served at a reachable eligible site. For terminating
dependencies, it suffices to select the eligible sites that cannot reach
another eligible site by a nonempty path.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.Relation.ReachabilityCover

open _root_.Relation (ReflTransGen TransGen reflTransGen_iff_eq_or_transGen)

universe u
variable {α : Type u}

/-- Continue along a nonempty dependency path to another eligible site. -/
def towardEligible (step : α → α → Prop) (eligible : α → Prop) (source target : α) : Prop :=
  TransGen step source target ∧ eligible target

def MinimalSite (step : α → α → Prop) (eligible : α → Prop) (site : α) : Prop :=
  eligible site ∧ IsNormal (towardEligible step eligible) site

def Covers (step : α → α → Prop) (eligible selected : α → Prop) : Prop :=
  ∀ source, eligible source → ∃ site, eligible site ∧ selected site ∧ ReflTransGen step source site

theorem exists_minimal_site {step : α → α → Prop} {eligible : α → Prop}
    (terminates : WellFounded (fun target source => step source target))
    {source : α} (allowed : eligible source) :
    ∃ site, ReflTransGen step source site ∧ MinimalSite step eligible site := by
  have accessible : Acc (fun target source => towardEligible step eligible source target) source :=
    Subrelation.accessible (fun move => TransGen.swap _ _ move.1)
      (accessible_transitiveClosure (terminates.apply source))
  obtain ⟨site, reaches, finished⟩ := exists_normalForm_of_acc accessible
  have eligibleSite : eligible site := by
    cases reaches with
    | refl => exact allowed
    | tail _ move => exact move.2
  have expand : towardEligible step eligible ≤ ReflTransGen step :=
    fun _ _ move => move.1.to_reflTransGen
  exact ⟨site, ReflTransGen.lift' id expand _ _ reaches, eligibleSite, finished⟩

theorem covers_iff_selects_minimal {step : α → α → Prop} {eligible selected : α → Prop}
    (terminates : WellFounded (fun target source => step source target)) :
    Covers step eligible selected ↔ ∀ site, MinimalSite step eligible site → selected site := by
  constructor
  · intro covers site minimal
    obtain ⟨target, allowed, chosen, reaches⟩ := covers site minimal.1
    rcases reflTransGen_iff_eq_or_transGen.mp reaches with equal | moves
    · exact equal ▸ chosen
    · exact False.elim (minimal.2 target ⟨moves, allowed⟩)
  · intro chooses source allowed
    obtain ⟨site, reaches, minimal⟩ := exists_minimal_site terminates allowed
    exact ⟨site, minimal.1, chooses site minimal, reaches⟩

private def twoOwners (source target : Nat) : Prop := source = 1 ∧ target = 0

example : Covers twoOwners (· ≤ 1) (· = 0) := by
  intro source eligible
  have cases : source = 0 ∨ source = 1 := by omega
  rcases cases with rfl | rfl
  · exact ⟨0, by decide, rfl, .refl⟩
  · exact ⟨0, by decide, rfl, .single ⟨rfl, rfl⟩⟩

example : ¬ Covers twoOwners (· ≤ 1) (· = 1) := by
  intro covers
  obtain ⟨site, _, chosen, reaches⟩ := covers 0 (by decide)
  have stopped : IsNormal twoOwners 0 := by
    intro target edge
    exact Nat.zero_ne_one edge.1
  have equal := stopped.reflTransGen_eq reaches
  exact Nat.zero_ne_one (equal.symm.trans chosen)

end Mettapedia.Logic.Relation.ReachabilityCover
