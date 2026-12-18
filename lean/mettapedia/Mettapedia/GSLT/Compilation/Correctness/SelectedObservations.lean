module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.BranchReplay
public import Mettapedia.GSLT.Core.SemanticCoverage

/-!
# Observations under restrictions of checked calls

An allowed history can establish an answer of the original program.
When a returned value can be used as the next request, this gives a
forward translation on the observed steps. The observation here is
literal equality of endpoints. No assertion about equality of proof
histories is needed.

Both universal tests pull back. `allNext` tests the successors of a
state and the adjoint `semanticBox` tests its predecessors. Removing
the last outgoing step can prevent eventual success at a non-goal.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.SelectedObservations

open Hosting.Premises CallReturn ReturnReplay
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search (Space)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open Mettapedia.GSLT.IndexedOperational

variable {X Y T I K : Type} [DecidableEq X]

section Results

variable [DecidableEq Y] {P : Program X Y T I}
  (reader : Reader P K) (book : Results X Y) (charge : Work X Y T K)
  (permit : X → List (Move X Y K) → Bool)

/-- Possible checked returns across all submissions satisfying the
history policy. One particular proposer may find fewer. -/
def accepted (q : X) (v : Y) : Prop :=
  ∃ ms paid, publish (Reason := Empty) reader book charge q (permit q) (.ok ms) =
    .checked v ms paid

theorem included (licensed : book.Valid P) :
    accepted reader book charge permit ≤ P.leastModel := by
  rintro q v ⟨_,_,yes⟩
  exact published_answer _ _ _ _ _ licensed yes

open BranchReplay (program initial initial_answer initial_restricts empty)

/-- Removing alternatives beyond a given position and screening their
full histories give exactly the same endpoint relation. -/
theorem initial_iff (S : Space X Y) (width : Nat) :
    accepted (BranchReplay.reader S) #[] (fun _ _ => 1)
      (fun _ ms => (ms.filterMap Move.entry?).all (fun i => decide (i < width))) =
      (program (initial S width)).leastModel := by
  funext x y
  apply propext
  constructor
  · rintro ⟨ms,paid,yes⟩
    obtain ⟨_,kept,ran⟩ := (checked_iff ..).mp yes
    have replayed := ((initial_restricts S width).checked_iff #[] (fun _ _ => 1) x
      (fun _ => true) (offer := .ok ms) (Reason := Empty)).mpr
      ⟨(checked_iff ..).mpr ⟨rfl,rfl,ran⟩,kept⟩
    exact published_answer _ _ _ _ _ (empty _) replayed
  · intro yes
    obtain ⟨ms,kept,valid⟩ := initial_answer S width yes
    exact ⟨ms,ms.length,(checked_iff ..).mpr ⟨rfl,kept,((checked_iff ..).mp valid).2.2⟩⟩

end Results

abbrev theory (r : X → X → Prop) := equalityGSLT X r

def test (r : X → X → Prop) (p : X → Prop) : EquationPredicate (theory r) :=
  ⟨p,fun {_ _} h => by cases h; rfl⟩

variable {P : Program X X T I} (reader : Reader P K) (book : Results X X)
  (charge : Work X X T K) (permit : X → List (Move X X K) → Bool)

local notation "chosen" => accepted reader book charge permit
local notation "base" => P.leastModel

def inclusion (licensed : book.Valid P) : OperationalTranslation (theory chosen) (theory base) where
  mapTerm x := x
  mapEquiv h := h
  mapStep := included reader book charge permit licensed _ _

variable (licensed : book.Valid P)
include licensed

theorem observations (p : X → Prop) (x : X) :
    (semanticDiamond (theory chosen) (test chosen p) x →
      semanticDiamond (theory base) (test base p) x) ∧
    (semanticReach (theory chosen) (test chosen p) x →
      semanticReach (theory base) (test base p) x) ∧
    (allNext (test base p) x → allNext (test chosen p) x) ∧
    (semanticBox (theory base) (test base p) x →
      semanticBox (theory chosen) (test chosen p) x) := by
  let f := inclusion reader book charge permit licensed
  refine ⟨?_,f.may (test base p) x,f.allNext_of_map (test base p) x,?_⟩
  · intro possible
    obtain ⟨y,edge,hit⟩ := (gsltDiamond_spec _ _ _).mp possible
    exact (gsltDiamond_spec _ _ _).mpr ⟨y,f.mapStep edge,hit⟩
  · intro all
    exact (gsltBox_spec _ _ _).mpr fun y edge => (gsltBox_spec _ _ _).mp all y (f.mapStep edge)

/-- Every successor property is reflected exactly when no endpoint
has been lost. The test separating a missing edge is the set of all
retained successors of its input. -/
theorem equality_iff :
    (∀ p x, allNext (test chosen p) x → allNext (test base p) x) ↔ chosen = base := by
  constructor
  · intro reflect
    refine le_antisymm (included reader book charge permit licensed) ?_
    exact fun x y step => reflect (chosen x) x (fun _ h => h) y step
  · intro same
    rw [same]
    exact fun _ _ h => h

theorem terminates {x : X} (ends : Acc (flip base) x) : Acc (flip chosen) x := by
  induction ends with
  | intro x _ ih =>
    exact .intro _ fun y edge => ih y (included reader book charge permit licensed x y edge)

theorem must {p : X → Prop} {x : X}
    (progress : ∀ y, ¬p y → (∃ z, base y z) → ∃ z, chosen y z)
    (always : mustReach (test base p) x) :
    mustReach (test chosen p) x := by
  change InevitableObservation.Inevitable base p x at always
  change InevitableObservation.Inevitable chosen p x
  induction always with
  | hit h => exact .hit h
  | @progress x active _ ih =>
    by_cases done : p x
    · exact .hit done
    · exact .progress (progress _ done active) fun y edge =>
        ih y (included reader book charge permit licensed _ _ edge)

#print axioms initial_iff
#print axioms observations
#print axioms equality_iff
#print axioms terminates
#print axioms must

end Mettapedia.GSLT.Compilation.Correctness.SelectedObservations
