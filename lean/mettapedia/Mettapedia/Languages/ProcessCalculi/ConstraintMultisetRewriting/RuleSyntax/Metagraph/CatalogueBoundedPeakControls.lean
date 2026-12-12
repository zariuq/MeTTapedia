module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CatalogueBoundedPeaks

/-!
# Changing guards and decreasing high counts

An early catalogue can split into two routes to a later catalogue.
The guard that allows one route sees whether the lock is present.
A separate rule may add the first lock; two locks may also reduce to
one. Removing the positive-lock route exposes a critical peak that
is invisible at the minimum input containing only the start atom.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CatalogueBag.Counted.BoundedPeakControls

open GroundBagConfluence (Bag score)
open Mettapedia.Logic.Relation (Confluent IsNormal confluent_of_accessible_forks)
open _root_.Relation
open StableCountGuards (Guard)
open Cutoffs (closed? ClosedAbove)

def beginA : Nat := 0
def leftB : Nat := 1
def rightC : Nat := 2
def doneD : Nat := 3
def lock : Nat := 4
def unlockCounter : Nat := 5

def price (a : Nat) := if a=lock then 1 else if a=unlockCounter then 2 else 4-a
def phaseRank (p : Bool) := if p then 0 else 1

def replace (src dst : Bool) (a b : Nat) (guard : Guard Nat := .yes) : Entry Bool Nat :=
  ⟨src,dst,⟨⟨[a],[],[],[b]⟩,guard⟩⟩

def splitLeft := replace false false beginA leftB
def splitRight := replace false true beginA rightC
def noLock := replace false true leftB doneD (.exactly lock 0)
def hasLock := replace false true leftB doneD (.not (.exactly lock 0))
def addLock (phase : Bool) := replace phase phase unlockCounter lock
def fewerLocks (phase : Bool) : Entry Bool Nat :=
  ⟨phase,phase,⟨⟨[lock,lock],[],[],[lock]⟩,.yes⟩⟩

def program (complete : Bool) : List (Entry Bool Nat) :=
  [splitLeft,splitRight,noLock] ++ (if complete then [hasLock] else []) ++
    [replace false false rightC doneD,
      replace true true beginA doneD,replace true true leftB doneD,replace true true rightC doneD,
      addLock false,addLock true,fewerLocks false,fewerLocks true]

def cleanInput : World Bool Nat := (false,([beginA] : Bag Nat))
def lockedInput : World Bool Nat := (false,([beginA,lock] : Bag Nat))

theorem accepts_changing_guards_and_high_decrements :
    BoundedPeaks.check phaseRank price (program true) = true := by decide +kernel

theorem global_not_only_the_seed :
    Confluent (Step (program true)) :=
  ((BoundedPeaks.check_exact phaseRank price (program true)).mp accepts_changing_guards_and_high_decrements).2.2

theorem counts_can_move_both_ways :
    Cutoffs.cap (program true) lock = 1 ∧
    Step (program true) (false,([lock,lock] : Bag Nat)) (false,([lock] : Bag Nat)) ∧
    Step (program true) (false,([unlockCounter] : Bag Nat)) (false,([lock] : Bag Nat)) ∧
    (Guard.exactly lock 0).eval (([unlockCounter] : Bag Nat).count) = true ∧
    (Guard.exactly lock 0).eval (([lock] : Bag Nat).count) = false := by
  refine ⟨by decide +kernel,?_,?_,by decide +kernel,by decide +kernel⟩
  · exact Cutoffs.fire (e:=fewerLocks false) (by decide +kernel) _ rfl (by decide +kernel)
  · exact Cutoffs.fire (e:=addLock false) (by decide +kernel) _ rfl (by decide +kernel)

/-- An actual nonjoinable fork can require the extra lock. Both
branches from the smaller seed join, so checking only the ordinary
minimum would miss the conflict. -/
theorem minimum_without_guard_inventory_misses_conflict :
    rank phaseRank price (program false) = true ∧ closed? (program false) = true ∧
    BoundedPeaks.check phaseRank price (program false) = false ∧
    diagnose phaseRank price (program false) cleanInput = .unique (packWorld (true,([doneD] : Bag Nat))) ∧
    diagnose phaseRank price (program false) lockedInput =
      .disagree (packWorld (false,([leftB,lock] : Bag Nat))) (packWorld (true,([doneD,lock] : Bag Nat))) := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

def dropLastLock : Entry Bool Nat :=
  ⟨false,false,⟨⟨[lock],[],[],[]⟩,.not (.exactly lock 0)⟩⟩

private theorem only_one_successor {s x y : World Bool Nat}
    (l : Step [dropLastLock] s x) (r : Step [dropLastLock] s y) : x = y := by
  obtain ⟨u,hu,_,xu,_,ru⟩ := l
  obtain ⟨v,hv,_,yv,_,rv⟩ := r
  obtain rfl := List.mem_singleton.mp hu
  obtain rfl := List.mem_singleton.mp hv
  obtain ⟨left,hleft,xdata,_,_⟩ := ru
  obtain ⟨right,hright,ydata,_,_⟩ := rv
  have rest : left=right := add_left_cancel (a:=([lock] : Bag Nat)) (hleft.symm.trans hright)
  exact Prod.ext (xu.trans yv.symm) (xdata.trans (rest.symm ▸ ydata.symm))

/-- The gate rejects a program that can leave its high region.
This deterministic program is still confluent; a declined licence
is not a negative result about the program. -/
theorem refusal_of_cutoff_is_not_nonconfluence :
    rank phaseRank price [dropLastLock] = true ∧
    closed? [dropLastLock] = false ∧
    BoundedPeaks.check phaseRank price [dropLastLock] = false ∧
    Confluent (Step [dropLastLock]) := by
  have ranked : rank phaseRank price [dropLastLock] = true := by decide +kernel
  refine ⟨ranked,by decide +kernel,by decide +kernel,?_⟩
  apply confluent_of_accessible_forks
  · intro s
    apply (Subrelation.wf ?_ (measure (fun t : World Bool Nat => score (Sum.elim phaseRank price) (packWorld t))).wf).apply
    intro x y step
    exact DynamicCountRuns.falls ranked ((original [dropLastLock] y _).mpr ⟨x,step,rfl⟩)
  · intro s x y left right
    obtain rfl := only_one_successor left right
    exact ⟨x,.refl,.refl⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CatalogueBag.Counted.BoundedPeakControls
