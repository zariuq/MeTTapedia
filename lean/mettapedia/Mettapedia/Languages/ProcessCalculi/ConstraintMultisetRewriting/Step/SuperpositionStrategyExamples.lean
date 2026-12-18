module

public import Mettapedia.GSLT.Core.StablePriorityOrder
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SuperpositionSearchExamples
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SuperpositionSimplifier

/-!
# A strategy-sensitive budget for a strategy-insensitive contradiction

The first clause is false at x = b. Its two orientations generate
two occurrences of b ≠ b. A heavier second clause postpones their
selection on an age turn. Both strategies have the same proportion
of protected turns and both are refutationally complete.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.SearchExamples

open Mettapedia.Logic.LP
open Mettapedia.GSLT.Core WeightedOccurrenceControl GivenClauseLoop Generation
open Mettapedia.GSLT.Core.GivenClauseLoop.Maintenance Scheduled
open LiftingControls

local instance : LinearOrder (GroundTerm csig) := params.order
local instance : WellFoundedLT (GroundTerm csig) := params.order_wellFounded
local instance : GroundSimplification csig := params.order_simplification

def simplify := Contraction.simplify params.grounded.toStableOrder
def wrapped : C := [⟨true,q (p b),q b⟩]
def closed : C := [⟨true,q b,q b⟩]
def pureWeight : Policy C where
  queue _ _ := weight
  backward _ _ := none
  simplify := simplify
def balanced := balance pureWeight score 2 3
def blocked := blocks pureWeight Clock.Controls.quota (by decide) 0

def two : C := [⟨true,p (x 0),p b⟩,⟨true,x 0,b⟩]
def other : C := [⟨true,q (p (p a)),q (p (p b))⟩]
def problem := [two,other]

def answer (π : Policy C) (ds : List C) (i : ℕ) :=
  Maintenance.verdict (Scheduled.run calculus π ds i)

theorem at_deadline :
    answer balanced problem 2 = .suspended ∧
    answer blocked problem 2 = .commit ∧
    answer balanced problem 3 = .commit := by
  unfold answer balanced blocked balance blocks pureWeight weight age fifo
  simp only [Timed.sorted_eq]
  decide +kernel

theorem after_two :
    (Scheduled.run calculus balanced problem 2).active.map Entry.clause = [two,other] ∧
    (Scheduled.run calculus blocked problem 2).active.map Entry.clause = [two] := by
  unfold balanced blocked balance blocks pureWeight weight age fifo
  simp only [Timed.sorted_eq]
  decide +kernel

theorem same_refutations (ds : List C) :
    Maintenance.Refutes params.grounded freshNames balanced ds ↔
      Maintenance.Refutes params.grounded freshNames blocked ds :=
  Maintenance.policy_agreement params.grounded freshNames balanced ds blocked θb
    (Contraction.checked params.grounded.toStableOrder)
    (Contraction.checked params.grounded.toStableOrder)
    (Scheduled.balanced pureWeight score 3 (by decide : 0 < 2))
    (rotated pureWeight Clock.Controls.quota (by decide) (i := 0) (w := 2)
      (by decide) (by decide))

def priority (i : Bool) : QueueDiscipline Job :=
  if i then age score else fifo C

def change (choose : ℕ → Board C → Bool) :=
  adaptive pureWeight Clock.Switching.aligned choose priority

theorem always_balance : change (fun _ _ => true) = balanced := by
  simp [change,adaptive,priority,Clock.Switching.aligned,balanced,balance,reserve]

theorem always_blocks : change (fun _ _ => false) = blocked := by
  simp [change,adaptive,priority,Clock.Switching.aligned,blocked,blocks,reserve,
    Clock.Blocks.alternate,Clock.Controls.quota,Clock.Blocks.two]
  constructor <;> funext i t <;> split_ifs <;> simp_all

theorem switching (choose : ℕ → Board C → Bool) (ds : List C) :
    Maintenance.Refutes params.grounded freshNames (change choose) ds ↔
      Maintenance.Refutes params.grounded freshNames balanced ds := by
  unfold change
  rw [Maintenance.adaptive_iff params.grounded freshNames pureWeight ds
      (Contraction.checked params.grounded.toStableOrder) θb Clock.Switching.aligned
      choose priority Clock.Switching.shared (by
        intro j
        cases j
        · exact Or.inr fifo_least
        exact Or.inl (age_least score))]
  exact (Maintenance.policy_iff params.grounded freshNames balanced ds
    (Contraction.checked params.grounded.toStableOrder) θb
    (Scheduled.balanced pureWeight score 3 (by decide : 0 < 2))).symm

theorem budget_separates :
    ¬ ∀ ds i, answer balanced ds i = answer blocked ds i := by
  intro same
  have wrong := same problem 2
  rw [at_deadline.1,at_deadline.2.1] at wrong
  contradiction

theorem demodulates : simplify wrapped [pxx] = some [closed] := by decide +kernel
theorem false_literal : simplify closed [] = some [[]] := by decide +kernel
theorem declines_direct : simplify pbNeB [pxx] = none := by decide +kernel

theorem no_contradiction :
    answer blocked [pxx] 0 = .suspended ∧ answer blocked [pxx] 1 = .refuted := by
  unfold answer blocked blocks pureWeight weight fifo
  simp only [Timed.sorted_eq]
  decide +kernel

/-- A new fact can also contract an already active clause.
Here the old clause is selected
from the active store and the equation is still waiting. -/
def revisit : Policy C := {pureWeight with backward := fun _ _ => some weight}

def before : Board C := ⟨inputs [wrapped],[⟨pxx,0,1,0⟩]⟩

theorem revisits_active :
    let t := (Scheduled.step calculus revisit 4 before).2
    t.active = [] ∧ t.passive.map Entry.clause = [pxx,closed] ∧
      t.passive.map Entry.height = [0,0] ∧ t.passive.map Entry.batch = [1,5] := by
  unfold revisit weight
  simp only [Timed.sorted_eq]
  decide +kernel

theorem retains_both :
    calculus.unary two = [[⟨true,b,b⟩],[⟨true,b,b⟩]] := by decide +kernel

theorem counting_subsumption :
    simplify [⟨true,a,b⟩,⟨true,a,b⟩] [[⟨true,a,b⟩]] = some [] ∧
    simplify [⟨true,a,b⟩,⟨true,a,b⟩] [[⟨true,a,b⟩,⟨true,a,b⟩]] = none := by
  decide +kernel

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.SearchExamples
