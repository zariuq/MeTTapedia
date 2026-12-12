module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ProjectionCapacityFault
-- cbv evaluates the exploration, which sorts bags with List.mergeSort
import all Init.Data.List.Sort.Basic

/-! # What a refused branch does not reveal
The two positive multiset programs differ only in the number of copies
their last rule consumes. Both have already settled a different terminal
when the private occurrence buffer refuses to grow. Even the whole
acknowledged report cannot decide whether the unread branch is terminal.
Inspecting the program or retrying the read is additional information. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.UnsettledTerminal
open Search.StructuralBreadthFirst AcknowledgedExploration ProjectionCapacityFault

protected def law (take make : List Nat) : StableCountRuns.Law Nat := ⟨⟨take,[],[],make⟩,.yes⟩
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.UnsettledTerminal (law)

/-- 0 may become a finished 1 or two copies of 2. At the latter state
the last rule needs two copies in one program, three in the other. -/
def rules (needsThree : Bool) :=
  [law [0] [1],law [0] [2,2],law (if needsThree then [2,2,2] else [2,2]) [3]]

def observe (needsThree : Bool) (fault : Option Nat) :=
  let rd := read 1 fault ProjectedBagExploration.singletonForm (fun _ => false)
    (ProjectedBagExploration.guarded (rules needsThree))
  run rd 10 (start [0]) (empty Nat)

theorem same_report : observe false (some 2) = observe true (some 2) := by cbv

theorem nonempty_prefix :
    let r := observe false (some 2)
    r.cut = .refused [2,2] ∧ r.frontier.terminals = [[1]] ∧
      r.frontier.queue = [[2,2]] ∧ r.published = 2 ∧ r.work = 3 := by cbv

theorem different_completions :
    (observe false none).frontier.terminals = [[1],[3]] ∧
    (observe true none).frontier.terminals = [[1],[2,2]] := by cbv

/-- No Boolean observer of the failed report alone can answer the
terminality question correctly on both admitted programs. This does
not preclude an observer that explicitly returns 'unknown'. -/
theorem cannot_decide_terminal_from_report :
    ¬ ∃ classify : Report (List Nat) (Device Nat) → Bool, ∀ b : Bool,
        classify (observe b (some 2)) = true ↔
          ¬ ∃ t, StableCountRuns.Full (rules b) (([2,2] : List Nat) : Multiset Nat) t := by
  rintro ⟨classify,ok⟩
  have three : ¬ ∃ t, StableCountRuns.Full (rules true) (([2,2] : List Nat) : Multiset Nat) t := by
    rintro ⟨t,step⟩
    have h : DynamicCountRuns.next (rules true) (([2,2] : List Nat) : Multiset Nat) = [] := by decide
    simp [← DynamicCountRuns.next_exact,h] at step
  have two : StableCountRuns.Full (rules false) (([2,2] : List Nat) : Multiset Nat) ([3] : List Nat) := by
    rw [← DynamicCountRuns.next_exact]; decide
  have yes := (ok true).2 three
  rw [← same_report] at yes
  exact (ok false).1 yes ⟨_,two⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.UnsettledTerminal
