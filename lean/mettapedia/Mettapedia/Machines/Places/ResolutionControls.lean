module

public import Mettapedia.Machines.Places.ResolutionStamps

/-!
# Where a resolution stamp stops working

A term can expose a variable through an earlier binding. Siblings can
write different cells at the same depth. Reusing the identity of an
activation can also make a restored free variable look bound.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.ResolvedValues.Examples

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open SupportShape

def zero : Term Nat := .node 0 .nil
def one : Term Nat := .node 1 .nil
def vars : Store Nat := Term.idx

/-- A direct substitution can skip a fresh destination. A subsequent
walk from the old input may now reach that destination. -/
theorem exposed_alias :
    let a := Function.update vars 0 (.idx 1)
    let b := Function.update a 1 zero
    1 ∉ support (.idx 0 : Term Nat) ∧
    Term.substituteMany a (.idx 0) = Term.substituteMany b (.idx 0) ∧
    expand a 2 (.idx 0) ≠ expand b 2 (.idx 0) := by
  constructor
  · simp [mem_support]
  · simp [expand, vars, zero]

/-- Binder depths one and three refer to the same external index.
The locally bound occurrence does not make index zero a dependency. -/
theorem two_depths (w : Term Nat) :
    Fixed (Function.update vars 0 w) (Controls.twice 2) ∧
    ¬ Fixed (Function.update vars 2 zero) (Controls.twice 2) := by
  have done : Fixed vars (Controls.twice 2) := Term.substituteMany_ids _
  rw [done.write, done.write, Controls.placed.2.1]
  simp [zero]

def source : Snapshot Nat := ⟨⟨fun i => i < 2,vars⟩,0⟩
def root := start vars 2
def fork := add root source (.write 0 zero)
def back := add fork source (.resume)
def other := add back source (.write 1 zero)

/-- Branching, then restoring the original snapshot, then writing on
the other arm. An issuer that rolled back with the branch would label
the two children alike. A remembered variable distinguishes them. -/
theorem fork_restore :
    Runs root [.write 0 zero,.resume,.write 1 zero] other ∧
    let a := issue root source (.write 0 zero)
    let b := issue back source (.write 1 zero)
    a.stamp ≠ b.stamp ∧ Fixed a.view.store (.idx 1) ∧ ¬ Fixed b.view.store (.idx 1) := by
  constructor
  · refine .step (parent := source) List.mem_cons_self ?_
    refine .step (parent := source) (List.mem_cons_of_mem _ List.mem_cons_self) ?_
    exact .step (parent := source)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (.nil _)
  · simp [back, fork, root, add, issue, Edit.cost, start, Fixed, source, vars, zero]

/-- If two branches take the *same* fresh name, they can disagree
about it while charging no ordinary writes. -/
theorem recycling :
    let a := enter source 2 1 (fun _ => Term.idx 2)
    let b := enter source 2 1 (fun _ => zero)
    a.stamp = b.stamp ∧ Visible a.view (.idx 2) ∧ Visible b.view (.idx 2) ∧
      Fixed a.view.store (.idx 2) ∧ ¬ Fixed b.view.store (.idx 2) := by
  refine ⟨rfl,visible_idx ?_,visible_idx ?_,?_⟩
  all_goals simp [Fixed, enter, zero]

/-- Two different bound images can agree on every fixedness test. -/
theorem recognition_only :
    let a : View Nat := ⟨fun i => i < 1,Function.update vars 0 zero⟩
    let b : View Nat := ⟨fun i => i < 1,Function.update vars 0 one⟩
    SameFree a b ∧ Term.substituteMany a.store (.idx 0) ≠ Term.substituteMany b.store (.idx 0) := by
  constructor
  · intro i live _
    have eq : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ live)
    simp [eq, zero, one]
  · simp [zero, one]

end Mettapedia.Machines.Places.ResolvedValues.Examples
