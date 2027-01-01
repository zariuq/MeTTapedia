module

public import Mettapedia.Machines.TIsa.Funded.Cycle
public import Mettapedia.Machines.TIsa.Funded.Bounded
public import Mettapedia.Machines.TIsa.Funded.Literal

/-!
# Lowering the extended word profile to Transform rules

In an open target family a new operation comes with one implementation
on resource cells. The compiler constructs regions, including their
placement and execution proofs, by recursion on the program. The common
vocabulary requires no target hypotheses.

Scope checking is done by the reader. The compiler treats each region
outside a turn as closed, so its two outgoing labels coincide there.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.FundedLoop.Regions

open SourceSyntax WordExecution Cells CellEffects Control StatementEdges WordStatementEdges

namespace Lowering

open Extended

/-- A target can provide additional instructions without a change to
the compiler of the common forms. -/
structure Family (E : Type) (halt : Word) where
  operation : E → Block
  realize : ∀ op, Lowering halt (.atom (operation op))

def common (halt : Word) : Family Empty halt :=
  ⟨Empty.elim,fun op => nomatch op⟩

variable {E : Type} {halt : Word}

/-- The compiler traverses the actual nested statements. All arithmetic
and control cases below produce graphs, not opaque calls to a word
evaluator inside a recipe. -/
def lower (target : Family E halt) : (term : Form E) →
    Lowering halt (meaning target.operation term)
  | .skip => by rw [meaning]; exact word halt .skip (fun _ _ _ => rfl)
  | .ret tag r => by rw [meaning]; exact word halt (.ret tag r) (fun _ _ _ => rfl)
  | .fund k => by rw [meaning]; exact word halt (.fund k) (fun _ _ _ => rfl)
  | .instruction i => by
    rw [meaning]
    split
    · exact word halt (.instruction _) (fun _ _ _ => rfl)
    · exact target.realize _
    · exact literal halt _ _ _ _
    · exact leave halt
    · rename_i d body pause seen
      exact funded d (lower target body) (lower target pause)
  | .seq x y => by rw [meaning]; exact seq (lower target x) (lower target y)
  | .branch c x y => by rw [meaning]; exact branch c (lower target x) (lower target y)
  | .counted i n cap body => by
    rw [meaning]
    exact bounded i n none cap (lower target body)
  | .early i n k cap body => by
    rw [meaning]
    exact bounded i n (some k) cap (lower target body)
termination_by term => sizeOf term
decreasing_by
  all_goals first
    | decreasing_tactic
    | cases i <;> simp_all [Instruction.view]
      omega

end Lowering
end Mettapedia.Machines.TIsa.FundedLoop.Regions
