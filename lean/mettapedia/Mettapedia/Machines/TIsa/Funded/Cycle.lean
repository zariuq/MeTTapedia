module

public import Mettapedia.Machines.TIsa.Funded.Entry

/-!
# Back edges in the resource calculus

The body has two successors. Ordinary completion goes back to the
debit gate, while LEAVE continues after the loop. The other edge of the
gate goes to the pause program. Its ordinary completion also leaves.
Every iteration reuses the same graph.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.FundedLoop.Regions

open SourceSyntax WordExecution Cells CellEffects Control StatementEdges WordStatementEdges

namespace Entry

variable (d : Funding.Grade) (body : OpenBlock) (pause : Block)

theorem step (s : State) :
    (OpenBlock.funded d body pause).run s =
      if d.units.toNat ≤ credit s then
        (body.plug (OpenBlock.funded d body pause)).run (pay s d.units)
      else pause.run s := by
  by_cases ok : Valid s
  · exact OpenBlock.step d body pause s ok
  · have zero : credit s = 0 := by unfold credit; unfold Valid at ok; omega
    have short := d.positive_toNat
    simp [OpenBlock.funded,zero,OpenBlock.iterate,Nat.ne_of_gt short]

/-- At each invocation the call may return, transfer to the outside,
or pay again. Recursion here is on the initial credit of this invocation.
Its proof bound never becomes a cell read by the graph. -/
theorem through {ctx : Context} {pc yes no exit : Word}
    (mem : ctx.Has (gates d pc yes no))
    (turn : ctx.Open yes pc exit body) (stop : ctx.Closed no exit pause)
    (s : State) :
    ctx.Runs pc exit s ((OpenBlock.funded d body pause).run s) := by
  rw [step]
  split
  · rename_i fits
    have h : Valid s := by
      have := d.positive_toNat
      unfold Valid
      unfold credit at fits
      omega
    have p := (charged _ fits h).1
    have rest := turn (OpenBlock.funded d body pause) (pay s d.units) (by
      intro t later
      exact through mem turn stop t)
    intro r tag v
    exact Ends.prepend (paid_step d mem fits r tag v) (rest r tag v)
  · rename_i short
    intro r tag v
    exact Ends.prepend (pause_step d mem short r tag v) (stop s r tag v)
termination_by credit s
decreasing_by exact Turn.smaller d h (by assumption) (later p.valid)

end Entry

namespace Lowering

/-- Two fresh edges share one control point. No unrolling and no second
debit are hidden in the placement of either child. -/
def funded {halt : Word} {body pause : OpenBlock}
    (d : Funding.Grade) (a : Lowering halt body) (b : Lowering halt pause) :
    Lowering halt (.atom (OpenBlock.funded d body pause.close)) where
  width := 1 + a.width + b.width
  build n next _ :=
    (Entry.gates d (pointAt n) (pointAt (n+1)) (pointAt (n+1+a.width))).union
      ((a.build (n+1) (pointAt n) next).union (b.build (n+1+a.width) next next))
  placed n next exit := by
    rw [← Nat.add_assoc,← Nat.add_assoc]
    exact (Entry.placed d _ _ _).join
      ((a.placed (n+1) (pointAt n) next).join (b.placed (n+1+a.width) next next))
  opens ctx n next exit same protect member := by
    have arms := ctx.has_right member
    have turn := a.opens ctx (n+1) (pointAt n) next same (by omega) (ctx.has_left arms)
    have stop := (b.opens ctx (n+1+a.width) next next same (by omega) (ctx.has_right arms)).close
    exact Context.Closed.atom (Entry.through d body pause.close (ctx.has_left member) turn stop)

end Lowering
end Mettapedia.Machines.TIsa.FundedLoop.Regions
