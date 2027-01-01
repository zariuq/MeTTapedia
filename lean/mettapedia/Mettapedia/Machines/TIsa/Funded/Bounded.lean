module

public import Mettapedia.Machines.TIsa.Funded.Assembly

/-!
# Nesting counted loops and funded loops

The existing counted and early-exit loops retain their existing control
edges. Only their body is supplied by the open compiler. The surrounding
iteration count is an ordinary protected slot in that body. A funded
loop in its place needs no such slot.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.FundedLoop.Regions

open SourceSyntax WordExecution Cells CellEffects Control StatementEdges WordStatementEdges

namespace Bounded

variable (i bound : Reg) (flag : Option Reg) (cap : BitVec 32)

/-- Consecutive addresses for the entry, header and latch. -/
def control (halt : Word) (n : ℕ) (next : Word) : Graph :=
  loopEdges (layout halt) i bound flag cap n (pointAt n) (pointAt (n+1)) (pointAt (n+3))
    (pointAt (n+2)) next

theorem placed (halt : Word) (n : ℕ) (next : Word) :
    Placed (control i bound flag cap halt n next) n (n+3) := by
  refine ⟨by omega,?_,?_,?_⟩
  · intro e mem
    obtain ⟨act,which⟩ := loop_starts mem
    refine ⟨act,?_⟩
    rcases which with eq | eq | eq
    · exact ⟨n,by omega,by omega,eq⟩
    · exact ⟨n+1,by omega,by omega,eq⟩
    · exact ⟨n+2,by omega,by omega,eq⟩
  · intro room
    exact loop_deterministic _ _ _ _ _ _ (pointAt_ne (by omega) (by omega) (by omega))
      (pointAt_ne (by omega) (by omega) (by omega)) (pointAt_ne (by omega) (by omega) (by omega))
  · intro l room e mem
    have below : n < l := by omega
    cases flag <;> simp only [control,loopEdges,Option.map_some,Option.map_none] at mem <;>
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      apply edge_inside <;> simp [entering,halting,test,advancing,heading,layout,
        register_mem,remaining_mem below,ending_mem]

theorem through {ctx : Context} {n : ℕ} {exit : Word} {body : Block}
    (protect : ctx.keep ≤ n)
    (mem : ctx.Has (control i bound flag cap ctx.halt n exit))
    (child : Context.Closed {ctx with keep := n+1} (pointAt (n+3)) (pointAt (n+2)) body) :
    ctx.Closed (pointAt n) exit (Block.counted i bound flag cap body) := by
  intro s r tag payload
  simp only [Block.counted]
  split
  · rename_i above
    refine ⟨r,fun _ _ => rfl,?_⟩
    exact halts (layout := layout ctx.halt) ctx.inside (mem _ (.inr (.inl rfl))) (cells s) r
      tag payload (by change (decide (cap.toNat < (s.registers bound).toNat) && true) = true; simp [above])
  · rename_i ok
    let r' := Function.update r n (s.registers bound)
    have first : Chain ctx.edges ctx.keys (config (pointAt n) (cells s) r tag payload)
        (config (pointAt (n+1)) (cells (s.write i 0)) r' tag payload) := by
      apply moves ctx.inside (mem _ (.inl rfl))
      · simp only [entering,List.map_cons,List.map_nil,slots,layout,r',cells_write,
          Function.update_self]
        change ((!decide (cap.toNat < (s.registers bound).toNat) && _ && _) = true)
        simp [ok]
        rfl
      · intro key other
        cases key with
        | cell x =>
          have distinct : x ≠ WordCell.data (.register i) :=
            fun eq => other (by simp [entering,Recipe.writes,layout,eq])
          simp only [slots,cells_write,Function.update_of_ne distinct]
        | remaining j =>
          have distinct : j ≠ n := fun eq => other (by simp [entering,Recipe.writes,eq])
          exact (Function.update_of_ne distinct _ _).symm
        | outcome | payload => rfl
    have sub : ∀ e, (control i bound flag cap ctx.halt n exit).union ctx.edges e → ctx.edges e :=
      fun e h => h.elim (mem e) id
    have rest := loop_chain (layout := layout ctx.halt) (encoding := encoding ctx.halt)
      sub ctx.inside body.run (fun t => child t) (s.registers bound).toNat
      (s.write i 0) r' tag payload (s.registers bound).isLt (by simp [r'])
    exact (Ends.prepend first rest).rebase protect (fun j lt =>
      Function.update_of_ne (show j ≠ n by omega) _ _)

end Bounded

def Lowering.bounded {halt : Word} {body : OpenBlock} (i n : Reg)
    (flag : Option Reg) (cap : BitVec 32) (a : Lowering halt body) :
    Lowering halt (.atom (Block.counted i n flag cap body.close)) where
  width := 3 + a.width
  build base next _ :=
    let latch := pointAt (base+2)
    (Bounded.control i n flag cap halt base next).union (a.build (base+3) latch latch)
  placed base next exit := by
    rw [← Nat.add_assoc]
    exact (Bounded.placed _ _ _ _ _ _ _).join (a.placed _ _ _)
  opens ctx base next exit same protect member := by
    subst halt
    let latch := pointAt (base+2)
    have child := (a.opens {ctx with keep := base+1} (base+3) latch latch rfl
      (show base+1 ≤ base+3 by omega) (ctx.has_right member)).close
    exact Context.Closed.atom (Bounded.through i n flag cap protect (ctx.has_left member) child)

end Mettapedia.Machines.TIsa.FundedLoop.Regions
