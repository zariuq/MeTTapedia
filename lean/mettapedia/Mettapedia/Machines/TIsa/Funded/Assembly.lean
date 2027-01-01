module

public import Mettapedia.Machines.TIsa.Funded.Regions

/-!
# Existing words, sequencing and the two control successors

At a sequence the first region closes onto the second. At a branch
both arms inherit the two successors. LEAVE jumps to the outer successor
even when the next-entry edge would go back to the same loop.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.FundedLoop.Regions

open SourceSyntax WordExecution Cells CellEffects Control StatementEdges WordStatementEdges

namespace Lowering

variable {halt : Word} {x y : OpenBlock}

def word (halt : Word) (code : Stmt)
    (flat : ∀ a z n, (compile (layout halt) code a z n).2 = n) :
    Lowering halt (.atom (.ofStmt code)) where
  width := 1
  build n next _ := (compile (layout halt) code (pointAt n) next n).1
  placed n next exit := by
    refine ⟨by omega,?_,?_,?_⟩
    · intro e mem
      obtain ⟨zero,src⟩ := compile_starts (determinate halt) code (pointAt n) next n e mem
      rw [flat] at src
      rcases src with eq | ⟨i,lo,hi,_⟩
      · exact ⟨zero,n,le_rfl,by omega,eq⟩
      · omega
    · intro room
      apply compile_deterministic (determinate halt)
      rw [flat]
      exact ⟨by omega,fun _ l h => by omega⟩
    · intro l bound
      exact inside_window halt code (pointAt n) next n l (by rw [flat];omega)
  opens ctx n next exit same protect member := by
    subst halt
    apply Context.Closed.atom
    intro s r tag payload
    have ran := run_is_chain instruction (realizes ctx.halt ctx.keys) code
      (pointAt n) next n s r tag payload (ctx.contains member)
    exact (ran.mono member).rebase protect (fun _ _ => rfl)

def leave (halt : Word) : Lowering halt .leave where
  width := 1
  build n _ exit := fun e => e = edge (pointAt n) exit jump
  placed n next exit := single
    (by rintro e rfl; exact ⟨rfl,rfl⟩)
    (jump_deterministic _ _)
    (by intro l; rintro e rfl; exact edge_inside _ _ _ _ (by simp [jump]) (by simp [jump]))
  opens ctx n next exit _ _ member := by
    intro k s _ r tag payload
    exact ⟨r, tag, payload, fun _ _ => rfl, moves ctx.inside (member _ rfl) rfl (fun _ _ => rfl)⟩

def seq (a : Lowering halt x) (b : Lowering halt y) :
    Lowering halt (.seq x.close y) where
  width := a.width + b.width
  build n next exit :=
    let mid := pointAt (n+a.width)
    (a.build n mid mid).union (b.build (n+a.width) next exit)
  placed n next exit := by
    let mid := pointAt (n+a.width)
    rw [← Nat.add_assoc]
    exact (a.placed n mid mid).join (b.placed (n+a.width) next exit)
  opens ctx n next exit same protect member := by
    let mid := pointAt (n+a.width)
    have left := (a.opens ctx n mid mid same protect (ctx.has_left member)).close
    have right := b.opens ctx (n+a.width) next exit same (by omega) (ctx.has_right member)
    exact Context.compose left right

theorem branch_at (halt : Word) (reg : Reg) (n : ℕ) (l r : Word) :
    Placed (branchEdges (layout halt) reg (pointAt n) l r) n (n+1) := by
  apply single
  · rintro e (rfl | rfl | rfl) <;> exact ⟨rfl,rfl⟩
  · exact branch_deterministic _ _ _ _ _
  · intro length
    rintro e (rfl | rfl | rfl)
    · exact edge_inside _ _ _ _ (by simp [test,layout,register_mem]) (by simp [test])
    · exact edge_inside _ _ _ _ (by simp [test,layout,register_mem]) (by simp [test])
    · exact edge_inside _ _ _ _ (by simp [halting,layout,register_mem]) (halting_outputs _ _ _ _ _)

def branch (reg : Reg) (a : Lowering halt x) (b : Lowering halt y) :
    Lowering halt (.branch reg x y) where
  width := 1 + a.width + b.width
  build n next exit :=
    (branchEdges (layout halt) reg (pointAt n) (pointAt (n+1)) (pointAt (n+1+a.width))).union
      ((a.build (n+1) next exit).union (b.build (n+1+a.width) next exit))
  placed n next exit := by
    rw [← Nat.add_assoc,← Nat.add_assoc]
    exact (branch_at _ _ _ _ _).join
      ((a.placed (n+1) next exit).join (b.placed (n+1+a.width) next exit))
  opens ctx n next exit same protect member := by
    subst halt
    let i := n+1
    let j := n+1+a.width
    have testsHere := ctx.has_left member
    have arms := ctx.has_right member
    intro k s cont r tag payload
    simp only [OpenBlock.branch,Block.branch]
    split
    · rename_i one
      have step := tests ctx.inside (testsHere _ (.inl rfl)) (cells s) r tag payload
        (by change (s.registers reg == 1) = true; simp [one])
      exact Ends.prepend step (a.opens ctx i next exit rfl (by unfold i;omega)
        (ctx.has_left arms) k s cont r tag payload)
    · rename_i notOne
      split
      · rename_i zero
        have step := tests ctx.inside (testsHere _ (.inr (.inl rfl))) (cells s) r tag payload
          (by change (s.registers reg == 0) = true; simp [zero])
        exact Ends.prepend step (b.opens ctx j next exit rfl (by unfold j;omega)
          (ctx.has_right arms) k s cont r tag payload)
      · rename_i notZero
        refine ⟨r,fun _ _ => rfl,?_⟩
        have step := halts (layout := layout ctx.halt) ctx.inside (testsHere _ (.inr (.inr rfl)))
          (cells s) r tag payload (by
            change (notBoolean (s.registers reg) && true) = true
            rw [notBoolean_of notZero notOne];rfl)
        exact step

end Lowering
end Mettapedia.Machines.TIsa.FundedLoop.Regions
