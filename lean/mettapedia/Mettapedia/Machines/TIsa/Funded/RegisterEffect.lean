module

public import Mettapedia.Machines.TIsa.Funded.Assembly

/-!
# A finite register effect with a direct failure edge

The operation only sees the ordered words of its input ports. Its
successful rule consumes the destination and the control token and
writes their successors. The failure rule reads the same inputs and
returns a status without writing the destination. Repeated inputs and
input-output aliases use the same old cell.

The compiler of control depends only on these two rules, independently
of how a target computes their result.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.FundedLoop.Regions

open SourceSyntax WordExecution Cells CellEffects Control StatementEdges WordStatementEdges

structure RegisterEffect where
  src : List Reg
  dst : Reg
  compute : List Word → Option Word
  failure : ExitStatus

namespace RegisterEffect

variable (op : RegisterEffect)

def block : Block where
  run s := match op.compute (op.src.map s.registers) with
    | some value => .continuing (s.write op.dst value)
    | none => fail op.failure s
  paid s h := by split <;> exact ⟨rfl,le_rfl,h⟩

def good : Recipe (Slot WordCell) where
  inputs := op.src.map registerSlot
  outputs := [registerSlot op.dst]
  guard ins outs := match outs with
    | [b] => decide (op.compute ins = some b)
    | _ => false

def bad : Recipe (Slot WordCell) :=
  failing (op.src.map registerSlot) (fun ins => (op.compute ins).isNone) op.failure

def rules (halt pc next : Word) : Graph :=
  fun e => e = edge pc next op.good ∨ e = edge pc halt op.bad

theorem functional : Functional op.good := by
  intro before a b x y
  simp only [good,List.map_cons,List.map_nil,decide_eq_true_eq] at x y ⊢
  rw [Option.some.inj (x.symm.trans y)]

theorem exclusive (halt pc next : Word) (c : Address → Word) :
    Agree c (edge pc next op.good) (edge pc halt op.bad) := by
  apply agree_of_exclusive
  intro a b x y
  have work := (edge_fires x).2
  have stop := (edge_fires y).2
  simp only [good,List.map_cons,List.map_nil,decide_eq_true_eq] at work
  simp only [bad,failing,halting,work,Option.isNone_some,Bool.false_and,Bool.false_eq_true] at stop

theorem placed (halt : Word) (n : ℕ) (next : Word) :
    Placed (op.rules halt (pointAt n) next) n (n+1) := by
  apply single
  · rintro e (rfl | rfl) <;> exact ⟨rfl,rfl⟩
  · rintro c e f (rfl | rfl) (rfl | rfl)
    · exact agree_self op.functional c
    · exact op.exclusive _ _ _ c
    · exact (op.exclusive _ _ _ c).symm
    · exact agree_self (halting_functional _ _ _ _) c
  · intro l
    have read : ∀ i ∈ op.src.map registerSlot, (Sum.inr i : Address) ∈ window l := by
      intro i member
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp member
      exact register_mem l r
    rintro e (rfl | rfl)
    · exact edge_inside _ _ _ _ read (by simp [good,registerSlot,register_mem])
    · exact edge_inside _ _ _ _ read (halting_outputs _ _ _ _ _)

theorem data (s : State) (r : Bank) (tag v : Word) :
    (op.src.map registerSlot).map (slots (cells s) r tag v) = op.src.map s.registers := by
  rw [List.map_map]
  rfl

theorem executes {ctx : Context} {pc next : Word}
    (mem : ctx.Has (op.rules ctx.halt pc next)) :
    ctx.Closed pc next op.block := by
  intro s r tag payload
  simp only [block]
  split
  · rename_i z ran
    refine ⟨r,tag,payload,fun _ _ => rfl,?_⟩
    apply moves ctx.inside (mem _ (.inl rfl)) _
      (writes_register (effect := op.good) (register := op.dst) rfl s z r tag payload)
    simp only [good,List.map_cons,List.map_nil,data,ran,decide_eq_true_eq,Option.some.injEq]
    change z = (s.write op.dst z).registers op.dst
    simp [State.write]
  · rename_i ran
    exact ⟨r,fun _ _ => rfl,halts (layout := layout ctx.halt) ctx.inside
      (mem _ (.inr rfl)) (cells s) r tag payload (by
        rw [data,ran]
        rfl)⟩

def lower (halt : Word) : Lowering halt (.atom op.block) where
  width := 1
  build n next _ := op.rules halt (pointAt n) next
  placed n next _ := op.placed halt n next
  opens ctx _ _ _ same _ member := by
    subst halt
    exact Context.Closed.atom (op.executes member)

end RegisterEffect
end Mettapedia.Machines.TIsa.FundedLoop.Regions
