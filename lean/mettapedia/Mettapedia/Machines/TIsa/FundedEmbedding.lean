module

public import Mettapedia.Machines.TIsa.FundedSyntax

/-!
# Conservation of the word machine and the open loop law

An extension can add target operations without changing the meaning
of an existing word program. The self-call fragment is interpreted by
the same control combinators as the rest of the language. On this
fragment the resulting runs agree with the loop defined by recursion on
the actual remaining allowance, including every unpaid entry and LEAVE.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.FundedLoop.Extended

open SourceSyntax WordExecution

variable {E : Type} (family : E → Block)

theorem ordinary (x : Stmt) :
    meaning family x.toStore = OpenBlock.atom (.ofStmt x) := by
  induction x with
  | instruction i => cases i <;> simp only [Statement.toStore, Instruction.toStore, meaning, Instruction.view]
  | skip | fund | ret => rw [Statement.toStore, meaning]
  | seq a b ia ib =>
    rw [Statement.toStore,meaning,ia,ib,OpenBlock.close_atom,OpenBlock.seq_atom]
    rfl
  | branch c a b ia ib =>
    rw [Statement.toStore,meaning,ia,ib,OpenBlock.branch_atom]
    rfl
  | counted i n cap body ih =>
    rw [Statement.toStore,meaning,ih,OpenBlock.close_atom]
    rfl
  | early i n k cap body ih =>
    rw [Statement.toStore,meaning,ih,OpenBlock.close_atom]
    rfl

theorem conserves (x : Stmt) (s : State) :
    (meaning family x.toStore).close.run s = execute s x := by
  rw [ordinary, OpenBlock.close_atom]
  rfl

theorem embedded_scope (x : Stmt) (tail : Bool) :
    wellScoped tail (x.toStore (Effect := Extra E)) = true := by
  induction x generalizing tail with
  | instruction i => cases i <;> simp [Statement.toStore,Instruction.toStore,wellScoped]
  | _ => simp_all only [Statement.toStore,wellScoped,Bool.and_self]

theorem literal_runs (operation : BinaryOperand.Op) (dst left : Reg) (k : Word) (s : State) :
    (meaning family (literal operation dst left k)).close.run s =
      BinaryOperand.run operation dst left (.immediate k) s := by
  simp only [literal,extra,meaning,Instruction.view,OpenBlock.close_atom]
  rfl

theorem target_runs (op : E) (s : State) :
    (meaning family (extra (.target op))).close.run s = (family op).run s := by
  simp only [extra,meaning,Instruction.view,OpenBlock.close_atom]

def tree : Turn → Form E
  | .next => .skip
  | .leave => extra .leave
  | .ret tag r => .ret tag r
  | .seq x rest => .seq x.toStore (tree rest)
  | .branch c a b => .branch c (tree a) (tree b)

theorem turns_scoped (d : Funding.Grade) (turn : Turn) (pause : Stmt) :
    wellScoped false (funded (E := E) d (tree turn) pause.toStore) = true := by
  rw [funded,extra,wellScoped,embedded_scope,Bool.and_true]
  induction turn <;> simp_all [tree,extra,wellScoped,embedded_scope]

theorem plug_tree (turn : Turn) (next : Block) (s : State) :
    ((meaning family (tree turn)).plug next).run s = turn.follow next.run s := by
  induction turn generalizing s with
  | next | leave | ret =>
    simp only [tree,extra,meaning,Instruction.view,Turn.follow]
    rfl
  | seq code more ih =>
    rw [tree,meaning,ordinary,OpenBlock.close_atom,Turn.follow]
    change (execute s code).thenContinue _ = _
    cases execute s code with
    | continuing t => exact ih t
    | returned => rfl
  | branch c a b ia ib =>
    simp only [tree,meaning,OpenBlock.branch,Block.branch,Turn.follow,ia,ib]

theorem tree_iterations (d : Funding.Grade) (turn : Turn) (pause : Stmt) (n : ℕ) (s : State) :
    (OpenBlock.iterate d (meaning family (tree turn)) (.ofStmt pause) n).run s =
      Turn.expand d turn pause n s := by
  induction n generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [OpenBlock.iterate,OpenBlock.enter,Turn.expand,plug_tree]
    split
    · exact congrArg (fun f => turn.follow f (pay s d.units)) (funext ih)
    · rfl

/-- The extension realizes the original recursive control law at every
valid state, even in the presence of unrelated target operations. -/
theorem loop (d : Funding.Grade) (turn : Turn) (pause : Stmt) (s : State) (h : Valid s) :
    (meaning family (funded d (tree turn) pause.toStore)).close.run s =
      Turn.run d turn pause s h := by
  simp only [funded,extra,meaning,Instruction.view,ordinary,OpenBlock.close_atom,
    OpenBlock.funded,tree_iterations]
  exact (Turn.enough d turn pause _ s h le_rfl).symm

end Mettapedia.Machines.TIsa.FundedLoop.Extended
