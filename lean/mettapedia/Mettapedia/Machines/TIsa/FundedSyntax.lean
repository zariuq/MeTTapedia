module

public import Mettapedia.Machines.TIsa.FundedBlocks

/-!
# An open extension of the existing structured words

Use the effect parameter of `SourceSyntax.Statement` for literals,
back edges and operations of a target family. A family supplies a
block for each of its operations. Receipt monotonicity licenses
recursion through such blocks. Correctness of an individual realization
is a separate obligation.

Every nested loop binds its own LEAVE. Only the tail of a sequence or
a conditional can inherit a surrounding exit. Neither a counted-loop
body nor a pause handler can jump to an enclosing loop's exit.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.FundedLoop

open SourceSyntax WordExecution

namespace OpenBlock

def atom (b : Block) : OpenBlock := seq b next

def close (openCode : OpenBlock) : Block := openCode.plug (Block.ofStmt .skip)

theorem close_atom (b : Block) : (atom b).close = b := by
  ext s
  change (b.run s).thenContinue _ = b.run s
  cases b.run s <;> rfl

@[ext] theorem ext {x y : OpenBlock} (same : ∀ k, x.plug k = y.plug k) : x = y := by
  cases x
  cases y
  congr
  exact funext same

theorem seq_atom (x y : Block) : seq x (atom y) = atom (x.seq y) := by
  ext k s
  exact (SelfTailBackEdge.thenContinue_assoc (x.run s) y.run k.run).symm

theorem branch_atom (c : Reg) (x y : Block) :
    branch c (atom x) (atom y) = atom (Block.branch c x y) := by
  ext k s
  simp only [atom,seq,next,branch,Block.branch,Block.seq]
  split <;> first | rfl | split <;> rfl

end OpenBlock

namespace Extended

inductive Extra (E : Type) where
  | target (operation : E)
  | literal (operation : BinaryOperand.Op) (dst left : Reg) (k : Word)
  | funded (price : Funding.Grade) (body pause : Statement (Extra E) true)
  | leave

abbrev Form (E : Type) := Statement (Extra E) true
abbrev Program (E : Type) := SourceProgram (Extra E) true

variable {E : Type}

def extra (ext : Extra E) : Form E := .instruction (.transform ext)

def funded (d : Funding.Grade) (body pause : Form E) : Form E :=
  extra (.funded d body pause)

def literal (operation : BinaryOperand.Op) (dst left : Reg) (k : Word) : Form E :=
  extra (.literal operation dst left k)

/-- Subtrees that are not tail positions do not inherit permission to leave. -/
def wellScoped (tail : Bool) : Form E → Bool
  | .instruction (.transform .leave) => tail
  | .instruction (.transform (.funded _ body pause)) => wellScoped true body && wellScoped false pause
  | .seq x y => wellScoped false x && wellScoped tail y
  | .branch _ x y => wellScoped tail x && wellScoped tail y
  | .counted _ _ _ a | .early _ _ _ _ a => wellScoped false a
  | _ => true
termination_by form => sizeOf form

/-- Body and pause are distinct children 0 and 1. -/
def atPath (stmt : Form E) : List ℕ → Option (Form E)
  | [] => some stmt
  | n :: ns => match stmt, n with
    | .seq a _, 0 | .branch _ a _, 1 | .counted _ _ _ a, 0
    | .early _ _ _ _ a, 0 | .instruction (.transform (.funded _ a _)), 0 => atPath a ns
    | .seq _ b, 1 | .branch _ _ b, 2
    | .instruction (.transform (.funded _ _ b)), 1 => atPath b ns
    | _, _ => none

/-- An old program keeps every successful and unsuccessful lookup. IF
reserves field zero for its condition, so its arms have indices 1 and 2. -/
theorem old_path (term : Stmt) (path : List ℕ) :
    atPath (term.toStore (Effect := Extra E)) path =
      (term.atPath path).map (fun s => s.toStore) := by
  induction path generalizing term with
  | nil => simp [atPath,Statement.atPath]
  | cons n rest ih =>
    cases term with
    | instruction i =>
      cases i <;> simp [Statement.toStore,Instruction.toStore,atPath,Statement.atPath]
    | _ =>
      rcases n with _ | _ | _ | n <;>
        simp [Statement.toStore,atPath,Statement.atPath,ih]

theorem funded_paths (d : Funding.Grade) (body pause : Form E) (p : List ℕ) :
    atPath (funded d body pause) (0::p) = atPath body p ∧
    atPath (funded d body pause) (1::p) = atPath pause p ∧
    atPath (funded d body pause) (2::p) = none := by
  simp only [atPath,funded,extra,and_self]

private theorem smaller {i : Instruction (Extra E) true} {d : Funding.Grade}
    {a b : Form E} (h : i.view = .inr (.funded d a b)) :
    sizeOf a < sizeOf (Statement.instruction i) ∧ sizeOf b < sizeOf (Statement.instruction i) := by
  cases i <;> simp only [Instruction.view,Sum.inr.injEq,reduceCtorEq] at h
  subst_vars
  simp
  omega

/-- The extension is interpreted by composition, with no change to the
register machine, the existing statements, or the representation of exits. -/
def meaning (family : E → Block) : Form E → OpenBlock
  | .skip => .atom (.ofStmt .skip)
  | .fund k => .atom (.ofStmt (.fund k))
  | .ret tag r => .atom (.ofStmt (.ret tag r))
  | .instruction i => match _h : i.view with
    | .inl base => .atom (.ofStmt (.instruction base))
    | .inr (.target x) => .atom (family x)
    | .inr (.literal op dst left k) => .atom (.immediate op dst left k)
    | .inr .leave => .leave
    | .inr (.funded d body pause) =>
      .atom (OpenBlock.funded d (meaning family body) (meaning family pause).close)
  | .seq a b => .seq (meaning family a).close (meaning family b)
  | .branch c a b => .branch c (meaning family a) (meaning family b)
  | .counted i n cap body => .atom (.counted i n none cap (meaning family body).close)
  | .early i n k cap body => .atom (.counted i n (some k) cap (meaning family body).close)
termination_by form => sizeOf form
decreasing_by
  all_goals first | exact (smaller (by assumption)).1 | exact (smaller (by assumption)).2 | decreasing_tactic

end Extended
end Mettapedia.Machines.TIsa.FundedLoop
