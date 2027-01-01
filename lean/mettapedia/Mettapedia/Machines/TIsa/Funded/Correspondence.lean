module

public import Mettapedia.Machines.TIsa.Funded.Operations
public import Mettapedia.Machines.TIsa.FundedCodec

/-!
# From a funded self call to the terminal multiset of the resource calculus

The two endpoints use different semantics. One is the equation's word
execution by recursion on credit. The other only consumes, reads and
produces the cells of the placed control graph. The additional resource
rules for a target are unnecessary for this result.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.FundedLoop.Regions

open SourceSyntax WordExecution Cells CellEffects Control StatementEdges WordStatementEdges

open Extended

namespace Lowering

abbrev standard (form : Form Empty) := lower (common 0) form

/-- State the program's required supply of control addresses separately
from its data footprint. -/
def Room (form : Form Empty) : Prop := 2 + (standard form).width ≤ 2 ^ 64

def Corresponds (form : Form Empty) (s : State) (answer : Flow) : Prop :=
  ∀ (r : Bank) (status payload : Word),
    ∃ z, Exact (standard form).graph (window (2 + (standard form).width))
      (config 2 (cells s) r status payload) answer z

theorem implements (form : Form Empty) (s : State) (room : Room form) :
    Corresponds form s ((meaning (common 0).operation form).close.run s) :=
  lower_exact (common 0) form room s

theorem existing (s : State) (code : Stmt) (room : Room code.toStore) :
    Corresponds code.toStore s (execute s code) := by
  have ran := implements code.toStore s room
  rwa [conserves] at ran

theorem immediate (op : BinaryOperand.Op) (dst left : Reg) (k : Word) (s : State)
    (room : Room (Extended.literal op dst left k)) :
    Corresponds (Extended.literal op dst left k) s
      (BinaryOperand.run op dst left (.immediate k) s) := by
  have ran := implements _ s room
  rwa [literal_runs] at ran

/-- One unconditional entry check per turn suffices. The declaration
below uses the original well-founded loop law as its answer. -/
theorem turns (d : Funding.Grade) (turn : Turn) (pause : Stmt) (s : State) (h : Valid s)
    (room : Room (Extended.funded d (tree turn) pause.toStore)) :
    Corresponds (Extended.funded d (tree turn) pause.toStore) s (Turn.run d turn pause s h) := by
  have ran := implements _ s room
  rwa [Extended.loop _ d turn pause s h] at ran

def equation (d : Funding.Grade) (turn : Turn) (pause exit : Stmt) : Form Empty :=
  .seq (Extended.funded d (tree turn) pause.toStore) exit.toStore

theorem equation_scoped (d : Funding.Grade) (turn : Turn) (pause exit : Stmt) :
    wellScoped false (equation d turn pause exit) = true := by
  rw [equation,wellScoped,turns_scoped,embedded_scope]
  rfl

theorem sequence (first second : Form Empty) (s : State) :
    let read := meaning (common 0).operation
    (read (.seq first second)).close.run s =
      ((read first).close.run s).thenContinue (read second).close.run := by
  dsimp only
  rw [meaning]
  rfl

/-- The suffix is shared by LEAVE and fall-through from the handler.
A return from inside the loop bypasses both. -/
theorem equation_exact (d : Funding.Grade) (turn : Turn) (pause exit : Stmt)
    (done : Turn.Terminal exit) (s : State) (h : Valid s)
    (room : Room (equation d turn pause exit)) :
    Corresponds (equation d turn pause exit) s
      ((run d (turn.statement exit) s h).thenContinue
        (fun t => (execute t pause).thenContinue (execute · exit))) := by
  have ran := implements _ s room
  unfold equation at ran
  rw [sequence, Extended.loop _ d turn pause s h] at ran
  have suffix : (meaning (common 0).operation exit.toStore).close.run = (execute · exit) :=
    funext (conserves _ exit)
  rw [suffix, Turn.run_then turn d pause done s h] at ran
  exact ran

/-- Word operations with literal stores and signed arithmetic may share
all the control forms. Admission of fields is separate from checking
how many program counters the resulting graph needs. -/
def words : Extended.Codec.Vocabulary WordOperation :=
  ⟨WordOperation.encode,WordOperation.decode,WordOperation.decoded,WordOperation.distinct⟩

/-- The spelling and the semantics can both be extended. The choice of
a capability check, a memory width or a checked operation belongs to the
generator. The surrounding control proof is shared. -/
theorem read_exact {E : Type} (v : Extended.Codec.Vocabulary E) (target : Family E 0)
    {text : String} {program : Extended.Program E}
    (read : Extended.Codec.read v text = .ok program)
    (room : 2 + (lower target program.body).width ≤ 2 ^ 64) (s : State) :
    ∃ raw, Algorithms.MeTTa.Simple.Parser.parseSExprWithDetailed MeTTailCore.MeTTaSyntax.petta text
      = .ok raw ∧ Extended.Codec.emit v program = some raw ∧
      ∀ (r : Bank) (status payload : Word),
        let code := lower target program.body
        ∃ z, Exact code.graph (window (2 + code.width)) (config 2 (cells s) r status payload)
          ((meaning target.operation program.body).close.run s) z := by
  obtain ⟨raw,parsed,_,printed⟩ := Extended.Codec.exact_read v read
  exact ⟨raw,parsed,printed,lower_exact target program.body room s⟩

theorem decoded_words {text : String} {p : Extended.Program WordOperation}
    (read : Extended.Codec.read words text = .ok p)
    (room : 2 + (lower (WordOperation.family 0) p.body).width ≤ 2 ^ 64)
    (s : State) (r : Bank) (status payload : Word) :
    let code := lower (WordOperation.family 0) p.body
    ∃ z, Exact code.graph (window (2 + code.width)) (config 2 (cells s) r status payload)
      ((meaning (WordOperation.family 0).operation p.body).close.run s) z := by
  obtain ⟨_,_,_,exec⟩ := read_exact words (WordOperation.family 0) read room s
  exact exec r status payload

end Lowering
end Mettapedia.Machines.TIsa.FundedLoop.Regions
