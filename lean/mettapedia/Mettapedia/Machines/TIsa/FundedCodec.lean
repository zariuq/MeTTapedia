module

public import Mettapedia.Machines.TIsa.BinaryOperandCodec
public import Mettapedia.Machines.TIsa.FundedSyntax

/-!
# Structured spelling of funded control

This is the S-expression boundary of the word profile, before machine
typing or register allocation. The base instruction decoder, region
declarations, register ranges and entry annotations are shared. Extra
targets supply the spelling of their operations. Each added spelling
must be recoverable and must leave the existing instruction names free.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.FundedLoop.Extended.Codec

open SourceSyntax
open Algorithms.MeTTa.Simple.Parser (SExpr)

structure Vocabulary (E : Type) where
  write : E → SExpr
  parse : SExpr → Option E
  recover : ∀ op, parse (write op) = some op
  fresh : ∀ op, BinaryOperand.decode .sexpr (write op) = none ∧ instr? (write op) = none

variable {E : Type} (v : Vocabulary E)

def encode : Form E → Option SExpr
  | .skip => some (.atom "TSkip")
  | .instruction (.transform .leave) => some (.atom "TLeave")
  | .instruction (.transform (.funded d body pause)) => do
    pure (.list [.atom "TFundedLoop",atom d.units.toNat,← encode body,← encode pause])
  | .instruction i => do
    let inst ← match i.view with
      | .inl base => encodeInstr base
      | .inr (.target op) => some (v.write op)
      | .inr (.literal op dst left k) => BinaryOperand.encode .sexpr ⟨op,dst,left,k⟩
      | _ => none
    pure (.list [.atom "TInstr",inst])
  | .seq x y => do pure (.list [.atom "TSeq",← encode x,← encode y])
  | .branch c x y => do pure (.list [.atom "TIf",atom c.val,← encode x,← encode y])
  | .counted i n cap body => do
    pure (.list [.atom "TCountLoop",atom i.val,atom n.val,atom cap.toNat,← encode body])
  | .early i n k cap body => do
    pure (.list [.atom "TEarlyLoop",atom i.val,atom n.val,atom k.val,atom cap.toNat,← encode body])
  | .fund k => encodeStmt (.fund k)
  | .ret tag r => encodeStmt (.ret tag r)
termination_by x => sizeOf x

def readInstruction (raw : SExpr) : Option (Form E) :=
  match BinaryOperand.decode .sexpr raw with
  | some x => some (literal x.operation x.dst x.left x.constant)
  | none => match instr? raw with
    | some i => some (.instruction i.toStore)
    | none => (v.parse raw).map (fun op => extra (.target op))

def decode : SExpr → Option (Form E)
  | .atom "TSkip" => some .skip
  | .atom "TLeave" => some (extra .leave)
  | .list [.atom "TInstr", raw] => readInstruction v raw
  | .list [.atom "TSeq", x,y] => do pure (.seq (← decode x) (← decode y))
  | .list [.atom "TIf", c,x,y] => do pure (.branch (← reg? c) (← decode x) (← decode y))
  | .list [.atom "TCountLoop", i,n,cap,body] => do
    pure (.counted (← reg? i) (← reg? n) (← u32? cap) (← decode body))
  | .list [.atom "TEarlyLoop", i,n,k,cap,body] => do
    pure (.early (← reg? i) (← reg? n) (← reg? k) (← u32? cap) (← decode body))
  | .list [.atom "TReturn", tag,r] => do pure (.ret (← outcome? tag) (← reg? r))
  | .list [.atom "TFund", k] => (u32? k).map Statement.fund
  | .list [.atom "TFundedLoop", units,body,pause] => do
    pure (funded (← Funding.Grade.of? (← u32? units)) (← decode body) (← decode pause))
  | _ => none
termination_by raw => sizeOf raw

def emit (program : Extended.Program E) : Option SExpr := do
  pure (.list [.atom "TProg",.list (program.regions.map encodeRegion),
    .list (← program.entry.mapM encodeEntry),← encode v program.body])

def accept : SExpr → Option (Extended.Program E)
  | .list [.atom "TProg",.list regions,.list entry,body] => do
    guard (regions.length ≤ 9)
    let form ← decode v body
    guard (wellScoped false form)
    pure ⟨← regions.mapM regionDecl?,← entry.mapM entry?,form⟩
  | _ => none

def read (text : String) : Except String (Extended.Program E) :=
  match Algorithms.MeTTa.Simple.Parser.parseSExprWithDetailed MeTTailCore.MeTTaSyntax.petta text with
  | .error e => .error e.render
  | .ok raw => match accept v raw with
    | none => .error "Invalid word fields or misplaced loop exit"
    | some p =>
      if emit v p = some raw then .ok p else .error "Noncanonical word fields"

theorem exact_read {text : String} {program : Extended.Program E}
    (ok : read v text = .ok program) :
    ∃ raw, Algorithms.MeTTa.Simple.Parser.parseSExprWithDetailed MeTTailCore.MeTTaSyntax.petta text
      = .ok raw ∧ accept v raw = some program ∧ emit v program = some raw := by
  unfold read at ok
  cases parsed : Algorithms.MeTTa.Simple.Parser.parseSExprWithDetailed MeTTailCore.MeTTaSyntax.petta text with
  | error => simp [parsed] at ok
  | ok raw =>
    cases got : accept v raw with
    | none => simp [parsed,got] at ok
    | some p =>
      by_cases same : emit v p = some raw
      · simp [parsed,got,same] at ok
        subst program
        exact ⟨raw,rfl,got,same⟩
      · simp [parsed,got,same] at ok

theorem new_exact (op : E) :
    decode v (.list [.atom "TInstr",v.write op]) = some (extra (.target op)) := by
  rw [decode,readInstruction,(v.fresh op).1]
  simp [(v.fresh op).2, v.recover]

theorem literal_exact (x : BinaryOperand.LiteralOp) {raw : SExpr}
    (printed : BinaryOperand.encode .sexpr x = some raw) :
    decode v (.list [.atom "TInstr",raw]) =
      some (literal x.operation x.dst x.left x.constant) := by
  rw [decode,readInstruction,BinaryOperand.exact_literal _ _ printed]

theorem loop_exact (d : Funding.Grade) {body pause : Form E} {x y : SExpr}
    (first : decode v x = some body) (second : decode v y = some pause) :
    decode v (.list [.atom "TFundedLoop",atom d.units.toNat,x,y]) = some (funded d body pause) := by
  have positive : Funding.Grade.of? d.units = some d := by
    simp [Funding.Grade.of?,d.positive]
  simp only [decode,BinaryOperand.u32_atom,first,second,bind,pure,Option.bind,positive]

theorem old_spelling (s : Stmt) : encode v s.toStore = encodeStmt s := by
  induction s with
  | instruction i =>
    cases i <;> simp [Statement.toStore,Instruction.toStore,encode,encodeStmt,Instruction.view]
  | _ => simp only [Statement.toStore,encode,encodeStmt, *]

end Mettapedia.Machines.TIsa.FundedLoop.Extended.Codec
