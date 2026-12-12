module

public import Mettapedia.Tools.Formats.GSLT.TermGraph
public import Mettapedia.Tools.Formats.GSLT.GuestReplies
public import Mettapedia.GSLT.Compilation.PrivateCalls.Schedule.Replay
import all Mettapedia.Tools.Formats.GSLT.GuestReplies

/-! # Operand and reply readback for compiled evaluator bodies

Request slots retain their native mode and ordered argument handles.
A caller can use only a reply that appeared in one of its reads before
the publication. The argument and reply readers use the lexical depth of
that invocation, including the extra level at a binding field.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.CallerReadback

open Mettapedia.Tools.Formats.GSLT

open Lean (Json)
open Mettapedia.OSLF.MeTTaIL Syntax
open EvaluationLocalWords (Program)
open PrivateCalls.Schedule (Event Finished Key)
open PrivateCalls.Queries.Ordered.GuestDepth (ScopeView Receipt Reply subjectAt historyAt proofAt readNativeGraph)

structure Frame where
  mode : String
  subject : Pattern
  fuel : Nat
  suffix : Nat
  depth : Nat
  deriving DecidableEq, Repr

@[expose] def Frame.word (frame : Frame) (p : Program) : Control.LocalStrategy.Word :=
  (p.interface.word frame.mode frame.subject).drop frame.suffix

@[expose] def Frame.sourceRequest (frame : Frame) (p : Program) : EvaluationLocalMeteredCalls.Request Pattern String String :=
  ⟨frame.fuel,frame.mode,frame.subject,frame.word p⟩

def variableReturn (p : Program) (frame : Frame) : Bool :=
  let neutral := match frame.subject with | .bvar _ | .fvar _ => true | _ => false
  neutral && (PrivateCalls.Queries.Ordered.GuestDepth.betaNames p).isSome &&
    (p.catalogue.lookup frame.mode).any (·.values.isNone)

structure Output where
  subject : Pattern
  receipt : Receipt
  remaining : Nat
  pending : Bool
  deriving DecidableEq, Repr

def Output.answer (output : Output) : Reply :=
  ⟨output.subject,output.receipt.occurrences,output.remaining,output.pending⟩

structure RawOutput where
  subject : Pattern
  receipt : Pattern
  remaining : Nat
  pending : Bool
  deriving DecidableEq

def RawOutput.read (p : Program) (raw : RawOutput) (depth : Nat) : Except String Output := do
  let scope := ScopeView.indices depth
  return ⟨← subjectAt p scope raw.pending raw.subject, ← historyAt p scope raw.receipt, raw.remaining, raw.pending⟩

structure Role where
  name : String
  arity : Nat

structure Reader where
  selected : String
  guest : Nat
  roles : Std.HashMap Nat Role
  terms : Std.HashMap Nat Pattern
  replies : Std.HashMap Nat RawOutput
  roots : Std.HashMap Nat (Pattern × Pattern)

protected def readRole (guest : Nat) (roles : Std.HashMap Nat Role) (row : Json) : Except String (Std.HashMap Nat Role) := do
  let [index,name,width] := (← row.getArr?).toList | throw "bad compiled caller mode"
  let id ← index.getNat?
  let role ← name.getStr?
  let arity ← width.getNat?
  unless !roles.contains id && id != guest && (arity == 3 || arity == 4) do
    throw "invalid compiled caller mode or argument width"
  return roles.insert id ⟨role,arity⟩
open Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.CallerReadback (readRole)

def read (selected : String) (wire : Json) : Except String Reader := do
  let [rootMode,rootRows,roleRows,callerRows,dag] := (← wire.getArr?).toList
    | throw "expected a caller and guest dictionary"
  let guest ← rootMode.getNat?
  let term ← readNativeGraph dag
  let roles ← (← roleRows.getArr?).toList.foldlM (readRole guest) ∅
  let mut terms : Std.HashMap Nat Pattern := ∅
  let mut replies : Std.HashMap Nat RawOutput := ∅
  let mut roots : Std.HashMap Nat (Pattern × Pattern) := ∅
  for row in (← rootRows.getArr?) ++ (← callerRows.getArr?) do
    match (← row.getArr?).toList with
    | [key,ref] =>
      let id ← key.getNat?
      unless id ≥ 2^31 || ref.getNat?.toOption == some id do throw "operand has a different native identity"
      let decoded ← term ref
      if let some previous := terms[id]? then
        unless previous == decoded do throw "native operand identity has two readings"
      terms := terms.insert id decoded
    | [key,value,proof] =>
      let id ← key.getNat?
      unless !roots.contains id do throw "duplicate native root reply"
      roots := roots.insert id (← term value,← term proof)
    | [key,value,receipt,left,status] =>
      let id ← key.getNat?
      unless !replies.contains id do throw "duplicate native evaluator reply"
      let pending ← match ← status.getStr? with
        | "done" => pure false
        | "guest-pending" => pure true
        | _ => throw "invalid native evaluator reply disposition"
      replies := replies.insert id ⟨← term value,← term receipt,← left.getNat?,pending⟩
    | _ => throw "wrong operand or reply row in compiled caller dictionary"
  return ⟨selected,guest,roles,terms,replies,roots⟩

protected def immediate (handle : Nat) : Except String Nat :=
  if 2^31 ≤ handle && handle < 2^31 + 2^29 then pure (handle - 2^31)
  else throw "caller register does not contain a native natural"
open Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.CallerReadback (immediate)

protected def Reader.term (reader : Reader) (id : Nat) : Except String Pattern := do
  let some value := reader.terms[id]? | throw "native operand has no readback"
  return value

protected def Reader.registers (reader : Reader) (key : Key) :
    Except String (Role × Option Nat × Nat × String × Pattern) := do
  let some role := reader.roles[key.mode]? | throw "caller refers to an unknown evaluator mode"
  unless key.context == 0 && role.arity == key.arguments.length do throw "wrong native caller key layout"
  let (depth,fuel,tag,subject) ← match key.arguments with
    | [fuel,tag,subject] => pure (none,fuel,tag,subject)
    | [depth,fuel,tag,subject] => pure (some (← immediate depth),fuel,tag,subject)
    | _ => throw "native caller has the wrong number of registers"
  let .apply register [] ← reader.term tag | throw "caller has no symbolic sort or suffix"
  return (role,depth,← immediate fuel,register,← reader.term subject)

protected def stage (p : Program) (register : String) (subject : Pattern) : Except String (String × Nat) := do
  let (resolved,start) ← PrivateCalls.Queries.Ordered.GuestDepth.suffixAt p register subject
  let word := p.interface.word resolved subject
  unless start < word.length do throw "suffix lies outside its declared word"
  match word[start - 1]? with
  | some .root | some (.guarded ..) => return (resolved,start)
  | _ => throw "suffix did not follow a conditional segment"
open Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.CallerReadback (stage)

/-- Read the operands of an evaluator call independently of its table slot.
A newly computed request has the same interpretation before allocation. -/
def Reader.frameFromOperands (p : Program) (reader : Reader) (role : String) (depth fuel : Nat)
    (register : String) (raw : Pattern) : Except String Frame := do
  let subject ← subjectAt p (.indices depth) false raw
  if role == "resume_word" then
    let (mode,start) ← stage p register subject
    return ⟨mode,subject,fuel,start,depth⟩
  else
    let mode ← if role == "evaluate" then pure reader.selected else
      let some i := TermGraph.taggedOrdinal "evaluate_" role | throw "not an evaluation entry"
      PrivateCalls.Queries.Ordered.GuestDepth.modeAt p i
    PrivateCalls.Queries.Ordered.GuestDepth.verifyCallSort p register subject
    return ⟨mode,subject,fuel,0,depth⟩

def Reader.frame (p : Program) (reader : Reader) (depth : Nat) (key : Key) : Except String Frame := do
  let (role,explicit,fuel,register,raw) ← reader.registers key
  unless explicit.all (· == depth) do throw "evaluation request has a different lexical depth"
  reader.frameFromOperands p role.name depth fuel register raw

protected def requiredDepth : Pattern → Nat
  | .apply "PcOpened" [.apply n []] => n.toNat?.getD 0 + 1
  | .apply _ parts => parts.attach.foldl (fun depth field => max depth (Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.CallerReadback.requiredDepth field.val)) 0
  | _ => 0
termination_by root => sizeOf root
decreasing_by
  have smaller := List.sizeOf_lt_of_mem field.property
  simp_wf
  omega
open Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.CallerReadback (requiredDepth)

def Reader.localFrame (p : Program) (reader : Reader) (key : Key) : Except String Frame := do
  let (_,explicit,_,_,raw) ← reader.registers key
  reader.frame p (explicit.getD (requiredDepth raw)) key

def Reader.output (p : Program) (reader : Reader) (depth id : Nat) : Except String Output := do
  let some reply := reader.replies[id]? | throw "native evaluator reply has no payload"
  reply.read p depth

def Reader.root (p : Program) (reader : Reader) (depth id : Nat) :
    Except String (Pattern × Pattern) := do
  let some (value,proof) := reader.roots[id]? | throw "native root reply has no payload"
  return (← subjectAt p (.indices depth) false value, ← proofAt p (.indices depth) proof)

def Reader.rootInput (p : Program) (reader : Reader) (depth : Nat) (key : Key) : Except String Pattern := do
  let [subject] := key.arguments | throw "guest call has the wrong input count"
  unless key.mode == reader.guest && key.context == 0 do throw "guest call has a different relation or context"
  subjectAt p (.indices depth) false (← reader.term subject)

structure Access where
  eventIndex : Nat
  key : Key
  replies : List Nat

structure Publication where
  caller : Key
  activation : Nat
  eventIndex : Nat
  answer : Nat
  reads : List Access
  completedMisses : List (Nat × Key)

/-- Take each caller's reads only from the activation that published the
answer. An isolated negative query does not contribute replies to that
caller's table. -/
def publications (guest : Nat) (run : Finished) (tape : Array Event) (probes : List Finished) :
    Except String (List Publication) := do
  let mut depth := 0
  let mut started : Option Nat := none
  let mut reads : List Access := []
  let mut published := #[]
  for (event,offset) in (tape.extract run.table.beginEvent (run.endEvent + 1)).toList.zipIdx do
    let index := run.table.beginEvent + offset
    match event with
    | .openTable => depth := depth + 1
    | .finish .. => depth := depth - 1
    | .poll _ =>
      if depth == 1 then
        started := none
        reads := []
    | .tick true => if depth == 1 then started := started.orElse (fun _ => some index)
    | .request _ key => if depth == 1 then reads := ⟨index,key,[]⟩ :: reads
    | .read slot seen =>
      if depth == 1 then
        let some request := run.table.entries[slot]? | throw "caller read has no slot"
        reads := ⟨index,request.key,request.answers.take seen⟩ :: reads
    | .yield slot answer =>
      if depth == 1 then
        let some request := run.table.entries[slot]? | throw "caller publication has no slot"
        if request.key.mode != guest then
          let some activation := started | throw "caller publication preceded its activation"
          let misses := probes.filterMap fun probe =>
            if probe.table.caller == some (activation,slot) && probe.endEvent < index &&
                probe.root.key.mode == guest && probe.closed && probe.root.answers.isEmpty then
              some (probe.endEvent,probe.root.key)
            else none
          published := published.push ⟨request.key,activation,index,answer,reads.reverse,misses⟩
    | _ => pure ()
  return published.toList

end Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.CallerReadback
