module

public import Mettapedia.Tools.Formats.GSLT.GuestReplies
public import Mettapedia.GSLT.Compilation.PrivateCalls.Schedule.Replay
import all Mettapedia.Tools.Formats.GSLT.GuestReplies

/-! # Term and reply dictionary for isolated root calls -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Root.IsolatedProbe

open Lean (Json)
open Mettapedia.OSLF.MeTTaIL.Syntax
open EvaluationLocalWords (Program)
open PrivateCalls.Queries.Root (WireAnswer)
open PrivateCalls.Schedule (Key)

structure Readback where
  subjects : Std.HashMap Nat Pattern := ∅
  replies : Std.HashMap Nat WireAnswer := ∅

def readTerms (p : Program) (packet : Json) : Except String Readback := do
  let [rows,graph] := (← packet.getArr?).toList | throw "expected a root probe dictionary and graph"
  let reader ← PrivateCalls.Queries.Ordered.GuestDepth.readGraph p graph true
  let mut terms : Readback := {}
  for row in ← rows.getArr? do
    match (← row.getArr?).toList with
    | [key,subject] =>
      let id ← key.getNat?
      unless id > 0 && !terms.subjects.contains id do throw "duplicate or invalid probe subject identity"
      if id < 2^31 then
        unless subject.getNat?.toOption == some id do throw "probe node does not have its scheduled identity"
      terms := {terms with subjects := terms.subjects.insert id (← reader.subject false subject)}
    | [key,value,proof] =>
      let id ← key.getNat?
      unless id > 0 && !terms.replies.contains id do throw "duplicate or invalid probe reply identity"
      terms := {terms with replies := terms.replies.insert id (← reader.subject false value, ← reader.proof proof)}
    | _ => throw "invalid root probe dictionary row"
  return terms

def Readback.subject (wire : Readback) (mode : Nat) (key : Key) : Except String (Nat × Pattern) := do
  let [id] := key.arguments | throw "root request has the wrong arity"
  unless key.context == 0 && key.mode == mode do
    throw "probe requested a different relation or assumption context"
  let some term := wire.subjects[id]? | throw "probe request has no term readback"
  return (id,term)

def Readback.reply (wire : Readback) (id : Nat) : Except String WireAnswer := do
  let some reply := wire.replies[id]? | throw "probe reply has no proof readback"
  return reply

end Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Root.IsolatedProbe
