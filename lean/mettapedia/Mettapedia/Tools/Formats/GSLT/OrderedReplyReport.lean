module

public import Mettapedia.Tools.Formats.GSLT.GuestReplies

/-! # Ordered answer checkpoints and interrupted depths -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.Publication

open Lean (Json)
open Control.AuthoredEvaluation (AnswerResult AnswerStatus)
open EvaluationLocalWords (Program)
open PrivateCalls.Queries.Ordered.GuestDepth (Answer Reply)

structure CompletedDepth where
  depth : Nat
  work : Nat
  replies : List Reply

structure InterruptedDepth where
  depth : Nat
  replies : List Reply

structure Observation where
  result : AnswerResult Answer
  work : Nat
  completed : Option CompletedDepth
  interrupted : Option InterruptedDepth

/-- The wire reserves 29 bits for a guest allowance. -/
@[expose] def guestDepthCount : Nat := 2 ^ 29

protected def readStatus (raw : Json) : Except String AnswerStatus := do
  match ← raw.getStr? with
  | "satisfied" => pure .satisfied
  | "exhausted" => pure .exhausted
  | "pending" => pure .pending
  | _ => throw "unrecognized ordered private status"
open Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.Publication (readStatus)

def readReport (p : Program) (wire : Json) : Except String Observation := do
  let [rawStatus,cost,rawAnswers,checkpoint,interrupted,dag] := (← wire.getArr?).toList
    | throw "expected an ordered private checkpoint"
  let status ← readStatus rawStatus
  let work ← cost.getNat?
  let reader ← PrivateCalls.Queries.Ordered.GuestDepth.readGraph p dag
  let result : AnswerResult Answer := ⟨← reader.readAnswers rawAnswers,status⟩
  let completed ← match checkpoint with
    | .null => pure none
    | _ => do
      let [depth,spent,replies] := (← checkpoint.getArr?).toList | throw "invalid completed guest depth"
      pure (some (⟨← depth.getNat?, ← spent.getNat?, ← reader.readReplies replies⟩ : CompletedDepth))
  let interrupted ← match interrupted with
    | .null => pure none
    | _ => do
      let [depth,replies] := (← interrupted.getArr?).toList | throw "invalid interrupted guest depth"
      pure (some (⟨← depth.getNat?, ← reader.readReplies replies⟩ : InterruptedDepth))
  return ⟨result,work,completed,interrupted⟩

end Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.Publication
