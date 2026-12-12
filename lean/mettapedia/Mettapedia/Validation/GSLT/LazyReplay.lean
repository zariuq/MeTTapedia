module

public import Mettapedia.Validation.GSLT.HeadReplay

/-! # Check a selected definition return

Replay identifies both initial ends, verifies the exact ranked source entry,
then checks that the definition resumes the selected continuation.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.LazyReplay

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.GSLT.Control.Comparison (End Frame Question)
open Mettapedia.GSLT
open Compilation.EvaluationComparison (Theory Key)
open LanguageDef.WellSorted (FreeTypeContext)
open Mettapedia.Tools.Formats.GSLT

inductive Side where
  | left | right
  deriving DecidableEq

structure Read (S : Theory) where
  head : Pattern
  frames : List (Frame Pattern Key)
  rank : Nat
  body : Pattern
  present : S.waiting head = some (rank,body)

def Read.resume {S : Theory} (read : Read S) (side : Side) (other : End Pattern Key) :
    Question Pattern Key :=
  match side with
  | .left => .back read.body read.frames other
  | .right => .right other read.body read.frames

structure Resumed (S : Theory) (a b : Pattern) where
  left : End Pattern Key
  right : End Pattern Key
  leftPath : S.language.Ends a [] left
  rightPath : S.language.Ends b [] right
  read : Read S
  side : Side
  selected : S.language.next (.ends left right) = .goto (read.resume side (if side = .left then right else left))
  result : End Pattern Key
  resumedPath : S.language.Ends read.body read.frames result
  leftTrace : Pattern
  rightTrace : Pattern
  resumedTrace : Pattern

def readStamped (owner revision : Nat) (packet : Lean.Json) : Except String Lean.Json := do
  let (observedOwner,observedRevision,report) ← ScopedEvaluationWire.readStamped packet
  unless observedOwner == owner && observedRevision == revision do
    throw "the comparison belongs to a different snapshot"
  return report

/-- This check establishes the comparison transition. Primitive trace
events remain proposals for evidence replay. -/
def checkResume (S : Theory) (free : FreeTypeContext) (a b : Pattern) (owner revision : Nat)
    (packet : Lean.Json) : Except String (Resumed S a b) := do
  let report ← readStamped owner revision packet
  let reply ← ScopedEvaluationWire.readReply "ready" report
  let graph ← TermGraph.readNodes ScopedEvaluationWire.reader reply.nodes
  let readRef := TermGraph.readRef ScopedEvaluationWire.reader graph
  let reported ← ScopedEvaluationWire.readLazyReturn (← readRef reply.value) (← readRef reply.trace)
  let side := if reported.onLeft then Side.left else .right
  let head ← HeadReplay.readTypedTerm S free reported.sort reported.head
  let body ← HeadReplay.readTypedTerm S free reported.sort reported.body
  let frames ← HeadReplay.readFrames S reported.stack
  let rank := reported.rank
  let moves := reply.work
  let some left := S.language.runToEnd moves a [] | throw "left head did not finish in the reported work"
  let some right := S.language.runToEnd moves b [] | throw "right head did not finish in the reported work"
  let (stopped,other,returned,unchanged) := if side = .left then (left.val,right.val,reported.left,reported.right)
    else (right.val,left.val,reported.right,reported.left)
  unless stopped == .stuck head frames do throw "the definition was read at a different head or continuation"
  unless (← HeadReplay.readEnd S free unchanged) == other do throw "the other side changed"
  if holds : S.waiting head = some (rank,body) then
    let read : Read S := ⟨head,frames,rank,body,holds⟩
    if choice : S.language.next (.ends left.val right.val) =
        .goto (read.resume side (if side = .left then right.val else left.val)) then
      let some result := S.language.runToEnd moves body frames
        | throw "the resumed definition did not finish in the reported work"
      unless (← HeadReplay.readEnd S free returned) == result.val do
        throw "the result of resuming the definition differs"
      return ⟨left.val,right.val,left.property,right.property,read,side,choice,
        result.val,result.property,reported.leftTrace,reported.rightTrace,reported.resumedTrace⟩
    else throw "the authored comparison selects a different continuation"
  else throw "the ranked definition read differs from the source snapshot"

end Mettapedia.Validation.GSLT.LazyReplay
