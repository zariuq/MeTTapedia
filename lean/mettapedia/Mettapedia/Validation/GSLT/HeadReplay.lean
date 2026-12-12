module

public import Mettapedia.GSLT.Compilation.EvaluationComparison
public import Mettapedia.Validation.GSLT.RootReplay

/-! # Readback of a stopped computation

A native frame names the phase after a field visit and keeps its constructor
occurrence. Readback uses that phase to recover the authored field and the
rest of its word. The independent comparison machine checks the resulting
end and its ordered continuation.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.HeadReplay

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.Control.Comparison (End Frame)
open Mettapedia.GSLT
open Compilation.EvaluationComparison (Theory Key)
open LanguageDef.WellSorted (FreeTypeContext checkHasType)
open Mettapedia.Tools.Formats.GSLT
open ScopedEvaluationWire (term)

def checkFrame (S : Theory) (claim : ScopedEvaluationWire.FrameClaim) :
    Except String (Frame Pattern Key) := do
  let next := claim.next
  let some selected := (S.program.catalogue.map Prod.fst)[claim.mode]? | throw "missing frame strategy"
  let some declaration := S.program.presentation.terms[claim.constructorIndex]?
    | throw "missing frame constructor"
  let parent ← term S.program.presentation claim.owner
  let .apply head _ := parent | throw "a saved frame has no constructor"
  unless selected == S.mode && head == declaration.label && next > 0 do
    throw "the saved return port does not belong to this constructor and strategy"
  let word := S.program.interface.word S.mode parent
  let some (.field field none) := word[next - 1]? | throw "the return port does not follow a field visit"
  let some (_, frame) := S.focus parent field (word.drop next) | throw "the source does not have this focus"
  return frame

def readFrames (S : Theory) (raw : Pattern) : Except String (List (Frame Pattern Key)) := do
  (← ScopedEvaluationWire.readFrames raw).mapM (checkFrame S)

def readTypedTerm (S : Theory) (free : FreeTypeContext) (tag object : Pattern) :
    Except String Pattern := do
  let ordinal ← ScopedEvaluationWire.readSortOrdinal tag
  let l := S.program.presentation
  let some decl := l.types[ordinal]? | throw "missing head sort"
  let value ← term l object
  unless checkHasType l free [] value (.base decl.name) do throw "wrong head sort"
  return value

def readEnd (S : Theory) (free : FreeTypeContext) (raw : Pattern) :
    Except String (End Pattern Key) := do
  let (sort,object,rest) ← ScopedEvaluationWire.readEnd raw
  let value ← readTypedTerm S free sort object
  match rest with
  | some frames => return .stuck value (← frames.mapM (checkFrame S))
  | none =>
    let .inr (.value key parts) := S.back value [] | throw "expected a value constructor"
    return .value key parts

/-- Check the reported end under the original theory. The returned trace is
the native proposal for a separate check of its primitive contractions. -/
def check (S : Theory) (free : FreeTypeContext) (subject : Pattern) (packet : Lean.Json) :
    Except String ({ e // S.language.Ends subject [] e } × Pattern) := do
  let reply ← ScopedEvaluationWire.readReply "ended" packet
  let graph ← TermGraph.readNodes ScopedEvaluationWire.reader reply.nodes
  let raw ← TermGraph.readRef ScopedEvaluationWire.reader graph reply.value
  let observed ← readEnd S free raw
  let some source := S.language.runToEnd reply.work subject []
    | throw "the source head did not finish in the reported work"
  unless observed == source.val do throw "the stopped head or saved continuation differs"
  return (source,← TermGraph.readRef ScopedEvaluationWire.reader graph reply.trace)

end Mettapedia.Validation.GSLT.HeadReplay
