module

public import Mettapedia.Validation.GSLT.LazyReplay

/-! # Check a completed comparison

The packet supplies a verdict and its native work count. The source machine
checks the verdict against the original terms and frozen definitions. The
returned trace can then propose primitive conversion evidence.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.ComparisonReplay

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern TypeExpr)
open Mettapedia.GSLT.Control.Comparison.Language (decides_of_answer)
open Mettapedia.GSLT
open Compilation.EvaluationComparison (Theory)
open LanguageDef.WellSorted (FreeTypeContext HasType checkHasType checkHasType_sound)
open Mettapedia.Tools.Formats.GSLT

structure Checked (S : Theory) (free : FreeTypeContext) (sort : TypeExpr) (a b : Pattern) where
  verdict : Bool
  leftTyped : HasType S.program.presentation free [] a sort
  rightTyped : HasType S.program.presentation free [] b sort
  decides : S.language.Decides a b verdict
  trace : Pattern
  traceRef : Lean.Json
  wireNodes : Array Lean.Json
  nodes : TermGraph.Table Pattern

def check (S : Theory) (free : FreeTypeContext) (sort : TypeExpr) (a b : Pattern)
    (owner revision : Nat) (packet : Lean.Json) : Except String (Checked S free sort a b) := do
  let report ← LazyReplay.readStamped owner revision packet
  let reply ← ScopedEvaluationWire.readReply "ready" report
  let verdict ← ScopedEvaluationWire.readVerdict reply.value
  let language := S.program.presentation
  if leftTyped : checkHasType language free [] a sort = true then
    if rightTyped : checkHasType language free [] b sort = true then
      if exact : S.language.answer reply.work a b = some verdict then
        let graph ← TermGraph.readNodes ScopedEvaluationWire.reader reply.nodes
        let evidence ← TermGraph.readRef ScopedEvaluationWire.reader graph reply.trace
        return ⟨verdict,checkHasType_sound leftTyped,checkHasType_sound rightTyped,
          decides_of_answer exact,evidence,reply.trace,reply.nodes,graph⟩
      else throw "the source does not give the verdict in the reported work"
    else throw "the right term does not have the requested sort"
  else throw "the left term does not have the requested sort"

end Mettapedia.Validation.GSLT.ComparisonReplay
