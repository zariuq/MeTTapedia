module

public import Mettapedia.Validation.GSLT.GuardedReplacements
public import Mettapedia.GSLT.Compilation.Correctness.ReplacementCalls
meta import Mettapedia.Validation.GSLT.GuardedReplacements
meta import Mettapedia.GSLT.Compilation.Correctness.ReplacementCalls

/-!
# Shared inputs and returned names at a typed swap

A request and its answer both use the same unknown. The answer can
choose a different display name for a lambda. Merging must retain
the concrete name already supplied by the request.

A nonlinear answer can instead choose the first of two different
display names. Permuting those occurrences preserves alpha equivalence
but changes the selected name.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.ReplacementReplies

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open Mettapedia.GSLT.LanguageDef ModuleSource WellSorted
open Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations
open Mettapedia.GSLT.Control.OperatorTemplates (term)
open ReplacementMaps (a)

def f := TypeExpr.arrow a a
def before : GrammarRule := {
  label := "Inspect", category := "A", syntaxPattern := []
  params := [.simple "first" f,.simple "second" f] }
def after : GrammarRule := {before with
  label := "Select", params := [.simple "second" f,.simple "first" f] }
def signature : Value := {
  entries := [
    newItem 0 .sort "A" (.sort "A"),
    newItem 0 .term before.label (.term before)] }

def identity (name : String) := Pattern.lambda (some name) (.bvar 0)
def outer := Pattern.lambda (some "z") (.bvar 1)
def input := Pattern.apply "Inspect" [.fvar "shared",.fvar "given"]
def pattern := Pattern.apply "Inspect" [.fvar "shared",.fvar "new"]
def answer := Pattern.apply "Inspect" [identity "fromChild",outer]
def initial : Bindings := [("given",outer)]
def result : Bindings := [("new",outer),("shared",identity "fromParent"),("given",outer)]
def sites := Pattern.apply "" [.fvar "given",.fvar "shared",.fvar "new"]
def frame := implicitFrame sites 0

def succeeds (x y value : Pattern) (wanted : Pattern) :=
  Inputs.schematic.request? frame initial 0 x result == some wanted &&
  (Inputs.schematic.outputs frame 0 y value (Inputs.schematic.enter? initial x result)).any
    (fun reply => Inputs.schematic.resolve? initial x reply result == some result)

def request := Pattern.apply "Inspect" [identity "fromParent",outer]

#guard checkHasType (flattenRaw "source" signature) FreeTypeContext.empty [a] answer a
#guard succeeds input pattern answer request
#guard (read before after).any fun r =>
  let t := term r.action
  succeeds (t input) (t pattern) (t answer) (t request) &&
  !succeeds (t input) (t pattern) (t answer) request &&
  !succeeds (t input) (t pattern) (t (.apply "Inspect" [outer,outer])) (t request)

/-- Distinct positions of repeated members remain distinct choices. -/
def choices (p x : Pattern) (k : CollType) :=
  let reply := Pattern.collection k [p] (some "more")
  let value := Pattern.collection k [x,x] none
  let site := Pattern.apply "" [reply]
  let answers := Inputs.schematic.outputs (implicitFrame site 0) 0 reply value none
  (answers.length,answers.all fun bs => bs.lookup "more" == some (.collection k [x] none) &&
    bs.lookup "shared" == some (identity "fromChild") && bs.lookup "new" == some outer)

#guard (read before after).any fun r =>
  let t := term r.action
  choices pattern answer .hashBag == (2,true) &&
  choices (t pattern) (t answer) .hashBag == (2,true) &&
  choices (t pattern) (t answer) .vec == (1,true)

def nonlinear := Pattern.apply "Inspect" [.fvar "same",.fvar "same"]
def different := Pattern.apply "Inspect" [identity "x",identity "y"]
def first (p x : Pattern) :=
  (Inputs.schematic.outputs (implicitFrame p 0) 0 p x none).head?.bind (·.lookup "same")

#guard checkHasType (flattenRaw "source" signature) FreeTypeContext.empty [] different a
#guard (read before after).any fun r =>
  let t := term r.action
  first nonlinear different == some (identity "x") &&
  first (t nonlinear) (t different) == some (identity "y") &&
  identity "x" != identity "y" && Frame.agrees (identity "x") (identity "y")

end Mettapedia.Validation.GSLT.ReplacementReplies
