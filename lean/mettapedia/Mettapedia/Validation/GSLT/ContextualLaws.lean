module

import Mettapedia.GSLT.Compilation.Correctness.ModuleGrammarSource
meta import Mettapedia.GSLT.Compilation.Correctness.ModuleGrammarSource
import Mettapedia.GSLT.Compilation.Correctness.ConditionalSearch
meta import Mettapedia.GSLT.Compilation.Correctness.ConditionalSearch

/-!
# A conditional equation can receive a function

Fetch has no binder on either side. Its premise returns a function
that the conclusion applies to the actual argument. Gather also
keeps an implicit capture under a different enclosing binder.
-/

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.ContextualLaws

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.Compilation
open Correctness ModuleGrammar
open ScopedPremiseCorrespondence.RequestInputs

def source := include_str "../../../../../metta/gslt/examples/ContextualLaws.module"

def entry : Option Entry := do
  let [(_,e)] ← Notation.reader.entries 4096 ⟨[],source⟩ .nominal | none
  return e

def step (l : LanguageDef.Source) (e : Equation) (depth n : Nat) (s : Pattern) : List Pattern :=
  ConditionalSearch.outputs (translate .schematic .empty l) [] ScopedSearch.unchanged n depth s
    (EquationFirings.orient e .forward .schematic)

def trials (e : Entry) : Option (List (List Pattern)) := do
  let [apply, guardLaw, capture, together] := e.language.equations | none
  let a := Pattern.apply "A" []
  let b := Pattern.apply "B" []
  let pair x y := Pattern.apply "Pair" [x,y]
  let under x := Pattern.apply "Under" [.lambda (some "u") x]
  let test q := step e.language q 0 6
  return [test apply (.apply "Run" [.lambda (some "id") (.bvar 0),a]),
    test apply (.apply "Run" [.lambda none (pair (.bvar 0) (.bvar 0)),b]),
    test guardLaw (.apply "Guard" [.lambda none (.bvar 0),a]),
    test guardLaw (.apply "Guard" [.lambda none b,a]),
    test capture (.apply "Fetch" [a]), test capture (.apply "Fetch" [b]),
    test together (under (.apply "Gather" [.lambda none (pair (.bvar 0) (.bvar 1)),a]))]

def expected : List (List Pattern) :=
  let a := Pattern.apply "A" []
  let b := Pattern.apply "B" []
  let result v := Pattern.apply "Result" [v]
  let pair x y := Pattern.apply "Pair" [x,y]
  [[result a], [result (pair b b)], [.apply "Accepted" [a]], [],
    [result (pair a a)], [result (pair b b)],
    [.apply "Under" [.lambda (some "z") (result (pair a (.bvar 0)))]]]

#guard entry.bind trials == some expected

end Mettapedia.Validation.GSLT.ContextualLaws
