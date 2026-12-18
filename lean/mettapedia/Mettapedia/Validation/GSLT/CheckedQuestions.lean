module

public import Mettapedia.GSLT.Compilation.Correctness.CheckedQuestions
public import Mettapedia.Validation.GSLT.DisplayScopes

/-!
# A concrete question over the same files in two binder orders

The quoted result uses a fresh display label. The source certificate
visits the second rule and its child at the third ordinal. Omitting that
child or returning a different index fails even when the same parse
and the same declaration proposal are supplied.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.CheckedQuestions

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open ModuleGrammar (Reader Files)
open AuthoredCompilation (Question)
open DisplayScopes (sort pair test)
open AuthoredSteps (Sample steps)

def judgment : ContextualReduction.Judgment := ⟨.empty,[],sort,sort⟩

def answer (files : Files String) (p : Reader.Parse) (s : Sample) (result : Pattern)
    (ids : List Nat) (declared : Bool := false) : Bool :=
  let q := if declared then Question.declared s.argument .contraction
    else Question.anywhere s.argument .contraction
  q.compareAt ModuleGrammar.Notation.source files .nominal judgment s.proof p
    (.source []) none (fun _ => steps sort ids) result 0

def controls (files : Files String) (p : Reader.Parse) (swap : Bool) : Decode Nat := do
  let (a,b) := if swap then (Pattern.bvar 0,Pattern.bvar 1) else (.bvar 1,.bvar 0)
  let legal := test swap false b (.bvar 0)
  let duplicate := test swap true (pair b b) (pair (.bvar 0) (.bvar 0))
  let excluded := test swap true a (.bvar 0)
  let quoted := fun t => Pattern.apply "Keep" [.lambda (some "result") t]
  let expect := quoted (pair (.bvar 0) (.bvar 0))
  let replay := answer files p
  let checks := [
    ("original",replay legal legal.expected [0]),
    ("alpha",replay legal (quoted (.bvar 0)) [0]),
    ("declared positions",answer files p legal legal.expected [0] true),
    ("dependent operand twice",replay duplicate expect [1,2]),
    ("excluded variable",!replay excluded excluded.expected [1,2]),
    ("foreign result",!replay duplicate (quoted (pair (.bvar 1) (.bvar 0))) [1,2]),
    ("missing visit",!replay duplicate expect [1]),
    ("wrong visit order",!replay duplicate expect [2,1]),
    ("missing witness",!replay {duplicate with proof := .rule 1 [("p",pair b b)] []} expect [1,2])]
  let failures := (checks.filter (!·.2)).map Prod.fst
  unless failures.isEmpty do throw s!"failed {failures}"
  return checks.length

def cases (swap : Bool) : Decode Nat := do
  let some reader := ModuleGrammar.Notation.moduleReader | throw "missing grammar"
  let files : Files String := ⟨[],DisplayScopes.source swap⟩
  let some alternatives := reader.entries 4096 files .nominal | throw "incomplete chart"
  if alternatives.isEmpty then throw "missing source"
  return (← alternatives.mapM (fun choice => controls files choice.1 swap)).sum

end Mettapedia.Validation.GSLT.CheckedQuestions
