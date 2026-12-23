import Mettapedia.GSLT.Compilation.Correctness.TypedOccurrenceReader
import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
import Mettapedia.Tools.Formats.GSLT.ModuleTree

/-!
Run from the Lean package with CETTA_ROOT set to the CeTTa checkout.
Named and anonymous slots must survive both source readers and printing.
-/

set_option autoImplicit false

namespace CheckMultipleBinders

section
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
#module_file "../../../metta/gslt/examples/MultipleBinders.module"
#module_roundtrip MultipleBinders
end

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern TypeExpr)

#guard Printer.pattern [] (.multiLambda 0 [] (.apply "Nil" [])) = "^[].\"Nil\""
#guard Printer.pattern [] (.multiLambda 3 [] (.bvar 0)) = "^[3].#0"
#guard Printer.pattern [] (.multiLambda 2 ["a","b"] (.bvar 1)) = "^[a,b].a"
#guard Printer.pattern [] (.multiLambda 2 ["a","b"] (.bvar 0)) = "^[a,b].b"
#guard Printer.pattern [] (.multiLambda 2 ["x","x"] (.bvar 1)) = "^[x,x].#1"
#guard Printer.pattern [some "outer"] (.multiLambda 2 [] (.bvar 2)) = "^[2].outer"

def check : IO Unit := do
  let some root ← IO.getEnv "CETTA_ROOT" | throw (IO.userError "set CETTA_ROOT")
  let tree ← CheckJudgmentSources.readTree root "../../metta/gslt/examples/MultipleBinders.module"
  let parsed ← IO.ofExcept (LbnfDecode.decode tree)
  unless parsed = MultipleBinders.module do throw (IO.userError "the two source readers disagree")
  let l ← IO.ofExcept (MultipleBinders.language.mapError reprStr)
  let r ← IO.ofExcept (TypedOccurrenceReader.read l [])
  unless l.rewrites.map (·.name) = ["EmptyBlock","Two","Three","Swap"] do
    throw (IO.userError "the rewrite order changed")
  for i in List.finRange l.rewrites.length do
    let row := l.rewrites.get i
    let typed ← IO.ofExcept ((r.atRule i).mapError fun msg => row.name ++ " " ++ msg)
    unless typed.source = row do throw (IO.userError "the typed rule and the source differ")
    match row.name with
    | "EmptyBlock" =>
      let .apply _ [.multiLambda 0 [] _] := row.left | throw (IO.userError "missing nullary binder")
    | "Two" =>
      let .apply _ [.multiLambda 2 ["u","v"] (.apply "Pair" [.bvar 1,.bvar 0])] := row.left
        | throw (IO.userError "the simultaneous binder changed its order")
      let .apply _ [.lambda (some "a") (.lambda (some "b") (.apply "Pair" [.bvar 1,.bvar 0]))] := row.right
        | throw (IO.userError "the fixed telescope has the wrong domains")
    | "Three" =>
      let .apply _ [.multiLambda 3 [] (.apply "Pair" [.bvar 2,.bvar 0])] := row.left
        | throw (IO.userError "the anonymous binder lost its arity")
    | "Swap" =>
      let some spec := row.bindings | throw (IO.userError "the exchange lost its declaration")
      let args := Mettapedia.OSLF.MeTTaIL.RuleBinding.arguments? row spec "p" .right [0,0]
      unless args = some [.bvar 1,.bvar 0] do throw (IO.userError "the exchange lost its permutation")
    | _ => throw (IO.userError "unknown source label")
    IO.println row.name

#eval check

end CheckMultipleBinders
