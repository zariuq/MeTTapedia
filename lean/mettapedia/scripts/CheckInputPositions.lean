import scripts.CheckJudgmentSources
import Mettapedia.GSLT.Compilation.Correctness.InputPositions
import Mettapedia.GSLT.Compilation.Correctness.ScopedValues

/-!
Run after compiling scripts.CheckJudgmentSources, with CETTA_ROOT set
to the CeTTa checkout. Compare input choices on the actual authored
blocks of judgment_search.module. Each tested extension includes
Links unchanged and adds its own declarations. Also compare the
generated terms up to a rank covering binders, constructors and application.
-/

set_option autoImplicit false

namespace CheckInputPositions

open Mettapedia.GSLT.Compilation.Correctness.InputPositions
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open CheckJudgmentSources
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.GSLT.Compilation.Correctness.ScopedValues (ofLanguage supply)
open Mettapedia.GSLT.LanguageDef.ModuleSource (elaborate)

def notationOf : Pattern → String
  | .bvar i => "^" ++ toString i
  | .lambda none body => "(lam " ++ notationOf body ++ ")"
  | .apply op args =>
    let name := if op = Pattern.evalHead then "@apply" else (Lean.toJson op).compress
    "(" ++ String.intercalate " " (name :: args.map notationOf) ++ ")"
  | _ => "unexpected shape"

def changes (ds : List Declaration) (rules : List Inference) : String :=
  let inputs := infer ds rules
  let fields := ds.filterMap fun d =>
    let all := List.range d.inputs.length
    let selected := all.filter fun i => (d.name,i) ∈ inputs
    if all == selected then none else
      some ("(" ++ (Lean.toJson d.name).compress ++ " (" ++
        String.intercalate " " (selected.map toString) ++ "))")
  "(" ++ String.intercalate " " fields ++ ")"

def compare : IO Unit := do
  let some root ← IO.getEnv "CETTA_ROOT" | throw (IO.userError "set CETTA_ROOT")
  let directory := (← IO.FS.realPath root) / "tests" / "tcalc"
  let file := directory / "judgment_search.module"
  let tree ← readTree root file
  let (src,blocks) ← IO.ofExcept (document tree)
  let some base := blocks.lookup "Links" | throw (IO.userError "missing base theory")
  let mut script := "!(import! &self \"lib/tcalc_gslt_stage_search.metta\")\n"
  let mut expected := ["true"]
  for (name,part) in blocks do
    let ds := if name = "Links" then base.declarations else base.declarations ++ part.declarations
    let rs := if name = "Links" then base.inferences else base.inferences ++ part.inferences
    let result := changes ds rs
    IO.println s!"{name} {result}"
    expected := expected ++ [result]
    script := script ++ "!(let (MapTheory $lang $named) (gslt:map-theory " ++
      (Lean.toJson file.toString).compress ++ " " ++ (Lean.toJson name).compress ++
      " LNil) (gslt:flow-choices $lang $named))\n"
  let carriers := directory / "judgment_collections.module"
  let (collections,_) ← IO.ofExcept (document (← readTree root carriers))
  let limit := 50
  let signatures := [(file,"Links",src), (carriers,"Collections",collections)]
  for (path,name,source) in signatures do
    let lang ← IO.ofExcept ((elaborate [] source).mapError fun e => reprStr e)
    let terms := (supply (ofLanguage lang) limit).map notationOf
    expected := expected ++ ["(" ++ String.intercalate " " terms ++ ")"]
    script := script ++ "!(let (MapTheory $lang $named) (gslt:map-theory " ++
      (Lean.toJson path.toString).compress ++ " " ++ (Lean.toJson name).compress ++ " LNil) " ++
      "(gslt:list-to-tuple (gslt:closed-values (gslt:language-terms $lang) " ++ toString limit ++ ")))\n"
  let result ← IO.Process.output {
    cmd := (System.FilePath.mk root / "cetta").toString
    args := #["-e",script]
    cwd := some root }
  unless result.exitCode == 0 do throw (IO.userError result.stderr)
  let actual := result.stdout.trimAscii.toString.splitOn "\n"
  unless actual == expected do
    throw (IO.userError s!"different readings {repr actual} versus {repr expected}")
  IO.println s!"{blocks.length} input selections and {limit * signatures.length} closed terms matched"

#eval compare

end CheckInputPositions
