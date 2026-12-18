import Mettapedia.Validation.GSLT.ModuleTree
import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentOwnership
import Mettapedia.GSLT.Compilation.Correctness.InputPositions
import Mettapedia.GSLT.Compilation.Correctness.ScopedValues

/-!
Run with CETTA_ROOT set to the CeTTa checkout.
Compare input choices on the authored blocks of judgment_search.module.
Each theory gets the declarations of the applications in its own body.
Also compare the
generated terms up to a rank covering binders, constructors and application.
-/

set_option autoImplicit false

namespace CheckInputPositions

open Mettapedia.GSLT.Compilation.Correctness.InputPositions
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open CheckJudgmentSources
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.GSLT.Compilation.Correctness.ScopedValues (ofLanguage supply)
open Mettapedia.GSLT.LanguageDef.ModuleSource (elaborateTheory)
open Mettapedia.GSLT.LanguageDef.ModuleSource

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
  let source ← IO.ofExcept (Owned.read tree)
  let src := source.document.presentation
  let blocks := Owned.grouped source
  let mut script := "!(import! &self \"lib/tcalc_gslt_stage_search.metta\")\n"
  let mut expected := ["true"]
  for (name,_) in blocks do
    let selected := {source with document.presentation.entry := some ([name],[])}
    let family ← IO.ofExcept (Owned.apply [] selected)
    let result := changes (family.contents.flatMap Blocks.declarations)
      (family.contents.flatMap Blocks.inferences)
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
    let lang ← IO.ofExcept ((elaborateTheory [] source [name]).mapError fun e => reprStr e)
    let terms := (supply (ofLanguage lang) limit).map notationOf
    expected := expected ++ ["(" ++ String.intercalate " " terms ++ ")"]
    script := script ++ "!(let (MapTheory $lang $named) (gslt:map-theory " ++
      (Lean.toJson path.toString).compress ++ " " ++ (Lean.toJson name).compress ++ " LNil) " ++
      "(gslt:list-to-tuple (gslt:closed-values (gslt:language-terms $lang) " ++ toString limit ++ ")))\n"
  let stdout ← runCeTTa root #["-e",script]
  let actual := stdout.trimAscii.toString.splitOn "\n"
  unless actual == expected do
    throw (IO.userError s!"different readings {repr actual} versus {repr expected}")
  IO.println s!"{blocks.length} input selections and {limit * signatures.length} closed terms matched"

#eval compare

end CheckInputPositions
