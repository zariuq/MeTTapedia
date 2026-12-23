import Mettapedia.Validation.GSLT.DependentMaps
import Mettapedia.Validation.GSLT.CallerImages
import Mettapedia.Tools.Formats.GSLT.ModuleTree
import Mettapedia.GSLT.Compilation.Correctness.ModuleNotation
import Mettapedia.GSLT.LanguageDef.ModuleSource.Equality

/-!
Run from the Lean package with CETTA_ROOT set to the CeTTa checkout.
Read the same source independently through the grammar parser and the
packed Lean reader. Check each resulting declaration and inference.
Set JUDGMENT_ONLY to a module file name to run a single example.
-/

open Mettapedia.Validation.GSLT.DependentJudgments
open Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentTelescopes

deriving instance DecidableEq for Header
deriving instance DecidableEq for Rule
deriving instance DecidableEq for Section

private def compare (path : System.FilePath) (root : String) (sections : List (Option String))
    (check : Mettapedia.Languages.MeTTa.OSLFCore.Atom → Except String Nat) : IO Unit := do
  let tree ← CheckJudgmentSources.readTree root path
  let n ← IO.ofExcept (check tree)
  let some R := Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Notation.moduleReader
    | throw <| IO.userError "the module grammar could not be read"
  let some readings := R.packed ⟨[],← IO.FS.readFile path⟩ 8192 some
    | throw <| IO.userError "the chart did not finish"
  if readings.isEmpty then throw <| IO.userError "no complete source reading"
  for (_,docs) in readings do
    for name in sections do
      let grammar ← IO.ofExcept (select [] tree name)
      let packed ← IO.ofExcept (select [] docs.main name)
      unless grammar = packed do
        throw <| IO.userError "the readers disagree on the selected declaration blocks"
    let m ← IO.ofExcept (check docs.main)
    unless m = n do throw <| IO.userError "the readers checked different applications"
  IO.println s!"{path.fileName.getD "input"} passed {n} checks per reading"
  IO.println s!"grammar readings 1, packed readings {readings.length}"

#eval show IO Unit from do
  let some root ← IO.getEnv "CETTA_ROOT" | throw <| IO.userError "set CETTA_ROOT to a CeTTa checkout"
  let tests := System.FilePath.mk root / "tests" / "tcalc"
  let only ← IO.getEnv "JUDGMENT_ONLY"
  let examples := [
    ("argument_maps.module",["Mark","View","Source","Target","BinderSource","BinderTarget"].map some,
      Mettapedia.Validation.GSLT.ArgumentMaps.all),
    ("judgment_telescopes.module",[none,some "WrongIndex",some "Relocated"],
      fun tree => do
        let n ← controls tree
        return n + (← Mettapedia.Validation.GSLT.CallerImages.check tree))]
  let selected := examples.filter (fun t => only.all (· == t.1))
  if selected.isEmpty then throw <| IO.userError "JUDGMENT_ONLY did not select a file"
  for (file,sections,check) in selected do compare (tests / file) root sections check
