import Mettapedia.Validation.GSLT.VariadicMovementControls
import Mettapedia.Tools.Formats.GSLT.ModuleTree

/-!
Run the indexed transition controls on both the exported syntax tree and
every complete grammar reading of the same two source files. Set CETTA_ROOT
to the checkout containing the native reader and its examples.
-/

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Validation.GSLT
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)

namespace CheckMovementBinders

def inspect (files : ModuleGrammar.Files Atom) : IO (List (String × Bool)) := do
  let checks ← IO.ofExcept (VariadicMovement.trials files)
  let failed := checks.filterMap fun (label,ok) => if ok then none else some label
  unless failed.isEmpty do
    throw (IO.userError ("failed indexed movement controls: " ++ String.intercalate ", " failed))
  return checks

def run : IO Unit := do
  let root : System.FilePath := (← IO.getEnv "CETTA_ROOT").getD "."
  let tests := root / "tests/tcalc"
  let file := tests / "modules/ordered/IndexedTransitions.module"
  let dependency := tests / "argument_maps.module"
  let key := "../../argument_maps.module"
  let tree ← CheckJudgmentSources.readTree root file
  let env ← CheckJudgmentSources.readTree root dependency
  let raw : ModuleGrammar.Files Atom := ⟨[(key,env)],tree⟩
  let reference ← inspect raw
  IO.println s!"{reference.length} movement controls passed on the exported tree"
  let some reader := ModuleGrammar.Notation.moduleReader | throw (IO.userError "no module grammar")
  let input : ModuleGrammar.Files String :=
    ⟨[(key,← IO.FS.readFile dependency)],← IO.FS.readFile file⟩
  let alternatives ← IO.ofExcept (ModuleTelescope.compare reader input raw 32768)
  for (_,p) in alternatives do
    unless (← inspect p) == reference do throw (IO.userError "the judgments disagree")
  IO.println s!"Complete grammar readings agreeing on all controls: {alternatives.length}"

#eval run

end CheckMovementBinders
