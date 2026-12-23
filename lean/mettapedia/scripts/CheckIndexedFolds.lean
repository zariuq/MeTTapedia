import Mettapedia.Tools.Formats.GSLT.ModuleTree
import Mettapedia.Validation.GSLT.IndexedFolds

/-!
Select the imported indexed theories from the actual source trees.
Set CETTA_ROOT to a CeTTa checkout providing the indexed fold examples.
-/

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open CheckJudgmentSources (readTree)

private def inputs (root : System.FilePath) : IO (ModuleGrammar.Files Atom) := do
  let tests := root / "tests" / "tcalc"
  let gslt := System.FilePath.mk "../../metta/gslt"
  let files := [gslt / "module" / "IndexedSearchTreeFold.module",
    gslt / "module" / "IndexedVectorTreeFold.module",
    gslt / "examples" / "IndexedOperationInterfaces.module",
    tests / "indexed_traversal.module"]
  let library ← files.mapM fun path => do
    return (path.fileName.getD "input", ← readTree root path)
  return ⟨library,← readTree root (tests / "indexed_folds.module")⟩

#eval show IO Unit from do
  let some root ← IO.getEnv "CETTA_ROOT" | throw <| IO.userError "set CETTA_ROOT to a CeTTa checkout"
  let docs ← inputs root
  IO.ofExcept (Mettapedia.Validation.GSLT.IndexedFolds.check docs)
  IO.println "Typed MapFoldBody and AllFoldBody, rejected the outer spine and incompatible vector index."
