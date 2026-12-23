module

import Mettapedia.Validation.GSLT.DependentGrowth
meta import Mettapedia.Validation.GSLT.DependentGrowth
import Mettapedia.Tools.Formats.GSLT.ModuleTree
meta import Mettapedia.Tools.Formats.GSLT.ModuleTree

/-!
Run from the Lean package with CETTA_ROOT set to the CeTTa checkout.
The public parser selects the same declarations for both signatures.
-/

#eval show IO Unit from do
  let some root ← IO.getEnv "CETTA_ROOT"
    | throw <| IO.userError "set CETTA_ROOT to a CeTTa checkout"
  let file := System.FilePath.mk root / "tests" / "tcalc" / "argument_maps.module"
  let tree ← CheckJudgmentSources.readTree root file
  let n ← IO.ofExcept (Mettapedia.Validation.GSLT.DependentGrowth.all tree)
  IO.println s!"{n} checks passed for typed dependent maps, transitions and relative claims"
