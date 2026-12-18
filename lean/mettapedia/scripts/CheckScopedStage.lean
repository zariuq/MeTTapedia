module

import Mettapedia.Validation.GSLT.ScopedStage
meta import Mettapedia.Validation.GSLT.ScopedStage

/-! Run from the Lean package with CETTA_ROOT set to the CeTTa checkout. -/

#eval show IO Unit from do
  let some root ← IO.getEnv "CETTA_ROOT"
    | throw <| IO.userError "set CETTA_ROOT to a CeTTa checkout"
  let file := System.FilePath.mk root / "tests" / "tcalc" / "scoped_guards.module"
  let n ← IO.ofExcept (Mettapedia.Validation.GSLT.ScopedStage.run ⟨[],← IO.FS.readFile file⟩ 8192)
  IO.println s!"{n} checked stage readings passed, both exchanges 0 to 1 and 1 to 0"
