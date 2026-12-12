module

public meta import Mettapedia.Validation.Lean.PreludeRun

/-!
# The `Init.Prelude` run as a program

`preludeRun TSV REVISION` checks every declaration of `Init.Prelude` in kernel order on the fuels
16, 32 and 64 (`PreludeRun.run`), with the checker compiled, prints the report, and writes the
verdicts to `TSV` (`Report.tsv`): a header with Lean's version, `REVISION` (the sources the run
was built from), whether the checker ran compiled or interpreted, the number of declarations and
the total time of the checks, then one line per declaration with the fuel its verdict was reached
at. Progress goes to the error stream. `runTo` is the same run, for the interpreter.
-/

public meta section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.PreludeRunMain

open _root_.Lean
open Mettapedia.Validation.Lean.PreludeRun

/-- The fuels each declaration climbs, until it is admitted or refused with fuel to spare. -/
def fuels : List Nat := [16, 32, 64]

/-- The header of the verdicts' file: what was checked, from which sources, and how long the
checks took (the reading of `Init.Prelude` excluded). -/
def header (revision mode : String) (r : Report) : String :=
  s!"# Init.Prelude of Lean {Lean.versionString}: each declaration checked by \
    Spec.Check.checkDecl in kernel order on the fuels {fuels}\n\
    # revision: {revision}\n\
    # mode {mode}\n\
    # declarations: {r.read}; total time of the checks: {r.totalMs} ms\n"

/-- The run, its report printed and its verdicts written to `tsv`; `mode` says whether the checker
runs compiled or interpreted. -/
def runTo (tsv revision mode : String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← preludeEnv
  let ctx : Core.Context := { fileName := "preludeRun", fileMap := default, maxHeartbeats := 0 }
  let (rep, _) ←
    ((PreludeRun.run env `Init.Prelude fuels (trace := true)).run' {} {}).toIO ctx { env }
  rep.print
  IO.FS.writeFile tsv (header revision mode rep ++ rep.tsv)

def run (args : List String) : IO UInt32 := do
  let [tsv, revision] := args
    | IO.eprintln "usage: preludeRun <tsv-file> <revision>"
      return 2
  runTo tsv revision "compiled"
  return 0

end Mettapedia.Validation.Lean.PreludeRunMain

public def main (args : List String) : IO UInt32 :=
  Mettapedia.Validation.Lean.PreludeRunMain.run args
