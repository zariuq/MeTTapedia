module

-- The executable needs runtime initialization for the search path and the checker.
public import Lean
public import Mettapedia.Validation.Lean.PreludeRun
public meta import Mettapedia.Validation.Lean.PreludeRun

/-!
# The `Init.Prelude` run as a program

`preludeRun TSV REVISION [MAX_FUEL]` checks every declaration of `Init.Prelude` in kernel order on
the fuels 16, 32 and 64 up to the selected rung (default 64), by the cached search
(`Spec.Check.checkDeclC`, which decides exactly as `Spec.Check.checkDecl`: `checkDeclC_eq`). It
prints the report and writes the verdicts to `TSV` (`Report.tsv`): a header with Lean's version,
`REVISION` (the sources the run was built from), whether the checker ran compiled or interpreted,
the number of declarations and the total time of the checks, then one line per declaration with the
fuel its verdict was reached at. The report also counts the dependency closure of the default
export roots separately. Progress goes to the error stream. `runTo` is the same run, for the
interpreter.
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
def header (revision mode : String) (r : Report) (ladder : List Nat := fuels) : String :=
  s!"# Init.Prelude of Lean {Lean.versionString}: each declaration checked by \
    Spec.Check.checkDeclC (the cached search, deciding as Spec.Check.checkDecl) in kernel order \
    on the fuels {ladder}\n\
    # revision: {revision}\n\
    # mode {mode}\n\
    # declarations: {r.read}; total time of the checks: {r.totalMs} ms\n"

/-- The default lean4export roots omit internal and unsafe names. Dependencies may
include internal names. Count each group once, including the quotient's four constants.
The verdicts still come from the full imported environment. -/
def printExportCoverage (env : Environment) (r : Report) : IO Unit := do
  let some idx := env.getModuleIdx? `Init.Prelude
    | throw <| IO.userError "missing Init.Prelude"
  let roots := env.header.moduleData[idx.toNat]!.constNames.toList.filter fun n =>
    !n.isInternal && (env.find? n).any (fun ci => !ci.isUnsafe)
  let groups := closure env `Init.Prelude roots
  let names := groups.foldl (fun s g => s.insert g.name) ({} : NameSet)
  let entries := r.verdicts.filter fun e => names.contains e.name
  let seen := entries.foldl (fun s e => s.insert e.name) ({} : NameSet)
  unless !groups.isEmpty && entries.size == groups.size && groups.all (fun g => seen.contains g.name) do
    throw <| IO.userError "incomplete or duplicate Prelude verdicts"
  let admitted := entries.countP fun e => e.verdict.kind == "admitted"
  let pending := entries.countP fun e => e.verdict.kind == "pending"
  let refused := entries.countP fun e => e.verdict.kind == "refused"
  let differing := r.records.countP names.contains
  IO.println s!"Default export closure: {admitted}/{groups.size} admitted ({differing} with \
    different records), {pending} pending, {refused} refused"

/-- The run, its report printed and its verdicts written to `tsv`; `mode` says whether the checker
runs compiled or interpreted. -/
def runTo (tsv revision mode : String) (ladder : List Nat := fuels) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← preludeEnv
  let ctx : Core.Context := { fileName := "preludeRun", fileMap := default, maxHeartbeats := 0 }
  let (rep, _) ←
    ((PreludeRun.run env `Init.Prelude ladder (trace := true) (cache := true)).run' {} {}).toIO
      ctx { env }
  rep.print
  printExportCoverage env rep
  IO.FS.writeFile tsv (header revision mode rep ladder ++ rep.tsv)

def parseArgs : List String → Option (String × String × List Nat)
  | [tsv, revision] => some (tsv, revision, fuels)
  | [tsv, revision, limit] => do
    let n ← limit.toNat?
    guard (fuels.contains n)
    return (tsv, revision, fuels.takeWhile (· ≤ n))
  | _ => none

#guard parseArgs ["out", "rev"] == some ("out", "rev", [16, 32, 64])
#guard parseArgs ["out", "rev", "32"] == some ("out", "rev", [16, 32])
#guard (parseArgs ["out", "rev", "0"]).isNone

def run (args : List String) : IO UInt32 := do
  let some (tsv, revision, ladder) := parseArgs args
    | IO.eprintln "usage: preludeRun <tsv-file> <revision> [16|32|64]"
      return 2
  runTo tsv revision "compiled" ladder
  return 0

end Mettapedia.Validation.Lean.PreludeRunMain

public def main (args : List String) : IO UInt32 :=
  Mettapedia.Validation.Lean.PreludeRunMain.run args
