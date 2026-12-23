import Lean

/-! Print the constants that compiled modules declare, for `check_missing_declarations.py`. The argument is a file
with one module name in each line. `MODULE name` starts a module, `NAME name` is one of its constants, and `ABSENT`
says that there is no object file. Only the module itself is read, not its imports. -/

open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  for line in ← IO.FS.lines args.head! do
    IO.println s!"MODULE {line}"
    let file ← findOLean line.toName
    if ← file.pathExists then
      let (data, _) ← readModuleData file
      for name in data.constNames do
        unless name.isInternal do IO.println s!"NAME {name}"
    else
      IO.println "ABSENT"
