import Lean

/-! Run from the Lean project after building `Mettapedia.GSLT.Tools.HostingCensus`.

    lake env lean --run ../../metta/gslt/tools/hosting_census.lean

Prints how each module of the library is hosted on the Transform step: by which theorem its run stops and finds every
answer, or at which questions the checks fail, or why the module is refused. The library is every module file in
`metta/gslt/module` and the authored languages in `artifacts`. Files and directories may be named instead.
-/
private def usage :=
  "hosting_census [--import-root DIRECTORY]... [FILE_OR_DIRECTORY]...\n" ++
  "  without files, every module of the library\n" ++
  "  --import-root DIRECTORY may be repeated; imports are looked for beside a file first"

/-- The library, from the Lean project. -/
private def library := ["../../metta/gslt/module", "artifacts/oslf-languages", "artifacts/upstream-authoring-20261008"]

private def options : List String → List String → Except String (List String × List String)
  | "--import-root" :: dir :: rest, roots => options rest (roots ++ [dir])
  | ["--import-root"], _ => .error "an import root needs a directory"
  | args, roots =>
    match args.find? (·.startsWith "--") with
    | some flag => .error s!"unknown option {flag}"
    | none => .ok (roots, args)

/-- The module files at a path: the file, or those in the directory and below. -/
private def modulesAt (path : System.FilePath) : IO (Array String) := do
  let path ← IO.FS.realPath path
  if ← path.isDir then
    let inside ← path.walkDir
    return (inside.filter fun p => p.extension == some "module").map (·.toString) |>.qsort (· < ·)
  return #[path.toString]

private def strings (items : List String) := "[" ++ String.intercalate ", " (items.map String.quote) ++ "]"

def main (arguments : List String) : IO UInt32 := do
  if arguments == ["--help"] then IO.println usage; return 0
  let (roots, named) ← match options arguments [] with
    | .ok parsed => pure parsed
    | .error msg => IO.eprintln s!"{msg}\n{usage}"; return 2
  let mut files := #[]
  for path in if named.isEmpty then library else named do files := files ++ (← modulesAt path)
  let mut search := []
  for root in if roots.isEmpty then library else roots do search := search ++ [(← IO.FS.realPath root).toString]
  let input := "import Mettapedia.GSLT.Tools.HostingCensus\n" ++
    "open scoped Mettapedia.GSLT.Tools.HostingCensus\nnamespace Census\n" ++
    s!"#hosting_census {strings files.toList}\n  using {strings search}\nend Census\n"
  Lean.initSearchPath (← Lean.findSysroot)
  unsafe Lean.enableInitializersExecution
  let checked ← Lean.Elab.runFrontend input {} "HostingCensus.lean" `HostingCensus
  return if checked.isSome then 0 else 1
