import Lean

/-! Run from the Lean project after building `Mettapedia.GSLT.Tools.TransformQuery`.

    lake env lean --run ../../metta/gslt/tools/query_transform.lean move ../../metta/gslt/examples/RetryProcess.module State '"Retry"' '"Arrived"' 64

Reads the module and its imports from disk for each invocation. A move tests a
single compiled move. Reach includes the empty path. A pending answer permits
a retry with larger budgets.
-/
private def usage :=
  "query_transform [OPTIONS] move FILE SORT FROM TO FUEL [SUPPLY ...]\n" ++
  "query_transform [OPTIONS] reach FILE SORT FROM TO FUEL DEPTH [SUPPLY ...]\n" ++
  "  --import-root DIRECTORY may be repeated\n  --static-inclusion or --positive-inclusion selects the interface policy\n" ++
  "  --constructor-supply includes the authored constructor labels before the supplied labels"

private structure Settings where
  roots : Array String := #[]
  policy : Option String := none
  constructorSupply : Bool := false

private def options (args : List String) (settings : Settings := {}) : Except String (Settings × List String) :=
  match args with
  | "--import-root" :: dir :: rest => options rest {settings with roots := settings.roots.push dir}
  | ["--import-root"] => .error "an import root needs a directory"
  | "--constructor-supply" :: rest => options rest {settings with constructorSupply := true}
  | flag :: rest =>
    if flag == "--static-inclusion" || flag == "--positive-inclusion" then
      if settings.policy.isSome then .error "select one theory application policy"
      else options rest {settings with policy := some (if flag == "--static-inclusion" then ".staticInclusion" else ".positiveInclusion")}
    else .ok (settings,args)
  | [] => .ok (settings,[])

private def strings (items : List String) := "[" ++ String.intercalate ", " (items.map String.quote) ++ "]"

def main (arguments : List String) : IO UInt32 := do
  if arguments == ["--help"] then IO.println usage; return 0
  let (settings, args) ← match options arguments with
    | .ok parsed => pure parsed
    | .error msg => IO.eprintln msg; return 2
  let mode :: file :: sort :: fromTerm :: toTerm :: fuelText :: rest := args
    | IO.eprintln usage; return 2
  let some fuel := fuelText.toNat? | IO.eprintln "fuel must be a natural number"; return 2
  let (depth, supply) ← match mode, rest with
    | "move", labels => pure ("none", labels)
    | "reach", n :: labels =>
      let some d := n.toNat? | IO.eprintln "depth must be a natural number"; return 2
      pure (s!"(some {d})", labels)
    | _, _ => IO.eprintln usage; return 2
  let path ← IO.FS.realPath file
  let search := if settings.roots.isEmpty then "" else " using " ++ strings settings.roots.toList
  let policy := settings.policy.getD ".nominal"
  let input := "import Mettapedia.GSLT.Tools.TransformQuery\n" ++
    "open scoped Mettapedia.GSLT.Tools.TransformQuery\n" ++
    s!"namespace TransformInput\n#module_tree {path.toString.quote} as Source{search}\n" ++
    "#eval show IO Unit from do\n" ++
    s!"  match Mettapedia.GSLT.Tools.TransformQuery.answer Source.library Source.module {policy} " ++
    s!"(module_endpoints% {sort.quote} {fromTerm.quote} {toTerm.quote}) {fuel} {depth} {strings supply} {settings.constructorSupply} with\n" ++
    "  | .ok .yes => IO.println \"yes\"\n  | .ok .no => IO.println \"no\"\n" ++
    "  | .ok .pending => IO.println \"pending\"\n  | .error msg => throw (IO.userError msg)\nend TransformInput\n"
  Lean.initSearchPath (← Lean.findSysroot)
  unsafe Lean.enableInitializersExecution
  let opts := ({} : Lean.Options).set `maxErrors (1 : Nat)
  let checked ← Lean.Elab.runFrontend input opts "TransformQuery.lean" `TransformQuery
  return if checked.isSome then 0 else 1
