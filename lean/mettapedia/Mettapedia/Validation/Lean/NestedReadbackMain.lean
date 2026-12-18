module

public import Mettapedia.Validation.Lean.NestedReadbackNative
public import Mettapedia.Languages.Lean.Spec.NestedChecks
public meta import Mettapedia.Validation.Lean.NestedReadbackNative
public meta import Mettapedia.Languages.Lean.Spec.NestedChecks

/-!
# Read back a batch of nested Lean exports

Pass one or more NDJSON files. The optional leading argument pair
`--native ROOT` enables independent comparison with the compiled rose-tree
modules under `ROOT`. Each file starts with its own empty environment.
Admission precedes exact metadata comparison. The latter can fail even
when the kernel has admitted the declaration.
-/

public meta section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.NestedReadback

open Mettapedia.Languages.Lean.Spec

def runFile (native : Option _root_.Lean.Environment) (path : System.FilePath) : IO Unit := do
  let i ← readFile path
  let p ← match Nested.check i.E i.eqL i.prior i.src with
    | .error e => throw <| IO.userError s!"expansion failed for {i.primaryName} ({repr e})"
    | .ok .out => throw <| IO.userError s!"out of fuel checking {i.primaryName}"
    | .ok .no => throw <| IO.userError s!"checker declined {i.primaryName}"
    | .ok (.ok p) => pure p
  let uses ← match checkSuffix i (Nested.restore p) with
    | .ok count => pure count
    | .error msg => throw <| IO.userError s!"{i.primaryName} passed admission, {msg}"
  if uses == 0 then
    throw <| IO.userError s!"no checked use of the recursor rules for {i.primaryName}"
  if let some env := native then Native.check env i
  IO.println s!"matched {i.primaryName} families {i.src.ntypes} copies {p.copies.length} \
    records {i.records.length} theorems {i.theorems.length} uses {uses} native {native.isSome}"

def run (args : List String) : IO UInt32 := do
  let (native, paths) ← match args with
    | "--native" :: root :: paths => do pure (some (← Native.environment root), paths)
    | _ => pure (none, args)
  if paths.isEmpty then
    IO.eprintln "expected [--native ROOT] EXPORT.ndjson ..."
    return 2
  for path in paths do runFile native path
  return 0

end Mettapedia.Validation.Lean.NestedReadback

public def main (args : List String) : IO UInt32 :=
  Mettapedia.Validation.Lean.NestedReadback.run args
