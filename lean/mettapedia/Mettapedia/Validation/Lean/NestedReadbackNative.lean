module

public import Lean
public import Mettapedia.Validation.Lean.NestedReadbackSuffix
public meta import Mettapedia.Validation.Lean.NestedReadbackSuffix
public meta import Mettapedia.Languages.Lean.Declarations.Reader
public meta import Mettapedia.Tools.Formats.Lean.KernelEnv

/-!
# Comparing a nested export with the elaborated Lean declarations

The native environment supplies an independent family inventory and field
levels. It is consulted only for comparison. The environment used to expand
the source comes from the earlier declarations in the export.
-/

public meta section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.NestedReadback.Native

open _root_.Lean
open Mettapedia.Languages.Lean
open Mettapedia.Tools.Formats.Lean

/-- Read the two validation modules built by the exporter. -/
def environment (root : System.FilePath) : IO Environment := do
  initSearchPath (← findSysroot)
  let saved ← searchPathRef.get
  try
    searchPathRef.set [root, (← findSysroot) / "lib" / "lean"]
    importModules #[{ module := `Mettapedia.Validation.Lean.NestedRose },
                    { module := `Mettapedia.Validation.Lean.NestedRoseControls }] {}
      (level := .private)
  finally
    searchPathRef.set saved

def record (ci : Spec.ConstInfo) : MetaM Unit := do
  let info ← getConstInfo ci.name
  let .ok native := KernelRead.readConst info
    | throwError "could not read native declaration {ci.name}"
  unless Spec.Check.ConstInfo.eqB ci native do
    throwError "native declaration differs for {ci.name}"

def inventory (i : Input) : MetaM Unit := do
  let input ← KernelEnv.blockInput i.primaryName
  unless input.levelParams == i.block.headType.levelParams && input.numParams == i.src.nparams &&
      input.numNested == i.block.headType.numNested && !input.isUnsafe &&
      input.types.map (·.name) == i.src.typeNames do
    throwError "native block differs for {i.primaryName}"
  let .ok src := KernelRead.readInduct input.levelParams input.numParams input.types input.levels
    | throwError "could not recover native telescopes for {i.primaryName}"
  for t in i.src.types, actual in src.types do
    let .ok reading ← Declarations.readFamilyShape t.name
      | throwError "could not read the authored family {t.name}"
    let family := reading.family
    unless family.name == t.name.toString && family.parameters.length == i.src.nparams &&
        family.indices.length == t.indices.length &&
        family.constructors.map (fun c => (c.name, c.fields.length)) ==
          t.ctors.map (fun c => (c.name.toString, c.fields.length)) do
      throwError "native family shape differs for {t.name}"
    for c in t.ctors, original in actual.ctors do
      unless c.name == original.name &&
          c.fields.map (·.level) == original.fields.map (·.level) do
        throwError "native field levels differ for {c.name}"
  for prior in i.prior do
    (Spec.Block.blockInfos prior false).forM record
  i.records.forM record
  for item in i.remaining do
    match item with
    | .induct b => (exported b).forM record
    | .thm t => (theoremDecl t).infos.forM record
    | _ => throwError "unsupported native comparison for {item.name}"

def check (env : Environment) (i : Input) : IO Unit := do
  let ctx : Core.Context := { fileName := "NestedReadback", fileMap := default }
  discard <| ((inventory i).run' {} {}).toIO ctx { env }

end Mettapedia.Validation.Lean.NestedReadback.Native
