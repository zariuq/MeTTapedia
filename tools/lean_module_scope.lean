import Mettapedia.Languages.Lean.ModuleManifest.ImportPhase
import Mettapedia.Languages.Lean.ModuleManifest.LogicalClosure
import Mettapedia.Languages.Lean.ModuleManifest.PublicImportBasis
import Lean

/-! Compare import path analysis with Lean's effective imports. Input graphs
come from `lean_import_graph.lean`. The output records phase disagreements
between the path semantics and the installed loader. -/

open Lean
open Mettapedia.Languages.Lean.ModuleManifest

namespace LeanModuleScopeAnalysis

private def moduleName (printed : String) : IO Name := do
  if !printed.contains '«' then return printed.toName
  let (imports, _, messages) ← Elab.parseImports ("prelude\nimport " ++ printed) "<module name>"
  let [entry] := imports.toList | throw (IO.userError s!"invalid module name {printed}")
  if messages.hasErrors || entry.module.toString != printed then
    throw (IO.userError s!"invalid module name {printed}")
  return entry.module

private structure Edge where
  «module» : String
  order : Nat
  isExported : Bool
  isMeta : Bool
  importAll : Bool
  deriving FromJson

private def Edge.toImport (row : Edge) : IO Lean.Import := do
  let name ← moduleName row.«module»
  return {
    module := name
    isExported := row.isExported
    isMeta := row.isMeta
    importAll := row.importAll }

private structure Header where
  «name» : String
  moduleSystem : Bool
  importEdges : Array Edge
  deriving FromJson

private abbrev Graph := Std.HashMap Name (Array Lean.Import)
private abbrev Accesses := Std.HashMap Name ImportAccess
private abbrev Phases := Std.HashMap Name IRPhases
private abbrev Origins := Std.HashMap Name (Array Nat)

private def readGraph (path : String) : IO Graph := do
  let encoded ← IO.FS.readFile path
  let rows : Array Header ← IO.ofExcept (Json.parse encoded >>= fromJson?)
  let mut graph : Graph := {}
  for row in rows do
    if row.moduleSystem then
      let modName ← moduleName row.name
      if graph.contains modName then throw (IO.userError s!"duplicate module {modName}")
      unless row.importEdges.map (·.order) == Array.range row.importEdges.size do
        throw (IO.userError s!"unordered imports in {modName}")
      graph := graph.insert modName (← row.importEdges.mapM Edge.toImport)
  return graph

@[noinline] private def compareHeader (name : Name) (header : Array Lean.Import) :
    IO (Bool × CompactedRegion) := do
  let (compiled, region) ← readModuleData (← findOLean name)
  return (compiled.isModule && compiled.imports == header, region)

private def requireHeader (name : Name) (header : Array Lean.Import) : IO Unit := do
  let (same, region) ← compareHeader name header
  unsafe region.free
  unless same do throw (IO.userError s!"compiled import header differs for {name}")

/-- Retain a route whenever it adds logical access. Phase-separated access
still records the combined result of all paths for comparison with Lean. -/
private def propagate (graph : Graph) (root : Name) : Except String Accesses := do
  let mut seen : Accesses := {}
  let mut certificate : LogicalClosure.Certificate := {}
  let mut pending : List (Name × ImportScope × Bool × List Nat) :=
    [(root, LogicalClosure.rootScope, false, [])]
  while let (modName, scope, metaIR, reversePath) :: rest := pending do
    pending := rest
    let old := seen[modName]?.getD ImportAccess.missing
    let next := old.join (ImportAccess.ofPath scope metaIR)
    if next == old then continue
    seen := seen.insert modName next
    let some header := graph[modName]? | throw s!"missing modular header {modName}"
    if next.logical != old.logical then
      let prior := (certificate[modName]?.map (·.routes)).getD []
      certificate := certificate.insert modName ⟨next.logical, reversePath.reverse :: prior⟩
    for i in [:header.size] do
      let edge := header[i]!
      let child := scope.follow edge.isExported edge.importAll
      pending := (edge.module, child, requestsMetaIR metaIR child edge.isMeta, i :: reversePath) :: pending
  let headers : ExportSupport.Headers := fun name => graph[name]?.getD #[]
  unless LogicalClosure.check headers root certificate do
    throw s!"invalid logical import closure for {root}"
  return seen.erase root

/-- Recover one displayed path from an accepted column. The depth bounds
the number of parent links, including the direct occurrence. -/
private def explainPath (column : ExportSupport.Column) (root target : Name) : Option (List Nat) := do
  let row ← column[target]?
  let mut name := target
  let mut path := []
  for _ in [:row.depth] do
    let entry ← column[name]?
    path := entry.slot :: path
    if entry.parent == root then return path
    name := entry.parent
  none

/-- Build and check one predecessor table per direct occurrence. Retain the
positions for each provider and reconstruct the requested explanation. -/
private def publicOrigins (graph : Graph) (root : Name) (direct : Array Lean.Import)
    (explain : Option Name) : IO (Origins × Array (Nat × List Nat)) := do
  let header : ExportSupport.Headers := fun name => graph[name]?.getD #[]
  let mut checked : NameSet := ({} : NameSet).insert root
  let mut origins : Origins := {}
  let mut witnesses := #[]
  for i in [0:direct.size] do
    let first := direct[i]!
    if !first.isExported then continue
    let mut column : ExportSupport.Column := {}
    let mut pending : List (Name × ExportSupport.Predecessor) := [(first.module, ⟨root, i, 1⟩)]
    while let (name, entry) :: rest := pending do
      pending := rest
      if column.contains name then continue
      if name == root then throw (IO.userError s!"public import cycle through {root}")
      let some edges := graph[name]? | throw (IO.userError s!"missing modular header {name}")
      unless checked.contains name do
        requireHeader name edges
        checked := checked.insert name
      column := column.insert name entry
      for j in [0:edges.size] do
        let edge := edges[j]!
        if edge.isExported then
          pending := (edge.module, ⟨name, j, entry.depth + 1⟩) :: pending
    unless ExportSupport.checkColumn header root i column do
      throw (IO.userError s!"invalid re-export certificate in {root} at occurrence {i}")
    for (name, _) in column do
      origins := origins.insert name ((origins[name]?.getD #[]).push i)
    if let some target := explain then
      if column.contains target then
        let some path := explainPath column root target | throw (IO.userError "missing export path")
        unless path.head? == some i && ExportSupport.publicTarget header ExportSupport.allEnabled root path == some target do
          throw (IO.userError "invalid export path")
        witnesses := witnesses.push (i, path)
  return (origins, witnesses)

private def audit (accesses : Accesses) (imports : Array Lean.Import) : IO (Nat × Phases) := do
  let env ← importModules imports {} (level := .exported)
  let mut phases : Phases := {}
  let mut localModules := 0
  for item in env.header.modules do
    let predicted := (accesses[item.module]?.getD ImportAccess.missing).logical
    unless item.hasData == predicted.hasData && item.importAll == predicted.readsPrivate &&
        item.isExported == predicted.reexports do
      let actual := (item.hasData, item.importAll, item.isExported)
      throw (IO.userError s!"scope disagrees at {item.module}: {repr predicted} vs {repr actual}")
    phases := phases.insert item.module item.irPhases
    if item.hasData then localModules := localModules + 1
  for (modName, access) in accesses do
    if access.logical.hasData && !phases.contains modName then
      throw (IO.userError s!"expected declaration data for {modName}")
  return (localModules, phases)

private def pathPhases (accesses : Accesses) : Phases :=
  accesses.fold (fun phases name access =>
    match access.irPhases with
    | none => phases
    | some phase => phases.insert name phase) {}

private def phaseName : Option IRPhases → Json
  | none => .null
  | some .runtime => .str "runtime"
  | some .comptime => .str "comptime"
  | some .all => .str "all"

private def phaseChanges (before after : Phases) (fromLabel toLabel : String) : Json := Id.run do
  let mut changed : NameSet := {}
  for (name, phase) in before do
    if after[name]? != some phase then changed := changed.insert name
  for (name, _) in after do
    if !before.contains name then changed := changed.insert name
  return Json.arr <| changed.toArray.map fun name =>
    Json.mkObj [("module", toJson name.toString), (fromLabel, phaseName before[name]?),
      (toLabel, phaseName after[name]?)]

def check (path root : String) (hide : Option Nat) : IO Json := do
  let root ← moduleName root
  let graph ← readGraph path
  let some header := graph[root]? | throw (IO.userError s!"missing modular header {root}")
  requireHeader root header
  let scopes ← IO.ofExcept (propagate graph root)
  let (checked, phases) ← audit scopes header
  let exported := scopes.toList.filter (·.2.logical.reexports)
  let privateNames := scopes.toList.countP (·.2.logical.readsPrivate)
  let edit ← match hide with
    | none => pure Json.null
    | some i => do
      let some direct := header[i]? | throw (IO.userError s!"no import at position {i}")
      unless direct.isExported do throw (IO.userError "the chosen import is already nonpublic")
      let newHeader := header.set! i { direct with isExported := false }
      let after ← IO.ofExcept (propagate (graph.insert root newHeader) root)
      let (afterChecked, afterPhases) ← audit after newHeader
      unless checked == afterChecked && scopes.toList.all (fun (n, access) =>
          access.logical.localScope == (after[n]?.getD ImportAccess.missing).logical.localScope) do
        throw (IO.userError "making the direct import nonpublic changed local declaration access")
      let lost := exported.filter (fun (n, _) => !(after[n]?.getD ImportAccess.missing).logical.reexports)
      pure (Json.mkObj [("position", toJson i), ("provider", toJson direct.module.toString),
        ("localModules", toJson afterChecked), ("lostReexports", toJson lost.length),
        ("examples", toJson ((lost.map (·.1.toString)).mergeSort |>.take 8)),
        ("phaseDifferences", phaseChanges (pathPhases after) afterPhases "paths" "lean"),
        ("phaseChanges", phaseChanges phases afterPhases "before" "after")])
  return Json.mkObj [("module", toJson root.toString), ("localModules", toJson checked),
    ("reexported", toJson exported.length), ("privateData", toJson privateNames),
    ("phaseDifferences", phaseChanges (pathPhases scopes) phases "paths" "lean"), ("edit", edit)]

private structure BasisGroup where
  provider : String
  positions : Array Nat
  chosen : Nat
  deriving ToJson

/-- Each maximal direct provider needs one of its own occurrences. Prefer
one that is already fixed, then the earliest occurrence. -/
private def publicBasis (header : Array Lean.Import) (paths : Origins) (fixed : List Nat) :
    Except String (Array BasisGroup) := do
  for i in fixed do
    unless header[i]?.any (·.isExported) do throw s!"no public import at fixed position {i}"
  let mut groups := #[]
  for i in [:header.size] do
    let edge := header[i]!
    if !edge.isExported then continue
    let some positions := paths[edge.module]? | throw s!"missing public provider {edge.module}"
    if positions[0]? == some i && ExportSupport.onlyOwnOccurrences
        (fun j => (header[j]?.filter (·.isExported)).map (·.module)) edge.module positions.toList then
      groups := groups.push ⟨edge.module.toString, positions, (positions.find? fixed.contains).getD i⟩
  return groups

/-- Explain re-exports by their supporting direct import occurrences. If
requested, also ask Lean to load a counterfactual header with those public
flags cleared, without editing the source or any build artifact. -/
def origins (path root : String) (hide : List Nat) (explain : Option String := none)
    (fixedPublic : Option (List Nat) := none) : IO Json := do
  let root ← moduleName root
  let graph ← readGraph path
  let some header := graph[root]? | throw (IO.userError s!"missing modular header {root}")
  requireHeader root header
  let (paths, witnesses) ← publicOrigins graph root header (← explain.mapM moduleName)
  let groups ← fixedPublic.mapM (fun fixed => IO.ofExcept (publicBasis header paths fixed))
  let hide : List Nat := match groups with
    | none => hide
    | some basis => header.toList.zipIdx.filterMap fun (entry : Lean.Import × Nat) =>
        let (edge, i) := entry
        if edge.isExported && !(fixedPublic.getD []).contains i && !basis.any (·.chosen == i)
        then some i else none
  let before ← IO.ofExcept (propagate graph root)
  let (localModules, phases) ← audit before header
  unless paths.toList.all (fun (n, _) => (before[n]?.getD ImportAccess.missing).logical.reexports) &&
      before.toList.all (fun (n, a) => !a.logical.reexports || paths.contains n) do
    throw (IO.userError "public path providers disagree with Lean's re-exports")
  let lost := paths.toList.filterMap fun (name, witnesses) =>
    if witnesses.all hide.contains then some name.toString else none
  if groups.isSome && !lost.isEmpty then throw (IO.userError "the public basis lost a provider")
  let changes ← if hide.isEmpty then pure (Json.arr #[]) else do
    let mut edited := header
    for i in hide do
      let some edge := header[i]? | throw (IO.userError s!"no import at position {i}")
      unless edge.isExported do throw (IO.userError s!"import at position {i} is already nonpublic")
      edited := edited.set! i { edge with isExported := false }
    let after ← IO.ofExcept (propagate (graph.insert root edited) root)
    let (afterLocal, actual) ← audit after edited
    unless localModules == afterLocal && before.toList.all (fun (n, access) =>
        access.logical.localScope == (after[n]?.getD ImportAccess.missing).logical.localScope) do
      throw (IO.userError "the new header changed local declaration access")
    let observed := paths.toList.filterMap fun (name, _) =>
      if (after[name]?.getD ImportAccess.missing).logical.reexports then none else some name.toString
    unless lost.mergeSort == observed.mergeSort do
      throw (IO.userError "first occurrences predicted different lost re-exports from Lean")
    pure (phaseChanges phases actual "before" "after")
  let counts : Array (Nat × Nat) := paths.fold (fun result _ witnesses =>
    witnesses.foldl (fun counts position =>
      let (supported, exclusive) := counts[position]!
      counts.set! position (supported + 1, exclusive + (if witnesses.size == 1 then 1 else 0)))
      result) (Array.replicate header.size (0, 0))
  let positions := header.toList.zipIdx.filterMap fun (edge, i) =>
    if !edge.isExported then none else
      let (supported, exclusive) := counts[i]!
      some <| Json.mkObj [("position", toJson i), ("provider", toJson edge.module.toString),
        ("supported", toJson supported), ("exclusive", toJson exclusive)]
  let detail := explain.map fun printed =>
    Json.mkObj [("provider", toJson printed), ("paths", toJson witnesses)]
  let result := Json.mkObj [("module", toJson root.toString), ("localModules", toJson localModules),
    ("reexported", toJson paths.size),
    ("positions", toJson positions), ("hidden", toJson hide),
    ("lostReexports", toJson lost.length), ("lostExamples", toJson (lost.mergeSort.take 8)),
    ("phaseChanges", changes), ("explanation", toJson detail)]
  return match groups with
    | none => result
    | some basis => (result.setObjVal! "minimumPublicBasis" (toJson basis)).setObjVal!
        "fixedPublic" (toJson (fixedPublic.getD []))

end LeanModuleScopeAnalysis

private def importPositions (positions : List String) : IO (List Nat) :=
  positions.mapM fun position => do
    let some i := position.toNat? | throw (IO.userError "expected zero-based import positions")
    return i

def main : List String → IO Unit
  | "--public-basis" :: graph :: root :: fixed => do
    IO.println (← LeanModuleScopeAnalysis.origins graph root [] (fixedPublic := some (← importPositions fixed))).compress
  | "--origins" :: graph :: root :: positions => do
    IO.println (← LeanModuleScopeAnalysis.origins graph root (← importPositions positions)).compress
  | ["--why-export", graph, root, target] => do
    IO.println (← LeanModuleScopeAnalysis.origins graph root [] (some target)).compress
  | [graph, root] => do IO.println (← LeanModuleScopeAnalysis.check graph root none).compress
  | [graph, root, position] => do
    let some i := position.toNat? | throw (IO.userError "expected a zero-based import position")
    IO.println (← LeanModuleScopeAnalysis.check graph root (some i)).compress
  | _ => throw (IO.userError
      "expected GRAPH ROOT [IMPORT_POSITION], --origins GRAPH ROOT [POSITION...], --why-export GRAPH ROOT PROVIDER, or --public-basis GRAPH ROOT [FIXED_PUBLIC_POSITION...]")
