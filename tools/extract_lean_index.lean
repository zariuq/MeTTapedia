import Lean

/-!
Batch extractor for the local Lean 4 declaration and module index.

Reads compiled `.olean` / `.olean.server` / `.olean.private` artifact parts via
`readModuleDataParts` so that:
- `module`-system public theorems and unexposed public definitions retain their
  true `ConstantInfo` kinds, bodies, and private helper declarations from the
  private part while preserving the public-vs-private and `@[expose]` boundary
  from the exported part;
- exact source spans come from `Lean.declRangeExt`;
- true visibility, `protected`, `meta`, `class`, `structure`, `instance`,
  `abbrev`/reducibility, projection, and generated-auxiliary flags come from
  Lean's serialized environment extensions;
- exported transitive axioms come from `exportedAxiomsExt`, with an optional
  checked-environment `collectAxioms` pass for private or audited declarations.

Usage:
  lean --run extract_lean_index.lean --request <request.json> [--output <out.jsonl>]
-/

open Lean

set_option autoImplicit false

private structure ModuleSpec where
  name : String
  olean : String
  oleanServer : Option String := none
  oleanPrivate : Option String := none
  deriving FromJson

private structure ExtractRequest where
  modules : Array ModuleSpec
  checkAxioms : Option Bool := none
  importMap : Option String := none
  publicReductionTagsOnly : Option Bool := none
  publicUniversesOnly : Option Bool := none
  deriving FromJson

private def readJsonFile {α : Type} [FromJson α] (path : System.FilePath) : IO α := do
  let text ← IO.FS.readFile path
  match Json.parse text >>= fromJson? with
  | .ok value => pure value
  | .error err => throw (IO.userError s!"failed to parse {path}: {err}")

private def kernelKindOf (ci : ConstantInfo) : String :=
  match ci with
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "induct"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"

private def peelForalls : Expr → Nat → (Nat × Expr)
  | .forallE _ _ body _, acc => peelForalls body (acc + 1)
  | .mdata _ inner, acc => peelForalls inner acc
  | e, acc => (acc, e)

private def headConstOf (e : Expr) : String :=
  match e.consumeMData.getAppFn.consumeMData with
  | .const n _ => n.toString
  | .sort _ => "Sort"
  | .bvar _ => "#bvar"
  | .proj s _ _ => s.toString
  | .lit (.natVal _) => "Nat.lit"
  | .lit (.strVal _) => "String.lit"
  | _ => ""

private def fmtBinder (bi : BinderInfo) (name : Name) (dom : String) : String :=
  let n := if name.isAnonymous then "_" else name.toString
  match bi with
  | .default => s!"({n} : {dom})"
  | .implicit => s!"\{{n} : {dom}}"
  | .strictImplicit => s!"⦃{n} : {dom}⦄"
  | .instImplicit => s!"[{dom}]"

private partial def renderExpr (depth : Nat) (e : Expr) : String :=
  if depth == 0 then
    "…"
  else
    match e.consumeMData with
    | .bvar i => s!"#{i}"
    | .fvar id => id.name.toString
    | .mvar id => s!"?{id.name}"
    | .sort .zero => "Prop"
    | .sort (.succ .zero) => "Type"
    | .sort u => s!"Sort {u}"
    | .const n _ => n.toString
    | .lit (.natVal n) => toString n
    | .lit (.strVal s) => reprStr s
    | .proj s i inner => s!"{renderExpr (depth - 1) inner}.{s}.{i}"
    | .lam n d b bi =>
      s!"fun {fmtBinder bi n (renderExpr (depth - 1) d)} => {renderExpr (depth - 1) b}"
    | .letE n t _ b _ =>
      s!"let {n} : {renderExpr (depth - 1) t} := …; {renderExpr (depth - 1) b}"
    | .forallE n d b bi =>
      if bi == .default && !b.hasLooseBVar 0 then
        s!"{renderExpr (depth - 1) d} → {renderExpr (depth - 1) b}"
      else
        s!"∀ {fmtBinder bi n (renderExpr (depth - 1) d)}, {renderExpr (depth - 1) b}"
    | .mdata _ inner => renderExpr depth inner
    | .app _ _ =>
      let fn := e.getAppFn
      let args := e.getAppArgs
      let fnStr := renderExpr (depth - 1) fn
      let shown := (args.toList.take 4).map (renderExpr (depth - 1))
      let tail := if args.size > 4 then ["…"] else []
      "(" ++ " ".intercalate (fnStr :: shown ++ tail) ++ ")"

private def compactTypeSummary (e : Expr) : String :=
  let s := renderExpr 5 e
  if s.length > 260 then
    (s.take 257).toString ++ "..."
  else
    s

private def uniqSortedNames (ns : Array Name) : Array String :=
  let seen := ns.foldl (init := ({} : Std.HashSet String)) fun acc n =>
    acc.insert n.toString
  seen.toList.mergeSort (· < ·) |>.toArray

private def hasGeneratedSuffix (n : Name) : Bool :=
  match n with
  | .str _ s =>
      s.startsWith "_proof_" || s.startsWith "match_" || s.startsWith "eq_" ||
      s.startsWith "_sizeOf_" || s.startsWith "_flat_ctor" || s.startsWith "_sunfold" ||
      s.startsWith "_cstage" || s.startsWith "_unary" || s.startsWith "_mutual" ||
      s == "rec" || s == "recOn" || s == "casesOn" || s == "brecOn" ||
      s == "below" || s == "ibelow" || s == "binductionOn" ||
      s == "noConfusion" || s == "noConfusionType" ||
      s == "ctorIdx" || s == "toCtorIdx" || s == "elim" ||
      s == "sizeOf_spec" || s == "injEq" || s == "inj" || s == "confuse"
  | _ => false

private structure ExtMeta where
  declRanges : NameMap DeclarationRanges := {}
  protectedSet : NameSet := {}
  auxRecSet : NameSet := {}
  noConfusionSet : NameSet := {}
  classSet : NameSet := {}
  instanceSet : NameSet := {}
  structureSet : NameSet := {}
  projectionSet : NameSet := {}
  reducibleSet : NameSet := {}
  metaSet : NameSet := {}
  exportedAxioms : NameMap (Array Name) := {}

private unsafe def collectExtMeta (parts : Array (ModuleData × CompactedRegion)) : ExtMeta := Id.run do
  let mut em : ExtMeta := {}
  for (md, _) in parts do
    for (extName, vals) in md.entries do
      let en := extName.toString
      if en == "Lean.declRangeExt" then
        for v in vals do
          let (n, dr) : Name × DeclarationRanges := unsafeCast v
          em := { em with declRanges := em.declRanges.insert n dr }
      else if en == "Lean.protectedExt" then
        for v in vals do
          let n : Name := unsafeCast v
          em := { em with protectedSet := em.protectedSet.insert n }
      else if en == "Lean.auxRecExt" then
        for v in vals do
          let n : Name := unsafeCast v
          em := { em with auxRecSet := em.auxRecSet.insert n }
      else if en == "Lean.noConfusionExt" then
        for v in vals do
          let (n, _) : Name × NoConfusionInfo := unsafeCast v
          em := { em with noConfusionSet := em.noConfusionSet.insert n }
      else if en == "Lean.classExtension" then
        for v in vals do
          let ce : ClassEntry := unsafeCast v
          em := { em with classSet := em.classSet.insert ce.name }
      else if en == "Lean.Meta.instanceExtension" then
        for v in vals do
          let se : ScopedEnvExtension.Entry Meta.InstanceEntry := unsafeCast v
          match se with
          | .global e | .scoped _ e =>
            if let some gn := e.globalName? then
              em := { em with instanceSet := em.instanceSet.insert gn }
      else if en == "Lean.projectionFnInfoExt" then
        for v in vals do
          let (n, _) : Name × ProjectionFunctionInfo := unsafeCast v
          em := { em with projectionSet := em.projectionSet.insert n }
      else if en.endsWith ".structureExt" then
        for v in vals do
          let si : StructureInfo := unsafeCast v
          em := { em with structureSet := em.structureSet.insert si.structName }
      else if en == "reducibilityCore" then
        for v in vals do
          let (n, st) : Name × ReducibilityStatus := unsafeCast v
          if st == .reducible then
            em := { em with reducibleSet := em.reducibleSet.insert n }
      else if en.endsWith ".metaExt" || en.endsWith ".declMetaExt" then
        for v in vals do
          let n : Name := unsafeCast v
          em := { em with metaSet := em.metaSet.insert n }
      else if en.endsWith ".exportedAxiomsExt" then
        for v in vals do
          let (n, axs) : Name × Array Name := unsafeCast v
          em := { em with exportedAxioms := em.exportedAxioms.insert n axs }
  return em

private def declKindOf (em : ExtMeta) (ci : ConstantInfo) (isGenerated : Bool) : String :=
  let n := ci.name
  if em.classSet.contains n then "class"
  else if em.structureSet.contains n then "structure"
  else if em.instanceSet.contains n then "instance"
  else if em.projectionSet.contains n then "projection"
  else
    match ci with
    | .defnInfo _ =>
      if em.reducibleSet.contains n && !isGenerated then "abbrev" else "def"
    | _ => kernelKindOf ci

private def rangeToJson (r : DeclarationRange) : Json :=
  Json.arr #[Json.num r.pos.line, Json.num r.pos.column, Json.num r.endPos.line, Json.num r.endPos.column]

private def collectCheckedAxiomsForModule (env : Environment) (declNames : Array Name) :
    IO (NameMap (Array String)) := do
  let opts := maxRecDepth.set (maxHeartbeats.set {} 0) 65536
  let action : CoreM (NameMap (Array String)) := do
    let privateEnv := (← getEnv).setExporting false
    setEnv privateEnv
    let mut out : NameMap (Array String) := {}
    for n in declNames do
      if privateEnv.find? n |>.isSome then
        let axs ← collectAxioms n
        out := out.insert n (uniqSortedNames axs)
    return out
  action.toIO' { fileName := "<extract_lean_index>", fileMap := default, options := opts } { env }

private def modulePartPaths (spec : ModuleSpec) : IO (Array System.FilePath × Array String) := do
  let olean : System.FilePath := ⟨spec.olean⟩
  let serverCandidate : System.FilePath :=
    match spec.oleanServer with
    | some p => ⟨p⟩
    | none => ⟨spec.olean ++ ".server"⟩
  let privateCandidate : System.FilePath :=
    match spec.oleanPrivate with
    | some p => ⟨p⟩
    | none => ⟨spec.olean ++ ".private"⟩

  let mut partPaths : Array System.FilePath := #[olean]
  let mut partLabels : Array String := #["exported"]
  if ← serverCandidate.pathExists then
    partPaths := partPaths.push serverCandidate
    partLabels := partLabels.push "server"
  if ← privateCandidate.pathExists then
    partPaths := partPaths.push privateCandidate
    partLabels := partLabels.push "private"
  return (partPaths, partLabels)

@[noinline]
private unsafe def extractModuleInner (spec : ModuleSpec) (checkedEnv? : Option Environment) :
    IO (String × Array CompactedRegion) := do
  let (partPaths, partLabels) ← modulePartPaths spec
  let parts ← readModuleDataParts partPaths
  let some (part0, _) := parts[0]?
    | throw (IO.userError s!"no module data loaded from {spec.olean}")
  let isMod := part0.isModule

  -- Build maps from Part 0 (public boundary) and highest part (true kinds + private decls + bodies).
  let mut part0Map : NameMap ConstantInfo := {}
  for c in part0.constants do
    part0Map := part0Map.insert c.name c

  let mut fullMap : NameMap ConstantInfo := {}
  let mut declOrder : Array Name := #[]
  let mut seenOrder : NameSet := {}
  for (md, _) in parts do
    for c in md.constants do
      -- Later parts (server, private) override Part 0 stubs with true ConstantInfo.
      fullMap := fullMap.insert c.name c
      if !seenOrder.contains c.name then
        seenOrder := seenOrder.insert c.name
        declOrder := declOrder.push c.name

  -- Imports: use highest part's imports if present (includes private imports in module files),
  -- preserving exact order and public/meta/all flags.
  let importSource :=
    match parts.back? with
    | some (lastMd, _) => lastMd.imports
    | none => part0.imports
  let mut importNames : Array Json := #[]
  let mut importEdges : Array Json := #[]
  let mut impIdx : Nat := 0
  for imp in importSource do
    let modStr := imp.module.toString
    importNames := importNames.push (Json.str modStr)
    importEdges := importEdges.push <| Json.mkObj [
      ("module", Json.str modStr),
      ("order", Json.num impIdx),
      ("isExported", Json.bool imp.isExported),
      ("isMeta", Json.bool imp.isMeta),
      ("importAll", Json.bool imp.importAll)
    ]
    impIdx := impIdx + 1

  let em := collectExtMeta parts

  let checkedMap : NameMap (Array String) ←
    match checkedEnv? with
    | some env => collectCheckedAxiomsForModule env declOrder
    | none => pure {}

  let mut declRows : Array Json := #[]
  for n in declOrder do
    let some ci := fullMap.find? n | continue
    let part0Ci? := part0Map.find? n
    let inPublicOlean := part0Ci?.isSome
    let isPrivName := isPrivateName n
    let isPrivate := (isMod && !inPublicOlean) || isPrivName
    let isProtected := em.protectedSet.contains n
    let visibility :=
      if isPrivate then "private"
      else if isProtected then "protected"
      else "public"

    let isExposed :=
      if isPrivate then false
      else if !isMod then
        match ci with
        | .defnInfo _ => true
        | _ => false
      else
        match part0Ci? with
        | some (.defnInfo _) => true
        | _ => false

    let isMeta := em.metaSet.contains n
    let dr? := em.declRanges.find? n
    let hasDeclRange := dr?.isSome
    let userNameObj := if isPrivName then privateToUserName n else n
    let isGenerated :=
      em.auxRecSet.contains n ||
      em.noConfusionSet.contains n ||
      userNameObj.isInternalDetail ||
      userNameObj.isInternal ||
      (!hasDeclRange && hasGeneratedSuffix userNameObj)

    let kKind := kernelKindOf ci
    let dKind := declKindOf em ci isGenerated
    let userName := userNameObj.toString
    let (binderCount, body) := peelForalls ci.type 0
    let headConst := headConstOf body
    let typeSummary := compactTypeSummary ci.type
    let typeRefs := uniqSortedNames ci.type.getUsedConstants
    let valueRefs :=
      match ci.value? (allowOpaque := true) with
      | some v => uniqSortedNames v.getUsedConstants
      | none => #[]
    let exportedAxs? := em.exportedAxioms.find? n |>.map uniqSortedNames
    let checkedAxs? := checkedMap.find? n
    let isSorry :=
      typeRefs.contains "sorryAx" ||
      valueRefs.contains "sorryAx" ||
      (exportedAxs?.map (·.contains "sorryAx") |>.getD false) ||
      (checkedAxs?.map (·.contains "sorryAx") |>.getD false)

    let row := Json.mkObj [
      ("name", Json.str n.toString),
      ("userName", Json.str userName),
      ("kernelKind", Json.str kKind),
      ("declKind", Json.str dKind),
      ("visibility", Json.str visibility),
      ("inPublicOlean", Json.bool inPublicOlean),
      ("isExposed", Json.bool isExposed),
      ("isProtected", Json.bool isProtected),
      ("isPrivate", Json.bool isPrivate),
      ("isMeta", Json.bool isMeta),
      ("isGenerated", Json.bool isGenerated),
      ("isSorry", Json.bool isSorry),
      ("defeqTags", match checkedEnv? with
        | some env => Json.mkObj [("defeq", toJson (defeqAttr.hasTag env n)),
            ("backward_defeq", toJson (backwardDefeqAttr.hasTag env n))]
        | none => Json.null),
      ("levelParams", Json.arr (ci.levelParams.map (Json.str ∘ toString)).toArray),
      ("binderCount", Json.num binderCount),
      ("headConst", Json.str headConst),
      ("typeSummary", Json.str typeSummary),
      ("range", match dr? with | some dr => rangeToJson dr.range | none => Json.null),
      ("selectionRange", match dr? with | some dr => rangeToJson dr.selectionRange | none => Json.null),
      ("typeRefs", Json.arr (typeRefs.map Json.str)),
      ("valueRefs", Json.arr (valueRefs.map Json.str)),
      ("exportedAxioms", match exportedAxs? with | some a => Json.arr (a.map Json.str) | none => Json.null),
      ("checkedAxioms", match checkedAxs? with | some a => Json.arr (a.map Json.str) | none => Json.null)
    ]
    declRows := declRows.push row

  let line := (Json.mkObj [
    ("name", Json.str spec.name),
    ("moduleSystem", Json.bool isMod),
    ("partsLoaded", Json.arr (partLabels.map Json.str)),
    ("imports", Json.arr importNames),
    ("importEdges", Json.arr importEdges),
    ("decls", Json.arr declRows)
  ]).compress
  let regions := parts.map (·.2)
  return (line, regions)

private unsafe def extractModule (spec : ModuleSpec) (checkedEnv? : Option Environment) : IO String := do
  let (line, regions) ← extractModuleInner spec checkedEnv?
  -- All ModuleData references in extractModuleInner have been released; free compacted regions now.
  for r in regions do
    r.free
  return line

/-- Read selected public interface metadata without loading imported modules. -/
@[noinline] private unsafe def publicInterface (spec : ModuleSpec) (tags universes : Bool) :
    IO (String × CompactedRegion) := do
  let (md, region) ← readModuleData ⟨spec.olean⟩
  let publicName (n : Name) := !isPrivateName n && !n.isInternal
  let names := md.constNames.filter publicName |>.map (·.toString)
  let tagged (attr : TagAttribute) := Id.run do
    for (ext, rows) in md.entries do
      if ext == attr.ext.name then
        -- A TagAttribute's serialized entries have type Name.
        return rows.filterMap fun v =>
          let n : Name := unsafeCast v
          if publicName n then some n.toString else none
    return #[]
  let mut fields := [("name", toJson spec.name), ("moduleSystem", toJson md.isModule), ("publicNames", toJson names)]
  if tags then
    fields := ("defeq", toJson (tagged defeqAttr)) :: ("backward_defeq", toJson (tagged backwardDefeqAttr)) :: fields
  if universes then
    let params := md.constants.filterMap fun ci =>
      if publicName ci.name && !ci.levelParams.isEmpty then some (ci.name.toString, toJson (ci.levelParams.map Name.toString))
      else none
    fields := ("levelParams", Json.mkObj params.toList) :: fields
  return ((Json.mkObj fields).compress, region)

private def sameConstantInterface (first second : ConstantInfo) : Bool :=
  first.name == second.name && first.type == second.type && first.levelParams == second.levelParams

/-- Read one theorem through its public export and recover its true kernel kind. -/
private def artifactTheorem (spec : ModuleSpec) (parts : Array (ModuleData × CompactedRegion))
    (name : String) : IO TheoremVal := do
  let some publicPart := parts[0]?
    | throw (IO.userError s!"{spec.name} has no public artifact data")
  let some publicInfo := publicPart.1.constants.find? (fun ci => ci.name.toString == name)
    | throw (IO.userError s!"{spec.name} has no public declaration {name}")
  let mut fullInfo := publicInfo
  for (part, _) in parts do
    if let some info := part.constants.find? (fun ci => ci.name == publicInfo.name) then
      fullInfo := info
  let .thmInfo theoremValue := fullInfo
    | throw (IO.userError s!"{spec.name}.{name} has a different kernel kind")
  unless sameConstantInterface publicInfo fullInfo do
    throw (IO.userError s!"{spec.name}.{name} has different public and private interfaces")
  match publicInfo with
  | .thmInfo publicTheorem =>
    unless publicTheorem.all == theoremValue.all do
      throw (IO.userError s!"{spec.name}.{name} has a different public theorem group")
  | .axiomInfo exported =>
    unless !exported.isUnsafe && theoremValue.all == [exported.name] do
      throw (IO.userError s!"{spec.name}.{name} has an incompatible export stub")
  | _ => throw (IO.userError s!"{spec.name}.{name} is not a public theorem interface")
  return theoremValue

private structure SharedTheoremRequest where
  name : String
  providers : List ModuleSpec
  deriving FromJson

private def verifySharedTheorems (path : System.FilePath) : IO Unit := do
  let groups : List SharedTheoremRequest ← readJsonFile path
  let mut modules : Std.HashMap (List String) (Array (ModuleData × CompactedRegion)) := {}
  for group in groups do
    let _ :: _ :: _ := group.providers
      | throw (IO.userError "a shared theorem needs two artifact providers")
    let mut baseline : Option TheoremVal := none
    for spec in group.providers do
      let (parts, _) ← modulePartPaths spec
      let key := parts.toList.map (·.toString)
      let data ← match modules[key]? with
        | some data => pure data
        | none => do
          let data ← readModuleDataParts parts
          modules := modules.insert key data
          pure data
      let actual ← artifactTheorem spec data group.name
      if let some expected := baseline then
        unless sameConstantInterface (.thmInfo expected) (.thmInfo actual) && expected.all == actual.all do
          throw (IO.userError s!"different theorem interfaces for {group.name}")
      else
        baseline := some actual
  IO.println (Json.arr (groups.map (fun group => Json.str group.name)).toArray).compress

unsafe def main (args : List String) : IO Unit := do
  if let ["--shared-theorems", path] := args then
    return ← verifySharedTheorems ⟨path⟩
  let mut reqPath? : Option System.FilePath := none
  let mut outPath? : Option System.FilePath := none
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--request" :: p :: tail =>
      reqPath? := some ⟨p⟩
      rest := tail
    | "--output" :: p :: tail =>
      outPath? := some ⟨p⟩
      rest := tail
    | other :: _ =>
      throw (IO.userError s!"unknown argument: {other}")
    | [] => break

  let some reqPath := reqPath?
    | throw (IO.userError "usage: extract_lean_index.lean --request <request.json> [--output <out.jsonl>]")
  let req : ExtractRequest ← readJsonFile reqPath

  let checkedEnv? : Option Environment ←
    if req.checkAxioms.getD false then
      initSearchPath (← findSysroot)
      enableInitializersExecution
      let roots := req.modules.map fun m => ({ module := m.name.toName } : Import)
      match req.importMap with
      | some mapFile =>
        let mapping : NameMap ImportArtifacts ← readJsonFile ⟨mapFile⟩
        let env ← importModules roots {} (loadExts := true) (arts := mapping)
        pure (some env)
      | none =>
        let env ← importModules roots {} (loadExts := true)
        pure (some env)
    else
      pure none

  let outHandle? : Option IO.FS.Handle ←
    match outPath? with
    | some p => pure (some (← IO.FS.Handle.mk p .write))
    | none => pure none

  for spec in req.modules do
    let tags := req.publicReductionTagsOnly.getD false
    let universes := req.publicUniversesOnly.getD false
    let line ← if tags || universes then do
      let (line, region) ← publicInterface spec tags universes
      region.free
      pure line
    else extractModule spec checkedEnv?
    match outHandle? with
    | some h => h.putStrLn line
    | none => IO.println line
