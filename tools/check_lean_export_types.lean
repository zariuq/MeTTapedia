import Lean

/-! Compare public constant types using Lean's definitional equality.
Run with `lean --run` in the package environment, supplying the module
name and the previous compiled module. Pass `--values` to compare the bodies
of public definitions as well. The comparison resolves constants in the
current environment. Use matching dependency versions and `--exact-private`
when local private definitions can differ. This expands their bodies from
each variant's own compiled artifacts before comparing. Retained local
inductives, constructors, and recursors require exact kernel declarations
and exact local dependencies. Pass `--baseline-imports`
when an import has been removed. The type and value comparison can use the
older dependencies once export visibility has been checked through the
current module alone. Use `--omit-proof-matchers` for the theorem
interface. This leaves out only registered matchers under theorem names
that are unreachable from the published types and executable bodies.
Pass `--binders` to also compare the names and explicitness of the callable
arguments after reducing transparent aliases. `--same-import-artifacts` enables
structural comparison when both inputs have independently recorded identical
resolved imports. It uses the same export policy and falls back to definitional
comparison when exact comparison is inconclusive.
With `--exact-private --local-exports`, require each export to be declared
by the candidate module. An equation theorem can also be generated on
demand from one of that module's definitions. This mode uses the candidate
imports for visibility. Prepend `--baseline-import-map FILE` after the
candidate map to also check equations generated from inherited definitions.
The defining module must agree in the two import closures.

An inherited statement can still mention a dependency's old private definition.
With both import maps, `--private-scope=MODULE` checks that dependency's public
exports independently, then expands private definitions from the corresponding
artifact on each side. The module must belong to both import closures.

A split can move a generated declaration into an imported module without
changing its name. With `--exact-private`, `--relocated-private-scope=MODULE`
allows the comparison to read its declarations when validating a relocated
local dependency. The module must belong to the candidate's actual import closure.
Private inductive families in the baseline can move to these modules with their
original user names. Each moved kernel declaration and its dependencies are
checked under the resulting name substitution.

For a modular candidate, `--exported-imports` checks the local exports in
the public import environment. The comparison still reads local private
declarations from both artifacts to compare the exported types and values.

`--batch MANIFEST` reads a JSON array with `module` and `baseline` strings.
It compares types and bodies with exact private scopes and omits isolated
proof matchers. Each module must retain its original import flags and
declare its exports in its own compiled artifact. The batch then loads
the shared imports once. Set `sameImports` on an entry when the two builds
record the same resolved import artifacts. Identical reachable declarations
can then be checked before the remaining entries load their imports.
With `--isolate`, entries that need separate visibility checks run in their
own import environments after the shared checks.

`--all-findings` emits one JSON diagnostic per unsuccessful declaration check.
It records a resource limit separately and continues with subsequent declarations.
The audit returns failure if any declaration check is unsuccessful.

Prepend `--import-map FILE` to use Lean's module-to-artifact mapping instead
of materializing a separate directory for the candidate imports. -/

open Lean Meta

private def isExportedName (name : Name) : Bool :=
  !name.isInternal && !isPrivateName name

private def requireExport (name : Name) : MetaM ConstantInfo := do
  unless (← getEnv).contains name do
    withCurrHeartbeats (executeReservedNameAction name)
  let some declaration := (← getEnv).find? name | throwError "Missing export {name}"
  return declaration

/-- Kernel data that stays behind a local name must retain its exact declaration,
including constructor order and the reduction rules of any recursor used. -/
private def sameLocalDeclaration (before after : ConstantInfo) : Bool :=
  match before, after with
  | .inductInfo a, .inductInfo b =>
      a.toConstantVal == b.toConstantVal && a.numParams == b.numParams &&
      a.numIndices == b.numIndices && a.all == b.all && a.ctors == b.ctors &&
      a.numNested == b.numNested && a.isRec == b.isRec && a.isUnsafe == b.isUnsafe &&
      a.isReflexive == b.isReflexive
  | .ctorInfo a, .ctorInfo b => a == b
  | .recInfo a, .recInfo b => a == b
  | .defnInfo a, .defnInfo b => a == b
  | .thmInfo a, .thmInfo b => a == b
  | .opaqueInfo a, .opaqueInfo b => a == b
  | _, _ => false

private def localReferences (info : ConstantInfo) (followProofs := true) : BaseIO (Array Name) := do
  let mut expressions := #[info.type]
  unless !followProofs && (info matches .thmInfo _) do
    if let some body := info.value? (allowOpaque := true) then
      expressions := expressions.push body
  let mut names := #[]
  match info with
  | .inductInfo value => names := (value.all ++ value.ctors).toArray
  | .ctorInfo value => names := #[value.induct]
  | .recInfo value =>
      names := (value.all ++ value.rules.map (·.ctor)).toArray
      expressions := expressions ++ (value.rules.map (·.rhs)).toArray
  | _ => pure ()
  let references ← IO.mkRef names
  for value in expressions do
    value.forEach fun term => do
      match term with
      | .const name _ | .proj name _ _ => references.modify (·.push name)
      | _ => pure ()
  references.get

private def relocatedInductiveNames (original current : NameMap ConstantInfo)
    (owner : Name) (providers : List Name) : IO (NameMap Name) := do
  let mut names : NameMap Name := {}
  for (name, info) in original do
    unless info matches .inductInfo _ | .ctorInfo _ | .recInfo _ do continue
    if current.contains name then continue
    let some userName := privateToUserName? name | continue
    if name != mkPrivateNameCore owner userName then continue
    let candidates := providers.filterMap fun provider =>
      let candidate := mkPrivateNameCore provider userName
      if current.contains candidate then some candidate else none
    match candidates with
    | [] => pure ()
    | [candidate] => names := names.insert name candidate
    | _ => throw (IO.userError s!"Ambiguous private relocation of {name}: {candidates}")
  return names

private def transportedName (names : NameMap Name) (name : Name) : Name :=
  (names.find? name).getD name

private def transportExpr (names : NameMap Name) (value : Expr) : CoreM Expr :=
  if names.isEmpty then pure value else
    Core.transform value (post := fun
      | term@(.const name levels) =>
        return .done ((names.find? name).map (fun n => .const n levels) |>.getD term)
      | term@(.proj name index body) =>
        return .done ((names.find? name).map (fun n => .proj n index body) |>.getD term)
      | term => return .done term)

private def transportDeclaration (names : NameMap Name) (info : ConstantInfo) :
    CoreM ConstantInfo := do
  if names.isEmpty then return info
  let rename := transportedName names
  let transform := transportExpr names
  let base : ConstantVal := {
    info.toConstantVal with
    name := rename info.name
    type := ← transform info.type }
  match info with
  | .inductInfo v =>
    return .inductInfo {
      v with
      toConstantVal := base
      all := v.all.map rename
      ctors := v.ctors.map rename }
  | .ctorInfo v => return .ctorInfo { v with toConstantVal := base, induct := rename v.induct }
  | .recInfo v =>
    let rules ← v.rules.mapM fun rule => do
      return { rule with ctor := rename rule.ctor, rhs := ← transform rule.rhs }
    return .recInfo { v with toConstantVal := base, all := v.all.map rename, rules }
  | .defnInfo v =>
    return .defnInfo {
      v with
      toConstantVal := base
      all := v.all.map rename
      value := ← transform v.value }
  | .thmInfo v =>
    return .thmInfo {
      v with
      toConstantVal := base
      all := v.all.map rename
      value := ← transform v.value }
  | .opaqueInfo v =>
    return .opaqueInfo {
      v with
      toConstantVal := base
      all := v.all.map rename
      value := ← transform v.value }
  | _ => return info

private def verifyStableLocal (original current : NameMap ConstantInfo) (verified : IO.Ref NameSet)
    (renamed : NameMap Name) (root : Name) : MetaM Unit := do
  let mut seen ← verified.get
  let mut pending := [root]
  while let name :: rest := pending do
    pending := rest
    if seen.contains name then continue
    let some before := original.find? name | continue
    let found := transportedName renamed name
    let some after := current.find? found | throwError "Missing local dependency {name} of {root}"
    let transported ← transportDeclaration renamed before
    unless sameLocalDeclaration transported after && transported.type.equal after.type do
      throwError "Changed local dependency {name} of {root}"
    seen := seen.insert name
    pending := (← localReferences before).toList ++ pending
  verified.set seen

/-- Expand local definitions and validate any baseline data left behind a private name.
Imported names refer to the shared dependency environment. -/
private def expandLocalPrivates (locals : NameMap ConstantInfo) (retain : Name → MetaM Unit)
    (value : Expr) : MetaM Expr :=
  Core.transform value (pre := fun term => do
    if let .proj structureName _ _ := term then
      if !isExportedName structureName && (locals.find? structureName).isSome then
        retain structureName
    let .const name levels := term | return .continue
    if isExportedName name then
      return .continue
    let some definition := locals.find? name | return .continue
    match definition with
    | .defnInfo info => return .visit (info.value.instantiateLevelParams info.levelParams levels)
    | .thmInfo info => return .visit (info.value.instantiateLevelParams info.levelParams levels)
    | _ =>
        retain name
        return .continue)

/-- Only Lean's recorded theorem matchers are eligible for omission. A
matcher read by an exported type or executable body remains in the check. -/
private unsafe def isolatedProofMatchers (baseline : ModuleData)
    (locals : NameMap ConstantInfo) : BaseIO NameSet := do
  let mut candidates : NameSet := {}
  for (extension, entries) in baseline.entries do
    if extension == Lean.Meta.Match.Extension.extension.name then
      for raw in entries do
        let entry : Lean.Meta.Match.Extension.Entry := unsafeCast raw
        if isExportedName entry.name then
          if let some (.thmInfo _) := locals.find? entry.name.getPrefix then
            candidates := candidates.insert entry.name
  if candidates.isEmpty then return {}
  let mut pending := baseline.constNames.toList.filter fun name =>
    isExportedName name && !candidates.contains name
  let mut visible : NameSet := {}
  while let name :: rest := pending do
    pending := rest
    if visible.contains name then continue
    let some info := locals.find? name | continue
    visible := visible.insert name
    pending := (← localReferences info (followProofs := false)).toList ++ pending
  return candidates.foldl (fun absent name =>
    if visible.contains name then absent else absent.insert name) {}

/-- Argument labels exposed by the elaborator, with the scope identity of
generated labels removed. A generated label and an ordinary label are distinct. -/
private def binderSurface (type : Expr) : MetaM (Array (Name × BinderInfo × Bool)) :=
  withReducible <| forallTelescopeReducing type fun arguments _ =>
    arguments.mapM fun argument => do
      let parameter ← argument.fvarId!.getDecl
      let name := parameter.userName
      return (name.eraseMacroScopes, parameter.binderInfo, name.hasMacroScopes)

/-- Compare the former module's public declaration types in the current environment. -/
private def checkExports (exports : Array ConstantInfo) (checkValues checkBinders : Bool)
    (scopes : Option (NameMap ConstantInfo × NameMap ConstantInfo))
    (renamed : NameMap Name := {}) : MetaM (Nat × Nat) := do
  let verified ← IO.mkRef ({} : NameSet)
  let expand (isBaseline : Bool) (value : Expr) : MetaM Expr :=
    match scopes with
    | none => pure value
    | some (original, current) =>
        if isBaseline then do
          let expanded ← expandLocalPrivates original (verifyStableLocal original current verified renamed) value
          transportExpr renamed expanded
        else
          expandLocalPrivates current (fun _ => pure ()) value
  let originalScope := scopes.map Prod.fst
  let currentScope := scopes.map Prod.snd
  let mut definitions : Nat := 0
  let currentExports ← exports.mapM fun declaration => requireExport declaration.name
  for (declaration, current) in exports.zip currentExports do
    let name := declaration.name
    unless declaration.levelParams.length == current.levelParams.length do
      throwError "Changed universe parameter count of {name}"
    -- Explicit universe arguments apply by position. Compare both signatures
    -- at the same sequence of abstract levels, allowing alpha renaming.
    let levels := declaration.levelParams.map Level.param
    let previousType ← expand true declaration.type
    let currentType ← expand false (current.type.instantiateLevelParams current.levelParams levels)
    -- Structural equality includes binder names and annotations. Identical
    -- types have the same reduced telescope in this shared environment.
    unless previousType.equal currentType do
      unless ← withCurrHeartbeats (withTransparency .reducible
          (isDefEq previousType currentType)) do
        -- The conservative meta check can leave ordinary definitions folded.
        let equality ← withCurrHeartbeats do
          let env ← getEnv
          pure (Kernel.isDefEq env {} previousType currentType)
        match equality with
        | .ok true => pure ()
        | .ok false => throwError "Changed type of {name}"
        | .error err => throwError "Kernel could not compare type of {name}\n{err.toMessageData (← getOptions)}"
      if checkBinders then
        let before ← withCurrHeartbeats (binderSurface previousType)
        let after ← withCurrHeartbeats (binderSurface currentType)
        unless before == after do
          throwError "Changed argument interface of {name}\nbefore: {repr before}\nafter: {repr after}"
    if checkValues then
      match (originalScope.bind (·.find? name)).getD declaration with
      | .defnInfo previous =>
          let .defnInfo next := (currentScope.bind (·.find? name)).getD current
            | throwError "Changed declaration kind of {name}"
          let body ← expand false (next.value.instantiateLevelParams next.levelParams
            (previous.levelParams.map Level.param))
          let previousBody ← expand true previous.value
          if previousBody != body then
            let equality ← withCurrHeartbeats do
              let env ← getEnv
              pure (Kernel.isDefEq env {} previousBody body)
            match equality with
            | .ok true => pure ()
            | .ok false => throwError "Changed definition {name}"
            | .error err =>
              throwError "Kernel could not compare definition {name}\n{err.toMessageData (← getOptions)}"
          definitions := definitions + 1
      | _ => pure ()
  return (exports.size, definitions)

private def readLocalScope (path : System.FilePath) (mainPart : ModuleData)
    (initial : NameMap ConstantInfo := {}) (privateOnly := false) :
    IO (NameMap ConstantInfo) := do
  let parts ← if mainPart.isModule then
    readModuleDataParts #[path, OLeanLevel.server.adjustFileName path,
      OLeanLevel.private.adjustFileName path]
  else
    pure #[]
  let mut locals := initial
  for declaration in mainPart.constants do
    if !privateOnly || !isExportedName declaration.name then
      locals := locals.insert declaration.name declaration
  for (part, _) in parts do
    for declaration in part.constants do
      if !privateOnly || !isExportedName declaration.name then
        locals := locals.insert declaration.name declaration
  return locals

/-- Keep theorem types, constructor data, and the bodies of reachable definitions.
Each side was independently kernel-checked against the same imported artifacts. -/
private def sameDeclaration (before after : ConstantInfo) : Bool :=
  before.name == after.name && before.levelParams == after.levelParams &&
    before.type.equal after.type &&
    match before, after with
    | .thmInfo old, .thmInfo new => old.all == new.all
    | .defnInfo old, .defnInfo new => old == new && old.value.equal new.value
    | .opaqueInfo old, .opaqueInfo new => old == new && old.value.equal new.value
    | .recInfo old, .recInfo new => old == new &&
        (old.rules.zip new.rules).all (fun (a,b) => a.rhs.equal b.rhs)
    | _, _ => sameLocalDeclaration before after

private def exportedSurface (baseline candidate : ModuleData)
    (old new : NameMap ConstantInfo) (omitted : NameSet) : IO (Except String (Nat × Nat)) := do
  unless baseline.isModule == candidate.isModule && baseline.imports == candidate.imports do
    return .error "changed header"
  let exports := baseline.constants.filter fun declaration =>
    isExportedName declaration.name && !omitted.contains declaration.name
  let visible := candidate.constNames.foldl (fun (names : NameSet) name => names.insert name) {}
  for item in exports do
    if !visible.contains item.name then return .error s!"missing export {item.name}"
  let mut pending := exports.map (·.name)
  let mut seen : NameSet := {}
  while let some name := pending.back? do
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    match old.find? name, new.find? name with
    | none, none => pure () -- Imports are fixed for this comparison.
    | some a, some b =>
        unless sameDeclaration a b do
          return .error s!"changed declaration {name}"
        pending := pending ++ (← localReferences a (followProofs := false))
    | _, _ => return .error s!"changed owner of {name}"
  let definitions := exports.countP fun entry =>
    (old.find? entry.name).any fun declaration => declaration matches .defnInfo _
  return .ok (exports.size, definitions)

private def auditOLean (artifacts : NameMap ImportArtifacts) (name : Name) : IO System.FilePath :=
  match artifacts.find? name with
  | none => findOLean name
  | some parts => match parts.olean? with
    | some path => pure path
    | none => throw (IO.userError s!"missing mapped olean for {name}")

private unsafe def withAuditImports {α : Type} (artifacts : NameMap ImportArtifacts)
    (imports : Array Import) (read : Environment → IO α)
    (level := OLeanLevel.private) : IO α := do
  let env ← importModules imports {} (level := level) (arts := artifacts)
  try read env finally env.freeRegions

private def declaredNames (data : ModuleData) : NameSet :=
  data.constNames.foldl (fun (names : NameSet) name => names.insert name) {}

private def localExportEquations (exports : Array ConstantInfo) (candidate : NameSet) :
    IO (Array Name) := do
  let mut equations := #[]
  for declaration in exports do
    let name := declaration.name
    if candidate.contains name then continue
    let .str _ suffix := name
      | throw (IO.userError s!"Missing local export {name}")
    unless (declaration matches .thmInfo _) && isEqnLikeSuffix suffix do
      throw (IO.userError s!"Missing local export {name}")
    equations := equations.push name
  return equations

private def definingModule (env : Environment) (name : Name) : Option Name := do
  let index ← env.getModuleIdxFor? name
  env.allImportedModuleNames[index.toNat]?

private unsafe def inheritedEquations (baseline : ModuleData) (candidate : NameSet)
    (equations : Array Name) (original : Option (NameMap ImportArtifacts)) : IO (NameMap String) := do
  let declared := declaredNames baseline
  let mut inherited := #[]
  for name in equations do
    if declared.contains name.getPrefix then
      unless candidate.contains name.getPrefix do
        throw (IO.userError s!"Missing local export {name}")
    else
      inherited := inherited.push name
  if inherited.isEmpty then return {}
  let some artifacts := original
    | throw (IO.userError s!"Requires original imports to check inherited equation {inherited[0]!}")
  withAuditImports artifacts baseline.imports fun env => do
    let mut owners : NameMap String := {}
    for name in inherited do
      let some owner := definingModule env name.getPrefix
        | throw (IO.userError s!"No original defining module for equation {name}")
      -- Keep only the name's spelling after releasing the imported regions.
      owners := owners.insert name (String.ofList owner.toString.toList)
    return owners

/-- Check ownership before any lookup can materialize a sibling equation theorem. -/
private def verifyLocalEquations (equations : Array Name) (inherited : NameMap String) : MetaM Unit := do
  let initial ← getEnv
  for name in equations do
    let some (owner, suffix) := declFromEqLikeName initial name
      | throwError "Missing local export {name}"
    if owner != name.getPrefix || name != mkEqLikeNameFor initial owner suffix then
      throwError "Missing local export {name}"
    match inherited.find? name with
    | none =>
        if initial.contains name then throwError "Missing local export {name}"
    | some expected =>
        unless (definingModule initial owner).map (·.toString) == some expected do
          throwError "Changed defining module of equation {name}"
  for name in equations do
    let .thmInfo _ ← requireExport name | throwError "Expected equation theorem {name}"

private unsafe def compareOne (artifacts : NameMap ImportArtifacts)
    (original : Option (NameMap ImportArtifacts)) (arguments : List String)
    (checkedScopes : List Name := []) : IO Unit := do
  let usage := "Usage: CheckLeanExportTypes MODULE BASELINE_OLEAN [--values] [--exact-private] [--baseline-imports] [--omit-proof-matchers] [--binders] [--same-import-artifacts] [--local-exports] [--exported-imports] [--all-findings] [--only=NAME] [--relocated-private-scope=MODULE]"
  let moduleName :: baselinePath :: flags := arguments | throw (IO.userError usage)
  let relocatedPrefix := "--relocated-private-scope="
  let (relocatedFlags, flags) := flags.partition (·.startsWith relocatedPrefix)
  let relocated := (relocatedFlags.map fun flag => (flag.drop relocatedPrefix.length).toString).eraseDups
  if relocated.contains "" || (!relocated.isEmpty && !flags.contains "--exact-private") then
    throw (IO.userError "--relocated-private-scope requires a module name and --exact-private")
  unless flags.all (fun flag => flag == "--values" || flag == "--exact-private" ||
      flag == "--baseline-imports" || flag == "--omit-proof-matchers" || flag == "--binders" ||
      flag == "--same-import-artifacts" || flag == "--local-exports" || flag == "--all-findings" ||
      flag == "--exported-imports" || flag.startsWith "--only=") do
    throw (IO.userError usage)
  let selected := (flags.filterMap fun f => if f.startsWith "--only=" then
    some (f.drop 7).toString else none).eraseDups
  if selected.contains "" then throw (IO.userError "expected a declaration name after --only=")
  let checkValues := flags.contains "--values"
  let checkBinders := flags.contains "--binders"
  let includeBaseline := flags.contains "--baseline-imports"
  let checkLocalExports := flags.contains "--local-exports"
  let importLevel := if flags.contains "--exported-imports" then OLeanLevel.exported else .private
  if checkLocalExports && (includeBaseline || !flags.contains "--exact-private") then
    throw (IO.userError "--local-exports requires --exact-private with candidate imports alone")
  if importLevel == .exported && !checkLocalExports then
    throw (IO.userError "--exported-imports requires --local-exports")
  if original.isSome && !checkLocalExports && checkedScopes.isEmpty then
    throw (IO.userError "--baseline-import-map requires --local-exports or --private-scope")
  initSearchPath (← findSysroot)
  let (baseline, _) ← readModuleData baselinePath
  let readCheckedScopes (mapping : NameMap ImportArtifacts) (extra : List String := []) :
      IO (NameMap ConstantInfo) := do
    let mut scope := {}
    for module in (checkedScopes ++ extra.map String.toName).eraseDups do
      let file ← auditOLean mapping module
      let (data, _) ← readModuleData file
      scope ← readLocalScope file data scope (privateOnly := !extra.contains module.toString)
    return scope
  let baselineScope ← if flags.contains "--exact-private" || flags.contains "--omit-proof-matchers" then
    readLocalScope baselinePath baseline (← readCheckedScopes (original.getD {}))
  else pure {}
  let omitted ← if selected.isEmpty && flags.contains "--omit-proof-matchers" then
    isolatedProofMatchers baseline baselineScope
  else pure {}
  let candidate ← if flags.contains "--exact-private" then do
    let path ← auditOLean artifacts moduleName.toName
    let (data, _) ← readModuleData path
    if importLevel == .exported && !data.isModule then
      throw (IO.userError "--exported-imports requires a modular candidate")
    let locals ← readLocalScope path data (← readCheckedScopes artifacts relocated)
    pure (some (data, locals))
  else pure none
  let scopes := candidate.map fun (_, locals) => (baselineScope, locals)
  let renamed ← if relocated.isEmpty then pure {} else
    let some (_, locals) := candidate | throw (IO.userError "missing candidate module data")
    relocatedInductiveNames baselineScope locals moduleName.toName (relocated.map String.toName)
  if selected.isEmpty && checkedScopes.isEmpty && relocated.isEmpty && checkValues &&
      flags.contains "--same-import-artifacts" && !includeBaseline then
    if let some (data, locals) := candidate then
      if let .ok (count, values) ← exportedSurface baseline data baselineScope locals omitted then
        IO.println s!"{moduleName}: {count} existing exported types agree"
        IO.println s!"{moduleName}: {values} existing definition bodies agree"
        unless omitted.isEmpty do
          IO.println s!"{moduleName}: {omitted.toList.length} isolated theorem matchers"
        IO.println s!"{moduleName}: identical reachable declarations under shared imports"
        return
  let exports := baseline.constants.filter fun declaration =>
    isExportedName declaration.name && !omitted.contains declaration.name &&
      (selected.isEmpty || selected.contains declaration.name.toString)
  unless selected.isEmpty do
    for name in selected do
      unless exports.any (fun decl => decl.name.toString == name) do
        throw (IO.userError s!"{moduleName}: no public baseline declaration named {name}")
    IO.println s!"{moduleName}: checking selected declarations {selected}"
  let (localEquations, inherited) ← if checkLocalExports then
    let some (data, _) := candidate | throw (IO.userError "missing candidate module data")
    let declared := declaredNames data
    let equations ← localExportEquations exports declared
    pure (equations, ← inheritedEquations baseline declared equations original)
  else pure (#[], {})
  let target : Array Import := #[{ module := moduleName.toName }]
  let options := if scopes.isSome then maxRecDepth.set {} 65536 else {}
  let context : Core.Context := { fileName := baselinePath, fileMap := default, options }
  let declared ← match candidate with
    | some (data, _) => pure (declaredNames data)
    | none => do
      let (data, _) ← readModuleData (← auditOLean artifacts moduleName.toName)
      pure (declaredNames data)
  let needsReservedNames := exports.any fun decl => !declared.contains decl.name
  let checkRelocated (environment : Environment) : IO Unit := do
    for scope in relocated do
      unless (environment.getModuleIdx? scope.toName).isSome do
        throw (IO.userError s!"Relocated private scope {scope} is outside the candidate's import closure")
  if includeBaseline then
    if needsReservedNames || !relocated.isEmpty then
      enableInitializersExecution
      let environment ← importModules target {} (loadExts := true) (arts := artifacts)
      checkRelocated environment
      if needsReservedNames then
        let checkVisibility : MetaM Unit := do
          for declaration in exports do
            let _ ← requireExport declaration.name
        checkVisibility.run' |>.toIO' context { env := environment }
  let imports := if includeBaseline then target ++ baseline.imports else target
  let verify (environment : Environment) : IO (Nat × Nat) := do
    checkRelocated environment
    let check : MetaM (Nat × Nat) := do
      verifyLocalEquations localEquations inherited
      unless flags.contains "--all-findings" do
        return ← checkExports exports checkValues checkBinders scopes renamed
      let mut checkedTypes : Nat := 0
      let mut checkedValues : Nat := 0
      let mut failures : Nat := 0
      for declaration in exports do
        let result ← tryCatchRuntimeEx
          (Except.ok <$> withCurrHeartbeats (withoutModifyingState <|
            checkExports #[declaration] checkValues checkBinders scopes renamed))
          (fun err => pure (.error err))
        match result with
        | .ok (types, values) =>
          checkedTypes := checkedTypes + types
          checkedValues := checkedValues + values
        | .error err =>
          failures := failures + 1
          let kind := if err.isRuntime then "resource_limit" else "comparison_failure"
          IO.println <| (Json.mkObj [("declaration", toJson declaration.name.toString),
            ("kind", toJson kind),
            ("diagnostic", toJson (← err.toMessageData.toString))]).compress
      if failures != 0 then
        throwError "{moduleName}: {checkedTypes} declarations verified, {failures} checks failed"
      return (checkedTypes, checkedValues)
    check.run' |>.toIO' context { env := environment }
  let (count, values) ← if needsReservedNames then do
    -- Reserved equations can be realized by the elaborator. Choose the environment
    -- before importing: its extension initializers can retain data from those imports.
    enableInitializersExecution
    let environment ← importModules imports {} (loadExts := true) (level := importLevel) (arts := artifacts)
    verify environment
  else
    withAuditImports artifacts imports verify (level := importLevel)
  IO.println s!"{moduleName}: {count} existing exported types agree"
  if checkValues then
    IO.println s!"{moduleName}: {values} existing definition bodies agree"
  unless omitted.isEmpty do
    IO.println s!"{moduleName}: {omitted.toList.length} isolated theorem matchers"
  unless localEquations.isEmpty do
    let countLocal := localEquations.countP fun name => (inherited.find? name).isNone
    if countLocal > 0 then
      IO.println s!"{moduleName}: {countLocal} equation exports realized from local definitions"
    if countLocal < localEquations.size then
      IO.println s!"{moduleName}: {localEquations.size - countLocal} equation exports checked through inherited definitions"

private structure BatchInput where
  module : String
  baseline : String
  sameImports : Option Bool := none
  deriving FromJson

private structure BatchScopes where
  original : NameMap ConstantInfo
  current : NameMap ConstantInfo
  exports : Array ConstantInfo

private structure BatchJob where
  input : BatchInput
  omitted : Nat
  check : Sum (Nat × Nat) BatchScopes

private unsafe def readBatchJob (artifacts : NameMap ImportArtifacts) (input : BatchInput) :
    IO (Except String BatchJob) := do
  let path ← auditOLean artifacts input.module.toName
  let (candidate, _) ← readModuleData path
  let (baseline, _) ← readModuleData input.baseline
  unless baseline.isModule == candidate.isModule && baseline.imports.all candidate.imports.contains do
    return .error s!"{input.module} needs a separate check for its changed module header"
  let original ← readLocalScope input.baseline baseline
  let current ← readLocalScope path candidate
  let omitted ← isolatedProofMatchers baseline original
  let exports := baseline.constants.filter fun declaration =>
    isExportedName declaration.name && !omitted.contains declaration.name
  let declared := candidate.constNames.foldl (fun (names : NameSet) name => names.insert name) {}
  for item in exports do
    unless declared.contains item.name do
      return .error s!"{item.name} needs a separate visibility check in {input.module}"
  let omittedCount := omitted.toList.length
  if input.sameImports == some true then
    if let .ok counts ← exportedSurface baseline candidate original current omitted then
      return .ok ⟨input, omittedCount, .inl counts⟩
  return .ok ⟨input, omittedCount, .inr ⟨original, current, exports⟩⟩

private unsafe def compareBatch (artifacts : NameMap ImportArtifacts) (manifest : String)
    (checkBinders isolate : Bool) : IO Unit := do
  let data ← IO.FS.readFile manifest
  let entries : Array BatchInput ← match (Json.parse data >>= fromJson?) with
    | .ok entries => pure entries
    | .error message => throw (IO.userError message)
  if entries.isEmpty then
    throw (IO.userError "empty export comparison manifest")
  initSearchPath (← findSysroot)
  let mut jobs := #[]
  let mut isolated := #[]
  for input in entries do
    match ← readBatchJob artifacts input with
    | .ok job => jobs := jobs.push job
    | .error reason =>
      unless isolate do throw (IO.userError reason)
      isolated := isolated.push (input, reason)
  let targets : Array Import := jobs.filterMap fun job =>
    match job.check with
    | .inl _ => none
    | .inr _ => some { module := job.input.module.toName }
  let verify (environment : Option Environment) : IO Unit := do
    for job in jobs do
      let (types, values) ← match job.check with
        | .inl counts => pure counts
        | .inr scopes => do
          let some env := environment | throw (IO.userError "missing batch import environment")
          for declaration in scopes.exports do
            unless env.contains declaration.name do
              throw (IO.userError s!"Missing export {declaration.name} in {job.input.module}")
          let context : Core.Context := {
            fileName := job.input.baseline, fileMap := default, options := maxRecDepth.set {} 65536 }
          (checkExports scopes.exports true checkBinders (some (scopes.original, scopes.current))).run'
            |>.toIO' context { env }
      IO.println s!"{job.input.module}: {types} existing exported types agree"
      IO.println s!"{job.input.module}: {values} existing definition bodies agree"
      unless job.omitted == 0 do
        IO.println s!"{job.input.module}: {job.omitted} isolated theorem matchers"
      if let .inl _ := job.check then
        IO.println s!"{job.input.module}: identical reachable declarations under shared imports"
  if targets.isEmpty then
    verify none
  else
    withAuditImports artifacts targets (verify ∘ some)
  for (input, reason) in isolated do
    IO.println reason
    let flags := ["--values", "--exact-private", "--omit-proof-matchers"]
    let flags := if checkBinders then flags ++ ["--binders"] else flags
    let flags := if input.sameImports == some true then flags ++ ["--same-import-artifacts"] else flags
    compareOne artifacts none (input.module :: input.baseline :: flags)

private def readImportMap (path : String) : IO (NameMap ImportArtifacts) := do
  let data ← IO.FS.readFile path
  match Json.parse data >>= fromJson? with
  | .ok artifacts => pure artifacts
  | .error message => throw (IO.userError message)

/-- Observe a congruence name through the same reserved-name lookup available
to a client of the public module. Audit the realized proof with bodies loaded. -/
private unsafe def observeCongruences (artifacts : NameMap ImportArtifacts)
    (moduleName baselinePath : String) (requested : List String) : IO Unit := do
  let names := requested.map String.toName
  let congrName (n : Name) : Bool :=
    match n with
    | .str _ suffix => isExportedName n && suffix == congrSimpSuffix
    | _ => false
  unless !names.isEmpty && names.all congrName do
    throw (IO.userError "expected public congr_simp names")
  initSearchPath (← findSysroot)
  let (baseline, _) ← readModuleData baselinePath
  let exports := baseline.constants.filter fun ci => names.contains ci.name
  unless exports.size == names.length && exports.all (· matches .thmInfo _) do
    throw (IO.userError "expected a baseline theorem for every congruence name")
  let options := maxRecDepth.set {} 65536
  let context : Core.Context := { fileName := baselinePath, fileMap := default, options }
  let imports : Array Import := #[{ module := moduleName.toName }]
  enableInitializersExecution
  let publicEnv ← importModules imports {} (loadExts := true) (level := .exported) (arts := artifacts)
  let compare : MetaM Unit := do
    for name in names do
      unless isReservedName (← getEnv) name do
        throwError "Unavailable public congruence {name}"
    discard <| checkExports exports false true none
  compare.run' |>.toIO' context { env := publicEnv }
  enableInitializersExecution
  let privateEnv ← importModules imports {} (loadExts := true) (arts := artifacts)
  let report : MetaM Unit := do
    discard <| checkExports exports false true none
    for name in names do
      let .thmInfo _ ← requireExport name
        | throwError "Expected a realized congruence theorem for {name}"
      let env ← getEnv
      let axioms ← collectAxioms name
      IO.println <| (Json.mkObj [
        ("name", toJson name.toString), ("kind", toJson "theorem"),
        ("visibility", toJson (if isProtected env name then "protected" else "public")),
        ("axioms", toJson (axioms.map Name.toString)),
        ("meta", toJson (isMarkedMeta env name)), ("exposed", toJson false),
        ("defeqTags", Json.mkObj [("defeq", toJson (defeqAttr.hasTag env name)),
          ("backward_defeq", toJson (backwardDefeqAttr.hasTag env name))])]).compress
  report.run' |>.toIO' context { env := privateEnv }

unsafe def main (arguments : List String) : IO Unit := do
  let (artifacts, arguments) ← match arguments with
    | "--import-map" :: path :: remaining => pure (← readImportMap path, remaining)
    | _ => pure ({}, arguments)
  match arguments with
  | "--observe-congruences" :: moduleName :: baselinePath :: names =>
      observeCongruences artifacts moduleName baselinePath names
  | "--batch" :: manifest :: flags =>
      unless flags.all (fun flag => flag == "--binders" || flag == "--isolate") do
        throw (IO.userError "Usage: --batch MANIFEST [--binders] [--isolate]")
      compareBatch artifacts manifest (flags.contains "--binders") (flags.contains "--isolate")
  | "--baseline-import-map" :: path :: remaining =>
      let original ← readImportMap path
      let (options, args) := remaining.partition (·.startsWith "--private-scope=")
      let scopes := (options.map fun opt => (opt.drop "--private-scope=".length).toString.toName).eraseDups
      unless scopes.isEmpty do
        let target :: baselineFile :: flags := args | throw (IO.userError "expected module and baseline file")
        unless ["--exact-private", "--values", "--binders"].all flags.contains && !flags.contains "--baseline-imports" do
          throw (IO.userError "--private-scope requires exact private scopes, values and binders with candidate imports alone")
        initSearchPath (← findSysroot)
        let checkImports (mapping : NameMap ImportArtifacts) (file : System.FilePath) : IO Unit := do
          let (data, _) ← readModuleData file
          withAuditImports mapping data.imports fun env => do
            for name in scopes do
              unless (env.getModuleIdx? name).isSome do
                throw (IO.userError s!"{name} is outside the import closure of {target}")
        checkImports original baselineFile
        checkImports artifacts (← auditOLean artifacts target.toName)
        for name in scopes do
          let some old := (original.find? name).bind (·.olean?)
            | throw (IO.userError s!"missing explicit original artifact for {name}")
          unless ((artifacts.find? name).bind (·.olean?)).isSome do
            throw (IO.userError s!"missing explicit candidate artifact for {name}")
          -- Qualify the dependency in its own environment before using its
          -- private definitions to normalize the dependent file's public types.
          compareOne artifacts (some original) [name.toString, old.toString, "--local-exports",
            "--exact-private", "--values", "--binders", "--omit-proof-matchers"]
      compareOne artifacts (some original) args scopes
  | _ => compareOne artifacts none arguments
