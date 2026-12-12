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
The opt-in `--omit-hoisted-proof-matchers` also permits registered matchers
of definitions when a same-owner hoisted theorem proof cites them, but
only if no published type or executable body reaches them. The default
policy does not change.
Pass `--binders` to also compare the names and explicitness of the callable
arguments after reducing transparent aliases. `--same-import-artifacts` enables
structural comparison when both inputs have independently recorded identical
resolved imports. It uses the same export policy and falls back to definitional
comparison when exact comparison is inconclusive.
With `--normalize-generated-sparse-cases`, also unfold independently tagged
compiler-local sparse recursors under exact local comparison. This handles the
compiler repartitioning its case cache when a definition becomes public.
The complete bodies at each use are still compared. A change to constructor
selection remains a mismatch. Export and visibility checks still apply.

Use `--legacy-inherited-equations` with a legacy baseline and public
module candidate to check inherited reserved equations in an independent
legacy import of that candidate. Owned declarations and equations are
still checked in the ordinary public module view.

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
Private declarations in the baseline can move to these modules with their
original user names. Each reachable moved declaration and its dependencies are
checked under the resulting name substitution.
`--relocated-export-owner=MODULE` also permits existing public names to move
there. The candidate must directly re-export that provider through an ordinary
import, and each moved name is checked in the candidate's exported environment.

`--promote-private-type=TYPE` permits the named private inductive family to
become public in the checked module. Its type, constructors and recursor
declarations must agree under the name substitution. The existing public types
and definition bodies are still compared.

`--promote-private-value=NAME` checks the same transport for a private definition
that becomes public. For a partial definition the generated recursive
implementation must agree too.

`--promote-private-theorem=NAME` checks the transport of a private theorem
whose proof is referenced by an exposed definition after the move. With
separate original and candidate import maps, its transported proposition
and checked axiom footprint must agree. The proof term may be re-elaborated.
`--recheck-theorem=OLD_NAME` applies the same proof check to another named
theorem in the original module, including a private theorem moved with it.
`--recheck-definition=OLD_NAME` compares the transported body of a named
relocated or promoted private definition by kernel definitional equality.
Its declaration type and reduction mode must still agree.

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

private def transportedPrivateNames (original current : NameMap ConstantInfo)
    (owner : Name) (providers promotedTypes promotedValues : List Name)
    (surface : Array ConstantInfo) (forced : List Name) : IO (NameMap Name) := do
  let mut names : NameMap Name := {}
  let mut ambiguous : Array (Name × List Name) := #[]
  for (name, _) in original do
    if current.contains name then continue
    let some userName := privateToUserName? name | continue
    if name != mkPrivateNameCore owner userName then continue
    let promotesValue := promotedValues.any (·.isPrefixOf userName)
    -- Generated eliminators such as casesOn are definitions in the type's namespace.
    let promotesType := promotedTypes.any (·.isPrefixOf userName)
    let candidates := if (promotesType || promotesValue) && current.contains userName then
      [userName]
    else providers.filterMap fun provider =>
      let candidate := mkPrivateNameCore provider userName
      if current.contains candidate then some candidate else none
    match candidates with
    | [] => pure ()
    | [candidate] => names := names.insert name candidate
    | _ => ambiguous := ambiguous.push (name, candidates)
  unless ambiguous.isEmpty do
    -- Different files can generate equal private names for independent proofs.
    -- Only ambiguities reachable from the compared interface need a transport.
    let mut pending := forced
    for declaration in surface do
      pending := (← localReferences declaration (followProofs := false)).toList ++ pending
    let mut reached : NameSet := {}
    while let name :: rest := pending do
      pending := rest
      if reached.contains name then continue
      let some declaration := original.find? name | continue
      reached := reached.insert name
      pending := (← localReferences declaration).toList ++ pending
    for (name, candidates) in ambiguous do
      if reached.contains name then
        -- An ordinary private theorem is compared by expanding the actual
        -- proof used on each side. Do not select one generated copy by name.
        -- Explicit rechecks and opaque kernel data still require an identity.
        unless !forced.contains name && (original.find? name).any (· matches .thmInfo _) do
          throw (IO.userError s!"Ambiguous private relocation of {name}: {candidates}")
  return names

private def transportedName (names : NameMap Name) (name : Name) : Name :=
  (names.find? name).getD name

private def stableBinderName (name : Name) : Name :=
  if name.hasMacroScopes then Lean.addMacroScope .anonymous name.eraseMacroScopes 0 else name

private def transportExpr (names : NameMap Name) (value : Expr)
    (normalizeGeneratedBinders := false) : CoreM Expr :=
  if names.isEmpty && !normalizeGeneratedBinders then pure value else
    Core.transform value (post := fun
      | term@(.const name levels) =>
        return .done ((names.find? name).map (fun n => .const n levels) |>.getD term)
      | term@(.proj name index body) =>
        return .done ((names.find? name).map (fun n => .proj n index body) |>.getD term)
      | term@(.forallE name type body info) =>
        return .done (if normalizeGeneratedBinders then .forallE (stableBinderName name) type body info else term)
      | term@(.lam name type body info) =>
        return .done (if normalizeGeneratedBinders then .lam (stableBinderName name) type body info else term)
      | term@(.letE name type value body nondep) =>
        return .done (if normalizeGeneratedBinders then .letE (stableBinderName name) type value body nondep else term)
      | term => return .done term)

private def transportDeclaration (names : NameMap Name) (info : ConstantInfo)
    (normalizeGeneratedBinders := false) :
    CoreM ConstantInfo := do
  if names.isEmpty && !normalizeGeneratedBinders then return info
  let rename := transportedName names
  let transform value := transportExpr names value normalizeGeneratedBinders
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

private def hoistedProof? (scope : NameMap ConstantInfo) (name : Name) : Option TheoremVal := do
  let .str _ suffix := name | none
  let proofSuffix := ["_proof_", "_simp_"].any fun stem =>
    suffix.startsWith stem && (suffix.drop stem.length).toString.toNat?.isSome
  if !proofSuffix then none else
    let some (.thmInfo proof) := scope.find? name | none
    some proof

/-- Restore local proofs lifted by elaboration so edits to their bodies remain visible. -/
private def expandHoistedProofs (scope : NameMap ConstantInfo) (info : ConstantInfo) :
    CoreM ConstantInfo := do
  let .defnInfo definition := info | return info
  let value ← Core.transform definition.value (pre := fun expression => do
    let .const name levels := expression.getAppFn | return .continue
    let some proof := hoistedProof? scope name | return .continue
    let body := proof.value.instantiateLevelParams proof.levelParams levels
    return .visit (body.beta expression.getAppArgs))
  return .defnInfo { definition with value }

/-- Relocation can change generated binder labels and source metadata in a proof.
The comparison still requires the transported kernel proof term to agree. -/
private def normalizeRelocatedDeclaration (info : ConstantInfo) : CoreM ConstantInfo := do
  let info ← transportDeclaration {} info (normalizeGeneratedBinders := true)
  let .thmInfo proof := info | return info
  let value ← Core.transform proof.value (post := fun
    | .mdata _ body => pure (.done body)
    | term => pure (.done term))
  return .thmInfo { proof with value }

/-- Expose the checked bodies of a snapshot's generated sparse
eliminators. The independently bound snapshot determines what is unfolded. -/
private def restoreGeneratedSparseCases (scope : NameMap ConstantInfo) (names : NameSet)
    (info : ConstantInfo) : CoreM ConstantInfo := do
  if names.isEmpty then return info
  let restore (expr : Expr) := Core.transform expr (pre := fun term => do
    let .const name levels := term | return .continue
    unless names.contains name do return .continue
    let some (.defnInfo body) := scope.find? name |
      throwError "Missing tagged sparse case definition {name}"
    return .visit (body.value.instantiateLevelParams body.levelParams levels))
  let base := { info.toConstantVal with type := ← restore info.type }
  match info with
  | .defnInfo d => return .defnInfo { d with toConstantVal := base, value := ← restore d.value }
  | .thmInfo t => return .thmInfo { t with toConstantVal := base, value := ← restore t.value }
  | _ => return info

private def verifyStableLocal (original current : NameMap ConstantInfo) (verified : IO.Ref NameSet)
    (renamed : NameMap Name) (root : Name) (recheckedTheorems recheckedDefs : NameSet := {})
    (sparse : NameSet × NameSet := ({}, {})) : MetaM Unit := do
  let mut seen ← verified.get
  let mut pending := [root]
  while let name :: rest := pending do
    pending := rest
    if seen.contains name then continue
    let some before := original.find? name | continue
    let found := transportedName renamed name
    let some after := current.find? found | throwError "Missing local dependency {name} of {root}"
    if recheckedTheorems.contains name then
      let a ← transportDeclaration renamed before (normalizeGeneratedBinders := true)
      let b ← transportDeclaration {} after (normalizeGeneratedBinders := true)
      unless (a matches .thmInfo _) && (b matches .thmInfo _) &&
          a.levelParams == b.levelParams && a.type.equal b.type do
        throwError "Changed rechecked theorem statement {name} of {root}"
      seen := seen.insert name
      pending := (← localReferences before (followProofs := false)).toList ++ pending
      continue
    let normalizedBefore ← if renamed.isEmpty then pure before else expandHoistedProofs original before
    let normalizedAfter ← if renamed.isEmpty then pure after else expandHoistedProofs current after
    let normalizedBefore ← restoreGeneratedSparseCases original sparse.1 normalizedBefore
    let normalizedAfter ← restoreGeneratedSparseCases current sparse.2 normalizedAfter
    let sharedProofs := normalizedBefore.value? != before.value? || normalizedAfter.value? != after.value?
    let transported ← transportDeclaration renamed normalizedBefore
    let agrees (a b : ConstantInfo) :=
      let equalDecl := if sharedProofs || found != name then
        match a, b with
        | .defnInfo a, .defnInfo b =>
          -- Regular height can change with proof sharing or with the import
          -- visibility of a promoted definition's dependencies.
          if a.hints.isRegular && b.hints.isRegular then {a with hints := b.hints} == b else a == b
        | _, _ => sameLocalDeclaration a b
      else sameLocalDeclaration a b
      equalDecl && a.type.equal b.type
    unless agrees transported normalizedAfter do
      if renamed.isEmpty && sparse.1.isEmpty && sparse.2.isEmpty then
        throwError "Changed local dependency {name} of {root}"
      let a ← normalizeRelocatedDeclaration transported
      let b ← normalizeRelocatedDeclaration normalizedAfter
      unless agrees a b do
        let .defnInfo oldDef := a | throwError "Changed local dependency {name} of {root}"
        let .defnInfo newDef := b | throwError "Changed local dependency {name} of {root}"
        unless recheckedDefs.contains name && oldDef.type.equal newDef.type &&
            agrees (.defnInfo {oldDef with value := newDef.value}) (.defnInfo newDef) do
          throwError "Changed local dependency {name} of {root}"
        match Kernel.isDefEq (← getEnv) {} oldDef.value newDef.value with
        | .ok true => pure ()
        | .ok false => throwError "Changed local definition {name} of {root}"
        | .error err =>
          throwError "Kernel could not compare relocated definition {name}\n{err.toMessageData (← getOptions)}"
    seen := seen.insert name
    pending := (← localReferences normalizedBefore).toList ++ pending
  verified.set seen

/-- Expand local definitions and validate any baseline data left behind a private name.
Imported names refer to the shared dependency environment. -/
private def expandLocalPrivates (locals : NameMap ConstantInfo) (retain : Name → MetaM Unit)
    (value : Expr) (recheckedTheorems : NameSet := {}) (inlineProofMatchers : NameSet := {}) : MetaM Expr :=
  Core.transform value (pre := fun term => do
    if let .proj structureName _ _ := term then
      if !isExportedName structureName && (locals.find? structureName).isSome then
        retain structureName
    let .const name levels := term | return .continue
    if recheckedTheorems.contains name then
      retain name
      return .continue
    if isExportedName name && !inlineProofMatchers.contains name then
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
    (locals : NameMap ConstantInfo) (includeHoisted := false) : BaseIO NameSet := do
  let mut citedByHoistedProof : NameSet := {}
  if includeHoisted then
    for (name, declaration) in locals do
      if (hoistedProof? locals name).isSome then
        for cited in ← localReferences declaration do
          if cited.getPrefix == name.getPrefix then
            citedByHoistedProof := citedByHoistedProof.insert cited
  let mut candidates : NameSet := {}
  for (extension, entries) in baseline.entries do
    if extension == Lean.Meta.Match.Extension.extension.name then
      for raw in entries do
        let entry : Lean.Meta.Match.Extension.Entry := unsafeCast raw
        if isExportedName entry.name then
          match locals.find? entry.name.getPrefix with
          | some (.thmInfo _) => candidates := candidates.insert entry.name
          | some (.defnInfo _) =>
              if citedByHoistedProof.contains entry.name then
                candidates := candidates.insert entry.name
          | _ => pure ()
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
    (renamed : NameMap Name := {}) (recheckedTheorems recheckedDefs : NameSet := {})
    (sparse : NameSet × NameSet := ({}, {})) (inlineProofMatchers : NameSet := {}) : MetaM (Nat × Nat) := do
  let verified ← IO.mkRef ({} : NameSet)
  let expand (isBaseline : Bool) (value : Expr) : MetaM Expr :=
    match scopes with
    | none => pure value
    | some (original, current) =>
        if isBaseline then do
          let expanded ← expandLocalPrivates original
            (fun name => verifyStableLocal original current verified renamed name recheckedTheorems recheckedDefs sparse)
            value recheckedTheorems inlineProofMatchers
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
      let reduced ← observing? (withCurrHeartbeats (withTransparency .reducible
        (isDefEq previousType currentType)))
      unless reduced == some true do
        -- Reducible elaboration can also fail while inferring a folded function type.
        -- Only a successful kernel comparison can accept that case.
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
    (initial : NameMap ConstantInfo := {}) (privateOnly := false)
    (mapped : Option ImportArtifacts := none) :
    IO (NameMap ConstantInfo) := do
  let parts ← if !mainPart.isModule then pure #[] else do
    let adjacent := #[path, OLeanLevel.server.adjustFileName path,
      OLeanLevel.private.adjustFileName path]
    let files ← match mapped with
      | some bundle =>
        let some primary := bundle.olean? | throw (IO.userError s!"missing mapped olean for {path}")
        -- The explicit baseline path can be independent of the import
        -- map, which also specifies the environment used for replay.
        let samePrimary ← if primary == path then pure true else
          try pure ((← IO.FS.realPath primary) == (← IO.FS.realPath path)) catch _ => pure false
        if samePrimary then
          let selected := bundle.oleanParts false
          unless selected.size == 3 do
            throw (IO.userError s!"missing mapped split olean parts for {path}")
          pure selected
        else pure adjacent
      | none => pure adjacent
    readModuleDataParts files
  let mut locals := initial
  for declaration in mainPart.constants do
    if !privateOnly || !isExportedName declaration.name then
      locals := locals.insert declaration.name declaration
  for (part, _) in parts do
    for declaration in part.constants do
      if !privateOnly || !isExportedName declaration.name then
        locals := locals.insert declaration.name declaration
  return locals

private unsafe def implementedByNames (data : ModuleData) (initial : NameSet := {}) : NameSet := Id.run do
  let mut names := initial
  for (extension, entries) in data.entries do
    if extension == Lean.Compiler.implementedByAttr.ext.name then
      for raw in entries do
        let entry : Name × Name := unsafeCast raw
        names := names.insert entry.1
  return names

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
    (old new : NameMap ConstantInfo) (omitted : NameSet) (migration : Bool := false) :
    IO (Except String (Nat × Nat)) := do
  let modeMatches := if migration then !baseline.isModule && candidate.isModule
    else baseline.isModule == candidate.isModule
  unless modeMatches && baseline.imports == candidate.imports do
    return .error "changed header"
  let exports := baseline.constants.filter fun declaration =>
    isExportedName declaration.name && !omitted.contains declaration.name
  let visible := candidate.constNames.foldl (fun (names : NameSet) name => names.insert name) {}
  for item in exports do
    if !visible.contains item.name then return .error s!"missing export {item.name}"
  if migration then
    let publicData := candidate.constants.foldl (fun (map : NameMap ConstantInfo) item =>
      map.insert item.name item) {}
    for item in exports do
      match item with
      | .defnInfo _ | .recInfo _ =>
          unless (publicData.find? item.name).any (sameDeclaration item) do
            return .error s!"changed exposed computation {item.name}"
      | _ => pure ()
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

local elab "footprintWorkerSource" : term => do
  let source ← IO.FS.realPath (← getFileName)
  let some directory := source.parent | throwError "Expected a checker source directory"
  return .lit (.strVal (directory / "check_lean_theorem_footprints.lean").toString)

private def checkedTheoremAxioms (artifacts : NameMap ImportArtifacts) (owner : Name)
    (names : List Name) : IO (List (List String)) := do
  -- The path resolver can retain a package name from an imported region.
  -- Give each footprint its own process lifetime instead of freeing that
  -- region before opening the other snapshot in the same process.
  IO.FS.withTempFile fun input path => do
    input.putStr <| (Json.mkObj [("artifacts", toJson artifacts),
      ("owner", toJson owner), ("declarations", toJson names)]).compress
    input.flush
    let exe ← IO.appPath
    let result ← IO.Process.output {cmd := exe.toString, args := #["--run", footprintWorkerSource, path.toString]}
    unless result.exitCode == 0 do
      throw (IO.userError s!"Theorem footprint check failed for {owner}:\n{result.stdout}{result.stderr}")
    let footprints : List (List String) ← IO.ofExcept (Json.parse result.stdout >>= fromJson?)
    unless footprints.length == names.length do
      throw (IO.userError s!"Incomplete theorem footprints for {owner}")
    return footprints

private def checkedSparseCases (artifacts : NameMap ImportArtifacts) (owner : Name)
    (scope : NameMap ConstantInfo) : IO NameSet := do
  let names := scope.foldl (fun names name _ =>
    match name with
    | .str _ suffix =>
        if (isPrivateName name || name.isInternal) && suffix.startsWith "_sparseCasesOn_"
          then name :: names else names
    | _ => names) ([] : List Name)
  if names.isEmpty then return {}
  IO.FS.withTempFile fun input path => do
    input.putStr <| (Json.mkObj [("artifacts", toJson artifacts), ("owner", toJson owner),
      ("declarations", toJson names), ("sparseCases", toJson true)]).compress
    input.flush
    let exe ← IO.appPath
    let result ← IO.Process.output {cmd := exe.toString, args := #["--run", footprintWorkerSource, path.toString]}
    unless result.exitCode == 0 do
      throw (IO.userError s!"Generated sparse case check failed for {owner}:
{result.stdout}{result.stderr}")
    let selected : List Name ← IO.ofExcept (Json.parse result.stdout >>= fromJson?)
    unless selected.all names.contains do
      throw (IO.userError "Generated sparse case worker returned an unexpected name")
    return selected.foldl (fun names name => names.insert name) ({} : NameSet)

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
  -- Imported package-name data can outlive a compacted region in the path resolver.
  -- Keep the original and candidate imports in separate process lifetimes.
  IO.FS.withTempFile fun input path => do
    input.putStr <| (Json.mkObj [("artifacts", toJson artifacts), ("owner", toJson Name.anonymous),
      ("declarations", toJson (inherited.map Name.getPrefix).toList),
      ("definingModulesFrom", toJson baseline.imports)]).compress
    input.flush
    let exe ← IO.appPath
    let result ← IO.Process.output {cmd := exe.toString, args := #["--run", footprintWorkerSource, path.toString]}
    unless result.exitCode == 0 do
      throw (IO.userError s!"Inherited equation ownership failed:\n{result.stdout}{result.stderr}")
    let modules : List (Option String) ← IO.ofExcept (Json.parse result.stdout >>= fromJson?)
    unless modules.length == inherited.size do throw (IO.userError "Incomplete equation ownership")
    let mut owners : NameMap String := {}
    for (name, owner) in inherited.toList.zip modules do
      let some owner := owner | throw (IO.userError s!"No original defining module for equation {name}")
      owners := owners.insert name owner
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

local elab "exportCheckerSource" : term => do
  let source ← IO.FS.realPath (← getFileName)
  return .lit (.strVal source.toString)

private def checkLegacyInheritedEquations (artifacts original : NameMap ImportArtifacts)
    (moduleName baselinePath : String) (equations : List Name) : IO Unit := do
  if equations.isEmpty then return
  IO.FS.withTempFile fun oldInput oldPath =>
    IO.FS.withTempFile fun newInput newPath => do
      oldInput.putStr (toJson original).compress
      newInput.putStr (toJson artifacts).compress
      oldInput.flush
      newInput.flush
      let exe ← IO.appPath
      let args := #["--run", exportCheckerSource, "--import-map", newPath.toString,
        "--baseline-import-map", oldPath.toString, moduleName, baselinePath,
        "--local-exports", "--exact-private", "--values", "--binders", "--all-findings"]
      let args := args ++ (equations.toArray.map fun name => "--only=" ++ name.toString)
      let result ← IO.Process.output {cmd := exe.toString, args}
      unless result.exitCode == 0 do
        throw (IO.userError s!"Legacy inherited equations failed:\n{result.stdout}{result.stderr}")
      IO.println s!"{moduleName}: {equations.length} inherited equations checked in the legacy reader view"

private unsafe def compareOne (artifacts : NameMap ImportArtifacts)
    (original : Option (NameMap ImportArtifacts)) (arguments : List String)
    (checkedScopes : List Name := []) : IO Unit := do
  let usage := "Usage: CheckLeanExportTypes MODULE BASELINE_OLEAN [--values] [--exact-private] [--baseline-imports] [--omit-proof-matchers] [--binders] [--same-import-artifacts] [--local-exports] [--exported-imports] [--all-findings] [--only=NAME] [--relocated-private-scope=MODULE] [--relocated-export-owner=MODULE] [--promote-private-type=TYPE] [--promote-private-value=NAME] [--promote-private-theorem=NAME] [--recheck-theorem=OLD_NAME] [--recheck-definition=OLD_NAME] [--normalize-generated-sparse-cases] [--legacy-inherited-equations]"
  let moduleName :: baselinePath :: flags := arguments | throw (IO.userError usage)
  let includeHoisted := flags.contains "--omit-hoisted-proof-matchers"
  let flags := flags.filter (· != "--omit-hoisted-proof-matchers")
  if includeHoisted && (original.isNone ||
      !["--values", "--exact-private", "--local-exports", "--exported-imports",
        "--omit-proof-matchers"].all flags.contains) then
    throw (IO.userError "hoisted proof matchers require the exact public module check")
  let legacyEqns := flags.contains "--legacy-inherited-equations"
  let flags := flags.filter (· != "--legacy-inherited-equations")
  if legacyEqns && (original.isNone ||
      !["--exact-private", "--values", "--local-exports", "--exported-imports"].all flags.contains) then
    throw (IO.userError "legacy inherited equations require both import maps and the exact public module check")
  let normalizeSparse := flags.contains "--normalize-generated-sparse-cases"
  let flags := flags.filter (· != "--normalize-generated-sparse-cases")
  if normalizeSparse && (original.isNone ||
      !["--exact-private", "--values", "--local-exports"].all flags.contains) then
    throw (IO.userError "sparse normalization requires both import maps, --exact-private, --values and --local-exports")
  let relocatedPrefix := "--relocated-private-scope="
  let (relocatedFlags, flags) := flags.partition (·.startsWith relocatedPrefix)
  let relocated := (relocatedFlags.map fun flag => (flag.drop relocatedPrefix.length).toString).eraseDups
  if relocated.contains "" || (!relocated.isEmpty && !flags.contains "--exact-private") then
    throw (IO.userError "--relocated-private-scope requires a module name and --exact-private")
  let exportOwnerPrefix := "--relocated-export-owner="
  let (exportOwnerFlags, flags) := flags.partition (·.startsWith exportOwnerPrefix)
  let exportOwners := (exportOwnerFlags.map fun flag => (flag.drop exportOwnerPrefix.length).toString).eraseDups
  if !exportOwners.all relocated.contains || (!exportOwners.isEmpty &&
      !["--exact-private", "--values", "--local-exports", "--exported-imports"].all flags.contains) then
    throw (IO.userError "public relocation needs an explicit relocated scope, exact values and exported local checks")
  let promotePrefix := "--promote-private-type="
  let (promoteFlags, flags) := flags.partition (·.startsWith promotePrefix)
  let promoted := (promoteFlags.map fun flag => (flag.drop promotePrefix.length).toString.toName).eraseDups
  if promoted.contains .anonymous || (!promoted.isEmpty &&
      !["--exact-private", "--values", "--local-exports"].all flags.contains) then
    throw (IO.userError "--promote-private-type requires a type name, --exact-private, --values and --local-exports")
  let promoteValuePrefix := "--promote-private-value="
  let (valueFlags, flags) := flags.partition (·.startsWith promoteValuePrefix)
  let promotedValues := (valueFlags.map fun flag =>
    (flag.drop promoteValuePrefix.length).toString.toName).eraseDups
  if promotedValues.contains .anonymous || (!promotedValues.isEmpty &&
      !["--exact-private", "--values"].all flags.contains) then
    throw (IO.userError "--promote-private-value requires a definition name, --exact-private and --values")
  let theoremPrefix := "--promote-private-theorem="
  let (theoremFlags, flags) := flags.partition (·.startsWith theoremPrefix)
  let promotedTheorems := (theoremFlags.map fun flag =>
    (flag.drop theoremPrefix.length).toString.toName).eraseDups
  let recheckedPrefix := "--recheck-theorem="
  let (recheckedFlags, flags) := flags.partition (·.startsWith recheckedPrefix)
  let recheckedNames := (recheckedFlags.map fun flag =>
    (flag.drop recheckedPrefix.length).toString.toName).eraseDups
  let definitionPrefix := "--recheck-definition="
  let (definitionFlags, flags) := flags.partition (·.startsWith definitionPrefix)
  let definitionNames := (definitionFlags.map fun flag =>
    (flag.drop definitionPrefix.length).toString.toName).eraseDups
  if definitionNames.contains .anonymous || (!definitionNames.isEmpty &&
      ((relocated.isEmpty && promotedValues.isEmpty) ||
        !["--exact-private", "--values"].all flags.contains)) then
    throw (IO.userError "definition rechecks require named transported definitions, --exact-private and --values")
  let theoremNames := promotedTheorems ++ recheckedNames
  if theoremNames.contains .anonymous || (!theoremNames.isEmpty &&
      (!["--exact-private", "--values"].all flags.contains || original.isNone)) then
    throw (IO.userError "theorem rechecks require named theorems, both import maps, --exact-private and --values")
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
  if original.isSome && !checkLocalExports && checkedScopes.isEmpty && theoremNames.isEmpty then
    throw (IO.userError "--baseline-import-map requires a local export, private scope, or named theorem check")
  initSearchPath (← findSysroot)
  let (baseline, _) ← readModuleData baselinePath
  if includeHoisted && baseline.isModule then
    throw (IO.userError "hoisted proof matchers require a legacy baseline")
  if legacyEqns && baseline.isModule then
    throw (IO.userError "legacy inherited equations require a legacy baseline")
  let readCheckedScopes (mapping : NameMap ImportArtifacts) (extra : List String := []) :
      IO (NameMap ConstantInfo) := do
    let mut scope := {}
    for module in (checkedScopes ++ extra.map String.toName).eraseDups do
      let file ← auditOLean mapping module
      let (data, _) ← readModuleData file
      scope ← readLocalScope file data scope (privateOnly := !extra.contains module.toString)
        (mapped := mapping.find? module)
    return scope
  let baselineScope ← if flags.contains "--exact-private" || flags.contains "--omit-proof-matchers" then
    readLocalScope baselinePath baseline (← readCheckedScopes (original.getD {}))
      (mapped := (original.getD {}).find? moduleName.toName)
  else pure {}
  let omitted ← if selected.isEmpty && flags.contains "--omit-proof-matchers" then
    isolatedProofMatchers baseline baselineScope includeHoisted
  else pure {}
  if includeHoisted then
    IO.println ("proof-only omitted: " ++ (toJson (omitted.toList.map Name.toString)).compress)
  let exports := baseline.constants.filter fun declaration =>
    isExportedName declaration.name && !omitted.contains declaration.name &&
      (selected.isEmpty || selected.contains declaration.name.toString)
  let candidate ← if flags.contains "--exact-private" then do
    let path ← auditOLean artifacts moduleName.toName
    let (data, _) ← readModuleData path
    if importLevel == .exported && !data.isModule then
      throw (IO.userError "--exported-imports requires a modular candidate")
    let locals ← readLocalScope path data (← readCheckedScopes artifacts relocated)
      (mapped := artifacts.find? moduleName.toName)
    pure (some (data, locals))
  else pure none
  let scopes := candidate.map fun (_, locals) => (baselineScope, locals)
  let owner := moduleName.toName
  let promotedDeclarations := promotedValues ++ promotedTheorems
  let renamed ← if relocated.isEmpty && promoted.isEmpty && promotedDeclarations.isEmpty then pure {} else
    let some (data, locals) := candidate | throw (IO.userError "missing candidate module data")
    for name in promoted do
      let original := mkPrivateNameCore owner name
      unless baselineScope.find? original |>.any (· matches .inductInfo _) do
        throw (IO.userError s!"{name} is not a private inductive in the original module")
      unless data.constants.any (fun decl => decl.name == name && (decl matches .inductInfo _)) do
        throw (IO.userError s!"{name} is not a public inductive in the candidate module")
    let names ← transportedPrivateNames baselineScope locals owner (relocated.map String.toName)
      promoted promotedDeclarations exports
      ((promoted ++ promotedDeclarations).map (mkPrivateNameCore owner) ++ recheckedNames ++ definitionNames)
    for name in promoted do
      unless names.find? (mkPrivateNameCore owner name) == some name do
        throw (IO.userError s!"could not transport the private inductive {name} to its public declaration")
    if !promotedDeclarations.isEmpty then
      let mut publicNames := data.constants.foldl (fun (acc : NameSet) decl => acc.insert decl.name) {}
      let originalRedirects := implementedByNames baseline
      let mut redirects := implementedByNames data
      for provider in relocated do
        let file ← auditOLean artifacts provider.toName
        let (part, _) ← readModuleData file
        publicNames := part.constants.foldl (fun acc decl => acc.insert decl.name) publicNames
        redirects := implementedByNames part redirects
      for name in promotedValues do
        let old := mkPrivateNameCore owner name
        if originalRedirects.contains old || redirects.contains name then
          throw (IO.userError s!"{name} uses an explicit compiled implementation override")
        unless publicNames.contains name && names.find? old == some name do
          throw (IO.userError s!"could not transport the private value {name} to its public declaration")
        match baselineScope.find? old with
        | some (.defnInfo _) => pure ()
        | some (.opaqueInfo _) =>
            let implementation := Lean.Compiler.mkUnsafeRecName old
            unless baselineScope.find? implementation |>.any (· matches .defnInfo _) do
              throw (IO.userError s!"{name} has no checked partial implementation")
            unless names.contains implementation do
              throw (IO.userError s!"Missing implementation of {name} in the candidate")
        | _ => throw (IO.userError s!"{name} is not a private definition in the original module")
      for name in promotedTheorems do
        let old := mkPrivateNameCore owner name
        unless baselineScope.find? old |>.any (· matches .thmInfo _) do
          throw (IO.userError s!"{name} is not a private theorem in the original module")
        unless publicNames.contains name && names.find? old == some name &&
            (locals.find? name).any (· matches .thmInfo _) do
          throw (IO.userError s!"{name} is not the transported public theorem in the candidate")
    pure names
  if selected.isEmpty && checkedScopes.isEmpty && relocated.isEmpty && promoted.isEmpty &&
      promotedDeclarations.isEmpty && recheckedNames.isEmpty && definitionNames.isEmpty && checkValues &&
      flags.contains "--same-import-artifacts" && !includeBaseline && !normalizeSparse && !legacyEqns then
    if let some (data, locals) := candidate then
      if let .ok (count, values) ← exportedSurface baseline data baselineScope locals omitted then
        IO.println s!"{moduleName}: {count} existing exported types agree"
        IO.println s!"{moduleName}: {values} existing definition bodies agree"
        unless omitted.isEmpty do
          IO.println s!"{moduleName}: {omitted.toList.length} isolated theorem matchers"
        IO.println s!"{moduleName}: identical reachable declarations under shared imports"
        return
  unless selected.isEmpty do
    for name in selected do
      unless exports.any (fun decl => decl.name.toString == name) do
        throw (IO.userError s!"{moduleName}: no public baseline declaration named {name}")
    IO.println s!"{moduleName}: checking selected declarations {selected}"
  let movedExports ← if exportOwners.isEmpty then pure ({} : NameMap Name) else do
    let some (data, _) := candidate | throw (IO.userError "missing candidate module data")
    let localNames := declaredNames data
    let baselineExports := exports.foldl (fun (acc : NameSet) d => acc.insert d.name) {}
    let mut moved : NameMap Name := {}
    for scope in exportOwners do
      let owner := scope.toName
      unless data.imports.any (fun edge => edge.module == owner && edge.isExported && !edge.isMeta && !edge.importAll) do
        throw (IO.userError s!"Relocated export owner {scope} is not directly re-exported by an ordinary import")
      let file ← auditOLean artifacts owner
      let (provider, _) ← readModuleData file
      for d in provider.constants do
        if isExportedName d.name && baselineExports.contains d.name && !localNames.contains d.name then
          if moved.contains d.name then
            throw (IO.userError s!"Ambiguous relocated export owner of {d.name}")
          moved := moved.insert d.name owner
    pure moved
  let (localEquations, inherited) ← if checkLocalExports then
    let some (data, _) := candidate | throw (IO.userError "missing candidate module data")
    let declared := movedExports.foldl (fun acc name _ => acc.insert name) (declaredNames data)
    let equations ← localExportEquations exports declared
    pure (equations, ← inheritedEquations baseline declared equations original)
  else pure (#[], {})
  if legacyEqns then
    let names := localEquations.toList.filter (fun name => inherited.contains name)
    checkLegacyInheritedEquations artifacts (original.getD {}) moduleName baselinePath names
  let exports := if legacyEqns then exports.filter (fun decl => !inherited.contains decl.name) else exports
  let localEquations := if legacyEqns then localEquations.filter (fun name => !inherited.contains name) else localEquations
  let target : Array Import := #[{ module := moduleName.toName }]
  let options := if scopes.isSome then maxRecDepth.set {} 65536 else {}
  let context : Core.Context := { fileName := baselinePath, fileMap := default, options }
  for name in recheckedNames do
    unless baseline.constNames.contains name && (baselineScope.find? name).any (· matches .thmInfo _) do
      throw (IO.userError s!"{name} is not a theorem declared by the original module")
  let theoremPairs := (promotedTheorems.map fun name => (mkPrivateNameCore owner name, name)) ++
    (recheckedNames.map fun name => (name, transportedName renamed name))
  let recheckedTheorems := theoremPairs.foldl (fun (names : NameSet) pair => names.insert pair.1) {}
  let recheckedDefs := definitionNames.foldl (fun (names : NameSet) name => names.insert name) {}
  for name in definitionNames do
    unless isPrivateName name && baseline.constNames.contains name && renamed.contains name &&
        (baselineScope.find? name).any (· matches .defnInfo _) do
      throw (IO.userError s!"{name} is not a private definition transported from the original module")
  unless theoremPairs.isEmpty do
    let originalArtifacts := original.getD {}
    let originalArtifact ← auditOLean originalArtifacts owner
    if (← IO.FS.realPath originalArtifact) != (← IO.FS.realPath baselinePath) then
      throw (IO.userError "the original import map does not select the baseline module")
    let oldAxioms ← checkedTheoremAxioms originalArtifacts owner (theoremPairs.map Prod.fst)
    let newAxioms ← checkedTheoremAxioms artifacts owner (theoremPairs.map Prod.snd)
    for ((pair, old), new) in (theoremPairs.zip oldAxioms).zip newAxioms do
      unless old == new do
        throw (IO.userError s!"Changed axiom footprint of theorem {pair.2}: {old} → {new}")
  let sparse ← if normalizeSparse then do
    let some (_, locals) := candidate | throw (IO.userError "missing candidate module data")
    let originalArtifacts := original.getD {}
    let originalArtifact ← auditOLean originalArtifacts owner
    if (← IO.FS.realPath originalArtifact) != (← IO.FS.realPath baselinePath) then
      throw (IO.userError "the original import map does not select the baseline module")
    let a ← checkedSparseCases originalArtifacts owner baselineScope
    let b ← checkedSparseCases artifacts owner locals
    IO.println s!"{moduleName}: generated sparse normalization candidates {a.toList.length} baseline, {b.toList.length} candidate"
    pure (a, b)
  else pure (({} : NameSet), ({} : NameSet))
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
      for (name, expected) in movedExports do
        let _ ← requireExport name
        unless definingModule (← getEnv) name == some expected do
          throwError "Changed relocated export owner of {name}"
      verifyLocalEquations localEquations inherited
      unless promoted.isEmpty && promotedDeclarations.isEmpty && recheckedNames.isEmpty && definitionNames.isEmpty do
        let some (_, locals) := candidate | throwError "Missing candidate module data"
        let verified ← IO.mkRef ({} : NameSet)
        for (old, new) in renamed do
          let promotedValue := promotedValues.any (·.isPrefixOf new)
          if promoted.any (·.isPrefixOf new) || promotedTheorems.contains new ||
              (promotedValue && (hoistedProof? baselineScope old).isNone) then
            verifyStableLocal baselineScope locals verified renamed old recheckedTheorems recheckedDefs sparse
        for name in recheckedNames do
          verifyStableLocal baselineScope locals verified renamed name recheckedTheorems recheckedDefs sparse
        for name in definitionNames do
          verifyStableLocal baselineScope locals verified renamed name recheckedTheorems recheckedDefs sparse
      unless flags.contains "--all-findings" do
        return ← checkExports exports checkValues checkBinders scopes renamed recheckedTheorems recheckedDefs sparse
          (if includeHoisted then omitted else {})
      let mut checkedTypes : Nat := 0
      let mut checkedValues : Nat := 0
      let mut failures : Nat := 0
      for declaration in exports do
        let result ← tryCatchRuntimeEx
          (Except.ok <$> withCurrHeartbeats (withoutModifyingState <|
            checkExports #[declaration] checkValues checkBinders scopes renamed recheckedTheorems recheckedDefs sparse
              (if includeHoisted then omitted else {})))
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
  let current ← readLocalScope path candidate (mapped := artifacts.find? input.module.toName)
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
  | ["--migration-surface", baselinePath, candidatePath] =>
      -- This checks only the structural surface. The caller must attest the
      -- imported artifacts, ordinary readers, and compiled axiom footprint.
      let (baseline, _) ← readModuleData baselinePath
      let (candidate, _) ← readModuleData candidatePath
      let old ← readLocalScope baselinePath baseline
      let new ← readLocalScope candidatePath candidate
      match ← exportedSurface baseline candidate old new {} true with
      | .ok (types, values) => IO.println s!"Checked migration surface: {types} types and {values} definitions"
      | .error reason => throw (IO.userError reason)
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
