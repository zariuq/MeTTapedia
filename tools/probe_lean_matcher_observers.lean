import Lean

/-! Inspect a generated matcher's reachability from one compiled structure definition.
This reports local observations. It neither certifies an export removal nor replaces
the exact interface and source-reader checks. -/

open Lean Meta

private structure FieldObservation where
  index : Nat
  proof : Bool
  typeRoute : Option (List String)
  valueRoute : Option (List String)
  deriving ToJson

private structure Report where
  owner : String
  matcher : String
  matcherProposition : Bool
  ownerTypeRoute : Option (List String)
  fields : Array FieldObservation
  status : String
  deriving ToJson

private def route (env : Environment) (localModule : ModuleIdx) (target : Name)
    (start : Expr) : Option (List String) := Id.run do
  let mut pending := start.getUsedConstants.toList.map (fun n => (n, []))
  let mut seen : NameSet := {}
  while let (name, reversePath) :: rest := pending do
    pending := rest
    if name == target then return some ((name :: reversePath).reverse.map Name.toString)
    if seen.contains name || env.getModuleIdxFor? name != some localModule then continue
    seen := seen.insert name
    if let some info := env.find? name then
      let constants := info.type.getUsedConstants.toList ++
        (info.value? (allowOpaque := true)).toList.flatMap (·.getUsedConstants.toList)
      pending := constants.map (fun next => (next, name :: reversePath)) ++ pending
  return none

private def inspect (moduleName owner matcher : Name) : MetaM Report := do
  let env ← getEnv
  let some localModule := env.getModuleIdx? moduleName | throwError "module not loaded: {moduleName}"
  unless env.getModuleIdxFor? owner == some localModule && env.getModuleIdxFor? matcher == some localModule do
    throwError "owner and matcher must be declared in {moduleName}"
  unless Lean.Meta.isMatcherCore env matcher do
    throwError "not a recorded matcher: {matcher}"
  let .defnInfo info ← getConstInfo owner | throwError "expected a definition: {owner}"
  let matcherProposition ← isProp (← getConstInfo matcher).type
  let observe := route env localModule matcher
  let ownerTypeRoute := observe info.type
  let fields ← lambdaTelescope info.value fun _ body => do
    let .const constructor _ := body.getAppFn | throwError "definition does not return a constructor application"
    let .ctorInfo ctor ← getConstInfo constructor | throwError "definition does not return a constructor application"
    let arguments := body.getAppArgs.extract ctor.numParams body.getAppNumArgs
    arguments.zipIdx.mapM fun (value, index) => do
      let type ← inferType value
      return { index, proof := ← isProp type, typeRoute := observe type, valueRoute := observe value }
  let status :=
    if ownerTypeRoute.isSome || fields.any (·.typeRoute.isSome) then "type_reference"
    else if fields.any (fun field => !field.proof && field.valueRoute.isSome) then "computational_reference"
    else if !fields.any (·.valueRoute.isSome) then "no_local_route"
    else if !matcherProposition then "matcher_not_proposition"
    else "owner_proof_fields_only"
  return { owner := owner.toString, matcher := matcher.toString, matcherProposition, ownerTypeRoute, fields, status }

unsafe def main (args : List String) : IO Unit := do
  let (mapping, requests) ← match args with
  | "--import-map" :: file :: rest =>
    let value : NameMap ImportArtifacts ← IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= fromJson?)
    pure (value, rest)
  | rest => pure ({}, rest)
  let [moduleName, owner, matcher] := requests
    | throw (IO.userError "expected [--import-map FILE] MODULE OWNER MATCHER")
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{module := moduleName.toName, importAll := true}] {} (loadExts := true) (arts := mapping)
  let report ← (inspect moduleName.toName owner.toName matcher.toName).run' |>.toIO'
    {fileName := moduleName, fileMap := default, options := maxRecDepth.set {} 65536} {env}
  IO.println (toJson report).compress
