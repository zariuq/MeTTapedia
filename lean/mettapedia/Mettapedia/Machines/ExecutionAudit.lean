module

public import Mettapedia.Machines.HEProducerCompletion
public import Mettapedia.Machines.NestedQueryEffects
public import Mettapedia.Machines.BufferedResidualReturn
public import Mettapedia.Machines.ConditionalRegistration
public import Mettapedia.Machines.NativeAliasDispatch
public import Mettapedia.Machines.CallbackSourceEntry
public import Mettapedia.Machines.ForeignCallbackInterruption
public import Mettapedia.Machines.CallbackCompletion
public import Mettapedia.Machines.PatternBranchFusion
public import Mettapedia.Machines.PreparedPauseEntry
public import Mettapedia.Machines.ActivationBranchEntry
public import Mettapedia.Machines.ActivationBudgetAdmission
public import Mettapedia.Machines.GraphInspection
public import Mettapedia.Machines.ParameterSpanOpening
public import Mettapedia.Machines.CallablePreparation
public import Mettapedia.Machines.IntegerPageCost
public import Mettapedia.Machines.DeepTermCost
public import Mettapedia.Machines.CallableArityCache
public import Mettapedia.Machines.CaseFirstObservation
public import Mettapedia.Machines.BackoffRetryCost
public import Mettapedia.Machines.CollectionTriggerPolicy
public import Mettapedia.Machines.PlannedInvocationOperands
public import Mettapedia.Machines.GenerationInvalidation
public import Mettapedia.Machines.InternChunkOwnership
public import Mettapedia.Machines.SourceResumeBoundary
public import Mettapedia.Machines.SourceCondition
public import Mettapedia.Machines.PreparedReturnCompletion
public import Mettapedia.Machines.AuthorityObservation
public import Mettapedia.Machines.SourceRoleElaboration
public import Mettapedia.Machines.SourceContextAdmission
public import Mettapedia.Machines.BranchLocalNeed.CacheLaws
public import Mettapedia.Machines.LexicalSourceOpening
public import Mettapedia.Languages.MeTTa.PeTTa.ValueOccurrences
public import Mettapedia.Machines.SourceStepSelection
public import Mettapedia.Machines.CompilerRefusalReport
public import Mettapedia.Machines.CollectionOfferScheduling
public import Mettapedia.Machines.PreparedRefusalCache
public import Mettapedia.Machines.NativeProjectionObservation
public import Mettapedia.Machines.PreparedCallerStorage
public import Mettapedia.Machines.NativeParentFusion
public import Mettapedia.Machines.ConditionalContinuation
public import Mettapedia.Machines.NativeCallReturn
public import Mettapedia.Machines.OwnedBind
public import Mettapedia.Machines.ExecutionControl
public import Mettapedia.Machines.ContextualCBPV
public import Mettapedia.Machines.CompilerDemandTrace
public import Mettapedia.Machines.IntrinsicDispatch
public import Mettapedia.Machines.InvocationResultDemand
public import Mettapedia.Machines.UnificationWorklist
public import Mettapedia.Machines.ContextualInvocation
public import Mettapedia.Data.List.OrderedOccurrenceCursor
public import Mettapedia.Machines.MatchIndexProjection
public import Mettapedia.Machines.Cursor.GenerationalSharing
public import Mettapedia.Machines.Cursor.NativeBorrowedReturn
public import Mettapedia.Machines.PartialHashIndex
public import Mettapedia.Machines.RegisterCode
public import Mettapedia.Machines.PreparedComputation
public import Mettapedia.Machines.SourceAccounting
public import Mettapedia.Machines.CollectionDemand
public import Mettapedia.Machines.Cursor.ScopedGraphLoan
public import Mettapedia.Machines.CalleeAdmission
public import Mettapedia.Machines.ContextualSourceAdmission
public import Mettapedia.Machines.SourceCollection
public import Mettapedia.Machines.SourceSchedulingBoundary
public import Mettapedia.Machines.Cursor.BoundedTermLookup
public import Mettapedia.Machines.SourceCase
public import Mettapedia.Machines.HEInstructionControl
public import Mettapedia.Machines.HEInstructionSource
public import Mettapedia.Machines.CapturedBindingProjection
public import Mettapedia.Machines.PreparedSyntax
public import Mettapedia.Machines.SourcePlanPositions
public import Mettapedia.Machines.FoldNativeCompletion
public import Mettapedia.Machines.CalleeRefusalScope
public import Mettapedia.Machines.NativeTailReturn
public import Mettapedia.Machines.ParameterizedBodyEntry
public import Mettapedia.Machines.CallerCursorJoin
public import Mettapedia.Machines.InvocationSpanEntry
public import Mettapedia.Machines.ClosedPatternRefutation
public import Mettapedia.Machines.CompletedContextReturn
public import Mettapedia.Machines.ResumptionClosure
public import Mettapedia.Machines.PreparedCallerProjection
public import Mettapedia.Machines.SourceWordAdmission
public import Mettapedia.Machines.HEInstructionCompletion
public import Mettapedia.Machines.OrderedHeadPlan
public import Mettapedia.Machines.InvocationEntrySchedule
public import Mettapedia.Machines.PackedPlanKey
public import Mettapedia.Machines.LocalWorklistStorage
public import Mettapedia.Machines.DispatchOperands
public import Mettapedia.Machines.ScopedFirst
public import Mettapedia.Logic.KernelFoundationManifest
public meta import Mettapedia.Logic.KernelFoundationManifest

/-!
# Foundations of the maintained execution models

The audit selects declarations by their recorded owning module, including
private and generated declarations. Every safe kernel declaration is checked
for transitive axioms in both its type and body. Only `propext`,
`Classical.choice` and `Quot.sound` are accepted. Compiler-only entries and
recognized unsafe runtime counterparts receive no mathematical proof credit.

The selected roots come from this file's actual direct imports. A module that
is also a dependency is audited once. The imported local-module inventory is
emitted separately for source/object identity receipts. These checks establish
foundations of the compiled environment, not native C correspondence or the
adequacy of a theorem's statement for its intended implementation.
-/

public meta section

set_option autoImplicit false

namespace Mettapedia.Machines.ExecutionAudit

open Lean Elab Command
open Mettapedia.Logic.KernelFoundationManifest

def allowedAxioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

/-- Fail on an actual primitive assumption, including an admitted body. -/
def requireAllowedAxioms (declaration : Name) (dependencies : Array Name) : MetaM Unit := do
  for dependency in dependencies do
    unless allowedAxioms.contains dependency do
      throwError "execution audit rejected {declaration}: nonstandard axiom {dependency}"

structure ModuleInventory where
  names : Array Name
  extras : Array Name
  exportOccurrences : Nat
  crossModuleExports : Nat
  deriving Inhabited

/-- Lazy equation helpers can be exported again by later importing modules.
Scan all import tables, assign by Lean's recorded owner and deduplicate names
before audit. A selected owner keeps helpers emitted from any imported table. -/
def collectInventories (roots : Array Name) : MetaM (Array ModuleInventory) := do
  let env ← getEnv
  let mut slots : Std.HashMap Nat Nat := {}
  for index in [:roots.size] do
    let some moduleIndex := env.getModuleIdx? roots[index]!
      | throwError "execution audit module is not imported: {roots[index]!}"
    slots := slots.insert moduleIndex.toNat index
  let mut names : Array NameSet := roots.map fun _ => {}
  let mut extras : Array NameSet := roots.map fun _ => {}
  let mut occurrences : Array Nat := roots.map fun _ => 0
  let mut cross : Array Nat := roots.map fun _ => 0
  for exportedFrom in [:env.header.moduleData.size] do
    let data := env.header.moduleData[exportedFrom]!
    for (entries, extra) in [(data.constNames, false), (data.extraConstNames, true)] do
      for name in entries do
        if let some owner := env.getModuleIdxFor? name then
          if let some slot := slots[owner.toNat]? then
            names := names.modify slot (·.insert name)
            occurrences := occurrences.modify slot (· + 1)
            if extra then extras := extras.modify slot (·.insert name)
            if owner.toNat != exportedFrom then cross := cross.modify slot (· + 1)
  return roots.mapIdx fun index _ =>
    ⟨names[index]!.toArray.qsort Name.lt, extras[index]!.toArray.qsort Name.lt,
      occurrences[index]!, cross[index]!⟩

structure OwnedSummary where
  moduleName : Name
  declarations : Nat
  checkedBodies : Nat
  theorems : Nat
  runtimeCounterparts : Array (Name × Name)
  compilerOnly : Array Name
  usedAxioms : Array Name
  exports : Nat
  crossExports : Nat

/-- Reuse the foundation manifest's safety and counterpart classification.
The trust input is the checked environment and module tables, not spelling or
source comments. A missing main kernel entry cannot look axiom-free. -/
def auditInventory (moduleName : Name) (inventory : ModuleInventory) : MetaM OwnedSummary := do
  let env ← getEnv
  let mut declarations := 0
  let mut bodies := 0
  let mut theorems := 0
  let mut counterparts := #[]
  let mut compilerOnly := #[]
  let mut axioms := #[]
  for name in inventory.names do
    let actualOwner := (env.getModuleIdxFor? name).bind (env.header.modules[·]?)
    unless actualOwner.any (·.module == moduleName) do
      throwError "execution audit ownership index mismatch: {moduleName} / {name}"
    if let some info := env.checked.get.find? name then
      if info.isUnsafe || info.isPartial then
        let some parent := runtimeCounterpart? env name
          | throwError "execution audit found an unpaired nonlogical implementation: {name}"
        counterparts := counterparts.push (name, parent)
      else
        let dependencies ← collectAxioms name
        requireAllowedAxioms name dependencies
        for dependency in dependencies do
          unless axioms.contains dependency do axioms := axioms.push dependency
        declarations := declarations + 1
        if hasCheckedBody env info then bodies := bodies + 1
        if originalKind env info == .thm then theorems := theorems + 1
    else if inventory.extras.contains name then
      compilerOnly := compilerOnly.push name
    else
      throwError "execution audit missing kernel declaration: {moduleName} / {name}"
  if bodies == 0 || theorems == 0 then
    throwError "execution audit root has no checked body/theorem coverage: {moduleName}"
  return ⟨moduleName, declarations, bodies, theorems, counterparts,
    compilerOnly, axioms.qsort Name.lt, inventory.exportOccurrences, inventory.crossModuleExports⟩

/-- The same owned-module check is available to isolated regression fixtures. -/
def auditOwnedModule (moduleName : Name) : MetaM OwnedSummary := do
  let inventory ← collectInventories #[moduleName]
  auditInventory moduleName inventory[0]!

def summaryJson (summary : OwnedSummary) : Json := Json.mkObj [
  ("module", .str summary.moduleName.toString),
  ("kernelDeclarations", toJson summary.declarations),
  ("checkedBodies", toJson summary.checkedBodies),
  ("theorems", toJson summary.theorems),
  ("exportOccurrences", toJson summary.exports),
  ("crossModuleExports", toJson summary.crossExports),
  ("duplicateExports", toJson (summary.exports - summary.declarations -
    summary.runtimeCounterparts.size - summary.compilerOnly.size)),
  ("runtimeCounterparts", .arr (summary.runtimeCounterparts.map fun pair =>
    Json.mkObj [("name", .str pair.1.toString), ("checkedParent", .str pair.2.toString)])),
  ("compilerOnly", .arr (summary.compilerOnly.map fun name => .str name.toString)),
  ("usedAxioms", .arr (summary.usedAxioms.map fun name => .str name.toString))
]

elab "#execution_foundation_audit" : command => do
  let env ← getEnv
  let excluded := #[`Init, `Mettapedia.Logic.KernelFoundationManifest]
  let roots := (env.header.imports.map (·.module)).filter (!excluded.contains ·)
    |>.toList.eraseDups |>.toArray.qsort Name.lt
  unless roots.size == 89 do
    throwError "execution audit expected 89 owned roots, found {roots.size}"
  let summaries ← liftTermElabM do
    let inventory ← collectInventories roots
    roots.mapIdxM fun index name => do
      let summary ← auditInventory name inventory[index]!
      pure summary
  let declarations := summaries.foldl (fun sum item => sum + item.declarations) 0
  let bodies := summaries.foldl (fun sum item => sum + item.checkedBodies) 0
  let theorems := summaries.foldl (fun sum item => sum + item.theorems) 0
  let counterparts := summaries.foldl (fun sum item => sum + item.runtimeCounterparts.size) 0
  let compilerOnly := summaries.foldl (fun sum item => sum + item.compilerOnly.size) 0
  let exports := summaries.foldl (fun sum item => sum + item.exports) 0
  let crossExports := summaries.foldl (fun sum item => sum + item.crossExports) 0
  let used := (summaries.flatMap (·.usedAxioms)).toList.eraseDups.toArray.qsort Name.lt
  let localModules := (env.header.moduleNames.filter (fun name => (`Mettapedia).isPrefixOf name)).push env.mainModule
    |>.toList.eraseDups |>.toArray.qsort Name.lt
  for name in localModules do logInfo m!"EXECUTION-THEORY-SOURCE {name}"
  for summary in summaries do logInfo m!"EXECUTION-THEORY-MODULE {(summaryJson summary).compress}"
  let result := Json.mkObj [
    ("schema", .str "execution-foundations-v1"),
    ("leanVersion", .str Lean.versionString),
    ("ownedModules", toJson roots.size),
    ("localSourceModules", toJson localModules.size),
    ("kernelDeclarations", toJson declarations),
    ("checkedBodies", toJson bodies),
    ("theorems", toJson theorems),
    ("runtimeCounterparts", toJson counterparts),
    ("compilerOnly", toJson compilerOnly),
    ("duplicateExports", toJson (exports - declarations - counterparts - compilerOnly)),
    ("crossModuleExports", toJson crossExports),
    ("allowedAxioms", .arr (allowedAxioms.map fun name => .str name.toString)),
    ("usedAxioms", .arr (used.map fun name => .str name.toString))
  ]
  logInfo m!"EXECUTION-THEORY-PASS {result.compress}"

end Mettapedia.Machines.ExecutionAudit

#execution_foundation_audit
