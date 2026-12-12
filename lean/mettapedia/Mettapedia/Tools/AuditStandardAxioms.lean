module

public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

/-!
# Checking axiom dependencies by imported module

An audit selects owned kernel declarations by their imported module names.
Every selected safe declaration must rely only on Lean's standard axioms.
Compiler-only and nonlogical entries are counted independently.
-/

public meta section

set_option autoImplicit false

namespace Mettapedia.Tools.AuditStandardAxioms

open Lean Elab Command

private def standard : Array Name := #[``propext, ``Quot.sound, ``Classical.choice]

def checkDeclaration (name : Name) : CoreM Unit := do
  let some info := (← getEnv).checked.get.find? name
    | throwError "Unknown kernel declaration {name}"
  if info.isUnsafe || info.isPartial then
    throwError "{name} has no checked mathematical body"
  let extra := (← collectAxioms name).filter (!standard.contains ·)
  unless extra.isEmpty do
    throwError "{name} depends on additional axioms {extra.toList}"

structure Receipt where
  modules : Nat := 0
  checked : Std.HashSet Name := {}
  nonlogical : Nat := 0
  compilerOnly : Nat := 0

def audit (prefixes : Array Name) : CoreM Receipt := do
  let env ← getEnv
  let names := env.header.moduleNames
  if prefixes.isEmpty then throwError "Supply at least one imported module prefix"
  for scope in prefixes do
    unless names.any scope.isPrefixOf do
      throwError "No imported module matches {scope}"
  let mut receipt : Receipt := {}
  for index in [:names.size] do
    unless prefixes.any (·.isPrefixOf names[index]!) do continue
    let data := env.header.moduleData[index]!
    receipt := { receipt with modules := receipt.modules + 1 }
    for name in (data.constNames ++ data.extraConstNames).toList.eraseDups do
      match env.checked.get.find? name with
      | none =>
        unless data.extraConstNames.contains name do
          throwError "Missing kernel declaration {name} from {names[index]!}"
        receipt := { receipt with compilerOnly := receipt.compilerOnly + 1 }
      | some info =>
        if info.isUnsafe || info.isPartial then
          receipt := { receipt with nonlogical := receipt.nonlogical + 1 }
        else unless receipt.checked.contains name do
          checkDeclaration name
          receipt := { receipt with checked := receipt.checked.insert name }
  if receipt.checked.isEmpty then throwError "The selected modules contain no safe kernel declarations"
  return receipt

syntax "#audit_standard_axioms " "[" ident,+ "]" : command

elab_rules : command
  | `(#audit_standard_axioms [$prefixes:ident,*]) => do
    let receipt ← liftCoreM <| audit (prefixes.getElems.map (·.getId))
    logInfo m!"Checked {receipt.checked.size} declarations in {receipt.modules} modules. \
      Nonlogical entries {receipt.nonlogical}. Compiler-only entries {receipt.compilerOnly}."

/-- Compute the union of the roots' dependencies. Current declarations share
one traversal, and imported declarations use Lean's axiom index. -/
private def collectCurrentAxioms (roots : Array Name) : CoreM (Std.HashSet Name) := do
  let env := (← getEnv).setExporting false
  let mut pending := roots
  let mut visited : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while let some name := pending.back? do
    pending := pending.pop
    if visited.contains name then continue
    visited := visited.insert name
    if (env.getModuleIdxFor? name).isSome then
      for dependency in ← collectAxioms name do
        axioms := axioms.insert dependency
      continue
    match env.checked.get.find? name with
    | none | some (.quotInfo _) => pure ()
    | some info =>
      for dependency in info.type.getUsedConstants do
        pending := pending.push dependency
      if let some value := info.value? (allowOpaque := true) then
        for dependency in value.getUsedConstants do
          pending := pending.push dependency
      match info with
      | .axiomInfo _ => axioms := axioms.insert name
      | .inductInfo value => pending := pending ++ value.ctors.toArray
      | _ => pure ()
  return axioms

/-- Check all safe kernel declarations owned by the current module. -/
def auditCurrent : CoreM Receipt := do
  let env ← getEnv
  let declarations := env.checked.get.constants.foldStage2 (fun owned name info =>
    if (env.getModuleIdxFor? name).isNone then owned.push info else owned) (#[] : Array ConstantInfo)
  let mut receipt : Receipt := { modules := 1 }
  let mut roots : Array Name := #[]
  for info in declarations do
    if info.isUnsafe || info.isPartial then
      receipt := { receipt with nonlogical := receipt.nonlogical + 1 }
    else
      receipt := { receipt with checked := receipt.checked.insert info.name }
      roots := roots.push info.name
  if roots.isEmpty then throwError "The current module contains no safe kernel declarations"
  let extra := (← collectCurrentAxioms roots).toList.filter (!standard.contains ·)
  unless extra.isEmpty do
    -- Identify a declaration responsible for the dependency in the error message.
    for name in roots do checkDeclaration name
    throwError "Current declarations depend on additional axioms {extra}"
  return receipt

elab "#audit_current_standard_axioms" : command => do
  let receipt ← liftCoreM auditCurrent
  logInfo m!"Checked {receipt.checked.size} declarations in the current module. \
    Nonlogical entries {receipt.nonlogical}."

end Mettapedia.Tools.AuditStandardAxioms
