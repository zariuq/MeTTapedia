import Lean
import Lean4Lean.Theory.LevelDecide
import Lean4Lean.Theory.Typing.HeadReduction

/-! # Check the imported theorem dependencies of the local model -/

open Lean

run_cmd do
  let env ← getEnv
  let standard := #[``propext, ``Classical.choice, ``Quot.sound]
  unless (← collectAxioms ``sorryAx).contains ``sorryAx do
    throwError "axiom inspection failed its negative control"
  let mut modules := 0
  let mut theorems := 0
  for moduleName in env.header.moduleNames do
    unless (`Lean4Lean).isPrefixOf moduleName do continue
    if (`Lean4Lean.Verify).isPrefixOf moduleName ||
        moduleName == `Lean4Lean.Theory.Typing.Injectivity ||
        moduleName == `Lean4Lean.Theory.Typing.UniqueTyping then
      throwError "unexpected model dependency {moduleName}"
    let some idx := env.getModuleIdx? moduleName | throwError "missing {moduleName}"
    modules := modules + 1
    let data := getElem! env.header.moduleData idx.toNat
    for name in data.constNames do
      let some info := env.checked.get.find? name | throwError "missing {name}"
      if info matches .axiomInfo _ then throwError "unexpected axiom {name}"
      if info matches .thmInfo _ then
        let extra := (← collectAxioms name).filter fun a => !standard.contains a
        unless extra.isEmpty do throwError "{name} uses {extra.toList}"
        theorems := theorems + 1
  logInfo m!"Lean4Lean model: {theorems} theorem declarations in {modules} modules"

#print axioms Lean4Lean.VEnv.addInduct_WF
#print axioms Lean4Lean.VInductDecl.iotaRule_extraForm
