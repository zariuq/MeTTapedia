import Mettapedia.Logic.KernelFoundationManifest

namespace RuntimeCounterpartControls
inductive Choice where | left | right
inductive Single where | unit
unsafe def Single.ctorIdx._impl (_ : Single) : Nat := 9
end RuntimeCounterpartControls

open Lean Elab Command Mettapedia.Logic.KernelFoundationManifest
run_cmd do
  let env ← getEnv
  let registered := `RuntimeCounterpartControls.Choice.ctorIdx._impl
  let spoofed := `RuntimeCounterpartControls.Single.ctorIdx._impl
  unless Compiler.getImplementedBy? env `RuntimeCounterpartControls.Choice.ctorIdx == some registered do
    throwError "the positive fixture has no recorded implementation"
  unless Compiler.getImplementedBy? env `RuntimeCounterpartControls.Single.ctorIdx == none do
    throwError "the negative fixture unexpectedly has a recorded implementation"
  unless runtimeCounterpart? env spoofed == none do throwError "unregistered namesake admitted"
  unless runtimeCounterpart? env registered == some `RuntimeCounterpartControls.Choice.ctorIdx do
    throwError "registered constructor-index implementation lost its owner"
