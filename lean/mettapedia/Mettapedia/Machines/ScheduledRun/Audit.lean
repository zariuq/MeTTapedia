module

public import Mettapedia.Machines.ScheduledRun
public import Lean.Util.CollectAxioms
public import Lean.Compiler.Old

public meta import Lean.Util.CollectAxioms
public meta import Lean.Compiler.Old
public meta import Lean.Elab.Command
import all Mettapedia.Machines.ScheduledRun
import all Mettapedia.Machines.ScheduledRun.BoundedClock
import all Mettapedia.Machines.ScheduledRun.CertificateControls
import all Mettapedia.Machines.ScheduledRun.CertificateReuse
import all Mettapedia.Machines.ScheduledRun.Certificates
import all Mettapedia.Machines.ScheduledRun.Controls
import all Mettapedia.Machines.ScheduledRun.Core
import all Mettapedia.Machines.ScheduledRun.Detection
import all Mettapedia.Machines.ScheduledRun.Finite
import all Mettapedia.Machines.ScheduledRun.LocalControls
import all Mettapedia.Machines.ScheduledRun.LocalDetection
import all Mettapedia.Machines.ScheduledRun.Monitor
import all Mettapedia.Machines.ScheduledRun.MonitorControls
import all Mettapedia.Machines.ScheduledRun.PeriodTracker
import all Mettapedia.Machines.ScheduledRun.Periodicity
import all Mettapedia.Machines.ScheduledRun.Replay
import all Mettapedia.Machines.ScheduledRun.Sharpness

@[expose] public section

/-!
# Strict qualification of scheduled-run certificates

The audit selects declarations by source-module origin, covering private
helpers and generated kernel declarations as well as public theorem names.
Only exact generated companions are treated separately: recursive companions
with safe total parents, and the compiler's implementation of an inductive
type's constructor index. No authored unsafe/partial definition or nonstandard logical axiom
is accepted.
-/

#print axioms Mettapedia.Machines.ScheduledRun.rotating_return_periodic
#print axioms Mettapedia.Machines.ScheduledRun.return_mod_lcm_periodic
#print axioms Mettapedia.Machines.ScheduledRun.return_mod_prefix_lcm_periodic
#print axioms Mettapedia.Machines.ScheduledRun.canonical_return_periodic
#print axioms Mettapedia.Machines.ScheduledRun.Controls.rotating_revisit_not_infinite
#print axioms Mettapedia.Machines.ScheduledRun.Controls.stale_phase_not_infinite
#print axioms Mettapedia.Machines.ScheduledRun.finite_infinite_detected
#print axioms Mettapedia.Machines.ScheduledRun.finite_reachable_infinite_detected
#print axioms Mettapedia.Machines.ScheduledRun.finite_run_never_claimed
#print axioms Mettapedia.Machines.ScheduledRun.claimsAt_sound
#print axioms Mettapedia.Machines.ScheduledRun.finite_monitor_reports_iff
#print axioms Mettapedia.Machines.ScheduledRun.finite_eventually_reports_iff
#print axioms Mettapedia.Machines.ScheduledRun.checkLoop_sound_of_entry
#print axioms Mettapedia.Machines.ScheduledRun.checkLoop_congr_next
#print axioms Mettapedia.Machines.ScheduledRun.checkLoop_reuse
#print axioms Mettapedia.Machines.ScheduledRun.finite_portfolio_reports_iff

open Lean Elab Command

run_cmd do
  let environment ← getEnv
  let root := `Mettapedia.Machines.ScheduledRun
  let modules := ([`Core, `Replay, `Periodicity, `Finite, `Controls, `PeriodTracker,
    `Monitor, `Detection, `Sharpness, `MonitorControls, `Certificates, `CertificateReuse,
    `CertificateControls, `LocalDetection, `LocalControls, `BoundedClock] : List Name).map
      (fun suffix => root ++ suffix)
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for moduleName in modules do
    unless environment.header.moduleNames.contains moduleName do
      throwError "Missing qualification module: {moduleName}"
  unless (← collectAxioms ``sorryAx).any (fun dependency => !allowed.contains dependency) do
    throwError "Proof-hole rejection control failed"
  let mut declarations : Nat := 0
  let mut theorems : Nat := 0
  let mut companions : Nat := 0
  for (name, info) in environment.constants.toList do
    let some index := environment.getModuleIdxFor? name | continue
    let origin := environment.header.moduleNames[index.toNat]!
    unless modules.contains origin do continue
    if name.toString.contains "_wanted" then throwError "Wishlist declaration: {name}"
    if info.isUnsafe then
      let generatedIndex : Bool :=
        match name with
        | .str parent "_impl" =>
          match parent with
          | .str inductiveName "ctorIdx" =>
            (match environment.find? inductiveName with
              | some (.inductInfo _) => true
              | _ => false) &&
            (match environment.find? parent with
              | some parentInfo => !parentInfo.isUnsafe && !parentInfo.isPartial
              | none => false)
          | _ => false
        | _ => false
      unless generatedIndex do
        throwError "Unsafe declaration: {name}"
      companions := companions + 1
      continue
    if info.isPartial then
      let some parent := Compiler.isUnsafeRecName? name
        | throwError "Authored partial declaration: {name}"
      let some parentInfo := environment.find? parent
        | throwError "Missing generated-companion parent: {name}"
      if parentInfo.isUnsafe || parentInfo.isPartial then throwError "Invalid generated-companion parent: {name}"
      companions := companions + 1
      continue
    if let .axiomInfo _ := info then throwError "Added axiom: {name}"
    for dependency in ← collectAxioms name do
      unless allowed.contains dependency do throwError "Unexpected axiom {dependency} in {name}"
    declarations := declarations + 1
    if let .thmInfo _ := info then theorems := theorems + 1
  if declarations == 0 || theorems == 0 then throwError "Empty scheduled-run qualification"
  logInfo m!"Scheduled-run strict audit: {modules.length} modules; {declarations} safe logical declarations; {theorems} theorem constants; {companions} checked compiler companions; only propext, Classical.choice and Quot.sound"
