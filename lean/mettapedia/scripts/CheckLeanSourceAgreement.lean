import Mettapedia.Languages.MM0.LeanLogic.World
import Mettapedia.Logic.TierZero.Certification.ReconstructionSource
import Mettapedia.Logic.TierZero.Certification.Detachment
import Mettapedia.Languages.MM0.LeanLogic.Binding
import Mettapedia.Languages.MM0.LeanLogic.UniverseCompleteness
import Mettapedia.Languages.MM0.LeanLogic.Examples
import Mettapedia.Logic.TierZero.Adequacy.LeanLogicSearchControls
import Mettapedia.Logic.TierZero.Adequacy.LeanDeclarationControls
import Mettapedia.Languages.Lean.KernelModule.DerivationControls
import Mettapedia.Logic.TierZero.Adequacy.LeanPresDeclControls

/-!
# Audit the source presentations and translation of Lean

After building the imports, run this script in the Lean package.
The assembly theorem checks the complete rules at their source positions.
This audit separately checks the inventory of named proofs, the axiom
dependencies of imported theorems in the listed namespaces and the
computable interfaces that connect them. The optional con-leche namespace
is covered when this script is run with SourceSoundness imported.
-/

open Lean Elab Command
open Mettapedia.Languages.Lean.KernelModule
open Mettapedia.Logic.TierZero.Adequacy

set_option maxHeartbeats 8000000
set_option autoImplicit false

#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let labels := rows.map (·.name)
  let names := Std.HashSet.ofList labels
  unless names.size == labels.length do throwError "duplicate source labels"
  let roots := [
    `Mettapedia.Logic.TierZero.ProofReconstruction,
    `Mettapedia.Logic.TierZero.ReconstructionSource,
    `Mettapedia.Languages.MM0.LeanLogic,
    `Mettapedia.Languages.Lean.ConLecheModel,
    `Mettapedia.Languages.Lean.KernelModule,
    `Mettapedia.Languages.Lean.Spec.Check,
    `Mettapedia.Logic.TierZero.Adequacy.LeanHypothetical,
    `Mettapedia.Logic.TierZero.Adequacy.LeanHypotheticalCalls,
    `Mettapedia.Logic.TierZero.Adequacy.LeanHypotheticalSearch,
    `Mettapedia.Logic.TierZero.Adequacy.LeanLogicSource,
    `Mettapedia.Logic.TierZero.Adequacy.LeanLogicSearch,
    `Mettapedia.Logic.TierZero.Adequacy.LeanSearchCertificate,
    `Mettapedia.Logic.TierZero.Adequacy.LeanSourceAgreement,
    `Mettapedia.Logic.TierZero.Adequacy.LeanExt.Owner,
    `Mettapedia.GSLT.Compilation.Correctness.InferenceSearch]
  let interfaces := [
    ``Mettapedia.Logic.TierZero.ProofReconstruction.annotate,
    ``Mettapedia.Logic.TierZero.ProofReconstruction.checkImplicit,
    ``Mettapedia.Languages.MM0.LeanLogic.translate,
    ``Mettapedia.Languages.MM0.LeanLogic.translateDerivation,
    ``Mettapedia.Languages.MM0.LeanLogic.Implicit.translate,
    ``Mettapedia.Languages.MM0.LeanLogic.Examples.casesToExport,
    ``LeanLogicSearch.compare, ``LeanLogicSearch.trees,
    ``LeanSearchCertificate.tryReplay, ``LeanSearchCertificate.certifyHit,
    ``LeanExt.Owner.Certificate.replay, ``LeanExt.Owner.Certificate.produce,
    ``LeanExt.Owner.Packet.replay, ``LeanExt.Owner.Packet.fromSource]
  let mut found : Std.HashSet String := {}
  let mut axioms : NameSet := {}
  let mut total : Nat := 0
  let mut checked : Nat := 0
  for (n, ci) in env.constants do
    unless roots.any (·.isPrefixOf n) do continue
    unless ci.isTheorem || interfaces.contains n do continue
    if ci.isTheorem then total := total + 1
    if interfaces.contains n then checked := checked + 1
    for ax in ← liftCoreM (collectAxioms n) do
      unless allowed.contains ax do throwError "unexpected axiom {ax} in {n}"
      axioms := axioms.insert ax
    unless (`Mettapedia.Languages.Lean.KernelModule.Rows).isPrefixOf n do continue
    let .str _ label := n | continue
    unless names.contains label do continue
    unless ci.type.getForallBody.isAppOf ``ValSoundW do throwError "wrong target for {n}"
    if found.contains label then throwError "duplicate proof for {label}"
    found := found.insert label
  unless checked == interfaces.length do throwError "interface missing from the audit"
  let missing := labels.filter fun s => !found.contains s
  unless missing.isEmpty do throwError "missing proofs for {missing}"
  logInfo m!"{labels.length} source rules, {found.size} named proofs, {missing.length} missing"
  logInfo m!"{total} theorems, {checked} interfaces, axioms {axioms.toList}"

#print axioms source_sound
#print axioms Request.verdict_eq
#print axioms Request.admission_sound
#print axioms Request.refusal_final
#print axioms LeanLogicSource.transform_iff
#print axioms LeanLogicSearch.eventually_iff
#print axioms LeanSourceAgreement.checker_to_search
#print axioms LeanSourceAgreement.certificate_iff_search
#print axioms LeanSourceAgreement.after_admission
#print axioms LeanExt.Owner.Packet.fromSource
#print axioms LeanExt.Owner.Packet.Verified.sound
#print axioms LeanSearchCertificate.certifyHit
#print axioms Mettapedia.Languages.Lean.Spec.Check.final_unique
#print axioms Mettapedia.Languages.Lean.Spec.Check.admittedInOrder_iff
