import Mettapedia.OSLF.Syntax.DeclaredBindingDependentInterpretation
import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.HOL.DeclaredBindingProofModel
import Mettapedia.Logic.KernelFoundationManifest
import Lean.Util.CollectAxioms

open Lean Elab Command
open Mettapedia.Logic.KernelFoundationManifest

run_cmd do
  let modules := #[
    `Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.PrivateIdentityContexts,
    `Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.DeclaredBindingDependent,
    `Mettapedia.OSLF.Syntax.DeclaredBindingDependentInterpretation,
    `Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Models.DeclaredBindingTraceSemantics,
    `Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.HOL.DeclaredBindingProofConsumption,
    `Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.HOL.DeclaredBindingProofModel]
  let constructive := #[
    `Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.PrivateIdentityContexts,
    `Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.DeclaredBindingDependent,
    `Mettapedia.OSLF.Syntax.DeclaredBindingDependentInterpretation]
  let allowed := #[``propext, ``Quot.sound, ``Classical.choice]
  let env ← getEnv
  let mut seen : Array Name := #[]
  let mut safe := 0
  let mut theorems := 0
  let mut chosen := 0
  let mut runtime := 0
  for moduleName in modules do
    let manifest ← liftTermElabM <| moduleManifest moduleName
    liftIO (IO.println (Json.mkObj [("kind", .str "module"), ("manifest", manifest)]).compress)
    let some index := env.header.moduleNames.toList.idxOf? moduleName
      | throwError "missing owned module {moduleName}"
    let data := env.header.moduleData[index]!
    for name in (data.constNames ++ data.extraConstNames).toList.eraseDups do
      if seen.contains name then continue
      seen := seen.push name
      let some info := env.checked.get.find? name | do
        unless data.extraConstNames.contains name do throwError "unrecorded declaration {name}"
        continue
      if info.isUnsafe || info.isPartial then
        let some parent := runtimeCounterpart? env name
          | throwError "unpaired nonlogical implementation {name}"
        liftIO (IO.println (Json.mkObj [
          ("kind", .str "runtime-implementation"), ("name", .str name.toString),
          ("safeCounterpart", .str parent.toString), ("certifiedImplementation", .bool false)]).compress)
        runtime := runtime + 1
        continue
      if info matches .axiomInfo _ then throwError "owned substitute axiom {name}"
      let dependencies ← liftCoreM <| collectAxioms name
      for dependency in dependencies do
        unless allowed.contains dependency do throwError "unpermitted dependency {name}: {dependency}"
      if dependencies.contains ``Classical.choice then
        if constructive.contains moduleName then throwError "constructive declaration uses Choice: {name}"
        chosen := chosen + 1
      safe := safe + 1
      if info matches .thmInfo _ then theorems := theorems + 1
  liftIO (IO.println (Json.mkObj [
    ("kind", .str "summary"), ("modules", toJson modules.size),
    ("safeKernelDeclarations", toJson safe), ("theorems", toJson theorems),
    ("hostChoiceDeclarations", toJson chosen), ("choiceFreeDeclarations", toJson (safe-chosen)),
    ("separateRuntimeImplementations", toJson runtime), ("containsAdmission", .bool false)]).compress)

def main : IO Unit := pure ()
