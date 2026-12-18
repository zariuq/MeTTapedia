import Lean
import Mettapedia.Languages.MeTTa.PrimeComparisons.SharedInterpretations

/-! Scan every owned kernel declaration in the shared-interpretation study. -/

open Lean Elab Command

run_cmd do
  let modules := #[`Mettapedia.GraphTheory.Representation.SourceAmalgamation,
    `Mettapedia.GraphTheory.Representation.SourceComparison,
    `Mettapedia.GraphTheory.Representation.PortIncidence,
    `Mettapedia.GSLT.LanguageDef.ScopedAmalgamation,
    `Mettapedia.Languages.MeTTa.PrimeComparisons.SharedScope,
    `Mettapedia.GraphTheory.Representation.InterpretedIncidence,
    `Mettapedia.GSLT.Scope.RouteDescent,
    `Mettapedia.GSLT.Dynamics.RevocableIdentifications,
    `Mettapedia.GSLT.Scope.SharedActions,
    `Mettapedia.GSLT.Scope.FiniteSharedActions,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.ReportedIdentity,
    `Mettapedia.GSLT.Dynamics.LiveRoutes,
    `Mettapedia.GSLT.LanguageDef.LiveCertificateTransport,
    `Mettapedia.CognitiveArchitecture.CollectiveAgency.AuthorizedTranslation,
    `Mettapedia.Logic.TheoryModel.LiveSupports,
    `Mettapedia.GSLT.Dynamics.SupportProfiles,
    `Mettapedia.GSLT.Dynamics.SupportCounts,
    `Mettapedia.PLN.WorldModel.RetractionProfiles,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.RetainedEvidence,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.NativeRetention,
    `Mettapedia.Logic.WorldModel.Indexed.ProofProfiles,
    `Mettapedia.Logic.Metaphysics.ObservableContinuations,
    `Mettapedia.TypeTheory.MaterialSets.Hypersets.IncidenceBehaviour,
    `Mettapedia.GSLT.Core.StagePerspectiveReconstruction,
    `Mettapedia.GSLT.Core.PerspectiveTests,
    `Mettapedia.Logic.WorldModel.Indexed.ProofGluing,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ReviewedTransfer,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ReviewedTransferControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ReviewedMenu,
    `Mettapedia.GSLT.Dynamics.AlternativeCoverage,
    `Mettapedia.GSLT.Memo.PositiveReads,
    `Mettapedia.Languages.MeTTa.PrimeComparisons.ReviewedFamilies,
    `Mettapedia.GraphTheory.Representation.SourceCollage,
    `Mettapedia.GSLT.Dynamics.JointInterpretation,
    `Mettapedia.Languages.MeTTa.PrimeComparisons.SharedInstrument,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ReviewPrograms,
    `Mettapedia.GSLT.Dynamics.CoverageSlices,
    `Mettapedia.Logic.WorldModel.TrialCorrespondence,
    `Mettapedia.GSLT.Dynamics.CalibrationQuestions,
    `Mettapedia.Algorithms.FiniteBayesObservation,
    `Mettapedia.GSLT.Dynamics.TrialPrediction,
    `Mettapedia.Languages.MeTTa.PrimeComparisons.SharedTransport,
    `Mettapedia.Languages.MeTTa.PrimeComparisons.SharedIdentity,
    `Mettapedia.Logic.WorldModel.PartnerComparisons,
    `Mettapedia.Machines.Specialization.JoinTreeObservation,
    `Mettapedia.GSLT.Dynamics.CoherentRecords]
  unless modules.toList.Nodup do throwError "duplicate study module"
  let env ← getEnv
  for n in env.header.moduleNames do
    if (`Mettapedia.Validation).isPrefixOf n || (`Mettapedia.Tools.Formats).isPrefixOf n then
      throwError "Unexpected import in theory: {n}"
  let allowed := #[``propext, ``Quot.sound, ``Classical.choice]
  let mut safe := 0
  let mut pure := 0
  let mut thms := 0
  let mut runtime := 0
  for moduleName in modules do
    let some index := env.header.moduleNames.toList.idxOf? moduleName
      | throwError "missing module {moduleName}"
    let data := env.header.moduleData[index]!
    for name in (data.constNames ++ data.extraConstNames).toList.eraseDups do
      let some info := env.checked.get.find? name | do
        unless data.extraConstNames.contains name do throwError "unrecorded declaration {name}"
        continue
      if info.isUnsafe || info.isPartial then
        unless name.toString.endsWith "._unsafe_rec" || name.toString.endsWith ".ctorIdx._impl" do
          throwError "unexpected nonlogical declaration: {name}"
        liftIO (IO.println s!"Nonlogical implementation: {name}")
        runtime := runtime + 1
        continue
      if info matches .axiomInfo _ then throwError "substitute axiom {name}"
      let axs ← liftCoreM <| collectAxioms name
      for ax in axs do
        unless allowed.contains ax do throwError "unpermitted dependency {name}: {ax}"
      safe := safe + 1
      if axs.isEmpty then pure := pure + 1
      if info matches .thmInfo _ then thms := thms + 1
  liftIO (IO.println s!"{modules.size} modules; safe {safe}, axiom-free {pure}, theorem entries {thms}, nonlogical {runtime}")
