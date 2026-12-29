import Mettapedia.GSLT.Compilation.Correctness.Families.NegativeReadings
import Mettapedia.GSLT.Compilation.Correctness.Observations.ChoiceAndQuestions
import Mettapedia.GSLT.Compilation.Correctness.Interpretations.ConditionControls
import Mettapedia.GSLT.Compilation.Correctness.Interpretations.VariableBlockControls
import Mettapedia.GSLT.LanguageDef.ModuleSource.ClauseReadingControls
import Mettapedia.GSLT.Compilation.Correctness.Interpretations.ParametricInputControls
import Mettapedia.GSLT.LanguageDef.ModuleSource.HandedControls
import Mettapedia.GSLT.LanguageDef.ModuleSource.LayerSelectionControls
import Mettapedia.GSLT.Compilation.Correctness.Families.ObservationTransport
import Mettapedia.GSLT.Compilation.Correctness.Execution.ProofTransport
import Mettapedia.GSLT.Compilation.Correctness.Binding.SlotExamples
import Mettapedia.GSLT.Compilation.Correctness.AuthoredMotionViews
import Mettapedia.GSLT.Compilation.Correctness.ContextualObservationReceipts
import Mettapedia.GSLT.Compilation.Correctness.ContextualPresentations
import Mettapedia.GSLT.Compilation.Correctness.ContextualReturns
import Mettapedia.GSLT.Compilation.Correctness.DependentMovementAgreement
import Mettapedia.GSLT.Compilation.Correctness.DependentMovementReading
import Mettapedia.GSLT.Compilation.Correctness.DependentMovementSupport
import Mettapedia.GSLT.Compilation.Correctness.LocalReplies
import Mettapedia.GSLT.Compilation.Correctness.RuleImageConditions
import Mettapedia.GSLT.LanguageDef.ModuleSource.ContextualLexer
import Mettapedia.GSLT.LanguageDef.ModuleSource.EmbeddedPatterns
import Mettapedia.GSLT.Compilation.Correctness.Interpretations.Generators
import Mettapedia.GSLT.Compilation.Correctness.Interpretations.PathImages
import Mettapedia.GSLT.Compilation.Correctness.Interpretations.Stages
import Mettapedia.GSLT.LanguageDef.ModuleSource.SuppliedNotation
import Mettapedia.GSLT.Compilation.Correctness.Families.JointTransport
import Mettapedia.GSLT.Compilation.Correctness.Families.VisitPrograms
import Mettapedia.GSLT.Compilation.Correctness.Families.QuestionsModulo
import Mettapedia.GSLT.Compilation.Correctness.Observations.EqualConstants
import Mettapedia.GSLT.Compilation.Correctness.Families.ModalQuestions
import Mettapedia.GSLT.Compilation.Correctness.Observations.GrowthTest
import Mettapedia.GSLT.Compilation.Correctness.Families.StepQuestions
import Mettapedia.GSLT.Compilation.Correctness.Families.TransportPrograms
import Mettapedia.GSLT.Compilation.Correctness.Interpretations.OperatorSubstitutionCollectionDisplays
import Mettapedia.GSLT.Compilation.Correctness.Interpretations.OperatorSubstitutionControls
import Mettapedia.GSLT.Compilation.Correctness.Interpretations.OperatorSubstitutionSortControls
import Mettapedia.GSLT.Compilation.Correctness.Interpretations.OperatorSubstitutionWidths
import Mettapedia.GSLT.Compilation.Correctness.Observations.FiniteCoverage
import Mettapedia.GSLT.Compilation.Correctness.Observations.CompatiblePositions
import Mettapedia.GSLT.Compilation.Correctness.Observations.PathsAtSorts
import Mettapedia.GSLT.Compilation.Correctness.Presentations.ReaderAgreement
import Mettapedia.GSLT.Compilation.Correctness.IndexedSourceDiagnostics
import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentCommands
import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader.Resolution
import Mettapedia.GSLT.Compilation.Correctness.Interpretations.LawExamples
import Mettapedia.GSLT.Compilation.Correctness.Interpretations.CellPaths
import Mettapedia.GSLT.Compilation.Correctness.Observations.NamedSorts
import Mettapedia.GSLT.Compilation.Correctness.Interpretations.InequalityExamples
import Mettapedia.GSLT.Compilation.Correctness.Observations.ReplacedOperators
import Mettapedia.GSLT.Compilation.Correctness.Binding.ResultParameters
import Mettapedia.GSLT.Compilation.Correctness.Binding.MemberParameters
import Mettapedia.GSLT.Compilation.Correctness.Interpretations.StrictIdentities
import Mettapedia.GSLT.Compilation.Correctness.Families.AnswersAtTheTip
import Mettapedia.GSLT.Compilation.Correctness.Interpretations.AskedNames
import Mettapedia.GSLT.Compilation.Correctness.Interpretations.RestsInInferences
import Mettapedia.GSLT.Compilation.Correctness.Execution.FinishedSearch
import Mettapedia.GSLT.Compilation.Correctness.Observations.RecordedAnswers
import Mettapedia.GSLT.Compilation.Correctness.Observations.StepsWithNot
import Mettapedia.GSLT.Compilation.Correctness.Observations.AlikeAlongArrows
import Lean.Util.CollectAxioms

/-!
# Axiom audit for the contextual compiler and its source readers

Run `lake env lean scripts/audit_gslt_contextual.lean` after building the
imports. Inspect the declarations of the imported source, compiler and
family declaration modules, including generated theorems. Dependencies outside
these modules are followed transitively. Report runtime implementations
separately, since they are outside the kernel evidence.
-/

open Lean Elab Command

private def covered (n : Name) : Bool :=
  [`Mettapedia.GSLT.Compilation.BagRewritesOnTheStep,
   `Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.FormationSensitiveNativeVectorAllUndeclaredComponents,
   `Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.FormationSensitiveNativeVectorAllEvidenceComponents,
   `Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.FormationSensitiveNativeVectorAllCanonicalReplay,
   `Mettapedia.GSLT.LanguageDef.PositiveInductiveVectorTreeBundleComponents,
   `Mettapedia.GSLT.LanguageDef.PositiveInductiveVectorTreeRightBundleComponents,
   `Mettapedia.Languages.Megalodon.ComparisonText,
   `Mettapedia.Languages.Megalodon.ComparisonQuestion,
   `Mettapedia.Languages.Megalodon.ComparisonQuestionSeed,
   `Mettapedia.Languages.Megalodon.ComparisonRecording,
   `Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationSensitiveElaborationAssembly,
   `Mettapedia.GSLT.LanguageDef.PositiveInductiveVectorTreeRightOuterComponents,
   `Mettapedia.GSLT.LanguageDef.ModuleFormat.Radix16ArithmeticBridge,
   `Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitivesBridge,
   `Mettapedia.GSLT.Compilation.ServiceReplyGraph,
   `Mettapedia.GSLT.Control.EvaluationMust,
   `Mettapedia.GSLT.Compilation.DispatchGraphControls,
   `Mettapedia.GSLT.Readers.Megalodon.Record,
   `Mettapedia.GSLT.Readers.TreeCheck,
   `Mettapedia.GSLT.Readers.TokenProfileV2,
   `Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.FormationSensitiveNativeVectorAllNegativeComponents,
   `Mettapedia.GSLT.Compilation.Correctness,
   `Mettapedia.GSLT.Compilation.EvaluationGroundRules,
   `Mettapedia.GSLT.Compilation.EvaluationGroundRunReceipt,
   `Mettapedia.GSLT.Compilation.Hosting.EngineStep.AuthoredPaper,
   `Mettapedia.GSLT.Compilation.Hosting.EngineStep.DeduktiKernelRules,
   `Mettapedia.GSLT.Compilation.Hosting.EngineStep.MM0KernelSoundness,
   `Mettapedia.GSLT.Compilation.Hosting.EngineStep.MegalodonKernelHelpers,
   `Mettapedia.GSLT.Compilation.Hosting.EngineStep.MegalodonKernelSoundness,
   `Mettapedia.GSLT.Compilation.Hosting.EngineStep.MicromathKernelSoundness,
   `Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader,
   `Mettapedia.GSLT.Compilation.Hosting.Soup,
   `Mettapedia.GSLT.Compilation.PrivateCalls.Compile,
   `Mettapedia.GSLT.Compilation.PrivateCalls.Source.ScopedRootRules,
   `Mettapedia.GSLT.Compilation.ProgramText,
   `Mettapedia.GSLT.Compilation.RootRewritesOnTheStep,
   `Mettapedia.GSLT.Compilation.TransformHornRound,
   `Mettapedia.GSLT.Compilation.Uniform.EquationRules,
   `Mettapedia.GSLT.LanguageDef.ConstructorLaws,
   `Mettapedia.GSLT.LanguageDef.ModuleSource,
   `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading,
   `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection].any (·.isPrefixOf n) ||
  n.toString.startsWith "Mettapedia.GSLT.Compilation.EvaluationLocalWord"

run_cmd do
  let env ← getEnv
  let permitted := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : Std.HashSet Name := {}
  let mut used := #[]
  let mut modules := 0
  let mut safe := 0
  let mut proofs := 0
  let mut runtime := 0
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if (`Mettapedia.Validation).isPrefixOf m || (`Mettapedia.Tools.Formats).isPrefixOf m then
      throwError "unexpected implementation dependency in the mathematical compiler: {m}"
    unless covered m do continue
    let data := env.header.moduleData[i]!
    let mut count := 0
    let mut thms := 0
    for name in data.constNames ++ data.extraConstNames do
      if seen.contains name then continue
      seen := seen.insert name
      let some info := env.checked.get.find? name | do
        unless data.extraConstNames.contains name do throwError "missing declaration {m}: {name}"
        continue
      if info matches .axiomInfo _ then throwError "declared axiom in {m}: {name}"
      if info.isUnsafe || info.isPartial then
        runtime := runtime + 1
        continue
      for dependency in ← liftCoreM (collectAxioms name) do
        unless permitted.contains dependency do
          throwError "unpermitted axiom {dependency} in {m}: {name}"
        unless used.contains dependency do used := used.push dependency
      count := count + 1
      if info matches .thmInfo _ then thms := thms + 1
    liftIO <| IO.println s!"{m} {count} kernel declarations including {thms} theorems"
    modules := modules + 1
    safe := safe + count
    proofs := proofs + thms
  if modules == 0 || proofs == 0 then throwError "empty audit"
  liftIO <| IO.println (Json.mkObj [
    ("modules", toJson modules), ("kernelDeclarations", toJson safe),
    ("theoremConstants", toJson proofs), ("runtimeImplementations", toJson runtime),
    ("transitiveAxioms", toJson (used.map Name.toString))]).compress
