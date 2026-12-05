import Mettapedia.Tools.AuditStandardAxioms
import Mettapedia.GSLT.Tools.TransformQuery
import Mettapedia.OSLF.MeTTaIL.DeclaredReductControls
import Mettapedia.GSLT.Compilation.AuthoredProcPrograms
import Mettapedia.GSLT.Compilation.CCSRecBodyControls
import Mettapedia.GSLT.Compilation.CoinsObservation
import Mettapedia.GSLT.Compilation.ImportRootControls
import Mettapedia.GSLT.Compilation.IndexedDataFormationControls
import Mettapedia.GSLT.Compilation.LibraryEntryControls
import Mettapedia.GSLT.Compilation.ModuleAdmissionControls
import Mettapedia.GSLT.Compilation.ModuleTypingControls
import Mettapedia.GSLT.Compilation.BindingAdmissionControls
import Mettapedia.GSLT.Compilation.BinderArityControls
import Mettapedia.GSLT.Compilation.ModuleCompilerBoundaryControls
import Mettapedia.GSLT.Compilation.FilteredProbeTables
import Mettapedia.GSLT.Compilation.SpellingsControls
import Mettapedia.GSLT.Compilation.StaticInterfaceQueries
import Mettapedia.GSLT.Compilation.StaticBridgeExecution
import Mettapedia.GSLT.Compilation.PositiveInterfaceControls
import Mettapedia.GSLT.LanguageDef.ModuleSource.HOLRReaderControls
import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceControls
import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceCertificates.KernelPrimitive
import Mettapedia.GSLT.LanguageDef.ModuleSource.OperationJoinControls
import Mettapedia.GSLT.LanguageDef.ModuleSource.PresentationModuleControls
import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticApplicationControls
import Mettapedia.GSLT.LanguageDef.IndexedTabulation
import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticApplicationBridges

/-! # Qualification of the authored module compiler

This target builds the reader, source admission, seven process-calculus
instances, indexed programs and executable observation controls together.
Its theorem audit checks the transitive axioms of their central results.
-/
#audit_standard_axioms [Mettapedia.GSLT.Compilation.ModuleProgram]
#audit_standard_axioms [Mettapedia.GSLT.Compilation.ModuleCompilerBoundary]
#audit_standard_axioms [Mettapedia.GSLT.Compilation.ModuleCompilerBoundaryControls]
#audit_standard_axioms [Mettapedia.GSLT.Compilation.FilteredProbeTables]
#audit_standard_axioms [Mettapedia.GSLT.Compilation.ModuleMoveQuery]
#audit_standard_axioms [Mettapedia.GSLT.Compilation.ModuleReachability]
#audit_standard_axioms [Mettapedia.GSLT.Compilation.AuthoredProcPrograms]
#audit_standard_axioms [Mettapedia.GSLT.Compilation.CCSRecBodyControls]
#audit_standard_axioms [Mettapedia.GSLT.Compilation.CompiledObjectRunner]
#audit_standard_axioms [Mettapedia.GSLT.Compilation.ModuleAdmission]
#audit_standard_axioms [Mettapedia.GSLT.Compilation.ModuleTyping]
#audit_standard_axioms [Mettapedia.GSLT.Compilation.PositiveInterfaceQueries]
#audit_standard_axioms [Mettapedia.GSLT.LanguageDef.IndexedOperationPrograms]
#audit_standard_axioms [Mettapedia.GSLT.LanguageDef.IndexedOperationFallback]
#audit_standard_axioms [Mettapedia.GSLT.LanguageDef.SortedStepInclusion]
#audit_standard_axioms [Mettapedia.GSLT.LanguageDef.PositiveInterface]
#audit_standard_axioms [Mettapedia.GSLT.LanguageDef.DeclarationInclusion]
#audit_standard_axioms [Mettapedia.GSLT.LanguageDef.ModuleSource.CheckedBindingRead]
#audit_standard_axioms [Mettapedia.GSLT.LanguageDef.ModuleSource.BinderArity]
#audit_standard_axioms [Mettapedia.GSLT.LanguageDef.ModuleSource.ElaboratedOperations]
#audit_standard_axioms [Mettapedia.GSLT.LanguageDef.ModuleSource.StaticSignature]
#audit_standard_axioms [Mettapedia.OSLF.MeTTaIL.ReferenceStepInclusion]
#audit_standard_axioms [Mettapedia.GSLT.Compilation.IndexedDataFormation, Mettapedia.GSLT.Compilation.IndexedDataFormationGuest, Mettapedia.GSLT.Compilation.IndexedDataFormationSource]
#audit_standard_axioms [Mettapedia.GSLT.Compilation.SelectedModuleProgram]
#audit_standard_axioms [Mettapedia.GSLT.Corpus.HOLRData, Mettapedia.GSLT.Corpus.HOLRStream]
#audit_standard_axioms [Mettapedia.GSLT.Compilation.SortedRootObservation, Mettapedia.GSLT.Compilation.CoinsObservation]
#audit_standard_axioms [Mettapedia.GSLT.LanguageDef.ModuleSource.CheckedViews]
#audit_standard_axioms [Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceCertificates.LeanExportToMegalodon,
  Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceCertificates.LeanToLeanExport,
  Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceCertificates.MeTTaToLean]
#audit_standard_axioms [Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceCertificates.KernelPrimitive,
  Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceCertificates.KernelPrimitiveSource,
  Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceCertificates.KernelPrimitiveSyntax,
  Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceCertificates.KernelPrimitiveInference]
