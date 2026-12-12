module

public import Mettapedia.Tools.AuditStandardAxioms
public import Mettapedia.GSLT.Tools.TransformQuery
public import Mettapedia.OSLF.MeTTaIL.DeclaredReductControls
public import Mettapedia.GSLT.Compilation.AuthoredProcPrograms
public import Mettapedia.GSLT.Compilation.CCSRecBodyControls
public import Mettapedia.GSLT.Compilation.CoinsObservation
public import Mettapedia.GSLT.Compilation.ImportRootControls
public import Mettapedia.GSLT.Compilation.IndexedDataFormationControls
public import Mettapedia.GSLT.Compilation.LibraryEntryControls
public import Mettapedia.GSLT.Compilation.ModuleAdmissionControls
public import Mettapedia.GSLT.Compilation.ModuleTypingControls
public import Mettapedia.GSLT.Compilation.BindingAdmissionControls
public import Mettapedia.GSLT.Compilation.BinderArityControls
public import Mettapedia.GSLT.Compilation.ModuleCompilerBoundaryControls
public import Mettapedia.GSLT.Compilation.FilteredProbeTables
public import Mettapedia.GSLT.Compilation.SpellingsControls
public import Mettapedia.GSLT.Compilation.StaticInterfaceQueries
public import Mettapedia.GSLT.Compilation.StaticBridgeExecution
public import Mettapedia.GSLT.Compilation.PositiveInterfaceControls
public import Mettapedia.GSLT.LanguageDef.ModuleSource.HOLRReaderControls
public import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceControls
public import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceCertificates.KernelPrimitive
public import Mettapedia.GSLT.LanguageDef.ModuleSource.OperationJoinControls
public import Mettapedia.GSLT.LanguageDef.ModuleSource.PresentationModuleControls
public import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticApplicationControls
public import Mettapedia.GSLT.LanguageDef.IndexedTabulation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticApplicationBridges

/-! # Qualification of the authored module compiler

This target builds the reader, source admission, seven process-calculus
instances, indexed programs and executable observation controls together.
Its theorem audit checks the transitive axioms of their central results.
-/

@[expose] public section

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
