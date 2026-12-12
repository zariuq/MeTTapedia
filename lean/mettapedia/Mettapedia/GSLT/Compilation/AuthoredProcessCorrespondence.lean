module

public import Mettapedia.GSLT.Compilation.AuthoredPiObservations
public import Mettapedia.GSLT.Compilation.Uniform.TypedEquationsAmbients
public import Mettapedia.GSLT.Compilation.Uniform.TypedEquationsReplicatedCCS
public import Mettapedia.GSLT.Compilation.Uniform.TypedEquationsRecursiveCCS

/-! # Compiling the authored CCS and ambient modules at Proc

The corpus certificates read each module from its actual text. Recursive
CCS retains the sorted provider for its Body relation. All five results use
the declarations written by elaboration and the ordinary public compiler.
-/

@[expose] public section

namespace Mettapedia.GSLT.Compilation.AuthoredProcessCorrespondence

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.Compilation.Uniform
open TypedCorrespondenceModules (procSort)
open QueryPremises (DataRows)
open CompiledGSLT (RunsAsSortedGSLT)
open ElaboratedOperationalCorrespondence (from_views)

theorem ccs_authored : RunsAsSortedGSLT RelationEnv.empty Corpus.ccs Corpus.ccsCanonical procSort [] :=
  from_views (library := Corpus.CCS.library) (module := Corpus.CCS.module)
    Corpus.ccs_loaded TypedEquationsProcessCalculi.ccsCore_reduced (by decide_cbv)
    TypedEquationsProcessCalculi.ccs_coreDeclarations_canonical Corpus.ccs_canonical TypedEquationsProcessCalculi.ccs_compiledGSLT

theorem ccsRep_authored : RunsAsSortedGSLT RelationEnv.empty Corpus.ccsRep Corpus.ccsRepCanonical procSort [] :=
  from_views (library := Corpus.CCSRep.library) (module := Corpus.CCSRep.module)
    Corpus.ccsRep_loaded TypedEquationsReplicatedCCS.ccsRepCore_reduced (by decide_cbv)
    TypedEquationsReplicatedCCS.ccsRep_coreDeclarations_canonical Corpus.ccsRep_canonical TypedEquationsReplicatedCCS.ccsRep_compiledGSLT

theorem ambientComm_authored : RunsAsSortedGSLT RelationEnv.empty Corpus.ambientComm Corpus.ambientCommCanonical procSort [] :=
  from_views (library := Corpus.MobileAmbientsComm.library) (module := Corpus.MobileAmbientsComm.module)
    Corpus.ambientComm_loaded TypedEquationsAmbients.ambientCommCore_reduced (by decide_cbv)
    TypedEquationsAmbients.ambientComm_coreDeclarations_canonical Corpus.ambientComm_canonical TypedEquationsAmbients.ambientComm_compiledGSLT

theorem ambientNu_authored : RunsAsSortedGSLT RelationEnv.empty Corpus.ambientNu Corpus.ambientNuCanonical procSort [] :=
  from_views (library := Corpus.MobileAmbientsNu.library) (module := Corpus.MobileAmbientsNu.module)
    Corpus.ambientNu_loaded TypedEquationsAmbients.ambientNuCore_reduced (by decide_cbv)
    TypedEquationsAmbients.ambientNu_coreDeclarations_canonical Corpus.ambientNu_canonical TypedEquationsAmbients.ambientNu_compiledGSLT

theorem ccsRec_authored (env : RelationEnv)
    (envRows : ∀ {relation : String} {asked row : List Pattern} {types : List TypeExpr},
      relationArgTypes? Corpus.ccsRecSignatures relation asked.length = some types →
      row ∈ env.tuples relation asked → RowSorted Corpus.ccsRec FreeTypeContext.empty types row)
    (dataRows : DataRows env Corpus.ccsRec) :
    RunsAsSortedGSLT env Corpus.ccsRec Corpus.ccsRecCanonical procSort [] :=
  from_views (library := Corpus.CCSRec.library) (module := Corpus.CCSRec.module)
    Corpus.ccsRec_loaded TypedEquationsRecursiveCCS.ccsRecCore_reduced (by decide_cbv)
    TypedEquationsRecursiveCCS.ccsRec_coreDeclarations_canonical Corpus.ccsRec_canonical
    (TypedEquationsRecursiveCCS.ccsRec_compiledGSLT env envRows dataRows)

end Mettapedia.GSLT.Compilation.AuthoredProcessCorrespondence
