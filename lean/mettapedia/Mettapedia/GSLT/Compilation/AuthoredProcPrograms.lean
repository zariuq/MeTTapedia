module

public import Mettapedia.GSLT.Compilation.ModuleProgram
public import Mettapedia.GSLT.Corpus.Rho
public import Mettapedia.GSLT.Corpus.Pi
public import Mettapedia.GSLT.Corpus.CCS
public import Mettapedia.GSLT.Corpus.CCSRec
public import Mettapedia.GSLT.Corpus.CCSRep
public import Mettapedia.GSLT.Corpus.AmbientNu
public import Mettapedia.GSLT.Corpus.AmbientComm

import all Mettapedia.GSLT.Compilation.ModuleProgram
import all Mettapedia.GSLT.Corpus.Rho
import all Mettapedia.GSLT.Corpus.Pi
import all Mettapedia.GSLT.Corpus.CCS
import all Mettapedia.GSLT.Corpus.CCSRec
import all Mettapedia.GSLT.Corpus.CCSRep
import all Mettapedia.GSLT.Corpus.AmbientNu
import all Mettapedia.GSLT.Corpus.AmbientComm
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-! # Public compiler admission for seven authored process calculi

Every selected file emits a program at Proc with an empty name supply. The
result retains the elaborated language and its relation declarations, including
the Body signature of recursive CCS.
-/
namespace Mettapedia.GSLT.Compilation.AuthoredProcPrograms

open Mettapedia.GSLT.Corpus
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource (Module)
open Uniform.CompiledGSLT (checks)

inductive Calculus where
  | rho | pi | ccs | ccsRec | ccsRep | ambientNu | ambientComm

structure Presentation where
  library : ModuleProgram.Library
  source : Module
  language : LanguageDef.Source
  signatures : List LogicRelationDecl

def presentation : Calculus → Presentation
  | .rho => ⟨RhoCalc.library,RhoCalc.module,rho,rhoSignatures⟩
  | .pi => ⟨PiCalc.library,PiCalc.module,pi,piSignatures⟩
  | .ccs => ⟨CCS.library,CCS.module,ccs,ccsSignatures⟩
  | .ccsRec => ⟨CCSRec.library,CCSRec.module,ccsRec,ccsRecSignatures⟩
  | .ccsRep => ⟨CCSRep.library,CCSRep.module,ccsRep,ccsRepSignatures⟩
  | .ambientNu => ⟨MobileAmbientsNu.library,MobileAmbientsNu.module,ambientNu,ambientNuSignatures⟩
  | .ambientComm => ⟨MobileAmbientsComm.library,MobileAmbientsComm.module,ambientComm,ambientCommSignatures⟩

set_option maxHeartbeats 5000000
set_option cbv.maxSteps 2500000
set_option maxRecDepth 16384

theorem emit (c : Calculus) :
    let p := presentation c
    ∃ out, ModuleProgram.compileAt p.library p.source (.base "Proc") [] = .ok out ∧
      out.entry.language = p.language ∧ out.entry.signatures = p.signatures := by
  cases c with
  | rho => exact ModuleProgram.emits_of_readings rho_loaded rho_signatures (by decide_cbv)
  | pi => exact ModuleProgram.emits_of_readings pi_loaded pi_signatures (by decide_cbv)
  | ccs => exact ModuleProgram.emits_of_readings ccs_loaded ccs_signatures (by decide_cbv)
  | ccsRec => exact ModuleProgram.emits_of_readings ccsRec_loaded ccsRec_signatures (by decide_cbv)
  | ccsRep => exact ModuleProgram.emits_of_readings ccsRep_loaded ccsRep_signatures (by decide_cbv)
  | ambientNu => exact ModuleProgram.emits_of_readings ambientNu_loaded ambientNu_signatures (by decide_cbv)
  | ambientComm => exact ModuleProgram.emits_of_readings ambientComm_loaded ambientComm_signatures (by decide_cbv)

open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (relationArgTypes? RowSorted)

/-- From the file, the selected Proc program agrees with the sorted source
moves, reachability modulo equations, and the Transform semantics of the
compiler's actual output. External queries retain their authored signatures. -/
theorem correct (c : Calculus) (env : RelationEnv)
    (rows : ∀ {rel : String} {asked answer : List Pattern} {types : List TypeExpr},
      relationArgTypes? (presentation c).signatures rel asked.length = some types →
      answer ∈ env.tuples rel asked → RowSorted (presentation c).language FreeTypeContext.empty types answer)
    (data : Uniform.QueryPremises.DataRows env (presentation c).language) :
    let p := presentation c
    ∃ out, ModuleProgram.compileAt p.library p.source (.base "Proc") [] = .ok out ∧
      Uniform.CompiledGSLT.RunsAsSortedGSLT env p.language p.language.eraseBinderMetadata (.base "Proc") [] ∧
      Uniform.EquationRules.compile p.language [] = .ok out.rules := by
  obtain ⟨out,emitted,lang,sigs⟩ := emit c
  have admissible : out.entry.SortedRows env := by
    intro rel args row types signature member
    rw [sigs] at signature
    rw [lang]
    exact rows signature member
  have result := ModuleProgram.correct emitted env admissible (lang.symm ▸ data)
  exact ⟨out,emitted,by simpa only [lang] using result⟩

end Mettapedia.GSLT.Compilation.AuthoredProcPrograms

end
