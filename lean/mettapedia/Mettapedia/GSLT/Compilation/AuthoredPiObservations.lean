module

public import Mettapedia.GSLT.Compilation.CommittedStoppingControls
public import Mettapedia.GSLT.Compilation.ElaboratedOperationalCorrespondence

/-! # Observable physical commits of the authored π calculus

The module elaborator writes the core binding declarations onto its
actual output. Transport along that theorem places the physical swap
and communication word at the unmodified public compiler entry.
-/

@[expose] public section

namespace Mettapedia.GSLT.Compilation.AuthoredPiObservations

open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.CoreReduction (withCoreDeclarations)
open Mettapedia.GSLT.Corpus (pi piCanonical pi_loaded pi_canonical)
open Mettapedia.GSLT.Compilation.Uniform
open TypedEquationsPiCalculus (piCore piCore_reduced piDeclaredCanonical coreDeclarations_canonical pi_compiledGSLT)
open DeclaredExchangeControls (written swapped communicated)
open TypedCorrespondenceModules (procSort)
open DemandRules (premiseRelations)
open EquationRules (placeRow moves)
open DemandTransformation (runRules current)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Presentation.Schematic (SState)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines (ReadsBag)

theorem declarations : withCoreDeclarations pi piCore = pi :=
  ElaboratedOperationalCorrespondence.declarations (library := Corpus.PiCalc.library) (module := Corpus.PiCalc.module)
    pi_loaded piCore_reduced (by decide_cbv)

theorem canonical : piDeclaredCanonical = piCanonical := by
  have equal := coreDeclarations_canonical
  rw [declarations] at equal
  exact equal.symm.trans pi_canonical

theorem compiled : CompiledGSLT.RunsAsSortedGSLT RelationEnv.empty pi piCanonical procSort [] := by
  simpa only [declarations,canonical] using pi_compiledGSLT

/-- An execution of the actual program returned for Pi.module publishes
the exchanged process and then the communication result, in order. -/
theorem exchange_then_comm {O : Type} [DecidableEq O] [Infinite O] :
    ∃ program, EquationRules.compile pi [] = .ok (runRules program moves) ∧
      ∀ physical : SState O, ReadsBag physical {current (placeRow [] procSort written)} →
        ∃ finish, DemandCommitTraces.Occurrences.Observed (premiseRelations RelationEnv.empty piCanonical)
          program moves physical [placeRow [] procSort swapped,placeRow [] procSort communicated] finish := by
  simpa only [declarations,canonical] using (CommittedStoppingControls.physical_exchange_then_comm (O := O))

end Mettapedia.GSLT.Compilation.AuthoredPiObservations
