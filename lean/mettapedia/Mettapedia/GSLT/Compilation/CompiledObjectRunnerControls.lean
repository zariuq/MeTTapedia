module

public import Mettapedia.GSLT.Compilation.CompiledObjectRunner
public import Mettapedia.GSLT.Compilation.AuthoredPiObservations
public import Mettapedia.GSLT.Compilation.FiniteInference.RetryProcess

/-! # Authored π exchange and closed reachability on a finite process

The π query returns the swapped intermediate before the next query
returns its communication result. In the retry graph the trap has one
self-successor. Finishing that query certifies the absence of arrival.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.CompiledObjectRunner.Controls
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (nil_mem_collectionFreeContexts_empty)
open Mettapedia.GSLT.Corpus (pi piCanonical pi_canonical)
open Mettapedia.GSLT.Compilation.Uniform
open TypedCorrespondenceModules (procSort)
open TypedEquationsPiCalculus (piDeclaredCanonical)
open DeclaredExchangeControls (written swapped communicated writtenObject swappedObject communicatedObject)
open DemandTransformation (Clause)
open CompiledMoveObservations.Language (row)

/-- Two move queries submitted to the public runner on the parsed π language.
The demanded inputs and returned letters name the intermediate explicitly. -/
theorem pi_exchange_then_comm :
    ∃ fuel₁ table₁ answers₁ fuel₂ table₂ answers₂,
      CompiledDemandRunner.run RelationEnv.empty pi [] (EquationRules.placeRow [] procSort written) fuel₁ = .ok (table₁,answers₁) ∧
      EquationRules.placeRow [] procSort swapped ∈ answers₁ ∧
      CompiledDemandRunner.run RelationEnv.empty pi [] (EquationRules.placeRow [] procSort swapped) fuel₂ = .ok (table₂,answers₂) ∧
      EquationRules.placeRow [] procSort communicated ∈ answers₂ := by
  have canon := pi_canonical.trans AuthoredPiObservations.canonical.symm
  have verified : CompiledGSLT.RunsAsSortedGSLT RelationEnv.empty pi piDeclaredCanonical procSort [] :=
    AuthoredPiObservations.canonical.symm ▸ AuthoredPiObservations.compiled
  have installed := verified
  obtain ⟨p,stored,_,_⟩ := installed
  have returns := authored_run_iff verified stored nil_mem_collectionFreeContexts_empty canon
  obtain ⟨f₁,t₁,a₁,one,found₁⟩ := (returns writtenObject _).mpr
    ⟨swappedObject,rfl,Or.inr (Or.inl DeclaredExchangeControls.exchange_step)⟩
  obtain ⟨f₂,t₂,a₂,two,found₂⟩ := (returns swappedObject _).mpr
    ⟨communicatedObject,rfl,Or.inl DeclaredExchangeControls.swapped_sortedStep⟩
  exact ⟨f₁,t₁,a₁,f₂,t₂,a₂,one,found₁,two,found₂⟩

namespace Retry
open FiniteInference.RetryProcess (language object verified)

theorem lowered : (EquationRules.clausesOf language []).toOption.isSome = true := by
  obtain ⟨_,ok,_,_⟩ := verified
  simp [ok,Except.toOption]

def program := (EquationRules.clausesOf language []).toOption.get lowered

theorem stored : EquationRules.clausesOf language [] = .ok program := by
  obtain ⟨p,ok,_,_⟩ := verified
  simp [program,ok,Except.toOption]

def stateRow (i : Fin 3) := EquationRules.placeRow [] (.base "State") (object i).val

def check (i j : Fin 3) (fuel depth : Nat) : PrefixVerdicts.Verdict :=
  classify RelationEnv.empty language program (stateRow i) (stateRow j) fuel depth

set_option maxHeartbeats 5000000 in
set_option cbv.maxSteps 2000000 in
set_option maxRecDepth 8192 in
theorem finite_controls :
    check 2 1 0 0 = .pending ∧ check 0 1 0 1 = .pending ∧
    check 2 1 8 0 = .no ∧ check 0 1 8 1 = .yes := by decide_cbv

/-- This negative covers every finite source path, including any number
of self-steps at the trap. The positive uses a genuine committed move. -/
theorem source_verdicts :
    ¬ ObjectReaches RelationEnv.empty language [] (.base "State") (object 2) (object 1) ∧
      ObjectReaches RelationEnv.empty language [] (.base "State") (object 0) (object 1) :=
  ⟨excluded_sound verified stored nil_mem_collectionFreeContexts_empty (object 2) (object 1) 8 0 finite_controls.2.2.1,
    (reached_iff verified stored nil_mem_collectionFreeContexts_empty _ _).mp ⟨1,8,finite_controls.2.2.2⟩⟩

end Retry
end Mettapedia.GSLT.Compilation.CompiledObjectRunner.Controls
