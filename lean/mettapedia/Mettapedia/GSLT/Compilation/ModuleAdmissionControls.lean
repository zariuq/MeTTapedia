module

public import Mettapedia.GSLT.Compilation.ModuleAdmission
public import Mettapedia.GSLT.Compilation.ModuleProgramControls

/-! # Public admission at the ordinary and indexed module entries -/

@[expose] public section

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 2000000
namespace Mettapedia.GSLT.Compilation.ModuleAdmission.Controls

open Mettapedia.GSLT.LanguageDef
open IndexedOperations.Corpus
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeNaturalVectorFamilies
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions
open DependentSignatures.StructuralTreeFolds (wire)

private def needsIndexed : Except ModuleSource.Error ModuleProgram.Entry → Bool
  | .error .requiresIndexedAdmission => true
  | _ => false

private theorem need {x} (h : needsIndexed x = true) : x = .error .requiresIndexedAdmission := by
  cases x with
  | ok => cases h
  | error e => cases e <;> first | rfl | cases h

/-- The same ordinary entry compiled by the public runner is returned
under either indexed-interface policy. -/
theorem retry_ordinary (policy : InterfacePolicy) :
    ∃ (out : ModuleProgram.Output (.base "State")),
      prepare policy ModuleProgramControls.RetryProcess.library ModuleProgramControls.RetryProcess.module =
        .ok (.ordinary out.entry) ∧ ModuleProgramControls.program = .ok out := by
  have accepted := ModuleProgramControls.admitted
  cases h : ModuleProgramControls.program with
  | error _ => rw [h] at accepted; cases accepted
  | ok p => exact ⟨p,(ordinary_iff ..).mpr ((ModuleProgram.compileAt_iff ..).mp h).1,rfl⟩

theorem append_prepared :
    prepare .registeredDefault [] Append.original = .ok (.indexed ⟨.registered,Append.source,.append⟩) :=
  (indexed_iff ..).mpr ⟨need (by decide_cbv), originals.1⟩

theorem missing_entry_is_preserved :
    prepare .registeredDefault [] ⟨[], "NoEntry", [], none⟩ = .error (.source .noEntry) := by
  apply source_error
  · simp [ModuleProgram.read,ModuleSource.withEntry]
    rfl
  · intro impossible; cases impossible

theorem malformed_interface :
    prepare .registeredDefault [] Append.wrong = .error .indexedInterface := by
  have indexedSource : ModuleProgram.read [] Append.wrong = .error .requiresIndexedAdmission := need (by decide_cbv)
  exact indexed_refusal indexedSource wrong_interface_refused (by decide_cbv)

/-- At one free Nat binder the registered program reads that binder from its
actual input. The open AddZero row uses a different rule and context than
the closed AppendCons example. -/
theorem append_open_add :
    ∃ selection : Selection, prepare .registeredDefault [] Append.original = .ok (.indexed selection) ∧
      ∃ machine, selection.atContext (.snoc (.nil : Tower.Ctx 0) natTm) 96 = machine ∧
        (wire 1).store (natTm,(.var 0 : Tower.Tm 1)) ∈ Executable.successors machine.hooks machine.rows
          ((wire 1).store (natTm,Programs.add zeroTm (.var 0))) := by
  refine ⟨_,append_prepared,Append.atContext (.snoc (.nil : Tower.Ctx 0) natTm) 96,?_,?_⟩
  · rfl
  · exact Append.open_add

section
open scoped ModuleSource.Commands
#module_file "../../../../../metta/gslt/module/IndexedNatVec.module"
end

def node (name : String) (xs : List ModuleSource.InductiveSyntax.Term := []) :
    ModuleSource.InductiveSyntax.Term := xs.foldl .app (.name name)

/-- A one-element vector is accepted at length one and rejected at zero.
Both answers are computed through the public entry of the rule-free file. -/
theorem indexed_data_length :
    (match prepare .strict IndexedNatVec.library IndexedNatVec.module with
     | .ok (.indexedData p) =>
       let v := node "Cons" [node "Nat",node "Zero",node "Zero",node "Nil" [node "Nat"]]
       some (p.answer? v (node "Vec" [node "Nat",node "Succ" [node "Zero"]]),
             p.answer? v (node "Vec" [node "Nat",node "Zero"]))
     | _ => none) = some (some true,some false) := by decide_cbv

end Mettapedia.GSLT.Compilation.ModuleAdmission.Controls
