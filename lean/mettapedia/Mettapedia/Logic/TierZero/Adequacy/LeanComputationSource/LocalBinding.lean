module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProjectionInstances
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EliminationReadings
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Local typing from the variable clause

A context records a binding. The diagonal conversion judgment is a
consequence of the variable clause in the authored logic.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace LocalBinding

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open GuardedPremises (Query Facts unit empty)
open Ordinary (From)
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open scoped UnseenValues
open UnseenValues (convert convertAt)
open Elimination (bindsAt)
open Introductions (Predicate)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}
  [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Predicate B}

/-- Introduction from a selected list of clauses. Unlike inversion,
introduction does not require the list to exhaust a judgment. -/
theorem included {atSites : List Nat}
    {rs : List (Reading (withRules logicText (part logicText.rules atSites)))}
    (read : readings (withRules logicText (part logicText.rules atSites)) = .ok rs)
    (bound : atSites.all (Nat.blt · logicText.rules.length) = true)
    (closed : (pageOf logicText).Closed B D) (C : GuardedPremises.Interpretation B) :
    ∀ a ∈ rs, a.Holds B C D := by
  have known := ((closed_iff_readings (readings_found logic_coded.1) B C D).mp
    ((closedOf_split _ C (ofClaims_of_fits fits_logic) D).mp
      (((pageOf logicText).closed_logic B C D).mpr closed))).2
  exact (Introductions.selected read bound C D).mp fun a h => known a (mem_of_part h)

def sites : List Nat := evaluated% (["Var"].map names.idxOf)

noncomputable def clause : ProjectionInputs.Rule sites :=
  let E := scope (names := []) [("x", expr), ("T", expr)] [("x",0),("T",0)]
  let x : T (unknowns E) [] expr := .op (.inr (.mk (0 : Fin 2))) .nil
  let t : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk [] E ([premise [] (bindsAt noSorts x t)], convert x x t)

theorem read :
    readings (withRules logicText (part logicText.rules sites)) = .ok [clause] := by
  kernel_reflexivity

theorem use (hs : Facts Judged B Γ) (σ : Parameter [] → Ty H V)
    (θ : Given clause σ B Γ) :
    let x : T B Γ expr := kernel! θ (0 : Fin 2)
    let t : T B Γ expr := kernel! θ (1 : Fin 2)
    Goes C D hs clause σ θ ↔
      (D ⟨Γ, hs, bindsAt noSorts x t⟩ → D ⟨Γ, hs, convert x x t⟩) := by
  intro x t
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ, writtenHyps hs, bindsAt (image σ) (written x) (written t)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ), writtenHyps_eq, written_eq, written_eq])
  · exact .trans (b := convertAt (image σ) (written x) (written x) (written t))
      (by kernel_rfl) (by rw [sorts_none (image σ), written_eq, written_eq])

theorem lookup {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Γ}
    {x t : T B Γ expr} (localTy : bindsAt noSorts x t ∈ hs) :
    From A ⟨Γ, hs, convert x x t⟩ := by
  obtain ⟨C⟩ := exists_interpretation B
  have holds := included (D := From A) read (by kernel_reflexivity)
    (pageOf logicText).derivesBy_closed C clause List.mem_cons_self
  exact (use hs noSorts (two (kernel! x) (kernel! t))).mp (holds _ _ _ hs)
    ((pageOf logicText).derivesBy_closed.hypothesis localTy)

end LocalBinding
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
