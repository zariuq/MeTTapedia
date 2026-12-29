module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Ordinary
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr

/-!
# Ordinary declarations, with their actual terms and binders

The five readings below are compared with the clauses of the imported
source. The statements about their uses are for an arbitrary context
and an arbitrary interpretation of the judgments.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false


namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Fields)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts Local unit empty)
open SuppliedJudgments (moved answer)
open CodedDerivations
open FamilyFormation
open ParametricSource (objects)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J name scheme issued issuedAt Policy policy admitted checked publishing image)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

open UnseenValues (expr level value assumed defined proved hidden saying forLevels convert sameLevel
  sayingAt assumedAt definedAt provedAt hiddenAt forLevelsAt convertAt sameLevelAt sortAt zeroAt prop
  operationOf firstOf secondOf saysOperation levelsOperation)
open scoped UnseenValues

namespace Ordinary

open Articles (admittedAt policyAt)

abbrev sourceRules : List (Scheme H ParametricDecode.Rule) := part logicText.rules positions

variable {U : Type} {F : Frame (Constructor.signature Terms U)} {Γ : List (Ty H U)}

abbrev sort (l : T F Γ level) : T F Γ expr := sortAt noSorts l

def axiomReading : Reading (withRules logicText sourceRules) :=
  let E := scope (names := []) [("T", expr), ("l", level)]
  let A : T (unknowns E) [] expr := .op (.inr (.mk (0 : Fin 2))) .nil
  let l : T (unknowns E) [] level := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk [] E ([premise [] (convert A A (sort l))], admitted Policy.open.term (saying A assumed))

def bodyReading (hide : Bool) : Reading (withRules logicText sourceRules) :=
  let E := scope (names := []) [("p", policy), ("T", expr), ("v", expr), ("l", level)]
  let p : T (unknowns E) [] policy := .op (.inr (.mk (0 : Fin 4))) .nil
  let A : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 4))) .nil
  let v : T (unknowns E) [] expr := .op (.inr (.mk (2 : Fin 4))) .nil
  let l : T (unknowns E) [] level := .op (.inr (.mk (3 : Fin 4))) .nil
  .mk [] E ([premise [] (convert A A (sort l)), premise [] (convert v v A)],
    admitted p (saying A (if hide then hidden v else defined v)))

def theoremReading : Reading (withRules logicText sourceRules) :=
  let E := scope (names := []) [("p", policy), ("T", expr), ("v", expr)]
  let p : T (unknowns E) [] policy := .op (.inr (.mk (0 : Fin 3))) .nil
  let A : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 3))) .nil
  let v : T (unknowns E) [] expr := .op (.inr (.mk (2 : Fin 3))) .nil
  .mk [] E ([premise [] (convert A A prop), premise [] (convert v v A)], admitted p (saying A (proved v)))

def polyReading : Reading (withRules logicText sourceRules) :=
  let E := scope (names := []) [("p", policy), ("S", .arrow level scheme)]
    [("S", 1), ("S", 1), ("p", 0), ("S", 0)]
  let p {Γ} : T (unknowns E) Γ policy := .op (.inr (.mk (0 : Fin 2))) .nil
  let S : T (unknowns E) [level] scheme := .op (.inr (.mk (1 : Fin 2))) (.cons (.var .zero) .nil)
  .mk [] E ([.claim ⟨[level], [sameLevel (.var .zero) (.var .zero)], admitted p S⟩], admitted p (forLevels S))

abbrev fiveReadings := [axiomReading, bodyReading false, theoremReading, bodyReading true, polyReading]

theorem five_read : readings (withRules logicText sourceRules) = .ok fiveReadings := by kernel_reflexivity

theorem present : fiveReadings = (part (found logicText) positions).map (·.within sourceRules) := by
  have inside : ∀ i ∈ positions, i < logicText.rules.length := by
    have result : positions.all (Nat.blt · logicText.rules.length) = true := by kernel_reflexivity
    exact fun i mem => Nat.blt_eq.mp (List.all_eq_true.mp result i mem)
  exact Except.ok.inj (five_read.symm.trans (readings_part logic_coded.1 inside))

variable {V : Type} [DecidableEq V] {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}
  {C : GuardedPremises.Interpretation B} {D : Query Judged B → Prop}

section
variable (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V)

theorem axiom_use (θ : Given axiomReading σ B Ω) :
    let A : T B Ω expr := kernel! θ (0 : Fin 2)
    let l : T B Ω level := kernel! θ (1 : Fin 2)
    Goes C D hs axiomReading σ θ ↔
      (D ⟨Ω, hs, convert A A (sort l)⟩ → D ⟨Ω, hs, admitted Policy.open.term (saying A assumed)⟩) := by
  intro A l
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω, writtenHyps hs, convertAt (image σ) (written A) (written A)
      (sortAt (image σ) (written l))⟩) (by kernel_rfl)
      (by rw [sorts_none (image σ), writtenHyps_eq, written_eq, written_eq])
  · exact .trans (b := admittedAt (image σ) (policyAt (image σ) .open)
      (sayingAt (image σ) (written A) (assumedAt (image σ)))) (by kernel_rfl)
      (by rw [sorts_none (image σ), written_eq])

theorem poly_use (θ : Given polyReading σ B Ω) :
    let p : T B Ω policy := kernel! θ (0 : Fin 2)
    let S : T B (level :: Ω) scheme := kernel! θ (1 : Fin 2)
    Goes C D hs polyReading σ θ ↔
      (D ⟨level :: Ω, sameLevel (.var .zero) (.var .zero) :: FamilyFormation.below level hs,
        admitted (weaken (S := ParametricSource.ParameterTerms Terms B) p) S⟩ →
       D ⟨Ω, hs, admitted p (forLevels S)⟩) := by
  intro p S
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨level :: Ω, sameLevelAt (image σ) (.var .zero) (.var .zero) ::
        FamilyFormation.below level hs, admittedAt (image σ) (writtenBelow level p) (writtenAtVar S)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ), writtenBelow_eq, writtenAtVar_eq])
  · exact .trans (b := admittedAt (image σ) (written p) (forLevelsAt (image σ) (writtenAtVar S)))
      (by kernel_rfl) (by rw [sorts_none (image σ), written_eq, writtenAtVar_eq])


theorem body_use (hide : Bool) (θ : Given (bodyReading hide) σ B Ω) :
    let p : T B Ω policy := kernel! θ (0 : Fin 4)
    let A : T B Ω expr := kernel! θ (1 : Fin 4)
    let v : T B Ω expr := kernel! θ (2 : Fin 4)
    let l : T B Ω level := kernel! θ (3 : Fin 4)
    Goes C D hs (bodyReading hide) σ θ ↔
      (D ⟨Ω, hs, convert A A (sort l)⟩ ∧ D ⟨Ω, hs, convert v v A⟩ →
       D ⟨Ω, hs, admitted p (saying A (if hide then hidden v else defined v))⟩) := by
  intro p A v l
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω, writtenHyps hs, convertAt (image σ) (written A) (written A)
      (sortAt (image σ) (written l))⟩) (by kernel_rfl)
      (by rw [sorts_none (image σ), writtenHyps_eq, written_eq, written_eq])
  · exact .trans (b := ⟨Ω, writtenHyps hs, convertAt (image σ) (written v) (written v) (written A)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ), writtenHyps_eq, written_eq, written_eq])
  · refine .trans (b := admittedAt (image σ) (written p)
      (sayingAt (image σ) (written A) (if hide then hiddenAt (image σ) (written v) else
        definedAt (image σ) (written v)))) ?_ ?_
    · cases hide <;> kernel_rfl
    · rw [sorts_none (image σ), written_eq, written_eq, written_eq]

theorem theorem_use (θ : Given theoremReading σ B Ω) :
    let p : T B Ω policy := kernel! θ (0 : Fin 3)
    let A : T B Ω expr := kernel! θ (1 : Fin 3)
    let v : T B Ω expr := kernel! θ (2 : Fin 3)
    Goes C D hs theoremReading σ θ ↔
      (D ⟨Ω, hs, convert A A prop⟩ ∧ D ⟨Ω, hs, convert v v A⟩ →
       D ⟨Ω, hs, admitted p (saying A (proved v))⟩) := by
  intro p A v
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω, writtenHyps hs, convertAt (image σ) (written A) (written A)
      (sortAt (image σ) (zeroAt (image σ)))⟩) (by kernel_rfl)
      (by rw [sorts_none (image σ), writtenHyps_eq, written_eq])
  · exact .trans (b := ⟨Ω, writtenHyps hs, convertAt (image σ) (written v) (written v) (written A)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ), writtenHyps_eq, written_eq, written_eq])
  · exact .trans (b := admittedAt (image σ) (written p) (sayingAt (image σ) (written A)
      (provedAt (image σ) (written v)))) (by kernel_rfl)
      (by rw [sorts_none (image σ), written_eq, written_eq, written_eq])
end
end Ordinary
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
