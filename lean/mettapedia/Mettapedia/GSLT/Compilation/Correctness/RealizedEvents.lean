module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentRealization

/-!
# Occurrences under filtered growth

The terms of a realized language identify representatives along every
interpretation. Its evidence can still name the stage, the local
endpoints, the proofs of each conversion and the reduction proof.
This is the observation of a dated proof. Identifying proofs after
transport would need a further action of stage maps on proofs.

There are two ways to erase an occurrence. On the source side it gives
a move derived in the ambient inference system. On the Transform side it
gives a step in the colimit of the compiled systems. The comparison keeps
all occurrence data, even when the map on endpoints is non-injective.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentReduction.Realization

open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.GSLT.ProofRelevant (ProofRelevantGSLT ExactTranslation StepEvidence)
open IndexedOperational.OperationalColimits (inject reduction_iff_has_stage_reduction)

variable (X : IndDiagram JudgmentReduction)

def ambient : GSLT where
  Term := State X
  equations := ⟨converted X, Relation.EqvGen.is_equivalence _⟩
  rewrites := move X
  rewrites_resp_left := by
    rintro x x' y same ⟨a,b,pre,fire,post⟩
    exact ⟨y,⟨a,b,.trans _ _ _ (.symm _ _ same) pre,fire,post⟩,.refl _⟩
  rewrites_resp_right := by
    rintro x y y' ⟨a,b,pre,fire,post⟩ same
    exact ⟨a,b,pre,fire,.trans _ _ _ post same⟩

abbrev output := IndexedOperational.OperationalColimits.theory (computation X)

abbrev Evidence := ∀ i : X.I, (X.F.obj i).State → (X.F.obj i).State → Type

structure Marked (E : Evidence X) (x y : State X) where
  stage : X.I
  first : (X.F.obj stage).State
  last : (X.F.obj stage).State
  origin : inject (computation X) stage first = x
  result : inject (computation X) stage last = y
  proof : E stage first last

variable {X} {E F : Evidence X}

/-- No choice of a canonical representative is involved in this map. -/
def occurrenceEquiv (atStage : ∀ i a b, E i a b ≃ F i a b) (x y : State X) :
    Marked X E x y ≃ Marked X F x y where
  toFun p := { p with proof := atStage p.stage p.first p.last p.proof }
  invFun p := { p with proof := (atStage p.stage p.first p.last).symm p.proof }
  left_inv := by rintro ⟨i,a,b,s,t,p⟩; simp
  right_inv := by rintro ⟨i,a,b,s,t,p⟩; simp

def sourceLabels (E : Evidence X) :=
  ∀ i a b, Nonempty (E i a b) ↔ (X.F.obj i).source.Step a b

def programLabels (F : Evidence X) :=
  ∀ i a b, Nonempty (F i a b) ↔ (X.F.obj i).program.Step a b

theorem erasure (erase : programLabels F) (x y : State X) :
    Nonempty (Marked X F x y) ↔ (output X).Step x y := by
  refine Iff.trans ?_ (reduction_iff_has_stage_reduction (computation X)).symm
  constructor
  · rintro ⟨⟨i,a,b,p,q,e⟩⟩
    exact ⟨i,a,b,p,q,(erase i a b).mp ⟨e⟩⟩
  · rintro ⟨i,a,b,p,q,h⟩
    obtain ⟨e⟩ := (erase i a b).mpr h
    exact ⟨⟨i,a,b,p,q,e⟩⟩

def stated (labels : sourceLabels E) : ProofRelevantGSLT where
  theory := ambient X
  steps := ⟨Marked X E,fun x y =>
    (erasure (F := E) (fun i a b =>
      (labels i a b).trans ((X.F.obj i).step_iff a b).symm) x y).trans
      (move_iff X x y).symm⟩

def observed (labels : programLabels F) : ProofRelevantGSLT where
  theory := output X
  steps := ⟨Marked X F,erasure labels⟩

def liftEvidence
    (left : ∀ i, StepEvidence (X.F.obj i).source)
    (right : ∀ i, StepEvidence (X.F.obj i).program)
    (atStage : ∀ i a b, (left i).Evidence a b ≃ (right i).Evidence a b) :
    ExactTranslation
      (stated (X := X) (E := fun i => (left i).Evidence) (fun i => (left i).erases_iff))
      (observed (X := X) (F := fun i => (right i).Evidence) (fun i => (right i).erases_iff)) where
  mapTerm := id
  mapEquiv := (conversion_iff X _ _).mp
  mapEvidence := fun {x y} p => occurrenceEquiv (X := X) atStage x y p
  liftEvidence := fun {x y} p => ⟨y,(occurrenceEquiv (X := X) atStage x y).symm p,⟨⟨rfl⟩⟩⟩
  evidenceEquiv := occurrenceEquiv (X := X) atStage
  evidenceEquiv_agrees := fun _ _ _ => rfl

variable (X)

/-- Replay complete ordered call traces, with their chosen stage. -/
def traces :=
  liftEvidence (X := X)
    (fun i =>
      let R := X.F.obj i
      (R.observable R.recorded R.sourceProof R.records).steps)
    (fun i =>
      let R := X.F.obj i
      (R.observable R.visited R.answer R.visits).steps)
    (fun i => (X.F.obj i).traces.evidenceEquiv)

/-- A graph may share subproofs and cite any earlier entry repeatedly. -/
def proofGraphs (read : ∀ i, ContextualPresentation.Enumeration (X.F.obj i).language) :=
  liftEvidence (X := X)
    (fun i =>
      let R := X.F.obj i
      (R.observable (R.graph (read i)) R.sourceProof (R.graphs (read i))).steps)
    (fun i =>
      let R := X.F.obj i
      (R.observable (R.executes (read i)) R.answer (R.executions (read i))).steps)
    (fun i => ((X.F.obj i).proofGraphs (read i)).evidenceEquiv)

#print axioms erasure
#print axioms traces
#print axioms proofGraphs

end Mettapedia.GSLT.Compilation.Correctness.JudgmentReduction.Realization
