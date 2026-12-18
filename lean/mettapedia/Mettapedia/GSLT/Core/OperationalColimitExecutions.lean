module

public import Mettapedia.GSLT.Core.OperationalColimitStageFactorization
public import Mettapedia.GSLT.Core.ProofRelevantGSLT
public import Mettapedia.GSLT.Core.CoveredObservations

/-!
# Infinite executions in a filtered language

A step can first transport its input to a new stage and then fire there.
The projection forgetting the current stage covers all future moves.
Consequently an infinite execution lifts to a chain of stages with an
individual proof at every visit. No fixed stage need support the chain.

One-step observations have simpler quantifiers. Possibility and finite
reachability require one later stage. Universal successor tests and
the OSLF right adjoint require all later stages. Inevitability has to
use the entire changing system.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.IndexedOperational.OperationalColimits

open _root_.CategoryTheory
open Mettapedia.GSLT.ProofRelevant (StepEvidence)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis

universe u

variable {J : Type u} [SmallCategory J] (D : J ⥤ OperationalTheory.{u})

def advance (x y : StageTerm D) : Prop :=
  ∃ f : x.1 ⟶ y.1, (D.obj y.1).theory.Step ((D.map f).mapTerm x.2) y.2

abbrev advancing := equalityGSLT (StageTerm D) (advance D)

def project (x : StageTerm D) := inject D x.1 x.2

theorem advance_step {x y : StageTerm D} (h : advance D x y) :
    (theory D).Step (project D x) (project D y) := by
  obtain ⟨f,step⟩ := h
  unfold project
  rw [inject_along D f]
  exact (inclusion D y.1).mapStep step

/-- Only the firing is observable. Changing stage alone cannot produce
a move or an infinite computation. -/
def projectCover [IsFilteredOrEmpty J] : CoveredTranslation (advancing D) (theory D) where
  mapTerm := project D
  mapEquiv := by
    rintro a b (rfl : a = b)
    exact (theory D).equations.iseqv.refl _
  cover :=
    { mapStep := advance_step D
      liftStep := by
        rintro ⟨i,x⟩ z step
        obtain ⟨k,f,y,act,eq⟩ := (reduction_from_stage_iff D x z).mp step
        exact ⟨⟨k,y⟩,⟨f,act⟩,eq⟩ }

structure Execution (E : ∀ i, StepEvidence (D.obj i).theory) where
  state : ℕ → StageTerm D
  route : ∀ n, (state n).1 ⟶ (state (n + 1)).1
  fire : ∀ n, (E (state (n + 1)).1).Evidence ((D.map (route n)).mapTerm (state n).2)
    (state (n + 1)).2

/-- Retain the actual visits of a given chain. The choices of
orientations, proof graphs or other witnesses can differ at each visit. -/
theorem Execution.exists_iff (E : ∀ i, StepEvidence (D.obj i).theory) (v : ℕ → StageTerm D) :
    (∃ run : Execution D E, run.state = v) ↔ ∀ n, advance D (v n) (v (n+1)) := by
  constructor
  · rintro ⟨run,rfl⟩ n
    exact ⟨run.route n,(E _).erase (run.fire n)⟩
  · intro moves
    have perVisit (n : ℕ) : ∃ f : (v n).1 ⟶ (v (n+1)).1,
        Nonempty ((E (v (n+1)).1).Evidence ((D.map f).mapTerm (v n).2) (v (n+1)).2) := by
      obtain ⟨f,ok⟩ := moves n
      exact ⟨f,(E _).witness ok⟩
    choose links events using perVisit
    exact ⟨⟨v,links,fun n => Classical.choice (events n)⟩,rfl⟩

variable [IsFilteredOrEmpty J]

/-- Every input representative works, including one whose stage
offers no moves initially. The statement concerns entire streams. -/
theorem execution_iff (E : ∀ i, StepEvidence (D.obj i).theory)
    (x : StageTerm D) (path : ℕ → Term D) :
    (project D x = path 0 ∧ ∀ n, (theory D).Step (path n) (path (n + 1))) ↔
      ∃ run : Execution D E, run.state 0 = x ∧ ∀ n, project D (run.state n) = path n := by
  constructor
  · rintro ⟨start,steps⟩
    obtain ⟨v,h0,moves,values⟩ := (projectCover D).lift_stream x path start steps
    obtain ⟨run,rfl⟩ := (Execution.exists_iff D E v).mpr moves
    exact ⟨run,h0,values⟩
  · rintro ⟨run,rfl,observed⟩
    refine ⟨observed 0,fun n => ?_⟩
    rw [← observed,← observed]
    exact advance_step D ⟨run.route n,(E _).erase (run.fire n)⟩

variable (P : EquationPredicate (theory D)) {i : J} (x : (D.obj i).theory.Term)

abbrev restricted (j : J) := (inclusion D j).equationMap.pullback P

theorem eventually_possible :
    semanticDiamond (theory D) P (inject D i x) ↔
      ∃ j, ∃ f : i ⟶ j, semanticDiamond (D.obj j).theory (restricted D P j)
        ((D.map f).mapTerm x) := by
  refine (gsltDiamond_spec (theory D) P.val (inject D i x)).trans ?_
  constructor
  · rintro ⟨y,h,holds⟩
    obtain ⟨j,f,b,step,rfl⟩ := (reduction_from_stage_iff D x y).mp h
    exact ⟨j,f,(gsltDiamond_spec _ _ _).mpr ⟨b,step,holds⟩⟩
  · rintro ⟨j,f,yes⟩
    obtain ⟨b,step,holds⟩ := (gsltDiamond_spec _ _ _).mp yes
    exact ⟨_,(reduction_from_stage_iff D x _).mpr ⟨j,f,b,step,rfl⟩,holds⟩

theorem eventually_reachable :
    semanticReach (theory D) P (inject D i x) ↔
      ∃ j, ∃ f : i ⟶ j, semanticReach (D.obj j).theory (restricted D P j)
        ((D.map f).mapTerm x) := by
  constructor
  · rintro ⟨y,h,holds⟩
    obtain ⟨j,f,b,path,rfl⟩ := (multiStep_from_stage_iff D x y).mp h
    exact ⟨j,f,b,path,holds⟩
  · rintro ⟨j,f,b,path,holds⟩
    exact ⟨_,(multiStep_from_stage_iff D x _).mpr ⟨j,f,b,path,rfl⟩,holds⟩

theorem all_successors :
    allNext P (inject D i x) ↔
      ∀ j, ∀ f : i ⟶ j, allNext (restricted D P j) ((D.map f).mapTerm x) := by
  constructor
  · intro yes j f b step
    exact yes _ ((reduction_from_stage_iff D x _).mpr ⟨j,f,b,step,rfl⟩)
  · intro all y h
    obtain ⟨j,f,b,step,rfl⟩ := (reduction_from_stage_iff D x y).mp h
    exact all j f b step

theorem all_predecessors :
    semanticBox (theory D) P (inject D i x) ↔
      ∀ j, ∀ f : i ⟶ j, semanticBox (D.obj j).theory (restricted D P j)
        ((D.map f).mapTerm x) := by
  constructor
  · intro yes j f
    apply (gsltBox_spec _ _ _).mpr
    intro b step
    have h := (inclusion D j).mapStep step
    change (theory D).Step (inject D j b) (inject D j ((D.map f).mapTerm x)) at h
    rw [← inject_along D f] at h
    exact (gsltBox_spec _ _ _).mp yes _ h
  · intro all
    apply (gsltBox_spec _ _ _).mpr
    intro y h
    obtain ⟨j,a,b,s,t,step⟩ := (reduction_iff_has_stage_reduction D).mp h
    obtain ⟨k,f,c,first,rfl⟩ := stage_relation_from_inject D
      (fun l u v => (D.obj l).theory.Step v u)
      (fun {_ _} g {_ _} => (D.map g).mapStep) x ⟨j,b,a,t,s,step⟩
    exact (gsltBox_spec _ _ _).mp (all k f) c first

theorem inevitability :
    mustReach P (inject D i x) ↔
      InevitableObservation.Inevitable (advance D) (fun a => P (project D a)) ⟨i,x⟩ :=
  ((projectCover D).mustReach_iff P ⟨i,x⟩).symm

#print axioms execution_iff
#print axioms eventually_possible
#print axioms eventually_reachable
#print axioms all_successors
#print axioms all_predecessors
#print axioms inevitability

end Mettapedia.GSLT.IndexedOperational.OperationalColimits
