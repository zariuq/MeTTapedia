module

public import Mettapedia.GSLT.Compilation.Correctness.Observations.PositiveMovements

/-!
# At what scale does a family preserve movement?

Read a state by asking its reflexive equation. This recovers the action
on states from the action on claims, including across a change of index.
A step in the diagram can then mean a single transition, a run modulo
equations, or a path through different displays. The choice is uniform
over the family. Only the listed generators need to be checked.

The indexing category is presented. Filteredness is required of its
quotient by the authored equations, which need not hold in the free
category of words.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation.Positive

open _root_.CategoryTheory
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open PresentedRoutes IndCompiler IndCompiler.Contextual DependentJudgments
open Receiving (ActionOf PositiveImages positive positive_image positive_observed)
open Program (Reads Reading)
open Motion (observe)

open Mettapedia.GSLT.Control.ListedStageRoutes (listed)
open OperationalColimits (inject theory Test)

variable {A B : Program}

/-- The equations remain fixed at each scale. -/
def graph (r : Reading A) : GSLT where
  Term := A.State
  equations := A.sourceGraph.equations
  rewrites := r.step
  rewrites_resp_left h p :=
    ⟨_,r.around (A.sourceGraph.equations.iseqv.symm h) p (.refl _),.refl _⟩
  rewrites_resp_right p h := r.around (.refl _) p h

namespace Family

variable {J K : Type} [SmallCategory J] [SmallCategory K] [DecidableEq J] [DecidableEq K]
    {P : Presentation J} {Q : Presentation K} (F : Family P) {T : Family Q}

variable {F} in
/-- The receiving vertex and both continuations are chosen before the
state. Agreement on just the endpoints used by one question would be weaker. -/
theorem Change.later_states (c : F.Change T) {i j : J} (u : i ⟶ j)
    (h : listed P.arrows u) :
    ∃ (k : K) (l : c.landing j ⟶ k) (r : c.landing i ⟶ k), ∀ x,
      (T.action l).state ((c.leg j).state ((F.action u).state x)) =
        (T.action r).state ((c.leg i).state x) := by
  obtain ⟨k,l,r,same⟩ := c.later u h
  refine ⟨k,l,r,point_eq_of_claim_eq (A := F.input i) (B := T.input k)
    (claim₁ := (T.action l).claim ∘ (c.leg j).claim ∘ (F.action u).claim)
    (claim₂ := (T.action r).claim ∘ (c.leg i).claim) ?_ ?_ same⟩
  · exact fun _ _ _ e => maps_equation _ _ _ _ (maps_equation _ _ _ _ (maps_equation _ _ _ _ e))
  · exact fun _ _ _ e => maps_equation _ _ _ _ (maps_equation _ _ _ _ e)

variable (free : P.Free) (r : ∀ A : Program, Reading A)

/-- A generator maps edges at the chosen scale to edges at that scale. -/
def Carries : Prop :=
  ∀ {i j} (u : i ⟶ j), listed P.arrows u →
    ∀ {x y}, (r (F.input i).program).step x y →
      (r (F.input j).program).step ((F.action u).state x) ((F.action u).state y)

theorem carries_paths : F.Carries Reading.any :=
  fun _ h _ _ edge => (atScale (F.localImages _ h)).path edge

theorem carries_runs (localRuns : ∀ {i j} (u : i ⟶ j), listed P.arrows u →
    PositiveImages (F.action u) (.run (F.input j).program)) : F.Carries Reading.run :=
  fun _ h _ _ edge => (expansions (localRuns _ h)).mapPath edge

theorem carries_steps (single : ∀ {i j} (u : i ⟶ j), listed P.arrows u →
    PositiveImages (F.action u) (.one (F.input j).program)) : F.Carries Reading.one :=
  fun _ h _ _ edge => (steps (single _ h)).mapStep edge

variable {r} (keeps : F.Carries r)

def movement (keeps : F.Carries r) {i j : J} (u : i ⟶ j) :
    OperationalTranslation (graph (r (F.input i).program)) (graph (r (F.input j).program)) where
  mapTerm := (F.action u).state
  mapEquiv := (F.preserves free u).conversion
  mapStep := by
    induction free.generated u with
    | of u hu => exact keeps u hu
    | id => intro x y h; erw [F.state_unit,F.state_unit]; exact h
    | comp_of u v _ hv ih =>
      intro x y h
      erw [F.state_comp,F.state_comp]
      exact keeps v hv (ih h)

def dynamics (keeps : F.Carries r) : J ⥤ OperationalTheory where
  obj i := ⟨graph (r (F.input i).program)⟩
  map u := F.movement free keeps u
  map_id i := OperationalTranslation.ext (funext (F.state_unit i))
  map_comp u v := OperationalTranslation.ext (funext (F.state_comp u v))

theorem respects_dynamics : P.Respects (F.dynamics free keeps) :=
  fun _ _ u v h => OperationalTranslation.ext (funext (F.state_agree u v h))

variable (support : P.Supported)

noncomputable def system :=
  (P.diagram free support (F.dynamics free keeps) (F.respects_dynamics free keeps)).F

variable {V E : Type*} [Finite V] [Finite E] {S : Finset J} {links : List Nat}
    (inside : P.Inside S links) (origin : V → J) (mem : ∀ v, origin v ∈ S)
    (x : ∀ v, (F.input (origin v)).program.State) (src dst : E → V)

include inside in
/-- Every finite positive observation graph can be decided positively
at a common receiving stage exactly when it holds in the limit. The
same word is used at every occurrence of an origin. -/
theorem common_stage (ask : E → Test) :
    let D := F.system free keeps support
    (∀ e, (ask e).holds (theory D)
      (inject D (P.project.obj (origin (src e))) (x (src e)))
      (inject D (P.project.obj (origin (dst e))) (x (dst e)))) ↔
    ∃ k word legs, P.Certified S links k word legs ∧ (F.input k).Witnessed ∧ ∀ e,
      (ask e).holds (graph (r (F.input k).program))
        ((F.action (legs _ (mem (src e)))).state (x (src e)))
        ((F.action (legs _ (mem (dst e)))).state (x (dst e))) := by
  intro D
  refine (P.network free support D inside origin mem x src dst ask).trans ?_
  refine exists_congr fun k => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right (fun _ => ?_)
  rw [and_iff_right (F.input k).witnessed]
  rfl

#print axioms Change.later_states
#print axioms common_stage

end Family
end Mettapedia.GSLT.FamilyInterpretation.Positive
