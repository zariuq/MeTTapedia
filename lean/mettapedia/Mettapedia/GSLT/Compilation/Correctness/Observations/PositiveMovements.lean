module

public import Mettapedia.GSLT.Compilation.Correctness.Families.PositiveTransport

/-!
# The operational content of a positive interpretation

Every checked route preserves conversion and positive paths.
A translation of the single-step graph requires an image at that
scale. A translation into the reflexive transitive closure requires
a run, which is stronger than an arbitrary change of display. These
distinctions apply to maps of families as well as a single arrow.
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

variable {A B : Program} {a : ActionOf A B} {x y : A.State} {R : Reading B}

/-- A reading specifies what a single action is allowed to become.
At every scale, an equation still has to become an equation. -/
def Preserves (a : ActionOf A B) (R : Reading B) :=
  ∀ q : A.Claim, positive A q → A.closed q → Reads R (a.claim q)

theorem atScale (images : PositiveImages a R) : Preserves a R :=
  fun _ pos proof => images.reads proof pos

theorem Route.preserves (h : Route a) : Preserves a (.any B) :=
  fun q pos proof => (h.send q ⟨pos,.proved proof⟩).2

theorem Family.preserves {J : Type} [SmallCategory J] [DecidableEq J]
    {P : Presentation J} (F : Family P) (free : P.Free) {i j : J} (u : i ⟶ j) :
    Preserves (F.action u) (.any (F.input j).program) :=
  fun q pos proof => (F.carry free u q ⟨pos,.proved proof⟩).2

namespace Preserves

variable (f : Preserves a R)
include f

theorem conversion (eq : A.sourceGraph.Equiv x y) :
    B.sourceGraph.Equiv (a.state x) (a.state y) := by
  change Relation.EqvGen (PathConversion.equation A.view A.closed) x y at eq
  induction eq with
  | rel l r e =>
    obtain ⟨q,read,done⟩ := e
    have same := (A.view_equation ..).mp read
    apply (Reads.equation_iff _).mp (f q (positive_observed (by rw [same]; nofun)) done)
    rw [ActionOf.shape,same]
    rfl
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih jh => exact .trans _ _ _ ih jh

theorem step (go : A.sourceGraph.Step x y) :
    R.step (a.state x) (a.state y) := by
  obtain ⟨l,r,before,⟨q,seen,proof⟩,after⟩ := go
  have observed := (A.view_step ..).mp seen
  refine R.around (f.conversion before)
    ((Reads.step_iff ?_).mp (f q (positive_observed (by rw [observed]; nofun)) proof))
    (f.conversion after)
  rw [ActionOf.shape,observed]
  rfl

theorem path (go : A.Reaches x y) :
    B.Reaches (a.state x) (a.state y) := by
  refine Relation.ReflTransGen.lift' a.state (fun l r ⟨q,seen,proof⟩ => ?_) _ _ go
  refine (Reads.path_iff ?_).mp (f q (positive_observed (by rw [seen]; nofun)) proof)
  rw [ActionOf.shape,seen]
  rfl

def paths : OperationalTranslation A.pathGraph B.pathGraph where
  mapTerm := a.state
  mapEquiv := f.conversion
  mapStep := f.path

def runs (limit : ∀ {s t}, R.step s t → B.sourceGraph.closure.Step s t) :
    PathTranslation A.sourceGraph B.sourceGraph where
  mapTerm := a.state
  mapEquiv := f.conversion
  mapStep go := limit (f.step go)

def operational (limit : ∀ {s t}, R.step s t → B.sourceGraph.Step s t) :
    OperationalTranslation A.sourceGraph B.sourceGraph where
  mapTerm := a.state
  mapEquiv := f.conversion
  mapStep go := limit (f.step go)

variable {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (W : Interface.Frames Tm Hom) (s : Obj) (prior : G)

theorem executed_step (go : (A.executionGraph W s prior).Step x y) :
    R.step (a.state x) (a.state y) := by
  exact f.step (((A.comparison W s prior).steps x y).mp go)

theorem executed_equation (eq : (A.executionGraph W s prior).Equiv x y) :
    (B.executionGraph W s prior).Equiv (a.state x) (a.state y) := by
  exact ((B.comparison W s prior).converts _ _).mpr
    (f.conversion (((A.comparison W s prior).converts x y).mp eq))

end Preserves

/-- Proper actions and runs give different translations even if they
have the same action on the terms. -/
def steps (h : PositiveImages a (.one B)) :
    OperationalTranslation A.sourceGraph B.sourceGraph :=
  (atScale h).operational (fun go => go)

def expansions (h : PositiveImages a (.run B)) :
    PathTranslation A.sourceGraph B.sourceGraph :=
  (atScale h).runs (fun go => go)

#print axioms Route.preserves
#print axioms Family.preserves
#print axioms Preserves.executed_step
#print axioms Preserves.executed_equation
#print axioms steps
#print axioms expansions

end Mettapedia.GSLT.FamilyInterpretation.Positive
