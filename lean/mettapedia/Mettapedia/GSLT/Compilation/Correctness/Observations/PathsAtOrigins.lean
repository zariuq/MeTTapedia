module

public import Mettapedia.GSLT.Compilation.Correctness.Families.ConeSupport
public import Mettapedia.GSLT.Compilation.Correctness.Observations.FamilyReindexing
public import Mettapedia.GSLT.Core.OperationalColimitPathReflection

/-!
# Operational meaning of a question with two origins

A statement about a path is a claim of the inference system. Its two
ends are also points of the operational system. In the limit it suffices
to identify the ends at any common receiver. They need not be written
in the same module, and a route to the receiver may expand or erase
actions.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation.Positive.Family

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

open OperationalColimits (inject theory Test inject_along stage_relation_same_route_iff)

variable {J : Type} [SmallCategory J] [DecidableEq J] {P : Presentation J}
    (F : Family P) (free : P.Free) (support : P.Supported)
    {r : ∀ A : Program, Reading A} {i j k : J}

/-- Even if two facts about a common point are first witnessed on
different routes, filteredness provides a single route for both ends. -/
theorem later_test (keeps : F.Carries r) (c : Test) (x y : (F.input i).program.State) :
    let D := F.system free keeps support
    c.holds (theory D) (inject D (P.project.obj i) x) (inject D (P.project.obj i) y) ↔
      ∃ (j : J) (u : i ⟶ j), c.holds (graph (r (F.input j).program))
        ((F.action u).state x) ((F.action u).state y) := by
  intro D
  let _ := P.filtered free support
  refine (c.local_iff D).trans ((stage_relation_same_route_iff D _
    (fun {_ _} f {_ _} h => c.carry (D.map f) h) x y).trans ?_)
  constructor
  · rintro ⟨⟨j⟩,f,proof⟩
    obtain ⟨u,rfl⟩ := P.project.map_surjective (X := i) (Y := j) f
    exact ⟨j,u,proof⟩
  · rintro ⟨j,u,proof⟩
    exact ⟨P.project.obj j,P.project.map u,proof⟩

theorem path_in_limit {q : (F.input k).Claim} {x y : (F.input k).program.State}
    (path : observe q.val = .path x.val y.val) :
    let D := F.system free F.carries_paths support
    F.Holds free support k q ↔ Test.contraction.holds (theory D)
      (inject D (P.project.obj k) x) (inject D (P.project.obj k) y) := by
  refine (F.facts_iff free support q).trans
    (Iff.trans ?_ (F.later_test free support F.carries_paths .contraction x y).symm)
  refine exists_congr fun j => exists_congr fun u => ?_
  have image : observe ((F.action u).claim q).val =
      .path ((F.action u).state x).val ((F.action u).state y).val := by
    rw [ActionOf.shape,path]
    rfl
  exact (and_iff_right (positive_observed (by rw [image]; nofun))).trans (Reads.path_iff image)

theorem equation_in_limit {q : (F.input k).Claim} {x y : (F.input k).program.State}
    (eq : observe q.val = .equation x.val y.val) :
    let D := F.system free F.carries_paths support
    F.Holds free support k q ↔ Test.equivalent.holds (theory D)
      (inject D (P.project.obj k) x) (inject D (P.project.obj k) y) := by
  refine (F.facts_iff free support q).trans
    (Iff.trans ?_ (F.later_test free support F.carries_paths .equivalent x y).symm)
  refine exists_congr fun j => exists_congr fun u => ?_
  have image := maps_equation (F.action u) q x y eq
  exact (and_iff_right (positive_observed (by rw [image]; nofun))).trans (Reads.equation_iff image)

/-- The comparison is independent of which common stage and which two
words make the question. It is the equality of represented points
that matters here, without any requirement of injectivity. -/
theorem path_at_origins (u : i ⟶ k) (v : j ⟶ k)
    (x : (F.input i).program.State) (y : (F.input j).program.State)
    {q : (F.input k).Claim}
    (path : observe q.val = .path ((F.action u).state x).val ((F.action v).state y).val) :
    let D := F.system free F.carries_paths support
    F.Holds free support k q ↔ Test.contraction.holds (theory D)
      (inject D (P.project.obj i) x) (inject D (P.project.obj j) y) := by
  intro D
  rw [inject_along D (P.project.map u) x,inject_along D (P.project.map v) y]
  exact F.path_in_limit free support path

#print axioms later_test
#print axioms path_at_origins
#print axioms equation_in_limit

end Mettapedia.GSLT.FamilyInterpretation.Positive.Family
