module

public import Mettapedia.GSLT.Core.OperationalPathColimits
public import Mettapedia.GSLT.Core.OperationalColimitStageEqualityControls

/-! # Reflecting reachability through filtered growth

When a query names both terms at one stage, one outgoing route suffices to
witness a positive result in the colimit. A negative result at that stage
persists exactly when no outgoing route connects the two images. Step
lifting and reflection of equations are sufficient to use a local test.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.IndexedOperational.OperationalColimits

open CategoryTheory Mettapedia.GSLT.Ultrainfinite

universe u

variable {J : Type u} [SmallCategory J] [IsFilteredOrEmpty J]

/-- Equalize the two transports of a pair of terms that begins at one stage. -/
theorem stage_relation_same_route_iff (diagram : J ⥤ OperationalTheory.{u})
    (relation : StageRelation diagram)
    (carry : ∀ {i j : J} (f : i ⟶ j) {a b : (diagram.obj i).theory.Term},
      relation i a b → relation j ((diagram.map f).mapTerm a) ((diagram.map f).mapTerm b))
    {i : J} (a b : (diagram.obj i).theory.Term) :
    HasStageRelation diagram relation (inject diagram i a) (inject diagram i b) ↔
      ∃ j, ∃ f : i ⟶ j, relation j ((diagram.map f).mapTerm a) ((diagram.map f).mapTerm b) := by
  constructor
  · intro observes
    obtain ⟨mid, f, c, front, last⟩ := stage_relation_from_inject diagram relation carry a observes
    obtain ⟨common, g, h, equals⟩ := (inject_eq_iff_eventually_equal diagram c b).mp last
    obtain ⟨later, onward, same⟩ := IsFilteredOrEmpty.cocone_maps (f ≫ g) h
    let route := (f ≫ g) ≫ onward
    have starts : (diagram.map route).mapTerm a =
        (diagram.map (g ≫ onward)).mapTerm ((diagram.map f).mapTerm a) := by
      dsimp only [route]
      rw [Category.assoc, diagram.map_comp f (g ≫ onward)]
      rfl
    have ends : (diagram.map route).mapTerm b = (diagram.map (g ≫ onward)).mapTerm c := by
      dsimp only [route]
      rw [same, diagram.map_comp h onward, diagram.map_comp g onward]
      exact (congrArg (diagram.map onward).mapTerm equals).symm
    refine ⟨later, route, ?_⟩
    rw [starts, ends]
    exact carry (g ≫ onward) front
  · rintro ⟨j, f, atStage⟩
    exact ⟨j, _, _, (inject_along diagram f a).symm, (inject_along diagram f b).symm, atStage⟩

theorem path_between_along_iff (diagram : J ⥤ PathTheory.{u}) {i : J}
    (a b : (diagram.obj i).theory.Term) :
    Reduction (diagram ⋙ PathTheory.closure) (inject (diagram ⋙ PathTheory.closure) i a)
        (inject (diagram ⋙ PathTheory.closure) i b) ↔
      ∃ j, ∃ f : i ⟶ j, (diagram.obj j).theory.closure.Step
        ((diagram.map f).mapTerm a) ((diagram.map f).mapTerm b) :=
  (reduction_iff_has_stage_reduction (diagram ⋙ PathTheory.closure)).trans
    (stage_relation_same_route_iff (diagram ⋙ PathTheory.closure) _
      (fun {_ _} f {_ _} path => (diagram.map f).mapPath path) a b)

/-- A local negative observation survives precisely when every future image
still has no path between the two terms. -/
theorem absence_iff_along (diagram : J ⥤ PathTheory.{u}) {i : J}
    (a b : (diagram.obj i).theory.Term) :
    (¬ Reduction (diagram ⋙ PathTheory.closure) (inject (diagram ⋙ PathTheory.closure) i a)
        (inject (diagram ⋙ PathTheory.closure) i b)) ↔
      ∀ j (f : i ⟶ j), ¬ (diagram.obj j).theory.closure.Step
        ((diagram.map f).mapTerm a) ((diagram.map f).mapTerm b) := by
  simp only [path_between_along_iff, not_exists]

/-- Exactness at a stage is equivalent to reflection along each outgoing
route, for each pair of terms observed at that stage. -/
theorem path_exact_at_iff (diagram : J ⥤ PathTheory.{u}) {i : J}
    (a b : (diagram.obj i).theory.Term) :
    (Reduction (diagram ⋙ PathTheory.closure) (inject (diagram ⋙ PathTheory.closure) i a)
        (inject (diagram ⋙ PathTheory.closure) i b) ↔ (diagram.obj i).theory.closure.Step a b) ↔
      ∀ j (f : i ⟶ j), (diagram.obj j).theory.closure.Step
        ((diagram.map f).mapTerm a) ((diagram.map f).mapTerm b) →
          (diagram.obj i).theory.closure.Step a b := by
  rw [path_between_along_iff]
  constructor
  · intro exactAt j f path
    exact exactAt.mp ⟨j, f, path⟩
  · intro reflects
    constructor
    · rintro ⟨j, f, path⟩
      exact reflects j f path
    · intro path
      refine ⟨i, 𝟙 i, ?_⟩
      rw [diagram.map_id]
      exact path

/-- The two requirements control separate sources of new paths. Coverage
lifts real steps. Equation reflection brings back the endpoint equivalence. -/
theorem path_exact_at_of_covered (diagram : J ⥤ PathTheory.{u}) {i : J}
    (covers : ∀ j (f : i ⟶ j), StepCover (diagram.obj i).theory (diagram.obj j).theory
      (diagram.map f).mapTerm)
    (reflects : ∀ j (f : i ⟶ j) {a b : (diagram.obj i).theory.Term},
      (diagram.obj j).theory.Equiv ((diagram.map f).mapTerm a) ((diagram.map f).mapTerm b) →
        (diagram.obj i).theory.Equiv a b)
    (a b : (diagram.obj i).theory.Term) :
    Reduction (diagram ⋙ PathTheory.closure) (inject (diagram ⋙ PathTheory.closure) i a)
        (inject (diagram ⋙ PathTheory.closure) i b) ↔ (diagram.obj i).theory.closure.Step a b := by
  apply (path_exact_at_iff diagram a b).mpr
  rintro j f ⟨endPoint, path, finish⟩
  obtain ⟨preimage, encoded, lifted⟩ := (covers j f).liftMultiStep path
  rw [← encoded] at finish
  exact ⟨preimage, lifted, reflects j f finish⟩

/-- A reverse interpretation need only restore the old endpoints up to
equations. A target path may pass through terms outside the forward image. -/
theorem reflects_path_of_retraction {source target : GSLT.{u}}
    (forward : PathTranslation source target) (back : PathTranslation target source)
    (restores : ∀ a, source.Equiv (back.mapTerm (forward.mapTerm a)) a)
    {a b : source.Term} (path : target.closure.Step (forward.mapTerm a) (forward.mapTerm b)) :
    source.closure.Step a b := by
  have first : source.closure.Step a (back.mapTerm (forward.mapTerm a)) :=
    ⟨a, .refl a, source.equations.iseqv.symm (restores a)⟩
  exact source.closure.rewrites_resp_right
    (GSLT.closure_step_trans first (back.mapPath path)) (restores b)

theorem path_exact_at_of_retractions (diagram : J ⥤ PathTheory.{u}) {i : J}
    (returns : ∀ j (f : i ⟶ j), ∃ back : PathTranslation (diagram.obj j).theory (diagram.obj i).theory,
      ∀ a, (diagram.obj i).theory.Equiv (back.mapTerm ((diagram.map f).mapTerm a)) a)
    (a b : (diagram.obj i).theory.Term) :
    Reduction (diagram ⋙ PathTheory.closure) (inject (diagram ⋙ PathTheory.closure) i a)
        (inject (diagram ⋙ PathTheory.closure) i b) ↔ (diagram.obj i).theory.closure.Step a b := by
  apply (path_exact_at_iff diagram a b).mpr
  intro j f path
  obtain ⟨back, restores⟩ := returns j f
  exact reflects_path_of_retraction (diagram.map f) back restores path

/-- Regard a step-preserving transport as a path-preserving transport. -/
def asPathDiagram : OperationalTheory.{u} ⥤ PathTheory.{u} where
  obj a := ⟨a.theory⟩
  map f := ⟨f.mapTerm, f.mapEquiv, fun path => GSLT.closure_step_of_step (f.mapStep path)⟩
  map_id _ := PathTranslation.ext rfl
  map_comp _ _ := PathTranslation.ext rfl

namespace PathReflectionExamples

open PathTranslation.Examples

def contractLine : PathTranslation twoEdgeLine oneEdge where
  mapTerm x := decide (x.val = 2)
  mapEquiv same := congrArg (fun x : Fin 3 => decide (x.val = 2)) same
  mapStep := by
    intro a b step
    change a.val + 1 = b.val at step
    have beforeLast : a.val ≠ 2 := by
      have bounds := b.isLt
      omega
    change oneEdge.closure.Step (decide (a.val = 2)) (decide (b.val = 2))
    simp only [beforeLast, decide_false]
    by_cases last : b.val = 2
    · simp only [last, decide_true]
      exact GSLT.closure_step_of_step ⟨rfl, rfl⟩
    · simp only [last, decide_false]
      exact GSLT.closure_step_refl _

/-- The two-edge reading reflects reachability between the old endpoints.
Its first edge cannot lift to one on the old carrier. -/
theorem path_reflection_without_step_coverage :
    (∀ a b, twoEdgeLine.closure.Step (expandEdge.mapTerm a) (expandEdge.mapTerm b) →
      oneEdge.closure.Step a b) ∧ ¬ StepCover oneEdge twoEdgeLine expandEdge.mapTerm := by
  refine ⟨fun _ _ => reflects_path_of_retraction expandEdge contractLine ?_, ?_⟩
  · intro point
    cases point <;> rfl
  · intro covers
    have first : twoEdgeLine.Step (expandEdge.mapTerm false) (1 : Fin 3) := rfl
    obtain ⟨next, _, hitsMiddle⟩ := covers.liftStep first
    have outside : ∀ point, expandEdge.mapTerm point ≠ (1 : Fin 3) := by
      intro point
      cases point with
      | false =>
        change (0 : Fin 3) ≠ 1
        decide
      | true =>
        change (2 : Fin 3) ≠ 1
        decide
    exact outside next hitsMiddle

theorem constant_diagram_exact (system : PathTheory.{u}) {i : J} (a b : system.theory.Term) :
    let diagram := (Functor.const J).obj system
    Reduction (diagram ⋙ PathTheory.closure) (inject (diagram ⋙ PathTheory.closure) i a)
        (inject (diagram ⋙ PathTheory.closure) i b) ↔ system.theory.closure.Step a b :=
  path_exact_at_of_covered ((Functor.const J).obj system)
    (fun _ _ => StepCover.id system.theory) (fun _ _ {_ _} equation => equation) a b

private theorem direct_path_from_normal {S : GSLT.{u}} {a b : S.Term}
    (normal : S.IsNormalForm a) (proof : S.closure.Step a b) : S.Equiv a b := by
  obtain ⟨after, path, finish⟩ := proof
  have stays := GSLT.MultiStep.rec (S := S)
    (motive := fun x y _ => S.IsNormalForm x → x = y)
    (fun _ _ => rfl) (fun step _ _ stopped => (stopped ⟨_, step⟩).elim) path normal
  rw [stays]
  exact finish

theorem equality_collapse_creates_path :
    let diagram := Controls.merging ⋙ asPathDiagram
    (¬ (diagram.obj 0).theory.closure.Step true false) ∧
      Reduction (diagram ⋙ PathTheory.closure) (inject (diagram ⋙ PathTheory.closure) 0 true)
        (inject (diagram ⋙ PathTheory.closure) 0 false) := by
  let diagram := Controls.merging ⋙ asPathDiagram
  refine ⟨?_, (path_between_along_iff diagram true false).mpr ?_⟩
  · intro path
    have same := direct_path_from_normal (S := Controls.booleanCarrier.theory)
      (fun ⟨_, impossible⟩ => impossible) path
    exact Bool.noConfusion (show true = false from same)
  · obtain ⟨future, route, equal⟩ := Controls.merged_has_single_route_witness
    refine ⟨future, route, ?_⟩
    change (diagram.map route).mapTerm true = (diagram.map route).mapTerm false at equal
    rw [equal]
    exact GSLT.closure_step_refl _

theorem new_edge_creates_path :
    let diagram := Controls.growing ⋙ asPathDiagram
    (¬ (diagram.obj 0).theory.closure.Step false true) ∧
      Reduction (diagram ⋙ PathTheory.closure) (inject (diagram ⋙ PathTheory.closure) 0 false)
        (inject (diagram ⋙ PathTheory.closure) 0 true) := by
  let diagram := Controls.growing ⋙ asPathDiagram
  refine ⟨?_, (path_between_along_iff diagram false true).mpr ?_⟩
  · intro path
    have same := direct_path_from_normal Controls.no_initial_step path
    exact Bool.noConfusion (show false = true from same)
  · let route := homOfLE (Nat.le_add_right 0 1)
    refine ⟨1, route, ?_⟩
    change (Controls.growingTheory 1).theory.closure.Step
      ((Controls.growing.map route).mapTerm false) ((Controls.growing.map route).mapTerm true)
    rw [show Controls.growing.map route = Controls.grow 0 from Functor.ofSequence_map_homOfLE_succ _ 0]
    exact GSLT.closure_step_of_step Controls.later_step

end PathReflectionExamples

#print axioms stage_relation_same_route_iff
#print axioms path_between_along_iff
#print axioms absence_iff_along
#print axioms path_exact_at_iff
#print axioms path_exact_at_of_covered
#print axioms path_exact_at_of_retractions
#print axioms PathReflectionExamples.path_reflection_without_step_coverage
#print axioms PathReflectionExamples.constant_diagram_exact
#print axioms PathReflectionExamples.equality_collapse_creates_path
#print axioms PathReflectionExamples.new_edge_creates_path

end Mettapedia.GSLT.IndexedOperational.OperationalColimits
