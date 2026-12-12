module

public import Mettapedia.GSLT.Core.OperationalColimitStageFactorization
public import Mettapedia.GSLT.Core.GSLTConstructions
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Filtered colimits for maps that carry a step to a path

A path translation preserves equations and sends each source step to a
finite target path modulo equations. The same map of terms is an
operational translation between the reflexive-transitive closures.
Consequently a positive path observation in a filtered diagram has a
witness in one future stage, together with a route from its starting
stage. The observation here is reachability.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.IndexedOperational

open CategoryTheory
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)

universe u v w

structure PathTranslation (source : GSLT.{u}) (target : GSLT.{v}) where
  mapTerm : source.Term → target.Term
  mapEquiv : ∀ {a b}, source.Equiv a b → target.Equiv (mapTerm a) (mapTerm b)
  mapStep : ∀ {a b}, source.Step a b → target.closure.Step (mapTerm a) (mapTerm b)

namespace PathTranslation

variable {source : GSLT.{u}} {target : GSLT.{v}} {last : GSLT.{w}}

@[ext] theorem ext {first second : PathTranslation source target}
    (same : first.mapTerm = second.mapTerm) : first = second := by
  cases first
  cases second
  cases same
  rfl

theorem mapPath (f : PathTranslation source target) {a b : source.Term}
    (path : source.closure.Step a b) :
    target.closure.Step (f.mapTerm a) (f.mapTerm b) := by
  obtain ⟨reached, run, finish⟩ := path
  have carried := GSLT.MultiStep.rec (S := source)
    (motive := fun first last _ => target.closure.Step (f.mapTerm first) (f.mapTerm last))
    (fun term => GSLT.closure_step_refl (f.mapTerm term))
    (fun step _ remaining => GSLT.closure_step_trans (f.mapStep step) remaining) run
  exact target.closure.rewrites_resp_right carried (f.mapEquiv finish)

def id (theory : GSLT.{u}) : PathTranslation theory theory where
  mapTerm := _root_.id
  mapEquiv := fun equivalent => equivalent
  mapStep := GSLT.closure_step_of_step

def comp (f : PathTranslation source target) (g : PathTranslation target last) :
    PathTranslation source last where
  mapTerm := g.mapTerm ∘ f.mapTerm
  mapEquiv := fun equivalent => g.mapEquiv (f.mapEquiv equivalent)
  mapStep := fun step => g.mapPath (f.mapStep step)

def onClosures : PathTranslation source target ≃
    OperationalTranslation source.closure target.closure where
  toFun f := ⟨f.mapTerm, f.mapEquiv, f.mapPath⟩
  invFun f := ⟨f.mapTerm, f.mapEquiv, fun step => f.mapStep (GSLT.closure_step_of_step step)⟩
  left_inv _ := PathTranslation.ext rfl
  right_inv _ := OperationalTranslation.ext rfl

end PathTranslation

structure PathTheory where
  theory : GSLT.{u}

instance : Category PathTheory.{u} where
  Hom source target := PathTranslation source.theory target.theory
  id source := PathTranslation.id source.theory
  comp f g := f.comp g
  id_comp _ := PathTranslation.ext rfl
  comp_id _ := PathTranslation.ext rfl
  assoc _ _ _ := PathTranslation.ext rfl

/-- Regard a complete path observation as one edge. -/
def PathTheory.closure : PathTheory.{u} ⥤ OperationalTheory.{u} where
  obj source := ⟨source.theory.closure⟩
  map f := PathTranslation.onClosures f
  map_id _ := OperationalTranslation.ext rfl
  map_comp _ _ := OperationalTranslation.ext rfl

def PathTheory.closureFullyFaithful :
    (PathTheory.closure : PathTheory.{u} ⥤ OperationalTheory.{u}).FullyFaithful where
  preimage f := PathTranslation.onClosures.symm f
  map_preimage f := PathTranslation.onClosures.apply_symm_apply f
  preimage_map f := PathTranslation.onClosures.symm_apply_apply f

theorem closure_path_iff (theory : GSLT.{u}) {a b : theory.Term} :
    theory.closure.MultiStep a b ↔ theory.closure.Step a b := by
  constructor
  · intro run
    exact GSLT.MultiStep.rec (S := theory.closure)
      (motive := fun first last _ => theory.closure.Step first last)
      (fun term => GSLT.closure_step_refl (S := theory) term)
      (fun step _ remaining => GSLT.closure_step_trans step remaining) run
  · intro step
    exact GSLT.MultiStep.step (S := theory.closure) step
      (GSLT.MultiStep.refl (S := theory.closure) b)

namespace OperationalColimits

variable {J : Type u} [SmallCategory J] [IsFilteredOrEmpty J]

/-- The colimit reachability observation factors through a named stage route. -/
theorem path_from_stage_iff (diagram : J ⥤ PathTheory.{u}) {site : J}
    (start : (diagram.obj site).theory.Term)
    {finish : Term (diagram ⋙ PathTheory.closure)} :
    Reduction (diagram ⋙ PathTheory.closure)
        (inject (diagram ⋙ PathTheory.closure) site start) finish ↔
      ∃ future, ∃ route : site ⟶ future, ∃ after : (diagram.obj future).theory.Term,
        (diagram.obj future).theory.closure.Step ((diagram.map route).mapTerm start) after ∧
        inject (diagram ⋙ PathTheory.closure) future after = finish :=
  reduction_from_stage_iff (diagram ⋙ PathTheory.closure) start finish

theorem path_reduction_refl (diagram : J ⥤ PathTheory.{u})
    (term : Term (diagram ⋙ PathTheory.closure)) :
    Reduction (diagram ⋙ PathTheory.closure) term term := by
  obtain ⟨site, start, rfl⟩ := term_from_stage (diagram ⋙ PathTheory.closure) term
  exact (reduction_iff_has_stage_reduction _).mpr
    ⟨site, start, start, rfl, rfl, GSLT.closure_step_refl (S := (diagram.obj site).theory) start⟩

/-- Two ambient path witnesses compose at a common stage with one middle term. -/
theorem path_reduction_trans (diagram : J ⥤ PathTheory.{u})
    {a b c : Term (diagram ⋙ PathTheory.closure)}
    (first : Reduction (diagram ⋙ PathTheory.closure) a b)
    (second : Reduction (diagram ⋙ PathTheory.closure) b c) :
    Reduction (diagram ⋙ PathTheory.closure) a c := by
  let closed := diagram ⋙ PathTheory.closure
  apply (reduction_iff_has_stage_reduction closed).mpr
  exact stage_relations_compose closed _ _ _
    (fun {_ _} route {_ _} path => (closed.map route).mapStep path)
    (fun {_ _} route {_ _} path => (closed.map route).mapStep path)
    (fun site {_ _ _} front back => GSLT.closure_step_trans (S := (diagram.obj site).theory) front back)
    ((reduction_iff_has_stage_reduction closed).mp first)
    ((reduction_iff_has_stage_reduction closed).mp second)

theorem path_reduction_iff_multiStep (diagram : J ⥤ PathTheory.{u})
    {a b : Term (diagram ⋙ PathTheory.closure)} :
    Reduction (diagram ⋙ PathTheory.closure) a b ↔
      (theory (diagram ⋙ PathTheory.closure)).MultiStep a b := by
  constructor
  · intro step
    exact GSLT.MultiStep.step (S := theory (diagram ⋙ PathTheory.closure)) step
      (GSLT.MultiStep.refl (S := theory (diagram ⋙ PathTheory.closure)) b)
  · intro run
    exact GSLT.MultiStep.rec (S := theory (diagram ⋙ PathTheory.closure))
      (motive := fun first last _ => Reduction (diagram ⋙ PathTheory.closure) first last)
      (path_reduction_refl diagram)
      (fun step _ remaining => path_reduction_trans diagram step remaining) run

end OperationalColimits

namespace PathTranslation.Examples

def oneEdge : GSLT := equalityGSLT Bool (fun a b => a = false ∧ b = true)

def twoEdgeLine : GSLT := equalityGSLT (Fin 3) (fun a b => a.val + 1 = b.val)

def endpoints : Bool → Fin 3
  | false => 0
  | true => 2

def expandEdge : PathTranslation oneEdge twoEdgeLine where
  mapTerm := endpoints
  mapEquiv := fun same => congrArg endpoints same
  mapStep := by
    rintro a b ⟨rfl, rfl⟩
    have first : twoEdgeLine.Step (0 : Fin 3) (1 : Fin 3) := rfl
    have second : twoEdgeLine.Step (1 : Fin 3) (2 : Fin 3) := rfl
    have path : twoEdgeLine.MultiStep (0 : Fin 3) (2 : Fin 3) :=
      GSLT.MultiStep.step (S := twoEdgeLine) first
        (GSLT.MultiStep.step (S := twoEdgeLine) second
          (GSLT.MultiStep.refl (S := twoEdgeLine) (2 : Fin 3)))
    exact ⟨(2 : Fin 3), path, rfl⟩

theorem two_steps_can_be_the_image_of_one :
    twoEdgeLine.closure.Step (expandEdge.mapTerm false) (expandEdge.mapTerm true) :=
  expandEdge.mapStep ⟨rfl, rfl⟩

theorem two_steps_do_not_give_one :
    ¬ twoEdgeLine.Step (expandEdge.mapTerm false) (expandEdge.mapTerm true) := by
  change ¬ (0 : Nat) + 1 = 2
  decide

end PathTranslation.Examples

#print axioms OperationalColimits.path_from_stage_iff
#print axioms OperationalColimits.path_reduction_trans
#print axioms PathTheory.closureFullyFaithful
#print axioms PathTranslation.Examples.two_steps_can_be_the_image_of_one
#print axioms PathTranslation.Examples.two_steps_do_not_give_one

end Mettapedia.GSLT.IndexedOperational
