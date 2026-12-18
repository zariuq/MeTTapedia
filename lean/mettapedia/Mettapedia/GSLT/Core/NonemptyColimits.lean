module

public import Mettapedia.GSLT.Core.NonemptyObservations
public import Mettapedia.GSLT.Core.OperationalColimitReductionSupport
public import Mathlib.CategoryTheory.Limits.Preserves.Basic

/-!
# Nonempty paths commute with filtered realization

The operation on theories replaces a step by a positive finite path.
It acts functorially on strict operational translations. Its ordinary
comparison map from the colimit of the changed diagram is invertible
for every small filtered diagram. The key fact is that a finite number
of successive stage paths, possibly supplied at different stages, can
be composed at one stage after identifying the intermediate terms.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.IndexedOperational.NonemptyPaths

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OperationalColimits (inject theory cocone inclusion descend term_from_stage
  reduction_iff_has_stage_reduction stage_relations_compose)
open Relation (TransGen)

universe u

variable (S : GSLT.{u})

def positive : GSLT where
  Term := S.Term
  equations := S.equations
  rewrites := TransGen S.Step
  rewrites_resp_left := by
    intro x x' y same steps
    obtain ⟨z,first,rest⟩ := TransGen.head'_iff.mp steps
    obtain ⟨w,step,eq⟩ := S.rewrites_resp_left same first
    exact ⟨y,TransGen.head' (S.rewrites_resp_right step (S.equations.iseqv.symm eq)) rest,
      S.equations.iseqv.refl _⟩
  rewrites_resp_right := by
    intro x y y' steps same
    obtain ⟨z,first,last⟩ := TransGen.tail'_iff.mp steps
    exact TransGen.tail' first (S.rewrites_resp_right last same)

theorem enabled (x : S.Term) :
    (positive S).IsRedex x ↔ S.IsRedex x := by
  constructor
  · rintro ⟨y,run⟩
    obtain ⟨z,h,_⟩ := TransGen.head'_iff.mp run
    exact ⟨z,h⟩
  · rintro ⟨y,h⟩
    exact ⟨y,.single h⟩

theorem persistent (P : S.Term → Prop) (stable : ∀ a b, S.Step a b → P a → P b) (x : S.Term) :
    InevitableObservation.Inevitable (positive S).Step P x ↔
      InevitableObservation.Inevitable S.Step P x :=
  NonemptyObservations.inevitable stable

def group : OperationalTheory.{u} ⥤ OperationalTheory.{u} where
  obj X := ⟨positive X.theory⟩
  map f :=
    ⟨f.mapTerm,f.mapEquiv,fun run => TransGen.lift f.mapTerm (fun _ _ h => f.mapStep h) _ _ run⟩
  map_id _ := OperationalTranslation.ext rfl
  map_comp _ _ := OperationalTranslation.ext rfl

def single : 𝟭 OperationalTheory.{u} ⟶ group where
  app _ := ⟨id,fun eq => eq,fun step => .single step⟩
  naturality _ _ _ := OperationalTranslation.ext rfl

variable {J : Type u} [SmallCategory J] (D : J ⥤ OperationalTheory.{u})

abbrev merged := D ⋙ group

def collect : (cocone (merged D)).pt ⟶ group.obj (cocone D).pt :=
  descend (group.mapCocone (cocone D))

def unitCone : Cocone D where
  pt := (cocone (merged D)).pt
  ι :=
    { app := fun i => single.app _ ≫ (cocone (merged D)).ι.app i
      naturality := by
        intro i j f
        exact OperationalTranslation.ext (funext fun x =>
          (OperationalColimits.inject_along (merged D) f x).symm) }

variable [IsFilteredOrEmpty J]

theorem transitive {x y z : OperationalColimits.Term (merged D)}
    (first : (theory (merged D)).Step x y) (last : (theory (merged D)).Step y z) :
    (theory (merged D)).Step x z := by
  apply (reduction_iff_has_stage_reduction (merged D)).mpr
  exact stage_relations_compose (merged D) _ _ _
    (fun {_ _} f {_ _} p => ((merged D).map f).mapStep p)
    (fun {_ _} f {_ _} p => ((merged D).map f).mapStep p)
    (fun _ {_ _ _} p q => TransGen.trans p q)
    ((reduction_iff_has_stage_reduction _).mp first)
    ((reduction_iff_has_stage_reduction _).mp last)

def distribute : group.obj (cocone D).pt ⟶ (cocone (merged D)).pt where
  mapTerm := (descend (unitCone D)).mapTerm
  mapEquiv := (descend (unitCone D)).mapEquiv
  mapStep := by
    intro x y steps
    change TransGen (theory D).Step x y at steps
    induction steps with
    | single step => exact (descend (unitCone D)).mapStep step
    | tail _ step ih => exact transitive D ih ((descend (unitCone D)).mapStep step)

def comparison : (cocone (merged D)).pt ≅ group.obj (cocone D).pt where
  hom := collect D
  inv := distribute D
  hom_inv_id := by
    apply OperationalTranslation.ext
    funext x
    obtain ⟨i,y,rfl⟩ := term_from_stage (merged D) x
    rfl
  inv_hom_id := by
    apply OperationalTranslation.ext
    funext x
    change OperationalColimits.Term D at x
    obtain ⟨i,y,rfl⟩ := term_from_stage D x
    rfl

def comparisonCone : cocone (merged D) ≅ group.mapCocone (cocone D) :=
  Cocone.ext (comparison D) (fun _ => OperationalTranslation.ext rfl)

def realized : IsColimit (group.mapCocone (cocone D)) :=
  IsColimit.ofIsoColimit (OperationalColimits.isColimit (merged D)) (comparisonCone D)

instance : PreservesColimit D group :=
  preservesColimit_of_preserves_colimit_cocone (OperationalColimits.isColimit D) (realized D)

theorem supported {a b : OperationalColimits.Term D} :
    TransGen (theory D).Step a b ↔
    ∃ (i : J) (x y : (D.obj i).theory.Term), inject D i x = a ∧ inject D i y = b ∧
      TransGen (D.obj i).theory.Step x y := by
  constructor
  · intro p
    obtain ⟨i,x,y,hx,hy,steps⟩ :=
      (reduction_iff_has_stage_reduction (merged D)).mp ((distribute D).mapStep p)
    have recover (z : OperationalColimits.Term D) :
        (collect D).mapTerm ((distribute D).mapTerm z) = z :=
      congrArg (fun f : group.obj (cocone D).pt ⟶ group.obj (cocone D).pt => f.mapTerm z)
        (comparison D).inv_hom_id
    exact ⟨i,x,y,(congrArg (collect D).mapTerm hx).trans (recover a),
      (congrArg (collect D).mapTerm hy).trans (recover b),steps⟩
  · rintro ⟨i,x,y,rfl,rfl,yes⟩
    exact (group.map ((cocone D).ι.app i)).mapStep yes

#print axioms comparison
#print axioms realized
#print axioms supported

end Mettapedia.GSLT.IndexedOperational.NonemptyPaths
