module

public import Mettapedia.GSLT.Core.InferenceColimits
public import Mettapedia.GSLT.Core.OperationalColimitReductionSupport

/-!
# Reduction and conversion from a diagram of judgments

An operation is observed by proving a judgment about its two
endpoints. A separate family of judgments generates conversions.
Transport acts on each question before any derivation has been
chosen. It suffices that the image is again a declared question.

For a filtered presentation we can first realize all the inference
rules and ask questions in the resulting theory. Alternatively we can
form the operational theory at every stage and realize the resulting
diagram. The two constructions have identical equations and moves.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.IndexedOperational

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open OperationalColimits (inject inject_along Term Equivalent reduction_iff_has_stage_reduction)

universe u v

def generated {A : Type u} (law step : A → A → Prop) : GSLT where
  Term := A
  equations := ⟨Relation.EqvGen law,Relation.EqvGen.is_equivalence _⟩
  rewrites x y := ∃ a b, Relation.EqvGen law x a ∧ step a b ∧ Relation.EqvGen law b y
  rewrites_resp_left := by
    rintro x x' y same ⟨a,b,pre,fire,post⟩
    exact ⟨y,⟨a,b,.trans _ _ _ (.symm _ _ same) pre,fire,post⟩,.refl _⟩
  rewrites_resp_right := by
    rintro x y y' ⟨a,b,pre,fire,post⟩ same
    exact ⟨a,b,pre,fire,.trans _ _ _ post same⟩

def generatedMap {A : Type u} {B : Type v} {p q : A → A → Prop} {p' q' : B → B → Prop}
    (f : A → B) (law : ∀ x y, p x y → p' (f x) (f y)) (move : ∀ x y, q x y → q' (f x) (f y)) :
    OperationalTranslation (generated p q) (generated p' q') := by
  have eq {x y} (h : Relation.EqvGen p x y) : Relation.EqvGen p' (f x) (f y) := by
    induction h with
    | rel _ _ u => exact .rel _ _ (law _ _ u)
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ik => exact .trans _ _ _ ih ik
  refine ⟨f,eq,?_⟩
  rintro x y ⟨a,b,first,step,last⟩
  exact ⟨_,_,eq first,move _ _ step,eq last⟩

variable {C : Type v} [Category.{u} C]

structure Questions (D : C ⥤ InferenceTheory.{u}) (S : C ⥤ Type u) where
  Label : C → Type u
  ask : ∀ i, Label i → S.obj i → S.obj i → (D.obj i).Judgment
  carry : ∀ {i j : C} (u : i ⟶ j) (c : Label i),
    ∃ d, ∀ x y, (D.map u).map (ask i c x y) = ask j d (S.map u x) (S.map u y)

structure Dynamics (D : C ⥤ InferenceTheory.{u}) (S : C ⥤ Type u) where
  laws : Questions D S
  moves : Questions D S

variable {D : C ⥤ InferenceTheory.{u}} {S : C ⥤ Type u}

namespace Questions

variable (q : Questions D S)

def supported (i : C) (x y : S.obj i) := ∃ c, (D.obj i).Holds (q.ask i c x y)

theorem later {i j : C} (f : i ⟶ j) (x y : S.obj i) :
    q.supported i x y → q.supported j (S.map f x) (S.map f y) := by
  rintro ⟨c,p⟩
  obtain ⟨d,eq⟩ := q.carry f c
  exact ⟨d,(eq x y) ▸ (D.map f).holds p⟩

end Questions

namespace Dynamics

variable (R : Dynamics D S)

def systems : C ⥤ OperationalTheory where
  obj i := ⟨generated (R.laws.supported i) (R.moves.supported i)⟩
  map f := generatedMap (S.map f) (R.laws.later f) (R.moves.later f)
  map_id i := OperationalTranslation.ext <| by
    change (fun x => S.map (𝟙 i) x) = id
    rw [S.map_id]
    rfl
  map_comp f g := OperationalTranslation.ext <| by
    change (fun x => S.map (f ≫ g) x) = (fun x => S.map g (S.map f x))
    rw [S.map_comp]
    rfl

variable (X : IndDiagram C)

abbrev steps := X.F ⋙ R.systems
abbrev State := Term (R.steps X)

def question (q : Questions D S) (x y : R.State X) :=
  ∃ (i : X.I) (a b : S.obj (X.F.obj i)), inject (R.steps X) i a = x ∧ inject (R.steps X) i b = y ∧
    ∃ c, (InferenceTheory.ambient (X.F ⋙ D)).Holds
      (InferenceTheory.inject (X.F ⋙ D) i (q.ask (X.F.obj i) c a b))

theorem question_iff (q : Questions D S) (x y : R.State X) :
    R.question X q x y ↔
      ∃ (i : X.I) (a b : S.obj (X.F.obj i)), inject (R.steps X) i a = x ∧
        inject (R.steps X) i b = y ∧ q.supported (X.F.obj i) a b := by
  constructor
  · rintro ⟨i,a,b,rfl,rfl,c,ok⟩
    obtain ⟨k,u,proof⟩ := (InferenceTheory.holds_iff (X.F ⋙ D) (i := i) _).mp ok
    obtain ⟨d,eq⟩ := q.carry (X.F.map u) c
    refine ⟨k,_,_,(inject_along (R.steps X) u a).symm,(inject_along (R.steps X) u b).symm,d,?_⟩
    exact (eq a b) ▸ proof
  · rintro ⟨i,a,b,first,last,c,ok⟩
    exact ⟨i,a,b,first,last,c,(InferenceTheory.inclusion (X.F ⋙ D) i).holds ok⟩

/-- The inferred relation uses only ambient derivations. -/
def inferred := generated (R.question X R.laws) (R.question X R.moves)

/-- Here equations and moves are formed before the operational colimit. -/
abbrev realized := OperationalColimits.theory (R.steps X)

theorem equations (x y : R.State X) :
    (R.inferred X).Equiv x y ↔ (R.realized X).Equiv x y := by
  change Relation.EqvGen (R.question X R.laws) x y ↔ Equivalent (R.steps X) x y
  constructor
  · intro h
    induction h with
    | rel x y p =>
      obtain ⟨i,a,b,rfl,rfl,localProof⟩ := (R.question_iff X R.laws x y).mp p
      exact .rel _ _ (.stage i (.rel a b localProof))
    | refl => exact .refl _
    | symm _ _ _ a => exact .symm _ _ a
    | trans _ _ _ _ _ a b => exact .trans _ _ _ a b
  · intro h
    induction h with
    | rel x y p =>
      cases p with
      | @stage i a b eq =>
        change Relation.EqvGen (R.laws.supported (X.F.obj i)) a b at eq
        induction eq with
        | rel a b h =>
          exact .rel _ _ ((R.question_iff X R.laws _ _).mpr ⟨i,a,b,rfl,rfl,h⟩)
        | refl => exact .refl _
        | symm _ _ _ u => exact .symm _ _ u
        | trans _ _ _ _ _ u v => exact .trans _ _ _ u v
    | refl => exact .refl _
    | symm _ _ _ a => exact .symm _ _ a
    | trans _ _ _ _ _ a b => exact .trans _ _ _ a b

theorem reductions (x y : R.State X) :
    (R.inferred X).Step x y ↔ (R.realized X).Step x y := by
  constructor
  · rintro ⟨u,v,before,selected,after⟩
    obtain ⟨i,a,b,rfl,rfl,fire⟩ := (R.question_iff X R.moves u v).mp selected
    exact ⟨_,_,(R.equations X _ _).mp before,.stage i ⟨a,b,.refl _,fire,.refl _⟩,
      (R.equations X _ _).mp after⟩
  · intro h
    obtain ⟨i,a,b,rfl,rfl,proof⟩ := (reduction_iff_has_stage_reduction (R.steps X)).mp h
    obtain ⟨u,v,before,fire,after⟩ := proof
    exact ⟨_,_,(R.equations X _ _).mpr (.rel _ _ (.stage i before)),
      (R.question_iff X R.moves _ _).mpr ⟨i,u,v,rfl,rfl,fire⟩,
      (R.equations X _ _).mpr (.rel _ _ (.stage i after))⟩

def comparison : (⟨R.inferred X⟩ : OperationalTheory) ≅ ⟨R.realized X⟩ where
  hom := ⟨id,(R.equations X _ _).mp,(R.reductions X _ _).mp⟩
  inv := ⟨id,(R.equations X _ _).mpr,(R.reductions X _ _).mpr⟩
  hom_inv_id := OperationalTranslation.ext rfl
  inv_hom_id := OperationalTranslation.ext rfl

#print axioms question_iff
#print axioms comparison

end Dynamics
end Mettapedia.GSLT.IndexedOperational
