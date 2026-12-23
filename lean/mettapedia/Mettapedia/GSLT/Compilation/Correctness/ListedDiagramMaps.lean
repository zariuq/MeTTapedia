module

public import Mettapedia.GSLT.Compilation.Correctness.ComparisonOfInterpretations

/-!
# An effective test on generators for maps of presented diagrams

The two presentations can have different shapes. A source generator
and two specified images of its endpoints give one finite equality
problem in the receiving ind-object. The resulting quantifiers are
pointwise in the source listing. No decision procedure for equality
of paths in either quotient is assumed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes

open _root_.CategoryTheory
open scoped _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (Represents)
open Control.ListedStageRoutes (listed)

universe u v

variable {I J : Type u} [SmallCategory I] [SmallCategory J] [DecidableEq I] [DecidableEq J]
  (P : Presentation I) (R : Presentation J) {C : Type v} [Category.{u} C]
  (A : I ⥤ C) (B : J ⥤ C)
  (atStage : I → J) (leg : ∀ i, A.obj i ⟶ B.obj (atStage i))
  (test : ∀ i j, DecidableEq (A.obj i ⟶ B.obj j))

/-- The receiving continuations can extend beyond both initially
chosen representatives. An empty listing position has no obligation. -/
def square (i : Nat) : Nat → Bool :=
  match P.arrows i with
  | none => fun _ => true
  | some e => R.same B (A.map e.arrow ≫ leg e.target) (leg e.source) (test e.source)

variable (free : P.Free) (directed : P.Supported) (respects : P.Respects A)
  (free' : R.Free) (directed' : R.Supported) (respects' : R.Respects B)

/-- Equality after a later pair of legs suffices separately for each
source generator. No enumeration or decidable equality of the sets of
all maps between stages is needed. -/
theorem one_map_of_generators
    (checks : ∀ {i j : I} (u : i ⟶ j), listed P.arrows u →
      Ind.yoneda.map (A.map u ≫ leg j) ≫
          (R.diagram free' directed' B respects').ι (R.project.obj (atStage j)) =
        Ind.yoneda.map (leg i) ≫
          (R.diagram free' directed' B respects').ι (R.project.obj (atStage i))) :
    let X := P.diagram free directed A respects
    let Y := R.diagram free' directed' B respects'
    ∃! f : X.value ⟶ Y.value, ∀ i : I,
      Represents f (P.project.obj i) (R.project.obj (atStage i)) (leg i) := by
  intro X Y
  let node (i : I) := Ind.yoneda.map (leg i) ≫ Y.ι (R.project.obj (atStage i))
  have obs {i j : I} (e : i ⟶ j) (named : listed P.arrows e) :
      Ind.yoneda.map (A.map e) ≫ node j = node i := by
    have agree := checks e named
    erw [Functor.map_comp,Category.assoc] at agree
    exact agree
  have natural {i j : I} (e : i ⟶ j) :
      Ind.yoneda.map (A.map e) ≫ node j = node i := by
    induction free.generated e with
    | of g listed => exact obs g listed
    | id => simp
    | comp_of first second _ named ih =>
      rw [Functor.map_comp,Functor.map_comp,Category.assoc,obs second named]
      exact ih
  let family : IndDiagram.Family X Y :=
    { stage i := R.project.obj (atStage i.as)
      leg i := leg i.as
      commutes := by
        rintro ⟨i⟩ ⟨j⟩ e
        obtain ⟨arrow,rfl⟩ := P.project.map_surjective (X := i) (Y := j) e
        exact (Y.eq_iff (j := R.project.obj (atStage j)) (k := R.project.obj (atStage i))
          (A.map arrow ≫ leg j) (leg i)).mp (by
            erw [Functor.map_comp,Category.assoc]
            exact natural arrow) }
  refine ⟨family.hom,fun i => family.rep (P.project.obj i),?_⟩
  intro g rep
  apply IndDiagram.hom_ext
  rintro ⟨i⟩
  exact (rep i).symm.trans (family.rep (P.project.obj i))

theorem one_map_iff :
    let X := P.diagram free directed A respects
    let Y := R.diagram free' directed' B respects'
    (∃! f : X.value ⟶ Y.value, ∀ i : I,
      Represents f (P.project.obj i) (R.project.obj (atStage i)) (leg i)) ↔
      ∀ n, ∃ d, square P R A B atStage leg test n d = true := by
  intro X Y
  constructor
  · rintro ⟨f,rep,_⟩ n
    unfold square
    cases arrow : P.arrows n with
    | none => exact ⟨0,rfl⟩
    | some e =>
      apply (R.same_iff B free' directed' respects' _ _ _).mpr
      exact ((rep e.target).pre (P.project.map e.arrow)).trans (rep e.source).symm
  · intro checks
    apply one_map_of_generators P R A B atStage leg free directed respects free' directed' respects'
    intro i j e named
    obtain ⟨n,here⟩ := named
    obtain ⟨d,yes⟩ := checks n
    simp only [square,here] at yes
    exact (R.same_iff B free' directed' respects'
      (A.map e ≫ leg j) (leg i) (test i)).mp ⟨d,yes⟩

#print axioms one_map_of_generators
#print axioms one_map_iff

end Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes
