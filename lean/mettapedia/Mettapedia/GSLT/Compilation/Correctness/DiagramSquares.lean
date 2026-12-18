module

public import Mettapedia.GSLT.Compilation.Correctness.CheckedDiagram
public import Mettapedia.GSLT.Compilation.Correctness.PresentedComparisons

/-!
# Generator squares for maps between checked diagrams

One representative of an ind-morphism is chosen at each source
vertex. Its receiving vertex can depend on that vertex alone.
The family presents a unique ind-morphism if and only if every
generator square commutes eventually. The squares need not commute
at the first receiving vertices.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.Scheme

open _root_.CategoryTheory
open scoped _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (Represents)
open Control.ListedStageRoutes (StageArrow listed)

universe u

variable {E T : Type} {n m : Nat} (D : Scheme n E)

def generator (i : Fin D.arrows.length) : StageArrow D.graph.Index :=
  Edge.lift (V := D.graph.Vertex) ⟨_,_,Reading.site (D := D) i⟩

theorem read_generator (i : Fin D.arrows.length) :
    D.index.arrows i.val = some (D.generator i) :=
  D.graph.at_generator (e := D.arrows.get i) (List.getElem?_eq_getElem i.isLt)

theorem at_generators (P : StageArrow D.graph.Index → Prop) :
    (∀ i, P (D.generator i)) ↔ ∀ d e, D.index.arrows d = some e → P e := by
  constructor
  · intro rows d e read
    obtain ⟨x,hx⟩ := D.graph.generator_exists read
    have bound := (List.getElem?_eq_some_iff.mp (show D.arrows[d]? = some x from hx)).choose
    let i : Fin D.arrows.length := ⟨d,bound⟩
    exact (Option.some.inj ((D.read_generator i).symm.trans read)) ▸ rows i
  · exact fun present i => present _ _ (D.read_generator i)

variable {D} {R : Scheme m T} {C : Type u} [Category.{0} C] {test : ArrowEquality C}

structure Family (X : D.Checked (test := test)) (Y : R.Checked (test := test)) where
  target : Fin (n+1) → Fin (m+1)
  action : ∀ i, test.Arrow (X.reading.object i) (Y.reading.object (target i))

namespace Family

variable {X : D.Checked (test := test)} {Y : R.Checked (test := test)}
  (a : Family X Y)

def destination (i : D.graph.Index) := R.graph.point (a.target (D.graph.name i))
def leg (i : D.graph.Index) : X.reading.functor.obj i ⟶ Y.reading.functor.obj (a.destination i) :=
  (a.action (D.graph.name i)).1

def comparison (e : StageArrow D.graph.Index) :
    Presentation.Pair Y.reading.functor R.objects.toFinset :=
  ⟨X.reading.functor.obj e.source,⟨a.destination e.target,R.member _⟩,
    ⟨a.destination e.source,R.member _⟩,X.reading.functor.map e.arrow ≫ a.leg e.target,
    a.leg e.source⟩

theorem respects {D : Scheme n E} (X : D.Checked (test := test)) :
    D.index.Respects X.reading.functor :=
  X.reading.respects ((D.agrees_iff _).mp X.equations)

def commutes (e : StageArrow D.graph.Index) :=
  (a.comparison e).agrees R.graph.free (R.supported Y.cone) (respects Y)

def represents (f : X.diagram.value ⟶ Y.diagram.value) :=
  ∀ i : D.graph.Index, Represents f (D.index.project.obj i)
    (R.index.project.obj (a.destination i)) (a.leg i)

theorem represents_iff : (∃! f, a.represents f) ↔ ∀ i, a.commutes (D.generator i) := by
  rw [D.at_generators a.commutes]
  constructor
  · rintro ⟨f,rep,_⟩ d e _
    exact ((rep e.target).pre (D.index.project.map e.arrow)).trans (rep e.source).symm
  · intro all
    let node (i : D.graph.Index) :=
      Ind.yoneda.map (a.leg i) ≫ Y.diagram.ι (R.index.project.obj (a.destination i))
    have edge {i j : D.graph.Index} (e : i ⟶ j) (inList : listed D.index.arrows e) :
        Ind.yoneda.map (X.reading.functor.map e) ≫ node j = node i := by
      obtain ⟨d,h⟩ := inList
      have square := all d ⟨i,j,e⟩ h
      change Ind.yoneda.map (X.reading.functor.map e ≫ a.leg j) ≫ _ = _ at square
      erw [Functor.map_comp,Category.assoc] at square
      exact square
    have natural {i j : D.graph.Index} (e : i ⟶ j) :
        Ind.yoneda.map (X.reading.functor.map e) ≫ node j = node i := by
      induction D.graph.free.generated e with
      | of g present => exact edge g present
      | id => simp
      | comp_of first second _ present ih =>
        rw [Functor.map_comp,Functor.map_comp,Category.assoc,edge second present]
        exact ih
    let family : IndDiagram.Family X.diagram Y.diagram :=
      { stage i := R.index.project.obj (a.destination i.as)
        leg i := a.leg i.as
        commutes := by
          rintro ⟨i⟩ ⟨j⟩ e
          obtain ⟨u,rfl⟩ := D.index.project.map_surjective (X := i) (Y := j) e
          apply (Y.diagram.eq_iff (j := R.index.project.obj (a.destination j))
            (k := R.index.project.obj (a.destination i))
            (X.reading.functor.map u ≫ a.leg j) (a.leg i)).mp
          erw [Functor.map_comp,Category.assoc]
          exact natural u }
    refine ⟨family.hom,fun i => family.rep (D.index.project.obj i),?_⟩
    intro g rep
    apply IndDiagram.hom_ext
    rintro ⟨i⟩
    exact (rep i).symm.trans (family.rep (D.index.project.obj i))

#print axioms represents_iff

end Family
end Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.Scheme
