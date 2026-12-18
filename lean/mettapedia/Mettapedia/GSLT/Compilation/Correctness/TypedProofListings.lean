module

public import Mettapedia.GSLT.Compilation.Correctness.TypedProofProgram
public import Mettapedia.GSLT.Compilation.Correctness.TypedProofTransport
public import Mathlib.Logic.Encodable.Pi

/-!
# Reading maps out of finite and infinite diagrams of proof tables

An ind-morphism is presented by naming a destination and giving a
finite program for each source vertex. This includes every morphism
of the represented diagrams. The schedule can inspect the program
at one vertex without checking all the others.

For finitely many source declarations the destinations and programs
can themselves be enumerated. The receiving diagram may be infinite.
Here the finite search for coherent programs is sound and exhaustive.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots.Source

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open PresentedRoutes (Scheme NamedGraph)
open PresentedRoutes.NamedGraph.Selection (Translation LocalMaps)
open ListedRepresentatives (ranks ranks_onto)

abbrev Plans (V W : Type) := V → W × Nat

variable {V W : Type} {G : NamedGraph V Label} {H : NamedGraph W Label}
    {s : G.Selection reader} {t : H.Selection reader}

def translation (p : Plans V W) : Translation V W Label :=
  ⟨fun i => (p i).1,fun _ => none,fun i => (p i).2⟩

def actions (s : G.Selection reader) (t : H.Selection reader) (p : Plans V W) :
    LocalMaps s t :=
  LocalMaps.read s t (translation p) reader

variable [DecidableEq V] [DecidableEq W] (X : s.Accepted) (Y : t.Accepted)

theorem represents (f : X.diagram.value ⟶ Y.diagram.value) :
    ∃ p, (actions s t p).realizes X Y f := by
  have one (i : V) :
      ∃ (j : W) (k : Nat) (a : Table.equality.Arrow (X.system.obj (G.point i))
        (Y.system.obj (H.point j))),
        Table.Code.trial _ _ k = some a ∧
        IndDiagram.Represents f (G.presentation.project.obj (G.point i))
          (H.presentation.project.obj (H.point j)) a.1 := by
    obtain ⟨⟨j⟩,a,rep⟩ := IndDiagram.exists_rep f (G.presentation.project.obj (G.point i))
    obtain ⟨k,h,yes⟩ := Table.Code.complete a
    exact ⟨H.name j,k,⟨a,h⟩,yes,rep⟩
  choose destination choice leg seen rep using one
  refine ⟨fun i => (destination i,choice i),?_⟩
  apply (LocalMaps.read_iff X Y _ reader f).mpr
  exact fun i => ⟨_,seen (G.name i),rep (G.name i)⟩

theorem unique (p : Plans V W) {f g : X.diagram.value ⟶ Y.diagram.value}
    (a : (actions s t p).realizes X Y f) (b : (actions s t p).realizes X Y g) : f = g := by
  apply IndDiagram.hom_ext
  rintro ⟨i⟩
  obtain ⟨u,first,known⟩ := a i
  obtain ⟨v,last,other⟩ := b i
  obtain rfl := Option.some.inj (first.symm.trans last)
  exact known.symm.trans other

theorem coherent (p : Plans V W) :
    (∃ f, (actions s t p).realizes X Y f) ↔
      (∀ i, (translation p).offered reader s t i) ∧
      ∀ n, (G.presentation.arrows n).isSome →
        ∃ k, (translation p).square reader s t n k = some true := by
  refine Iff.trans ?_ (LocalMaps.effective X Y (translation p) reader)
  exact ⟨fun ⟨f,ok⟩ => ⟨f,ok,fun _ h => unique X Y p h ok⟩,fun ⟨f,ok,_⟩ => ⟨f,ok⟩⟩

theorem equal (a b : Plans V W) {f g : X.diagram.value ⟶ Y.diagram.value}
    (one : (actions s t a).realizes X Y f) (two : (actions s t b).realizes X Y g) :
    (∀ i, ∃ d, (translation a).pair (translation b) reader s t i d) ↔ f = g :=
  (translation a).compares (translation b) reader X Y
    ((LocalMaps.read_iff X Y _ _ _).mp one) ((LocalMaps.read_iff X Y _ _ _).mp two)

section FiniteSource

variable {n : Nat} {D : Scheme n Label}
    (u : D.graph.Selection reader) (v : H.Selection reader)

def confirms (p : Plans (Fin (n+1)) W) (rank : Nat) :=
  D.objects.all (fun i => (translation p).offered reader u v i) &&
    (List.finRange D.arrows.length).all (fun i =>
      decide ((translation p).square reader u v i.val
        (ranks D.arrows.length rank i) = some true))

variable {u v} (U : u.Accepted) (R : v.Accepted)

theorem confirms_iff (p : Plans (Fin (n+1)) W) :
    (∃ k, confirms u v p k) ↔ ∃ f, (actions u v p).realizes U R f := by
  rw [coherent]
  simp only [confirms,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.mem_finRange,
    true_implies,exists_and_left]
  constructor
  · rintro ⟨objects,k,arrows⟩
    refine ⟨fun i => objects i (List.mem_toFinset.mp (D.member i)),?_⟩
    intro m active
    obtain ⟨e,found⟩ := Option.isSome_iff_exists.mp active
    obtain ⟨_,defined⟩ := D.graph.generator_exists found
    have inside : m < D.arrows.length := (List.getElem?_eq_some_iff.mp defined).choose
    exact ⟨_,arrows ⟨m,inside⟩⟩
  · rintro ⟨vertices,squares⟩
    have site (i : Fin D.arrows.length) : (D.graph.presentation.arrows i.val).isSome :=
      Option.isSome_iff_exists.mpr ⟨_,D.graph.at_generator (e := D.arrows.get i)
        (List.getElem?_eq_getElem i.isLt)⟩
    choose choices ready using fun i => squares _ (site i)
    obtain ⟨k,h⟩ := ranks_onto D.arrows.length choices
    exact ⟨fun i _ => vertices i,k,by rw [h];exact ready⟩

variable [Encodable W]

def searchMap (u : D.graph.Selection reader) (v : H.Selection reader) (rank : Nat) :
    Option (Plans (Fin (n+1)) W) :=
  let (choice,trial) := rank.unpair
  (Encodable.decode choice).filter fun p => confirms u v p trial

theorem searchMap_iff (p : Plans (Fin (n+1)) W) :
    (∃ k, searchMap u v k = some p) ↔ ∃ f, (actions u v p).realizes U R f := by
  rw [← confirms_iff]
  constructor
  · rintro ⟨_,ok⟩
    exact ⟨_,(Option.filter_eq_some_iff.mp ok).2⟩
  · rintro ⟨k,yes⟩
    exact ⟨Nat.pair (Encodable.encode p) k,by simp [searchMap,yes]⟩

theorem all_maps (f : U.diagram.value ⟶ R.diagram.value) :
    ∃ k p, searchMap u v k = some p ∧ (actions u v p).realizes U R f := by
  obtain ⟨p,h⟩ := represents U R f
  obtain ⟨k,seen⟩ := (searchMap_iff U R p).mpr ⟨f,h⟩
  exact ⟨k,p,seen,h⟩

end FiniteSource

#print axioms represents
#print axioms coherent
#print axioms equal
#print axioms searchMap_iff
#print axioms all_maps

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots.Source
