module

public import Mettapedia.GSLT.Compilation.Correctness.ListedDiagramEquality

/-!
# Supported maps between open listings

Different source objects can have the same receiving object. A
selection gives one supported representative per source vertex.
There is exactly one map of the ind-objects with those representatives
if and only if every generator square succeeds at some finite rank.

The same word search detects eventual agreement of two families
pointwise. No uniform bound or decision of global equality is implied.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.NamedGraph.Selection

open _root_.CategoryTheory
open scoped _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (Represents)

universe u

variable {V W U E D L S T P : Type} [DecidableEq V] [DecidableEq W] [DecidableEq U]
  {C : Type u} [Category.{0} C] {test : ArrowEquality C}
  {source : DiagramReader S E test} {target : DiagramReader T D test} {last : DiagramReader P L test}
  {G : NamedGraph V E} {H : NamedGraph W D} {K : NamedGraph U L}
  {s : G.Selection source} {t : H.Selection target} {r : K.Selection last}

structure Family (X : s.Accepted) (Y : t.Accepted) where
  destination : G.Index → H.Index
  arrow : ∀ i, test.Arrow (X.system.obj i) (Y.system.obj (destination i))

namespace Family

variable {X : s.Accepted} {Y : t.Accepted} {Z : r.Accepted} (a b : Family X Y)

def leg (i : G.Index) := (a.arrow i).1

def names (f : X.diagram.value ⟶ Y.diagram.value) :=
  ∀ i : G.Index, Represents f (G.presentation.project.obj i)
    (H.presentation.project.obj (a.destination i)) (a.leg i)

def square (i : Nat) (rank : Nat) : Bool :=
  match G.presentation.arrows i with
  | none => true
  | some e =>
    let toLast := test.combine (X.stage.named e.arrow) (a.arrow e.target).2
    Y.compares (i := a.destination e.target) (j := a.destination e.source)
      ⟨_,toLast⟩ (a.arrow e.source) rank

theorem square_iff : (∃! f, a.names f) ↔ ∀ i, ∃ d, a.square i d := by
  classical
  let eq : ∀ i j, DecidableEq (X.system.obj i ⟶ Y.system.obj j) := fun _ _ => Classical.decEq _
  refine (one_map_iff G.presentation H.presentation X.system Y.system a.destination a.leg
    eq G.free X.cones X.respects H.free Y.cones Y.respects).trans ?_
  apply forall_congr'
  intro i
  cases h : G.presentation.arrows i with
  | none => simp [PresentedRoutes.square,square,h]
  | some e =>
    let first : test.Arrow (X.system.obj e.source) (Y.system.obj (a.destination e.target)) :=
      ⟨_,test.combine (X.stage.named e.arrow) (a.arrow e.target).2⟩
    simp only [PresentedRoutes.square,square,h]
    exact (H.presentation.same_iff Y.system H.free Y.cones Y.respects
      first.1 (a.leg e.source) (eq e.source)).trans
        (Y.compares_iff first (a.arrow e.source)).symm

def compare (i : G.Index) := Y.compares (a.arrow i) (b.arrow i)

theorem agree_iff {f g : X.diagram.value ⟶ Y.diagram.value} (first : a.names f) (second : b.names g) :
    (∀ i, ∃ d, a.compare b i d) ↔ f = g := by
  constructor
  · intro agrees
    apply IndDiagram.hom_ext
    rintro ⟨i⟩
    have equality := (Y.compares_iff (a.arrow i) (b.arrow i)).mp (agrees i)
    exact (first i).symm.trans (equality.trans (second i))
  · rintro rfl i
    exact (Y.compares_iff _ _).mpr ((first i).trans (second i).symm)

def identity (X : s.Accepted) : Family X X where
  destination := id
  arrow _ := ⟨𝟙 _,test.ident _⟩

def comp (g : Family Y Z) : Family X Z where
  destination := g.destination ∘ a.destination
  arrow i := ⟨_,test.combine (a.arrow i).2 (g.arrow (a.destination i)).2⟩

theorem identity_rep (X : s.Accepted) :
    (identity X).names (𝟙 X.diagram.value) :=
  fun i => IndDiagram.represents_id X.diagram (G.presentation.project.obj i)

theorem comp_rep (h : Family Y Z) {f : X.diagram.value ⟶ Y.diagram.value}
    {g : Y.diagram.value ⟶ Z.diagram.value} (first : a.names f) (second : h.names g) :
    (a.comp h).names (f ≫ g) :=
  fun i => (first i).comp (second (a.destination i))

#print axioms square_iff
#print axioms agree_iff
#print axioms comp_rep

end Family
end Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.NamedGraph.Selection
