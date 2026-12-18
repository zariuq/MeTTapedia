module

public import Mettapedia.GSLT.Compilation.Correctness.OpenTransfers

/-!
# Executing maps across differently indexed presentations

At a given vertex the procedure returns two actual objects and a
supported interpretation between them. Composing two such procedures
reads only the intermediate vertex selected by the first. The proof
that a composite represents the composite ind-morphism uses eventual
commutativity. It requires no functor between the indexing categories.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.NamedGraph.Selection

open _root_.CategoryTheory
open Mettapedia.CategoryTheory.IndDiagram (Represents represents_id)

universe u

variable {V W U E D R S T F P L : Type}
  {C : Type u} [Category.{0} C] {test : ArrowEquality C}
  {source : DiagramReader S E test} {target : DiagramReader T D test}
  {after : DiagramReader F R test}
  {G : NamedGraph V E} {H : NamedGraph W D} {K : NamedGraph U R}
  {s : G.Selection source} {t : H.Selection target} {r : K.Selection after}

structure Restriction (s : G.Selection source) (t : H.Selection target)
    (i : G.Index) (j : H.Index) where
  first : (s.object (G.name i)).isSome
  last : (t.object (H.name j)).isSome
  arrow : test.Arrow ((s.object (G.name i)).get first) ((t.object (H.name j)).get last)

def Restriction.comp {i : G.Index} {j : H.Index} {k : K.Index}
    (a : s.Restriction t i j) (b : t.Restriction r j k) : s.Restriction r i k :=
  ⟨a.first,b.last,a.arrow.1 ≫ b.arrow.1,test.combine a.arrow.2 b.arrow.2⟩

structure LocalMaps (s : G.Selection source) (t : H.Selection target) where
  destination : G.Index → H.Index
  inspect : ∀ i, Option (s.Restriction t i (destination i))

namespace LocalMaps

def read (s : G.Selection source) (t : H.Selection target) (q : Translation V W L)
    (how : DiagramReader P L test) : LocalMaps s t where
  destination := q.location H G
  inspect i :=
    if x : (s.object (G.name i)).isSome then
      if y : (t.object (H.name (q.location H G i))).isSome then
        (q.leg how s t i x y).map fun a => ⟨x,y,a⟩
      else none
    else none

def identity (s : G.Selection source) : LocalMaps s s where
  destination i := i
  inspect i := if h : (s.object (G.name i)).isSome then some ⟨h,h,𝟙 _,test.ident _⟩ else none

def comp (a : LocalMaps s t) (b : LocalMaps t r) : LocalMaps s r where
  destination i := b.destination (a.destination i)
  inspect i := do return (← a.inspect i).comp (← b.inspect (a.destination i))

variable [DecidableEq V] [DecidableEq W] [DecidableEq U]
    (X : s.Accepted) (Y : t.Accepted) (Z : r.Accepted)

def realizes (a : LocalMaps s t) (f : X.diagram.value ⟶ Y.diagram.value) :=
  ∀ i, ∃ l, a.inspect i = some l ∧
    Represents f (G.presentation.project.obj i)
      (H.presentation.project.obj (a.destination i)) l.arrow.1

theorem read_iff (q : Translation V W L) (how : DiagramReader P L test)
    (f : X.diagram.value ⟶ Y.diagram.value) :
    (read s t q how).realizes X Y f ↔ q.presents how X Y f := by
  apply forall_congr'
  intro i
  simp only [read,dite_eq_left (X.active.vertices _),dite_eq_left (Y.active.vertices _)]
  constructor
  · rintro ⟨l,ok,rep⟩
    obtain ⟨a,seen,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact ⟨a,seen,rep⟩
  · rintro ⟨a,ok,rep⟩
    exact ⟨_,Option.map_eq_some_iff.mpr ⟨a,ok,rfl⟩,rep⟩

theorem effective (q : Translation V W L) (how : DiagramReader P L test) :
    (∃! f, (read s t q how).realizes X Y f) ↔
      (∀ i, q.offered how s t i) ∧ ∀ n, (G.presentation.arrows n).isSome →
        ∃ rank, q.square how s t n rank = some true := by
  simp only [read_iff,q.presents_iff]

theorem unit : (identity s).realizes X X (𝟙 X.diagram.value) := by
  intro i
  refine ⟨⟨X.active.vertices _,X.active.vertices _,𝟙 _,test.ident _⟩,?_,represents_id X.diagram _⟩
  exact dite_eq_left (X.active.vertices _)

variable {X Y Z}

theorem realizes.comp {a : LocalMaps s t} {b : LocalMaps t r}
    {f : X.diagram.value ⟶ Y.diagram.value} {g : Y.diagram.value ⟶ Z.diagram.value}
    (ha : a.realizes X Y f) (hb : b.realizes Y Z g) :
    (a.comp b).realizes X Z (f ≫ g) := by
  intro i
  obtain ⟨u,ok,first⟩ := ha i
  obtain ⟨v,later,second⟩ := hb (a.destination i)
  refine ⟨u.comp v,?_,first.comp second⟩
  simp only [LocalMaps.comp,ok,later]
  rfl

#print axioms effective
#print axioms unit
#print axioms realizes.comp

end LocalMaps
end Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.NamedGraph.Selection
