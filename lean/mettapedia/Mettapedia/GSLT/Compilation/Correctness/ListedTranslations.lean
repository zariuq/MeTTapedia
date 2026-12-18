module

public import Mettapedia.GSLT.Compilation.Correctness.ListedDiagramFamilies

/-!
# Reading candidate maps one generator at a time

A translation offers a vertex image and a local declaration at each
source vertex. No coherence proof is needed to run one square test.
The square reads the two selected interpretations and searches for
compatible receiving continuations. Every individual declaration
must be accepted, including those at isolated vertices.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.NamedGraph.Selection

open _root_.CategoryTheory
open Mettapedia.CategoryTheory.IndDiagram (Represents)

universe u

variable {V W E D S T P L : Type} [DecidableEq V] [DecidableEq W]
  {C : Type u} [Category.{0} C] {test : ArrowEquality C}
  {source : DiagramReader S E test} {target : DiagramReader T D test}
  {G : NamedGraph V E} {H : NamedGraph W D}
  {s : G.Selection source} {t : H.Selection target}

structure Translation (V W L : Type) where
  destination : V → W
  declaration : V → L
  choice : V → Nat

namespace Translation

variable (q : Translation V W L) (read : DiagramReader P L test)
  (X : s.Accepted) (Y : t.Accepted)

def location (H : NamedGraph W D) (G : NamedGraph V E) (i : G.Index) :=
  H.point (q.destination (G.name i))

def atVertex (i : G.Index) : Option (test.Arrow (X.system.obj i)
    (Y.system.obj (q.location H G i))) :=
  read.edge (X.system.obj i) (Y.system.obj (q.location H G i))
    (q.declaration (G.name i)) (q.choice (G.name i))

def testSquare (n rank : Nat) : Bool :=
  match G.presentation.arrows n with
  | none => true
  | some e =>
    match q.atVertex read X Y e.source,q.atVertex read X Y e.target with
    | some a,some b =>
      let back := test.combine (X.stage.named e.arrow) b.2
      Y.compares (i := q.location H G e.target) (j := q.location H G e.source)
        ⟨_,back⟩ a rank
    | _,_ => false

def readAt := ∀ i, (q.atVertex read X Y i).isSome

def family (all : q.readAt read X Y) : Family X Y where
  destination := q.location H G
  arrow i := (q.atVertex read X Y i).get (all i)

theorem coherent (all : q.readAt read X Y) (n rank : Nat) :
    q.testSquare read X Y n rank = (q.family read X Y all).square n rank := by
  unfold testSquare Family.square
  cases G.presentation.arrows n with
  | none => rfl
  | some e =>
    dsimp only
    rw [← Option.some_get (all e.source),← Option.some_get (all e.target)]
    rfl

def presents (f : X.diagram.value ⟶ Y.diagram.value) :=
  ∀ i, ∃ a, q.atVertex read X Y i = some a ∧
    Represents f (G.presentation.project.obj i) (H.presentation.project.obj (q.location H G i)) a.1

theorem at_all (all : q.readAt read X Y) (f : X.diagram.value ⟶ Y.diagram.value) :
    q.presents read X Y f ↔ (q.family read X Y all).names f := by
  constructor
  · intro h i
    obtain ⟨a,ok,rep⟩ := h i
    have eq := Option.some.inj ((Option.some_get (all i)).trans ok)
    rw [← eq] at rep
    exact rep
  · intro h i
    exact ⟨_,(Option.some_get (all i)).symm,h i⟩

theorem admitted_iff :
    (∃! f, q.presents read X Y f) ↔
      q.readAt read X Y ∧ ∀ n, ∃ r, q.testSquare read X Y n r := by
  by_cases all : q.readAt read X Y
  · rw [and_iff_right all]
    have same := funext fun f => propext (q.at_all read X Y all f)
    rw [show q.presents read X Y = (q.family read X Y all).names from same]
    simp only [Family.square_iff,q.coherent read X Y all]
  · constructor
    · rintro ⟨_,h,_⟩
      exact False.elim (all (fun i => (h i).elim (fun a ha =>
        Option.isSome_iff_exists.mpr ⟨a,ha.1⟩)))
    · exact fun h => (all h.1).elim

#print axioms admitted_iff

end Translation
end Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.NamedGraph.Selection
