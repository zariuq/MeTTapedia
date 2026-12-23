module

public import Mettapedia.GSLT.Compilation.Correctness.NamedGraph
public import Mettapedia.GSLT.Compilation.Correctness.PresentedDiagrams

/-!
# The index with one new language at every successor

Arrows are enumerated by their source. For each finite request take the
largest requested index. The path there from an earlier index is exactly
the list of intervening arrows. All the triangles commute as words, so
the growing family needs no global cone or quotient equations.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.Successors

open _root_.CategoryTheory
open Control.ListedStageRoutes

variable {E : Type} (label : Nat → E)

def graph : NamedGraph Nat E where
  generators k := some ⟨k,k+1,label k⟩
  laws _ := none

abbrev index := (graph label).presentation

def path (i : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => i :: path (i+1) k

def edge (i : Nat) : StageArrow (graph label).Index :=
  ⟨(graph label).point i,(graph label).point (i+1),
    (Paths.of _).map (show (graph label).Link ⟨i⟩ ⟨i+1⟩ from ⟨i,label i,rfl⟩)⟩

theorem arrow (i : Nat) : (index label).arrows i = some (edge label i) :=
  (graph label).at_generator (e := ⟨i,i+1,label i⟩) rfl

theorem forward (i n : Nat) :
    ∃ f : (graph label).point i ⟶ (graph label).point (i+n),
      (index label).read ((graph label).point i) (path i n) =
        some ⟨(graph label).point (i+n), f⟩ := by
  induction n generalizing i with
  | zero => exact ⟨𝟙 _,rfl⟩
  | succ n ih =>
    rw [show i + (n+1) = i+1+n by omega]
    obtain ⟨g,tail⟩ := ih (i+1)
    have first : (index label).read ((graph label).point i) [i] =
        some ⟨(graph label).point (i+1),(edge label i).arrow⟩ := by
      simp [Presentation.read,readRoute,arrow,edge]
      exact ⟨rfl,rfl⟩
    exact ⟨_,readRoute_append first tail⟩

theorem supported : (index label).Supported := by
  intro S E inside
  let G := graph label
  let k := S.sup G.name
  refine ⟨G.point k,fun i => path (G.name i) (k - G.name i),?_,?_⟩
  · intro i mem
    have le : G.name i ≤ k := Finset.le_sup (f := G.name) mem
    have read := forward label (G.name i) (k - G.name i)
    rw [Nat.add_sub_of_le le] at read
    exact read
  · intro n here d named
    obtain ⟨d',found,_,last⟩ := inside n here
    cases Option.some.inj (found.symm.trans named)
    cases Option.some.inj ((arrow label n).symm.trans found)
    have bound : n+1 ≤ k := Finset.le_sup (f := G.name) last
    change ∃ rank, (index label).tryRank (G.point n) (n :: path (n+1) (k-(n+1))) rank =
      some (path n (k-n))
    rw [show k-n = k-(n+1)+1 by omega, path]
    exact ⟨Encodable.encode ([] : List Edit), by simp [Presentation.tryRank,Presentation.applyEdits]⟩

theorem filtered : IsFiltered (_root_.CategoryTheory.Quotient (index label).relation) :=
  (index label).filtered (graph label).free (supported label)

#print axioms supported
#print axioms filtered

end Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.Successors
