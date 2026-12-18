module

public import Mettapedia.GSLT.Compilation.Correctness.ListedDiagramAdmission
public import Mettapedia.GSLT.Compilation.Correctness.ListedDiagramMaps

/-!
# Comparing supported actions in a listed receiving diagram

Given two arrows with a common domain, check their images after
two compatible words of generators. The supports of those words
are calculated by the path interpreter. No decidable equality of
the ambient hom-set or of the ind-object is used by the search.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.NamedGraph.Selection

open _root_.CategoryTheory
open scoped _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)

universe u

variable {V E T : Type} {G : NamedGraph V E} {C : Type u} [Category.{0} C]
  {test : ArrowEquality C} {read : DiagramReader T E test}
  [DecidableEq V] {s : G.Selection read}

namespace Accepted

variable (h : s.Accepted)

abbrev stage := s.reading h.active
abbrev system := h.stage.functor

theorem respects : G.presentation.Respects h.system := h.stage.respects h.agrees

variable {D : C} {i j : G.Index}
  (a : test.Arrow D (h.system.obj i)) (b : test.Arrow D (h.system.obj j))

/-- The order of the two supplied indices is irrelevant to equality.
When the indices agree they share a single continuation. -/
def compares (rank : Nat) :=
  let requests := [i,j]
  (G.presentation.visit requests (by simp [requests]) [] rank).any fun ⟨_,r⟩ =>
    let k := Presentation.request h.system a.1 b.1
    test.compare
      (test.combine a.2 (h.stage.named (r _ k.left.property)))
      (test.combine b.2 (h.stage.named (r _ k.right.property)))

theorem compares_iff :
    (∃ n, h.compares a b n) ↔
      Ind.yoneda.map a.1 ≫ h.diagram.ι (G.presentation.project.obj i) =
      Ind.yoneda.map b.1 ≫ h.diagram.ι (G.presentation.project.obj j) := by
  let k := Presentation.request h.system a.1 b.1
  have inside : G.presentation.Inside [i,j].toFinset [] := by intro n hn; contradiction
  have eq := G.presentation.comparisons G.free h.cones inside h.system h.respects
    (fun _ : Fin 1 => k)
  constructor
  · rintro ⟨n,yes⟩
    change (G.presentation.visit [i,j] _ [] n).any _ = true at yes
    cases seen : G.presentation.visit [i,j] (by simp) [] n with
    | none => rw [seen] at yes; contradiction
    | some c =>
      obtain ⟨t,r⟩ := c
      rw [seen] at yes
      obtain ⟨_,valid⟩ := G.presentation.visit_sound seen
      exact eq.mpr ⟨t,_,r,valid,fun _ => (test.exact _ _).mp yes⟩ 0
  · intro same
    obtain ⟨t,w,r,valid,hit⟩ := eq.mp (fun _ => same)
    obtain ⟨rank,found⟩ := G.presentation.visit_complete (by simp) inside valid
    refine ⟨rank,?_⟩
    change (G.presentation.visit [i,j] _ [] rank).any _ = true
    rw [found]
    exact (test.exact _ _).mpr (hit 0)

#print axioms compares_iff

end Accepted
end Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.NamedGraph.Selection
