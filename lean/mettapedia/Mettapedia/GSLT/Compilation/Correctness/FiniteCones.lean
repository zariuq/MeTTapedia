module

public import Mettapedia.GSLT.Compilation.Correctness.CheckedDiagram
public import Mettapedia.GSLT.Compilation.Correctness.ExplicitCones

/-!
# Finite diagram syntax with supplied cone data

The object and arrow choices and the witnesses of the cone can all
be given explicitly. Existence of an accepted reading is equivalent
to finding the same declarations through the general enumerator.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.Scheme

open _root_.CategoryTheory

universe u

variable {C : Type u} [Category.{0} C] {test : ArrowEquality C}
    {E T : Type} {n : Nat} (D : Scheme n E) (R : DiagramReader T E test)
    (data : Fin (n+1) → T)

def inspectCone (choices : D.Choices) (w : Words D.graph.Index D.edges) : Option (D.Reading test) :=
  (D.interpret R data choices).filter fun q =>
    D.agrees q.interpreted && (D.index.explicitCone D.objects D.nonempty w).isSome

theorem reads_iff (q : D.Reading test) :
    (∃ choices words, inspectCone D R data choices words = some q) ↔
      ∃ rank p, D.search R data rank = some p ∧ p.data = q := by
  rw [D.search_iff]
  constructor
  · rintro ⟨choices,w,h⟩
    obtain ⟨read,checks⟩ := Option.filter_eq_some_iff.mp h
    obtain ⟨valid,cone⟩ := Bool.and_eq_true_iff.mp checks
    obtain ⟨n,_,same⟩ := D.index.occurs D.objects D.nonempty w
    have used := (D.interpret_iff R data choices q).mp read
    exact ⟨⟨fun i => ⟨_,used.1 i⟩,fun i => ⟨_,used.2 i⟩⟩,(D.agrees_iff _).mp valid,
      D.cone_iff.mp ⟨n,by unfold Scheme.cone;rw [← same];exact cone⟩⟩
  · rintro ⟨spelling,legal,filtered⟩
    obtain ⟨_,h⟩ := (D.interprets_iff R data _).mpr spelling
    obtain ⟨choices,_,seen⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rank,found⟩ := D.cone_iff.mpr filtered
    refine ⟨choices,Words.atRank D.objects D.edges rank,Option.filter_eq_some_iff.mpr
      ⟨seen,Bool.and_eq_true_iff.mpr ⟨(D.agrees_iff _).mpr legal,?_⟩⟩⟩
    rw [PresentedRoutes.Presentation.atRank]
    exact found


#print axioms reads_iff

end Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.Scheme
