module

public import Mettapedia.GSLT.Compilation.Correctness.CanonicalIndex
public import Mettapedia.GSLT.Compilation.Correctness.OpenPresentationSearch
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredFilteredSearch

/-!
# Search over the original filtered diagram

An effective index category gives its own search by presenting every
arrow as a generator. The specification below is consequence in the
original filtered diagram. No separate diagram of route words occurs
in that specification.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.Canonical

open _root_.CategoryTheory
open scoped _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)

universe v

section Inferences

open ContextualPresentation

variable (X : IndDiagram ContextualPresentation) [Encodable (Edge X.I)]
  (supply : ∀ i, Enumeration (X.F.obj i))
  (indices : List (Paths X.I)) (ne : indices ≠ []) (arrows : List Nat)
  (good : (presentation X.I).Inside indices.toFinset arrows)
  {V : Type v} {m : Nat} (origin : V → ↥indices.toFinset)
  (facts : ∀ v, (X.F.obj (origin v).val).Fact)
  (premises : Fin m → List V) (conclusion : Fin m → V)

/-- The resulting search needs no enumeration of the objects or paths
in a quotient category. -/
def inferences : Nat → Bool :=
  search (presentation X.I) (pathComposition X.I ⋙ X.F) supply indices ne arrows
    origin facts premises conclusion

include good in
theorem inferences_iff :
    (∃ n, inferences X supply indices ne arrows origin facts premises conclusion n = true) ↔
      ∀ e, Provable X (fun v => (origin v).val) facts (premises e) (conclusion e) := by
  refine (ContextualPresentation.colimit_iff (presentation X.I) (free X.I) (supported X.I)
    (pathComposition X.I ⋙ X.F) (respects_map X.I X.F) supply indices ne arrows good
    origin facts premises conclusion).trans ?_
  let point := fun v => (presentation X.I).project.obj (origin v).val
  let base : V → X.I := fun v => (origin v).val
  have acted : (fun v => Interpretation.judgment (𝟙 (X.F.obj (base v))) (facts v)) = facts :=
    funext fun v => Interpretation.judgment_ident (facts v)
  constructor
  · intro yes e
    have proof := carries (diagramIso X).hom point base (fun v => 𝟙 (X.F.obj (base v)))
      (fun v => at_origin X (base v)) facts _ _ (yes e)
    erw [acted] at proof
    exact proof
  · intro yes e
    have proof := carries (diagramIso X).inv base point (fun v => 𝟙 (X.F.obj (base v)))
      (fun v => inverse_origin X (base v)) facts _ _ (yes e)
    erw [acted] at proof
    exact proof

end Inferences

section Computations

open AuthoredStages
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open IndexedOperational.OperationalColimits (Test theory transport transport_inject)

variable (X : IndDiagram Language) [Encodable (Edge X.I)]
  (guides : ∀ i, (data (X.F.obj i)).Guide)
  (indices : List (Paths X.I)) (ne : indices ≠ []) (arrows : List Nat)
  (good : (presentation X.I).Inside indices.toFinset arrows)
  {V : Type v} [Finite V] {m : Nat}
  (origin : V → Paths X.I) (inside : ∀ v, origin v ∈ indices.toFinset)
  (terms : V → Pattern) (src dst : Fin m → V) (query : Fin m → Test)

def computations : Nat → Bool :=
  Network.search (presentation X.I) (pathComposition X.I ⋙ X.F) guides
    indices ne arrows origin inside terms src dst query

include good in
theorem computations_iff :
    (∃ n, computations X guides indices ne arrows origin inside terms src dst query n = true) ↔
      ∀ e, (query e).holds (theory (original X))
        (atSource X (origin (src e)) (terms (src e)))
        (atSource X (origin (dst e)) (terms (dst e))) := by
  refine (Network.colimit_iff (presentation X.I) (pathComposition X.I ⋙ X.F)
    guides indices ne arrows origin inside terms src dst query
    (free X.I) (supported X.I) (respects_map X.I X.F) good).trans ?_
  constructor
  · intro yes e
    have proof := (query e).carry (transport source (diagramIso X).hom) (yes e)
    unfold atSource original at proof
    erw [transport_inject source (at_origin X (origin (src e))),
      transport_inject source (at_origin X (origin (dst e)))] at proof
    exact proof
  · intro yes e
    have proof := (query e).carry (transport source (diagramIso X).inv) (yes e)
    unfold atSource original at proof
    erw [transport_inject source (inverse_origin X (origin (src e))),
      transport_inject source (inverse_origin X (origin (dst e)))] at proof
    exact proof

end Computations

#print axioms inferences_iff
#print axioms computations_iff

end Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.Canonical
