module

public import Mettapedia.GSLT.Compilation.Correctness.EndpointSearch
public import Mettapedia.GSLT.Compilation.Correctness.ExplicitCones

/-!
# Requesting observed computations along explicit paths

A supplied cone shortens the search for compatible theory maps.
The submitted paths and equation edits are consumed unchanged.
The resulting answer belongs to the same search over all finite
witnesses. The caller can inspect the selected interpretation of
each input and the receiving stage.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Endpoint

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.OSLF.MeTTaIL Syntax
open Control (OperationSupport)
open Structural (Event)
open Structural.Table (unrestricted)
open IndexedOperational (OperationalTheory OperationalTranslation)
open PresentedRoutes (ArrowEquality DiagramReader)

open PresentedRoutes (NamedGraph)
open PresentedRoutes.NamedGraph.Selection (Arrival)
open IndexedOperational.OperationalColimits (Test theory inject transport transport_inject)
open Mettapedia.GSLT.Scope.DisparitySearch (diagonal exists_diagonal_eq)
open PresentedRoutes (Words)
open PresentedRoutes.NamedGraph.Selection (receive)

universe v

variable {V E T : Type} [DecidableEq V] {G : NamedGraph V E}
    {read : DiagramReader T E equality} (s : G.Selection read)
    (sites : List G.Index) (occupied : sites ≠ []) (links : List Nat)
    {P : Type v} {m : Nat} (origin : P → G.Index) (inside : ∀ i, origin i ∈ sites.toFinset)
    (terms : P → Pattern) (src dst : Fin m → P) (query : Fin m → Test)

def submit := s.submit sites occupied links (passes s sites origin inside terms src dst query)

theorem occurs (w : Words G.Index links) (depth : Nat) :
    ∃ n, answer s sites occupied links origin inside terms src dst query n =
      submit s sites occupied links origin inside terms src dst query w depth :=
  s.occurs sites occupied links _ w depth

theorem accepts (h : s.Accepted) [Finite P] (contained : G.presentation.Inside sites.toFinset links) :
    (∃ w depth, (submit s sites occupied links origin inside terms src dst query w depth).isSome) ↔
      ∀ e, (query e).holds (theory (h.diagram.F ⋙ emitted))
        (inject (h.diagram.F ⋙ emitted) (G.presentation.project.obj (origin (src e))) (terms (src e)))
        (inject (h.diagram.F ⋙ emitted) (G.presentation.project.obj (origin (dst e))) (terms (dst e))) := by
  exact (s.submits_iff sites occupied links _).trans
    (executed s sites occupied links origin inside terms src dst query h contained)

#print axioms occurs
#print axioms accepts

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Endpoint
