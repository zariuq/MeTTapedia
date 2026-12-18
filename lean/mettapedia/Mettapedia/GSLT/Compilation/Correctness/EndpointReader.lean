module

public import Mettapedia.GSLT.Compilation.Correctness.EndpointCones
public import Mettapedia.GSLT.Compilation.Correctness.FiniteCones
public import Mettapedia.GSLT.Compilation.Correctness.GradedDiagram
public import Mettapedia.GSLT.Compilation.Correctness.OpenTransfers

/-!
# Effective reading of diagrams with changing signatures

Every vertex receives a checked reading of its own source. A generator
may rename or merge symbols, interpret a constructor by an expression,
or change its typed argument order. The interpretation retains a
transformer of individual proofs. Equations of this diagram compare
the action on endpoints.

The endpoint observation forgets the charge table of a source file.
Comparing charges or proofs uses a finer class of maps.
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
open PresentedRoutes (Words Scheme)
open RuleObservations (File)
open AuthoredCompilation (ReadingOf sourceSignatures)

variable {T V : Type}

def reader (pick : T → Nat → Option Stage) : DiagramReader T Label equality where
  vertex := pick
  edge A B label _ := read A B label

abbrev files (V : Type) := reader (@File.pick V)

def available (f : File V) (x : Object) :=
  ReadingOf sourceSignatures .empty f.grammar f.input f.policy (here x).result

theorem parsed {f : File V} {n : Nat} {A : Object} (h : (files V).vertex f n = some A) :
    available f A := by
  have yes := (f.picked_iff (show Stage from A).result).mp ⟨n,A,h,rfl⟩
  exact ⟨yes.1,yes.2.1,rfl⟩

namespace Finite

variable {n : Nat} (D : Scheme n Label)

theorem issued {fs : Fin (n+1) → File V} {choices w q}
    (seen : D.inspectCone (files V) fs choices w = some q) (i : Fin (n+1)) :
    available (fs i) (q.objects i) := by
  obtain ⟨input,_⟩ := Option.filter_eq_some_iff.mp seen
  exact parsed (((D.interpret_iff ..).mp input).1 i)

def direct (fs : Fin (n+1) → File V) (depth : Nat) (w : Words D.graph.Index D.edges) :=
  D.inspectCone (files V) fs (fun _ => File.direct depth,fun _ => 0) w

#print axioms issued

end Finite

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Endpoint
