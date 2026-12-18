module

public import Mettapedia.GSLT.Compilation.Correctness.ListedPreparation
public import Mettapedia.GSLT.Compilation.Correctness.DependentDiagram

/-!
# Dependent search by reading a finite part of an open diagram

The caller selects a finite family of already read vertices. Each
attempt looks up the chosen routes and the laws used by its edit
scripts. The same receiving object checks the translated questions.
The algorithm does not take a proof that the rest of the diagram
has been read or even that it is filtered. Those hypotheses are
used to relate its results to the ind-object.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Public.OpenDiagram

open _root_.CategoryTheory
open PresentedRoutes (NamedGraph)
open PresentedRoutes.NamedGraph.Selection (present vertex receive received Arrival)
open Mettapedia.GSLT.Scope.DisparitySearch (diagonal exists_diagonal_eq)
open Mettapedia.Computability.PrefixEnumeration (Enumeration)
open Mixed (holds position)

variable {V E T : Type} [DecidableEq V] {n m : Nat}
  {G : NamedGraph V E} {read : PresentedRoutes.DiagramReader T E (ChannelMap.equality n)}
  {s : G.Selection read}
  (sites : List G.Index) (ne : sites ≠ []) (links : List Nat)
  (ready : s.present sites.toFinset)
  (questions : Fin m → Probe.Question (vertex ready))

def tryWord {k : G.Index} (u : Arrival ready k) (depth : Nat) (word : List Nat) :=
  let chosen := fun i => (u.map i).1
  let support := fun i => (u.map i).2
  ((Probe.enumeration chosen questions).atWord depth word).any (Probe.accepted chosen support questions)

/-- Each request is interpreted in the selected receiving signature. -/
def inspect {k : G.Index} (u : Arrival ready k) (rank : Nat) : Bool :=
  ((Encodable.decode rank : Option (Nat × List Nat))).any fun p => tryWord sites ready questions u p.1 p.2

theorem inspect_iff {k : G.Index} (u : Arrival ready k) (rank : Nat) :
    inspect sites ready questions u rank =
      Probe.trial (fun i => (u.map i).1) (fun i => (u.map i).2) questions rank := by
  unfold inspect tryWord Probe.trial Enumeration.atRank
  cases Encodable.decode (α := Nat × List Nat) rank <;> rfl

def check (route depth : Nat) (word : List Nat) : Bool :=
  s.lawsUsed links route &&
    (G.presentation.visit sites ne links route).any fun ⟨k,r⟩ =>
      (receive ready k r).any fun u => tryWord sites ready questions u depth word

def search (rank : Nat) : Bool :=
  let (route,attempt) := diagonal rank
  s.lawsUsed links route &&
    (G.presentation.visit sites ne links route).any fun ⟨k,r⟩ =>
      (receive ready k r).any fun u => inspect sites ready questions u attempt

theorem check_occurs (route depth : Nat) (word : List Nat) :
    ∃ rank, search sites ne links ready questions rank = check sites ne links ready questions route depth word := by
  obtain ⟨rank,eq⟩ := exists_diagonal_eq route (Encodable.encode (depth,word))
  exact ⟨rank,by simp [search,check,eq,inspect]⟩

theorem coincides (h : s.Accepted) (rank : Nat) :
    search sites ne links ready questions rank =
      Probe.search G.presentation h.system (fun a => h.stage.named a)
        sites ne links questions rank := by
  unfold search Probe.search PresentedRoutes.Presentation.search
  cases diagonal rank with
  | mk route attempt =>
    dsimp only
    rw [NamedGraph.Selection.respects h,Bool.true_and]
    cases G.presentation.visit sites ne links route with
    | none => rfl
    | some c =>
      obtain ⟨k,r⟩ := c
      simp only [Option.any_some,received ready h,inspect_iff]
      rfl

theorem search_iff (h : s.Accepted) (good : G.presentation.Inside sites.toFinset links) :
    (∃ rank, search sites ne links ready questions rank) ↔
      ∀ i, holds h.diagram (position G.presentation sites.toFinset) (questions i).ask := by
  simp only [coincides sites ne links ready questions h]
  exact Probe.search_iff G.presentation h.system (fun a => h.stage.named a)
    sites ne links questions G.free h.cones h.respects good

#print axioms check_occurs
#print axioms search_iff

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Public.OpenDiagram
