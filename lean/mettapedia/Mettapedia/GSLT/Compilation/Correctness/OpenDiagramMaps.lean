module

public import Mettapedia.GSLT.Compilation.Correctness.OpenDiagramSearch
public import Mettapedia.GSLT.Compilation.Correctness.OpenTransfers
public import Mettapedia.GSLT.Compilation.Correctness.DependentTransfer

/-!
# Sending open questions through a listed interpretation

Read the selected declarations at the finitely many requested
origins. Push the arguments, assumptions, and chosen observations
through those maps before searching for a single receiving stage.
The operation also applies when two distinct origins have the same
destination. An incorrect reading at either origin invalidates the
trial.

When the declarations present a genuine ind-morphism, every positive
source observation is found in the target. An isomorphism also gives
the reverse implication.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Public.OpenDiagram

open _root_.CategoryTheory
open PresentedRoutes (NamedGraph DiagramReader)
open PresentedRoutes.NamedGraph.Selection (Translation vertex)
open Mettapedia.CategoryTheory.IndDiagram (Represents)
open Mixed (holds position)

variable {V W E D S T P L : Type} [DecidableEq V] [DecidableEq W] {n m : Nat}
  {source : DiagramReader S E (ChannelMap.equality n)}
  {target : DiagramReader T D (ChannelMap.equality n)}
  {G : NamedGraph V E} {H : NamedGraph W D}
  {s : G.Selection source} (t : H.Selection target) (q : Translation V W L)
  (read : DiagramReader P L (ChannelMap.equality n))
  (sites : List G.Index) (ne : sites ≠ []) (ready : s.present sites.toFinset)

abbrev places (H : NamedGraph W D) := sites.map (q.location H G)

omit [DecidableEq V] [DecidableEq W] in
theorem nonempty (H : NamedGraph W D) (ne : sites ≠ []) : places q sites H ≠ [] := by
  simp [places,ne]

def destination (H : NamedGraph W D) (i : sites.toFinset) : (places q sites H).toFinset :=
  ⟨q.location H G i.val,List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_toFinset.mp i.property))⟩

structure Delivery (ready : s.present sites.toFinset) where
  received : t.present (places q sites H).toFinset
  leg : ∀ i, (ChannelMap.equality n).Arrow (vertex ready i) (vertex received (destination q sites H i))

def choose (y : t.present (places q sites H).toFinset) (i : sites.toFinset) :=
  q.leg read s t i.val (ready _ i.property) (y _ (destination q sites H i).property)

def deliver : Option (Delivery t q sites ready) :=
  if seen : t.offered (places q sites H).toFinset then
    let y := (t.offered_iff _).mp seen
    if ok : ∀ i, (choose t q read sites ready y i).isSome = true then
      some ⟨y,fun i => (choose t q read sites ready y i).get (ok i)⟩
    else none
  else none

variable (questions : Fin m → Probe.Question (vertex ready))
  (links : List Nat) (u : Delivery t q sites ready)

def sent (j : Fin m) :=
  Probe.send (H := vertex u.received) (destination q sites H)
    (fun i => (u.leg i).1) (fun i => (u.leg i).2) (questions j)

def deliverAt (route depth : Nat) (word : List Nat) :=
  (deliver t q read sites ready).any fun p =>
    check (places q sites H) (nonempty q sites H ne) links p.received
      (sent t q sites ready questions p) route depth word

def explore (rank : Nat) :=
  (deliver t q read sites ready).any fun p =>
    search (places q sites H) (nonempty q sites H ne) links p.received
      (sent t q sites ready questions p) rank

theorem explore_iff (Y : t.Accepted)
    (good : H.presentation.Inside (places q sites H).toFinset links)
    (issued : deliver t q read sites ready = some u) :
    (∃ rank, explore t q read sites ne ready questions links rank) ↔
      ∀ j, holds Y.diagram (position H.presentation (places q sites H).toFinset)
        (sent t q sites ready questions u j).ask := by
  simp only [explore,issued,Option.any_some]
  exact search_iff _ _ _ _ _ Y good

variable {t} (X : s.Accepted) (Y : t.Accepted)

theorem issued {f : X.diagram.value ⟶ Y.diagram.value} (rep : q.presents read X Y f) :
    ∃ p, deliver t q read sites ready = some p ∧
      ∀ i : sites.toFinset, Represents f (G.presentation.project.obj i.val)
        (H.presentation.project.obj (destination q sites H i).val) (p.leg i).1 := by
  have seen : t.offered (places q sites H).toFinset :=
    (t.offered_iff _).mpr (fun _ _ => Y.active.vertices _)
  let y := (t.offered_iff _).mp seen
  have all (i : sites.toFinset) : (choose t q read sites ready y i).isSome = true := by
    obtain ⟨a,ok,_⟩ := rep i.val
    exact Option.isSome_iff_exists.mpr ⟨a,ok⟩
  let p : Delivery t q sites ready := ⟨y,fun i => (choose t q read sites ready y i).get (all i)⟩
  refine ⟨p,?_,?_⟩
  · rw [deliver,dite_eq_left seen]
    exact dite_eq_left all
  · intro i
    obtain ⟨a,ok,yes⟩ := rep i.val
    have same : p.leg i = a := Option.some.inj ((Option.some_get _).trans ok)
    rw [same]
    exact yes

theorem send {f : X.diagram.value ⟶ Y.diagram.value} (rep : q.presents read X Y f)
    (good : H.presentation.Inside (places q sites H).toFinset links)
    (positive : ∀ j, holds X.diagram (position G.presentation sites.toFinset) (questions j).ask) :
    ∃ rank, explore t q read sites ne ready questions links rank := by
  obtain ⟨p,ok,legs⟩ := issued q read sites ready X Y rep
  apply (explore_iff t q read sites ne ready questions links p Y good ok).mpr
  intro j
  exact Mixed.carries (X := X.diagram) (Y := Y.diagram) (position G.presentation sites.toFinset)
    (position H.presentation (places q sites H).toFinset) (destination q sites H)
    (fun i => (p.leg i).1) f legs (questions j).ask (positive j)

theorem reflect (e : X.diagram.value ≅ Y.diagram.value) (rep : q.presents read X Y e.hom)
    (good : H.presentation.Inside (places q sites H).toFinset links) :
    (∃ rank, explore t q read sites ne ready questions links rank) ↔
      ∀ j, holds X.diagram (position G.presentation sites.toFinset) (questions j).ask := by
  obtain ⟨p,ok,legs⟩ := issued q read sites ready X Y rep
  rw [explore_iff t q read sites ne ready questions links p Y good ok]
  exact forall_congr' fun j =>
    (Mixed.iso_iff (X := X.diagram) (Y := Y.diagram) (position G.presentation sites.toFinset)
      (position H.presentation (places q sites H).toFinset) (destination q sites H)
      (fun i => (p.leg i).1) e legs (questions j).ask).symm

#print axioms send
#print axioms reflect

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Public.OpenDiagram
