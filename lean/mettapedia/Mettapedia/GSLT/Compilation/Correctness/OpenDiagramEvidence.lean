module

public import Mettapedia.GSLT.Compilation.Correctness.OpenDiagramMaps

/-!
# Evidence returned by local diagram search

A returned answer includes the receiving vertex, one path per origin,
the realized maps at that vertex and the checked evidence of every
question. Each choice of receiving paths and each accepted tuple of
proofs occurs at some rank. The caller can also specify a route and
a proof word directly.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Public.OpenDiagram

open _root_.CategoryTheory
open PresentedRoutes (NamedGraph DiagramReader)
open PresentedRoutes.NamedGraph.Selection (vertex receive action Arrival)
open Mettapedia.GSLT.Scope.DisparitySearch (diagonal exists_diagonal_eq)
open Mettapedia.Computability.PrefixEnumeration (Enumeration)
open Mixed (holds position)

variable {V E T : Type} [DecidableEq V] {n m : Nat}
  {G : NamedGraph V E} {read : DiagramReader T E (ChannelMap.equality n)}
  {s : G.Selection read}
  (sites : List G.Index) (ne : sites ≠ []) (links : List Nat)
  (ready : s.present sites.toFinset)
  (questions : Fin m → Probe.Question (vertex ready))

abbrev Data {k : G.Index} (u : Arrival ready k) :=
  Probe.Evidence (fun i => (u.map i).1) questions

abbrev Response :=
  Σ k : G.Index, (∀ i ∈ sites.toFinset, i ⟶ k) ×
    Σ u : Arrival ready k, Data sites ready questions u

def inspectData {k : G.Index} (u : Arrival ready k) (p : Data sites ready questions u) :=
  Probe.accepted (fun i => (u.map i).1) (fun i => (u.map i).2) questions p

def offer {k : G.Index} (u : Arrival ready k) (depth : Nat) (word : List Nat) :=
  ((Probe.enumeration (fun i => (u.map i).1) questions).atWord depth word).filter
    (inspectData sites ready questions u)

def responseAt (route depth : Nat) (word : List Nat) : Option (Response sites ready questions) :=
  if s.lawsUsed links route then
    (G.presentation.visit sites ne links route).bind fun ⟨k,r⟩ =>
      (receive ready k r).bind fun u =>
        (offer sites ready questions u depth word).map fun w => ⟨k,r,u,w⟩
  else none

def response (rank : Nat) : Option (Response sites ready questions) :=
  let (route,attempt) := diagonal rank
  (Encodable.decode attempt : Option (Nat × List Nat)).bind fun p =>
    responseAt sites ne links ready questions route p.1 p.2

theorem at_iff (route depth : Nat) (word : List Nat) :
    (responseAt sites ne links ready questions route depth word).isSome =
      check sites ne links ready questions route depth word := by
  unfold responseAt check
  cases s.lawsUsed links route with
  | false => rfl
  | true =>
    cases G.presentation.visit sites ne links route with
    | none => rfl
    | some c =>
      obtain ⟨k,r⟩ := c
      simp only [ite_true,Option.bind_some,Option.any_some,Bool.true_and]
      cases receive ready k r with
      | none => rfl
      | some u =>
        simp only [Option.bind_some,Option.isSome_map,Option.any_some,offer,tryWord]
        cases (Probe.enumeration (fun i => (u.map i).1) questions).atWord depth word with
        | none => rfl
        | some a => simp [inspectData]

theorem response_iff (rank : Nat) :
    (response sites ne links ready questions rank).isSome =
      search sites ne links ready questions rank := by
  unfold response search
  cases diagonal rank with
  | mk route attempt =>
    dsimp only
    cases decoded : Encodable.decode (α := Nat × List Nat) attempt with
    | none =>
      simp only [Option.bind_none,Option.isSome_none]
      unfold inspect
      cases G.presentation.visit sites ne links route <;> simp_all
    | some p =>
      rw [Option.bind_some,at_iff]
      unfold check
      congr 2
      funext a
      obtain ⟨k,r⟩ := a
      dsimp only
      congr 1
      funext u
      unfold inspect
      simp_all

theorem returns_iff (h : s.Accepted) (k : G.Index) (r : ∀ i ∈ sites.toFinset, i ⟶ k)
    (u : Arrival ready k) (p : Data sites ready questions u) :
    (∃ rank, response sites ne links ready questions rank = some ⟨k,r,u,p⟩) ↔
      G.presentation.Inside sites.toFinset links ∧
      (∃ word, G.presentation.Certified sites.toFinset links k word r) ∧
      receive ready k r = some u ∧ inspectData sites ready questions u p := by
  constructor
  · rintro ⟨rank,found⟩
    unfold response at found
    obtain ⟨code,_,ok⟩ := Option.bind_eq_some_iff.mp found
    unfold responseAt at ok
    rw [ite_eq_left (NamedGraph.Selection.respects h _ _)] at ok
    obtain ⟨⟨j,f⟩,seen,result⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨v,hv,answer⟩ := Option.bind_eq_some_iff.mp result
    obtain ⟨a,yes,eq⟩ := Option.map_eq_some_iff.mp answer
    cases eq
    obtain ⟨inside,issued⟩ := G.presentation.visit_sound seen
    exact ⟨inside,⟨_,issued⟩,hv,(Option.filter_eq_some_iff.mp yes).2⟩
  · rintro ⟨inside,⟨w,ok⟩,path,accepted⟩
    obtain ⟨route,seen⟩ := G.presentation.visit_complete ne inside ok
    obtain ⟨attempt,issued⟩ := (Probe.enumeration (fun i => (u.map i).1) questions).reaches p
    obtain ⟨code,decoded,hp⟩ := Option.bind_eq_some_iff.mp issued
    obtain ⟨rank,index⟩ := exists_diagonal_eq route attempt
    refine ⟨rank,?_⟩
    rw [response,index]
    dsimp only
    rw [decoded,Option.bind_some]
    simp [responseAt,NamedGraph.Selection.respects h,seen,path,offer,hp,accepted]

section Maps

open PresentedRoutes.NamedGraph.Selection (Translation)

variable {W D U P L : Type} [DecidableEq W] {H : NamedGraph W D}
  {target : DiagramReader U D (ChannelMap.equality n)}
  (t : H.Selection target) (q : Translation V W L)
  (operator : DiagramReader P L (ChannelMap.equality n))

abbrev Returned :=
  Σ u : Delivery t q sites ready, Response (places q sites H) u.received
    (sent t q sites ready questions u)

def forwardAt (route depth : Nat) (word : List Nat) :
    Option (Returned sites ready questions t q) :=
  (deliver t q operator sites ready).bind fun u =>
    (responseAt (places q sites H) (nonempty q sites H ne) links u.received
      (sent t q sites ready questions u) route depth word).map (fun answer => ⟨u,answer⟩)

def forward (rank : Nat) : Option (Returned sites ready questions t q) :=
  (deliver t q operator sites ready).bind fun u =>
    (response (places q sites H) (nonempty q sites H ne) links u.received
      (sent t q sites ready questions u) rank).map (fun answer => ⟨u,answer⟩)

theorem forwardAt_iff (route depth : Nat) (word : List Nat) :
    (forwardAt sites ne links ready questions t q operator route depth word).isSome =
      deliverAt t q operator sites ne ready questions links route depth word := by
  unfold forwardAt deliverAt
  cases deliver t q operator sites ready <;> simp [at_iff]

theorem forward_iff (rank : Nat) :
    (forward sites ne links ready questions t q operator rank).isSome =
      explore t q operator sites ne ready questions links rank := by
  unfold forward explore
  cases deliver t q operator sites ready <;> simp [response_iff]

variable {t} (X : s.Accepted) (Y : t.Accepted)

theorem reaches {f : X.diagram.value ⟶ Y.diagram.value} (rep : q.presents operator X Y f)
    (good : H.presentation.Inside (places q sites H).toFinset links)
    (positive : ∀ j, holds X.diagram (position G.presentation sites.toFinset) (questions j).ask) :
    ∃ rank witness, forward sites ne links ready questions t q operator rank = some witness := by
  simp only [← Option.isSome_iff_exists,forward_iff]
  exact send q operator sites ne ready questions links X Y rep good positive

theorem recovers (e : X.diagram.value ≅ Y.diagram.value) (rep : q.presents operator X Y e.hom)
    (good : H.presentation.Inside (places q sites H).toFinset links) :
    (∃ rank witness, forward sites ne links ready questions t q operator rank = some witness) ↔
      ∀ j, holds X.diagram (position G.presentation sites.toFinset) (questions j).ask := by
  simp only [← Option.isSome_iff_exists,forward_iff]
  exact reflect q operator sites ne ready questions links X Y e rep good

#print axioms reaches
#print axioms recovers

end Maps

#print axioms response_iff
#print axioms returns_iff

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Public.OpenDiagram
