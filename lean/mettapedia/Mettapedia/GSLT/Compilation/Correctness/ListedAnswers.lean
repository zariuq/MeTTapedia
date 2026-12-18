module

public import Mettapedia.GSLT.Compilation.Correctness.ExplicitCones

/-!
# Receiving an observation at an actual target of a listed diagram

The search reads a finite cone, including every path and each used
equation. The final test has access to the actual receiving object
and one supported arrow per named origin. A caller can supply the
same words and edits directly.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.NamedGraph.Selection

open _root_.CategoryTheory
open Mettapedia.GSLT.Scope.DisparitySearch (diagonal exists_diagonal_eq)

universe u

variable {V E T : Type} [DecidableEq V] {G : NamedGraph V E}
    {C : Type u} [Category.{0} C] {test : ArrowEquality C}
    {read : DiagramReader T E test} (s : G.Selection read)
    (sites : List G.Index) (occupied : sites ≠ []) (links : List Nat)

structure Response where
  ready : s.present sites.toFinset
  receiver : G.Index
  paths : ∀ i ∈ sites.toFinset, i ⟶ receiver
  arrival : Arrival ready receiver
  depth : Nat

def Response.atTarget (a : Response s sites) : C :=
  (s.object (G.name a.receiver)).get a.arrival.endpoint

def propose (route depth : Nat) : Option (Response s sites) := do
  if readAt : s.offered sites.toFinset then
    guard (s.lawsUsed links route)
    let ⟨k,r⟩ ← G.presentation.visit sites occupied links route
    let ready := (s.offered_iff _).mp readAt
    return ⟨ready,k,r,← receive ready k r,depth⟩
  else none

def marked (w : Words G.Index links) (depth : Nat) : Option (Response s sites) := do
  if readAt : s.offered sites.toFinset then
    guard ((List.finRange links.length).all (fun i => (w.proof i).all fun p => s.law p.1))
    let ⟨k,r⟩ ← G.presentation.explicitCone sites occupied w
    let ready := (s.offered_iff _).mp readAt
    return ⟨ready,k,r,← receive ready k r,depth⟩
  else none

theorem atRank (route depth : Nat) :
    marked s sites occupied links (Words.atRank sites links route) depth =
      propose s sites occupied links route depth := by
  simp only [marked,propose,PresentedRoutes.Presentation.atRank]
  rfl

variable (ok : Response s sites → Bool)

def answer (rank : Nat) : Option (Response s sites) :=
  let (route,depth) := diagonal rank
  (s.propose sites occupied links route depth).filter ok

def submit (w : Words G.Index links) (depth : Nat) :=
  (s.marked sites occupied links w depth).filter ok

theorem occurs (w : Words G.Index links) (depth : Nat) :
    ∃ n, s.answer sites occupied links ok n = s.submit sites occupied links ok w depth := by
  obtain ⟨route,edits,legs⟩ := G.presentation.occurs sites occupied w
  obtain ⟨n,h⟩ := exists_diagonal_eq route depth
  have used : s.lawsUsed links route =
      (List.finRange links.length).all (fun i => (w.proof i).all fun p => s.law p.1) := by
    exact congrArg (fun p : Fin links.length → List PresentedRoutes.Edit =>
      (List.finRange links.length).all (fun i => (p i).all fun e => s.law e.1)) edits
  exact ⟨n,by simp only [answer,h,submit,marked,legs,propose,used]⟩

theorem submits_iff :
    (∃ w depth, (s.submit sites occupied links ok w depth).isSome) ↔
      ∃ rank, (s.answer sites occupied links ok rank).isSome := by
  constructor
  · rintro ⟨w,d,found⟩
    obtain ⟨n,seen⟩ := s.occurs sites occupied links ok w d
    exact ⟨n,by rw [seen]; exact found⟩
  · rintro ⟨n,seen⟩
    unfold answer at seen
    cases h : diagonal n with
    | mk route depth =>
      rw [h] at seen
      exact ⟨Words.atRank sites links route,depth,by rw [submit,atRank];exact seen⟩

theorem inspected {rank : Nat} {a : Response s sites}
    (hit : s.answer sites occupied links ok rank = some a) :
    G.presentation.Inside sites.toFinset links ∧
    (∃ words, G.presentation.Certified sites.toFinset links a.receiver words a.paths) ∧ ok a := by
  unfold answer at hit
  cases h : diagonal rank with
  | mk route depth =>
    rw [h] at hit
    obtain ⟨seen,checked⟩ := Option.filter_eq_some_iff.mp hit
    unfold propose at seen
    split at seen <;> try contradiction
    obtain ⟨_,_,later⟩ := Option.bind_eq_some_iff.mp seen
    obtain ⟨⟨k,r⟩,found,built⟩ := Option.bind_eq_some_iff.mp later
    obtain ⟨_,_,assigned⟩ := Option.bind_eq_some_iff.mp built
    cases assigned
    have result := G.presentation.visit_sound found
    exact ⟨result.1,⟨_,result.2⟩,checked⟩

variable (h : s.Accepted)

def issued (k : G.Index) (r : ∀ i ∈ sites.toFinset, i ⟶ k) (depth : Nat) : Response s sites :=
  let ready : s.present sites.toFinset := fun _ _ => h.active.vertices _
  .mk ready k r (action ready h k r) depth

theorem same (rank : Nat) :
    (s.answer sites occupied links ok rank).isSome =
      G.presentation.search sites occupied links (fun k r d => ok (s.issued sites h k r d)) rank := by
  have present : s.offered sites.toFinset :=
    (s.offered_iff _).mpr (fun _ _ => h.active.vertices _)
  unfold answer PresentedRoutes.Presentation.search
  cases diagonal rank with
  | mk route depth =>
    simp only [propose,present,dite_true,respects h,
      guard,ite_true,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    cases G.presentation.visit sites occupied links route with
    | none => rfl
    | some p =>
      obtain ⟨k,r⟩ := p
      simp only [Option.bind_some,received _ h,Option.any_some,Option.isSome_filter]
      rfl

theorem eventually :
    (∃ rank, (s.answer sites occupied links ok rank).isSome) ↔
    G.presentation.Inside sites.toFinset links ∧
      ∃ k words r, G.presentation.Certified sites.toFinset links k words r ∧
        ∃ d, ok (s.issued sites h k r d) := by
  simp only [s.same sites occupied links ok h]
  exact G.presentation.search_iff sites occupied links _

#print axioms inspected
#print axioms submits_iff
#print axioms eventually

end Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.NamedGraph.Selection
