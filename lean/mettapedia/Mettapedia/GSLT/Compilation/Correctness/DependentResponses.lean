module

public import Mettapedia.GSLT.Compilation.Correctness.DependentSearch

/-!
# All answers of a finite dependent search

The receiving stage and its arrows determine the types of the
certificate components. The answer retains all three. Every specific
sound certificate over a commuting family occurs at some rank, even
if another one has already established the same judgments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Public.Probe

open _root_.CategoryTheory
open Mettapedia.GSLT.Scope.DisparitySearch (diagonal exists_diagonal_eq)
open Mixed (holds localAt atSource after position)

variable {n m : Nat} {J : Type} [SmallCategory J] [DecidableEq J]
  (P : PresentedRoutes.Presentation J) (G : J ⥤ View n) (support : Supports G)
  (sites : List J) (ne : sites ≠ []) (links : List Nat)
  (requests : Fin m → Question (atSource G sites.toFinset))

abbrev Response :=
  Σ k : J, Σ legs : ∀ i ∈ sites.toFinset, i ⟶ k, Evidence (after G k legs) requests

def selected (k : J) (u : ∀ i ∈ sites.toFinset, i ⟶ k)
    (data : Evidence (after G k u) requests) :=
  accepted (after G k u) (fun i => support (u _ i.property)) requests data

def decode (k : J) (u : ∀ i ∈ sites.toFinset, i ⟶ k) (rank : Nat) :=
  ((enumeration (after G k u) requests).atRank rank).filter (selected G support sites requests k u)

def response (rank : Nat) : Option (Response G sites requests) :=
  let (p,r) := diagonal rank
  (P.visit sites ne links p).bind fun ⟨k,legs⟩ =>
    (decode G support sites requests k legs r).map fun w => ⟨k,legs,w⟩

theorem response_iff (rank : Nat) :
    (response P G support sites ne links requests rank).isSome =
      search P G support sites ne links requests rank := by
  unfold response search PresentedRoutes.Presentation.search
  cases diagonal rank with
  | mk p r =>
    dsimp only
    cases P.visit sites ne links p with
    | none => rfl
    | some c =>
      obtain ⟨k,legs⟩ := c
      change ((decode G support sites requests k legs r).map _).isSome = attempt G support sites requests k legs r
      unfold decode attempt trial
      cases (enumeration (after G k legs) requests).atRank r with
      | none => rfl
      | some w => simp [selected]

theorem returns_iff (k : J) (u : ∀ i ∈ sites.toFinset, i ⟶ k)
    (w : Evidence (after G k u) requests) :
    (∃ rank, response P G support sites ne links requests rank = some ⟨k,u,w⟩) ↔
      P.Inside sites.toFinset links ∧ (∃ word, P.Certified sites.toFinset links k word u) ∧
        selected G support sites requests k u w := by
  constructor
  · rintro ⟨rank,found⟩
    unfold response at found
    obtain ⟨⟨j,r⟩,visited,receipt⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨a,ok,eq⟩ := Option.map_eq_some_iff.mp receipt
    cases eq
    obtain ⟨inside,issued⟩ := P.visit_sound visited
    exact ⟨inside,⟨_,issued⟩,(Option.filter_eq_some_iff.mp ok).2⟩
  · rintro ⟨inside,⟨word,issued⟩,ok⟩
    obtain ⟨p,hp⟩ := P.visit_complete ne inside issued
    obtain ⟨r,hr⟩ := (enumeration (after G k u) requests).reaches w
    obtain ⟨rank,seen⟩ := exists_diagonal_eq p r
    exact ⟨rank,by simp [response,seen,hp,decode,hr,ok]⟩

theorem complete (free : P.Free) (certs : P.Supported) (respects : P.Respects G)
    (inside : P.Inside sites.toFinset links) :
    (∃ rank answer, response P G support sites ne links requests rank = some answer) ↔
      ∀ i, holds (P.diagram free certs G respects) (position P sites.toFinset) (requests i).ask := by
  simp only [← Option.isSome_iff_exists,response_iff]
  exact search_iff P G support sites ne links requests free certs respects inside

#print axioms response_iff
#print axioms returns_iff
#print axioms complete

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Public.Probe
