module

public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementGrowth

/-!
# Simultaneous search at a common receiving stage

A finite query lists source positions and dependent sequents. The
search visits a compatible family of routes and a tuple of complete
proofs at their common receiver. It returns the routes and the evidence.
Every accepted tuple survives the listing, even if an earlier tuple
has already established the same conclusions.

All component proofs at one receiver can be reproduced with one
parse of its files and a single finite table of implicit types.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

open Mettapedia.GSLT.LanguageDef
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ModuleSource
open PathPremises (Shape)

variable {ds : Signature} {n m : Nat}

namespace Consequences

open Hosting.Premises CallReturn
open _root_.CategoryTheory



open ModuleGrammar (Files Reader)
open Motion.Listing (Witness Observation)
open Mettapedia.CategoryTheory (IndDiagram)

open _root_.CategoryTheory.Limits
open scoped _root_.CategoryTheory
open Mettapedia.CategoryTheory.IndDiagram (mapDiagram mapHom Represents)
open Stage (systems)

open Mettapedia.Computability.PrefixEnumeration (Enumeration)
open Mettapedia.GSLT.Scope.DisparitySearch (diagonal exists_diagonal_eq)

namespace Stage

variable {m : Nat} (A : Stage) (ask : Fin m → A.Judgment)

abbrev Batch := ∀ i, A.Proof (ask i)

def batches : Enumeration (A.Batch ask) :=
  Enumeration.finite (B := fun i => A.Proof (ask i)) (fun i =>
    Listing.proofs A.theory (ask i).val)

def approves (w : A.Batch ask) :=
  (List.finRange m).all fun i => A.valid (ask i) (w i)

theorem approves_iff (w : A.Batch ask) :
    A.approves ask w ↔ ∀ i, A.valid (ask i) (w i) := by
  simp [approves]

theorem batch_iff :
    (∃ w, A.approves ask w) ↔ ∀ i, (systems.obj A).Holds (ask i) := by
  constructor
  · rintro ⟨w,ok⟩ i
    exact (valid_iff A (ask i)).mp ⟨w i,(approves_iff ..).mp ok i⟩
  · intro proofs
    choose w good using fun i => (valid_iff A (ask i)).mpr (proofs i)
    exact ⟨w,(approves_iff ..).mpr good⟩

/-- All receipts can be recovered with the same syntax certificate.
The receiver's type proposals are shared across the full family. -/
theorem one_reading (w : A.Batch ask) (accepted : A.approves ask w) :
    ∃ (ts : Advice.Tables) (h : Advice.Installed A.theory (Advice.read ts))
      (p : Reader.Parse), ∀ i, ∃ n,
      (ts,Advice.transfer A.theory (ask i).val ts h p (w i)) ∈
        Advice.observations A.selection A.parser A.input n := by
  obtain ⟨ts,_,h⟩ := Advice.installed A.theory
  let T := Advice.reread A.theory (Advice.read ts) h
  obtain ⟨docs,parsed,selected⟩ := A.original
  have observed : load A.selection (Advice.read ts) docs = some T :=
    (load_iff ..).mpr ⟨selected.1,Advice.recompiled _ _ h⟩
  obtain ⟨p,seen⟩ := (A.parser.interpret_iff A.input _ T).mpr ⟨docs,parsed,observed⟩
  refine ⟨ts,h,p,fun i => (Advice.membership A.selection A.parser A.input ts _).mpr ?_⟩
  refine (Listing.exact_record T (ask i).val A.selection (Advice.read ts) A.parser A.input p
    ((w i).1,Advice.recordAt A.theory _ h (w i).2)).mpr ⟨seen,?_⟩
  exact (Advice.same_result A.theory _ h (ask i).val (w i).1 (w i).2).trans
    ((A.approves_iff ask w).mp accepted i)

end Stage

namespace Search

variable {J : Type} [SmallCategory J] [DecidableEq J] {m : Nat}
  (P : PresentedRoutes.Presentation J) (G : J ⥤ Stage) (sites : List J)
  (ne : sites ≠ []) (links : List Nat)
  (origin : Fin m → sites.toFinset)
  (ask : ∀ i, (G.obj (origin i).val).Judgment)

def received (k : J) (r : ∀ i ∈ sites.toFinset, i ⟶ k) (i : Fin m) :
    (G.obj k).Judgment :=
  ((G ⋙ systems).map (r (origin i).val (origin i).property)).map (ask i)

abbrev Response :=
  Σ k : J, Σ r : ∀ i ∈ sites.toFinset, i ⟶ k, (G.obj k).Batch (received G sites origin ask k r)

def search (rank : Nat) : Option (Response G sites origin ask) :=
  let (a,b) := diagonal rank
  (P.visit sites ne links a).bind fun ⟨k,r⟩ =>
    let targets := received G sites origin ask k r
    let issued := (G.obj k).batches targets
    ((issued.atRank b).filter ((G.obj k).approves targets)).map (fun h => ⟨k,r,h⟩)

theorem response_iff (k : J) (r : ∀ i ∈ sites.toFinset, i ⟶ k)
    (w : (G.obj k).Batch (received G sites origin ask k r)) :
    (∃ n, search P G sites ne links origin ask n = some ⟨k,r,w⟩) ↔
      P.Inside sites.toFinset links ∧ (∃ word, P.Certified sites.toFinset links k word r) ∧
        (G.obj k).approves (received G sites origin ask k r) w := by
  constructor
  · rintro ⟨n,found⟩
    unfold search at found
    obtain ⟨⟨j,u⟩,visited,receipt⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨data,ok,same⟩ := Option.map_eq_some_iff.mp receipt
    cases same
    obtain ⟨inside,issued⟩ := P.visit_sound visited
    exact ⟨inside,⟨_,issued⟩,(Option.filter_eq_some_iff.mp ok).2⟩
  · rintro ⟨inside,⟨word,issued⟩,ok⟩
    obtain ⟨a,ha⟩ := P.visit_complete ne inside issued
    obtain ⟨b,hb⟩ := ((G.obj k).batches (received G sites origin ask k r)).reaches w
    obtain ⟨n,both⟩ := exists_diagonal_eq a b
    exact ⟨n,by simp [search,both,ha,hb,ok]⟩

theorem simultaneous (free : P.Free) (certs : P.Supported) (respects : P.Respects G)
    (inside : P.Inside sites.toFinset links) :
    (∀ i, Holds (P.diagram free certs G respects) (P.project.obj (origin i).val) (ask i)) ↔
      ∃ k word r, P.Certified sites.toFinset links k word r ∧
        ∀ i, (systems.obj (G.obj k)).Holds (received G sites origin ask k r i) := by
  let X := P.diagram free certs G respects
  let D := (outputs X).F
  have joint := FilteredSequents.simultaneous P free certs D inside origin ask
    (fun _ : Fin m => []) id
  have empty {Y : Type} : (fun y : Y => y ∈ ([] : List Y)) = (fun _ => False) := by
    funext y
    simp
  simp only [List.map_nil,id_eq] at joint
  erw [empty] at joint
  simpa only [Holds,realization,judgment,InferenceTheory.Holds,empty,received] using! joint

theorem search_iff (free : P.Free) (certs : P.Supported) (respects : P.Respects G)
    (inside : P.Inside sites.toFinset links) :
    (∃ n ans, search P G sites ne links origin ask n = some ans) ↔
      ∀ i, Holds (P.diagram free certs G respects) (P.project.obj (origin i).val) (ask i) := by
  rw [simultaneous P G sites links origin ask free certs respects inside]
  constructor
  · rintro ⟨n,⟨k,r,w⟩,yes⟩
    obtain ⟨_,⟨word,route⟩,approved⟩ :=
      (response_iff P G sites ne links origin ask k r w).mp ⟨n,yes⟩
    exact ⟨k,word,r,route,((G.obj k).batch_iff _).mp ⟨w,approved⟩⟩
  · rintro ⟨k,word,r,route,all⟩
    obtain ⟨w,approved⟩ := ((G.obj k).batch_iff _).mpr all
    obtain ⟨n,yes⟩ := (response_iff P G sites ne links origin ask k r w).mpr
      ⟨inside,⟨word,route⟩,approved⟩
    exact ⟨n,_,yes⟩

end Search

end Consequences

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Consequences.Stage.one_reading
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Consequences.Search.response_iff
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Consequences.Search.search_iff
