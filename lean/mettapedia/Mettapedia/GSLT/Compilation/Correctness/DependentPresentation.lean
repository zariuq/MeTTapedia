module

public import Mettapedia.GSLT.Compilation.Correctness.DependentTransfer
public import Mettapedia.GSLT.Compilation.Correctness.CanonicalIndex

/-!
# Dependent receipts in the original filtered diagram

A short word can be submitted directly, preserving the proof one
would obtain from the corresponding rank. When concrete arrows are
encodable we can use the canonical presentation and state the
existence theorem against the original diagram.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open _root_.CategoryTheory
open scoped _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)

namespace Mixed

universe u v w

variable {C : Type u} [Category.{v} C] {S : Type w} {F : S → C}
  {D : C ⥤ InferenceTheory.{v}} {O : C ⥤ IndexedOperational.OperationalTheory.{v}}

theorem image_identity (q : Query F D O) :
    image (G := F) id (fun i => 𝟙 (F i)) q = q := by
  have factId : pushFact (F := F) (G := F) (D := D) id (fun i => 𝟙 (F i)) = id := by
    funext x
    obtain ⟨i,c⟩ := x
    unfold pushFact
    rw [D.map_id]
    rfl
  have stateId : pushState (F := F) (G := F) (O := O) id (fun i => 𝟙 (F i)) = id := by
    funext x
    obtain ⟨i,t⟩ := x
    unfold pushState
    rw [O.map_id]
    rfl
  cases q <;> simp only [image,factId,stateId,List.map_id,id_eq,Category.comp_id]

end Mixed

namespace DependentJudgments.Public.Probe

open Mettapedia.GSLT.Scope.DisparitySearch (exists_diagonal_eq)
open Mettapedia.Computability.PrefixEnumeration (Enumeration)
open Mixed (holds atSource after position)

variable {n m : Nat}

section Direct

variable {J : Type} [SmallCategory J] [DecidableEq J]
  (P : PresentedRoutes.Presentation J) (G : J ⥤ View n) (support : Supports G)
  (sites : List J) (ne : sites ≠ []) (links : List Nat)
  (requests : Fin m → Question (atSource G sites.toFinset))

def submit (route depth : Nat) (word : List Nat) : Option (Response G sites requests) :=
  (P.visit sites ne links route).bind fun ⟨k,legs⟩ =>
    let readings := (enumeration (after G k legs) requests).atWord depth word
    (readings.filter (selected G support sites requests k legs)).map fun w => ⟨k,legs,w⟩

theorem submit_occurs (route depth : Nat) (word : List Nat) :
    ∃ rank, response P G support sites ne links requests rank =
      submit P G support sites ne links requests route depth word := by
  obtain ⟨rank,eq⟩ := exists_diagonal_eq route (Encodable.encode (depth,word))
  exact ⟨rank,by simp [response,submit,eq,decode,Enumeration.atRank]⟩

end Direct

end DependentJudgments.Public.Probe

namespace PresentedRoutes.Canonical

open DependentJudgments.Public (View Probe)
open Mixed (holds atSource position)

variable {n m : Nat} (X : IndDiagram (View n)) [Encodable (Edge X.I)]
  (support : Probe.Supports X.F)
  (indices : List (Paths X.I)) (ne : indices ≠ []) (arrows : List Nat)
  (good : (presentation X.I).Inside indices.toFinset arrows)
  (qs : Fin m → Probe.Question (atSource (pathComposition X.I ⋙ X.F) indices.toFinset))

def pathSupport : Probe.Supports (pathComposition X.I ⋙ X.F) :=
  fun p => support ((pathComposition X.I).map p)

def answers :=
  Probe.response (presentation X.I) (pathComposition X.I ⋙ X.F) (pathSupport X support)
    indices ne arrows qs

include good in
theorem answers_iff :
    (∃ i x, answers X support indices ne arrows qs i = some x) ↔
      ∀ e, holds X (fun a : ↥indices.toFinset => a.val) (qs e).ask := by
  refine (Probe.complete (presentation X.I) (pathComposition X.I ⋙ X.F)
    (pathSupport X support) indices ne arrows qs (free X.I) (supported X.I)
    (respects_map X.I X.F) good).trans ?_
  let point := position (presentation X.I) indices.toFinset
  let direct := fun i : ↥indices.toFinset => (show X.I from i.val)
  refine forall_congr' (fun e => ?_)
  have move := Mixed.iso_iff (X := named X) (Y := X) point direct id
    (fun i => 𝟙 (X.F.obj (direct i))) (diagramIso X)
    (fun i => at_origin X (direct i)) (qs e).ask
  exact move.trans (iff_of_eq (congrArg (holds X direct) (Mixed.image_identity (qs e).ask)))

#print axioms answers_iff

end PresentedRoutes.Canonical

end Mettapedia.GSLT.Compilation.Correctness
