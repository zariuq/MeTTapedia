module

public import Mettapedia.GSLT.Compilation.Correctness.MixedTransport

/-!
# Mixed observations over a presented index category

Finite words and equation derivations describe the index category.
On the quotient diagram the questions can mention any combination
of map comparisons, sequents with local assumptions and operational
observations. Every successful family has a simultaneous certificate
using words in the original generators.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.Mixed

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open IndexedOperational (OperationalTheory)

universe u v w

variable {J : Type u} [SmallCategory J] [DecidableEq J] {C : Type v} [Category.{u} C]
  {D : C ⥤ InferenceTheory.{u}} {O : C ⥤ OperationalTheory.{u}}
  (P : PresentedRoutes.Presentation J) (free : P.Free) (certs : P.Supported)
  (F : J ⥤ C) (h : P.Respects F)
  {S : Finset J} {edges : List Nat} (good : P.Inside S edges)

abbrev atSource (F : J ⥤ C) (S : Finset J) (i : S) := F.obj i.val

abbrev position (P : PresentedRoutes.Presentation J) (S : Finset J) (i : S) := P.project.obj i.val

def after (F : J ⥤ C) {S : Finset J} (k : J) (r : ∀ i ∈ S, i ⟶ k) (i : S) :
    atSource F S i ⟶ F.obj k := F.map (r i.val i.property)

include good in
theorem represented {E : Type w} [Finite E] (q : E → Query (atSource F S) D O) :
    (∀ e, holds (P.diagram free certs F h) (position P S) (q e)) ↔
      ∃ k w r, P.Certified S edges k w r ∧ ∀ e, localAt (after F k r) (q e) := by
  let X := P.diagram free certs F h
  let _ := P.filtered free certs
  let Q := fun e => checked X (position P S) (q e)
  have every :
      (∀ e, holds X (position P S) (q e)) ↔ (∀ e, ∃ k u, Q e k u) :=
    forall_congr' fun e => holds_iff X (position P S) (q e)
  exact every.trans (P.one_cone free certs good Q (fun e => later X (position P S) (q e)))

/-- A receiving test sees only the presented arrows and the actual
languages at their endpoints. Abstraction to the quotient is used in
the proof, never to obtain a representative for the test. -/
theorem discover_iff {E : Type w} [Finite E] (sites : List J) (ne : sites ≠ [])
    (gens : List Nat) (inside : P.Inside sites.toFinset gens)
    (qs : E → Query (atSource F sites.toFinset) D O)
    (run : (k : J) → (∀ i ∈ sites.toFinset, i ⟶ k) → Nat → Bool)
    (exactRun : ∀ k r, (∃ n, run k r n) ↔ ∀ e, localAt (after F k r) (qs e)) :
    (∃ n, P.search sites ne gens run n) ↔
      ∀ e, holds (P.diagram free certs F h) (position P sites.toFinset) (qs e) := by
  rw [P.search_iff,and_iff_right inside,represented P free certs F h inside qs]
  exact exists_congr fun k => exists_congr fun _ => exists_congr fun r =>
    and_congr_right (fun _ => exactRun k r)

#print axioms represented
#print axioms discover_iff

end Mettapedia.GSLT.Compilation.Correctness.Mixed
