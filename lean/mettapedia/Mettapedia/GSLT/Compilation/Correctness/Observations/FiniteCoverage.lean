module

public import Mettapedia.GSLT.Compilation.Correctness.Observations.SuccessorCoverage
public import Mettapedia.GSLT.Compilation.Correctness.Observations.CheckedCoverage

/-!
# When finite successor lists suffice

A state can have infinitely many concrete successors with only finitely
many classes modulo its equations. A finite list for a projection exists
exactly when the source has finitely many such classes at each point
and the map lifts the receiving successors. A checked inverse discharges
the lifting condition even for renamed or permuted operations.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation

open _root_.CategoryTheory
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open PresentedRoutes IndCompiler IndCompiler.Contextual DependentJudgments
open Receiving (ActionOf PositiveImages positive positive_image positive_observed)
open Program (Reads Reading)
open Motion (observe)

open Receiving (OpenInterpretation Hop)

namespace CoverageCertificate

/-- Count classes of actual successors. No choice of a normal form or
of a canonical representative is needed. -/
def successors (P : Program) (x : P.State) : Set (Quotient P.sourceGraph.equations) :=
  (Quotient.mk P.sourceGraph.equations) '' {y | P.sourceGraph.Step x y}

theorem finite_iff (P : Program) (x : P.State) :
    (successors P x).Finite ↔
    ∃ ys : List P.State, (∀ y ∈ ys, P.sourceGraph.Step x y) ∧ P.coverage x ys := by
  classical
  constructor
  · intro finite
    let _ := finite.fintype
    have represent (c : successors P x) :
        ∃ y, P.sourceGraph.Step x y ∧ Quotient.mk P.sourceGraph.equations y = c.val :=
      c.property
    choose value allowed chosen using represent
    refine ⟨Finset.univ.toList.map value,?_,(P.coverage_iff ..).mpr ?_⟩
    · intro y mem
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp mem
      exact allowed c
    · intro y edge
      let c : successors P x := ⟨_,y,edge,rfl⟩
      exact ⟨value c,List.mem_map.mpr ⟨c,by simp,rfl⟩,Quotient.exact (chosen c).symm⟩
  · rintro ⟨ys,_,complete⟩
    apply (Set.finite_range fun i : Fin ys.length =>
      Quotient.mk P.sourceGraph.equations (ys.get i)).subset
    rintro _ ⟨y,step,rfl⟩
    obtain ⟨z,mem,same⟩ := (P.coverage_iff ..).mp complete y step
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    exact ⟨i,(Quotient.sound same).symm⟩

variable {A B : Submission} (f : Projection A B)

theorem exists_iff :
    Nonempty (CoverageCertificate f) ↔
      (∀ x, (successors A.program x).Finite) ∧ ∀ x, f.outgoing x := by
  constructor
  · rintro ⟨c⟩
    exact ⟨fun x => (finite_iff ..).mpr ⟨_,c.sound x,c.sourceComplete x⟩,c.outgoing⟩
  · rintro ⟨finite,lift⟩
    choose ys sound complete using fun x => (finite_iff ..).mp (finite x)
    refine ⟨⟨ys,sound,complete,fun x => (f.list_iff x _ ?_ (complete x)).mpr (lift x)⟩⟩
    exact fun y mem => (A.program.verifies ..).mpr (sound x y mem)

end CoverageCertificate

namespace Reversible

variable {A B : Submission} {a : ActionOf A.program B.program}

def projection (act : OpenInterpretation a) : Projection A B where
  claim := a.claim
  images := act.obligations.toImages
  point := a.state
  law := Positive.maps_equation a

theorem steps (act : OpenInterpretation a) :
    (projection (A := A) (B := B) act).preservesSteps := by
  intro q x y seen
  change observe (a.claim q).val = _
  rw [ActionOf.shape,seen]
  rfl

/-- At each checked map this gives the finite evidence used by
`CoverageCertificate.modal_and_reach`. Finiteness of the classes
is needed for this format, even when the map is an isomorphism. -/
theorem finite_coverage {h : Hop} {back : Hop → List Hop} {k : Nat}
    (read : Receiving.action h A.program B.program = some a.val)
    (yes : check back a h k) :
    Nonempty (CoverageCertificate (projection (A := A) (B := B) (sound read yes).maps)) ↔
      ∀ x, (CoverageCertificate.successors A.program x).Finite := by
  let certified := sound read yes
  let f := projection (A := A) (B := B) certified.maps
  have one : f.preservesSteps := steps certified.maps
  have lift : ∀ x, f.outgoing x :=
    (f.outgoing_iff one).mpr fun x y go => certified.lifts x y go
  exact (CoverageCertificate.exists_iff f).trans (and_iff_left lift)

#print axioms CoverageCertificate.exists_iff
#print axioms finite_coverage

end Reversible
end Mettapedia.GSLT.FamilyInterpretation
