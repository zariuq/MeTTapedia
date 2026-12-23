module

public import Mettapedia.GSLT.Compilation.Correctness.VerifiedAssignmentsLeaves

/-!
# Child requests and guard observations in the installed branches

A query uses the exact argument offered at its premise. The selected
guard observation comes from the existing rows read of that premise.
Both child calls preserve the full local assignment.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Split.OpenJob.Verified

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Mettapedia.GSLT.LanguageDef WellSorted
open Mettapedia.OSLF.MeTTaIL.ContextSubstitution (Assignment)
open Batch.Phase (direct front back)

open Engine (RelationEnv)
open VerifiedAssignments (CheckedPort CheckedPorts)
open TypedOccurrences (Formation Demand)

variable {Γ Δ : List TypeExpr} {u : Pattern}

theorem branch_fields (l : Leg) (a : Typed Γ u) : Fields Γ (row l).locals (initial l u) :=
  Fields.put rfl external (Fields.put rfl a (Fields.put rfl (atom_typed l) Fields.nil))

theorem leaf_request (l : Leg) (a : Typed Γ u) :
    Field (env l) Γ (frame l) (initial l u) (leafPremise l) (.call [] T T)
      (step l u) (initial l u) := by
  refine CheckedPort.invoke (s := beginAt l (.fvar "x")) (t := endAt l (.fvar "x"))
    (x := beginAt l u) (y := endAt l u) (ms := [("x",u)]) (w := (single l u).proof)
    rfl (.ordinary _ _ _ _ _ List.suffix_rfl) ?_ ?_ (run_single l a) ?_ (resolved l u)
  · cases l <;> rfl
  · have zero : schematic.level (frame l) (leafPremise l) = 0 := by cases l <;> rfl
    rw [zero];exact requested l u
  · have zero : schematic.level (frame l) (leafPremise l) = 0 := by cases l <;> rfl
    rw [zero,outputs]
    exact List.mem_cons_self

theorem fresh_request (l : Leg) (u : Pattern) :
    Field (env l) Γ (schematic.next (frame l)) (initial l u) checkPremise (.call [] T T)
      (fast l u) (initial l u) := by
  refine CheckedPort.invoke (s := .apply "Check" [.fvar "v",.fvar "y"]) (t := Batch.done)
    (x := (apart l).start) (y := Batch.done) (ms := []) (w := (apart l).proof)
    rfl (.ordinary _ _ _ _ _ List.suffix_rfl) ?_ ?_ (run_apart l) ?_ ?_
  · cases l <;> rfl
  · cases l <;> rfl
  · cases l <;> exact List.mem_cons_self
  · cases l <;> rfl

theorem query_read {l : Leg} {f : Frame} (q : queryAt l u f)
    (value : f.offer (initial l u) 0 [.fvar "y"] = some [atom l]) :
    Field (env l) Γ f (initial l u) (test l) (.relation [T])
      (.base (initial l u)) (initial l u) := by
  unfold queryAt at q
  rw [Native.one] at q
  obtain ⟨m,read,_⟩ := Option.map_eq_some_iff.mp q
  exact CheckedPort.query ((Native.base_iff .rows _ _).mp ⟨m,read⟩).2 value
    (.cons (atom_typed l) .nil)

theorem final_fields (l : Leg) (u : Pattern) {f : Frame} :
    Panel (env l) Γ f (row l).locals (initial l u) [] [] [] (initial l u) :=
  CheckedPorts.stop
    (.supplied (by intro h; cases h) (.supplied (by intro h; cases h)
      (.supplied (by intro h; cases h) .nil)))

#print axioms leaf_request
#print axioms fresh_request
#print axioms query_read

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Split.OpenJob.Verified
