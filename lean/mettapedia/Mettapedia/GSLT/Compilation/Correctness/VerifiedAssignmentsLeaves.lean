module

public import Mettapedia.GSLT.Compilation.Correctness.VerifiedAssignmentsTrace

/-!
# The two recursive calls at the selected sites

Type the complete assignments, including the repeated field of Pair
in the first receiving phase. The freshness call is discharged against
its actual guard and keeps both supplied values.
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

namespace Fields

variable {x : String} {bs : Bindings} {ctx : TypedOccurrences.Context}

theorem nil : Fields Γ [] bs := fun _ _ _ h => nomatch h

theorem put (found : bs.lookup x = some u) (typed : Typed (Δ ++ Γ) u)
    (tail : Fields Γ ctx bs) : Fields Γ ((x,Δ,T)::ctx) bs := by
  intro y Λ a here t ok
  rcases List.mem_cons.mp here with h | m
  · cases h
    obtain rfl := Option.some.inj (found.symm.trans ok)
    exact typed
  · exact tail _ _ _ m _ ok

theorem vacant (noneAt : bs.lookup x = none)
    (tail : Fields Γ ctx bs) : Fields Γ ((x,Δ,T)::ctx) bs := by
  intro y Λ a here t ok
  rcases List.mem_cons.mp here with h | m
  · cases h
    rw [noneAt] at ok
    contradiction
  · exact tail _ _ _ m _ ok

end Fields

theorem run_single (l : Leg) (a : Typed Γ u) : Run (env l) Γ (single l u) := by
  obtain ⟨start,finish⟩ := single_typed l a
  refine fire (i := leafIndex l) (form := leaf) (r := leafRule l) (bs := [("x",u)])
    (ws := []) (final := [("x",u)]) (x := (single l u).start)
    (by cases l <;> decide) (by cases l <;> rfl) (declared l).2.1 start ?_ ?_ ?_
    (single_reduced l u) finish
  · rw [single_matched];exact List.mem_cons_self
  · exact Fields.put rfl a Fields.nil
  · exact CheckedPorts.stop (.supplied (by intro h; cases h) .nil)

def apartValues (l : Leg) : Bindings := [("y",atom l),("v",v)]

theorem apart_fields (l : Leg) : Fields Γ apartSite.locals (apartValues l) :=
  Fields.put rfl external (Fields.put rfl (atom_typed l) Fields.nil)

theorem run_apart (l : Leg) : Run (env l) Γ (apart l) := by
  obtain ⟨start,finish⟩ := apart_typed (Γ := Γ) l
  refine fire (i := 1) (form := apartSite) (r := apartRule) (bs := apartValues l)
    (ws := [.base (apartValues l)]) (final := apartValues l) (x := (apart l).start)
    (y := Batch.done) (by decide) rfl (declared l).2.2.1 start ?_ (apart_fields l)
    ?_ ?_ finish
  · cases l <;> exact List.mem_cons_self
  · refine CheckedPorts.more (mid := apartValues l) (CheckedPort.fresh ?_)
      (apart_fields l) (CheckedPorts.stop
        (.supplied (by intro h; cases h) (.supplied (by intro h; cases h) .nil)))
    rw [Guard.read_fresh]
    cases l <;> decide +kernel
  · rfl

#print axioms run_single
#print axioms run_apart

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Split.OpenJob.Verified
