module

public import Mettapedia.OSLF.Framework.WMCalculusSemantics

/-!
# Deciding agreement of finitely supported world observations

World names and query names may both be infinite. Each named world
supplies a finite ledger of contributions with zero outside that ledger.
Revision adds contributions. To separate two compound states it suffices
to search their two supports, and a mismatch includes its query name.

A ledger is a closed interpretation. No such conclusion follows from an
unfinished search for contributions in an open relation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.Consumers.WorldObservations

open Mettapedia.OSLF.Framework.WMCalculusOSLFBridge
open Mettapedia.OSLF.Framework.WMCalculusContextEncoding
open Mettapedia.OSLF.Framework.WMCalculusSemantics

abbrev Ledger (V : Type) := String → List (String × V)

variable {V : Type} [AddCommMonoid V] (rows : Ledger V)

/-- Repeated observations contribute separately, including at the same name. -/
def total (q : String) : List (String × V) → V
  | [] => 0
  | (key, v) :: rest => (if key = q then v else 0) + total q rest

def reading : WMReading (String → V) String V where
  world w q := total q (rows w)
  query := id
  revise w v q := w q + v q
  extract w q := w q
  combine := (· + ·)
  zero := 0

theorem laws : (reading rows).CoreLaws :=
  ⟨fun _ _ _ => rfl, add_comm, add_assoc, add_zero⟩

/-- Query names mentioned directly or supplied by any world in the term. -/
def support : {s : WMSort} → WMTerm s → List String
  | _, .state w => (rows w).map Prod.fst
  | _, .query q => [q]
  | _, .revise w v => support w ++ support v
  | _, .extract w q => support w ++ support q
  | _, .combine e f => support e ++ support f
  | _, .zero => []

def observe (w : WMTerm .state) (q : String) : V :=
  (reading rows).denote (.extract w (.query q))

theorem total_outside {q : String} {ls : List (String × V)}
    (absent : q ∉ ls.map Prod.fst) : total q ls = 0 := by
  induction ls with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨key, v⟩
    simp only [List.map, List.mem_cons, not_or] at absent
    simp [total, Ne.symm absent.1, ih absent.2]

theorem outside (w : WMTerm .state) (q : String)
    (absent : q ∉ support rows w) : observe rows w q = 0 := by
  cases w with
  | state name => exact total_outside (q := q) (ls := rows name) absent
  | revise first second =>
    simp only [support,List.mem_append,not_or] at absent
    change observe rows first q + observe rows second q = 0
    rw [outside first q absent.1, outside second q absent.2, zero_add]
termination_by sizeOf w

/-- An observation is stable even if a reduction occurred at a subterm
of the state and changed the enumeration order. -/
theorem observe_steps {w v : WMTerm .state} (steps : WMContextStepStar w v) (q : String) :
    observe rows w q = observe rows v q :=
  (laws rows).agree_of_contextStepStar steps q

variable [DecidableEq V]

def distinguish (w v : WMTerm .state) : Option String :=
  (support rows w ++ support rows v).find? fun q => decide (observe rows w q ≠ observe rows v q)

theorem distinguish_some {w v : WMTerm .state} {q : String} (hit : distinguish rows w v = some q) :
    observe rows w q ≠ observe rows v q :=
  of_decide_eq_true (List.find?_some (p := fun name => decide (observe rows w name ≠ observe rows v name)) hit)

theorem distinguish_none_iff (w v : WMTerm .state) :
    distinguish rows w v = none ↔
      (reading rows).Agree .state ((reading rows).denote w) ((reading rows).denote v) := by
  change _ ↔ ∀ q, observe rows w q = observe rows v q
  simp only [distinguish, List.find?_eq_none, List.mem_append, decide_eq_true_eq, ne_eq, not_not]
  constructor
  · intro test q
    by_cases h : q ∈ support rows w ∨ q ∈ support rows v
    · exact test q h
    · rw [outside rows w q (not_or.mp h).1, outside rows v q (not_or.mp h).2]
  · exact fun h q _ => h q

theorem distinguish_after {w w' v v' : WMTerm .state}
    (left : WMContextStepStar w w') (right : WMContextStepStar v v') :
    distinguish rows w' v' = none ↔ distinguish rows w v = none := by
  rw [distinguish_none_iff, distinguish_none_iff]
  change (∀ q, observe rows w' q = observe rows v' q) ↔ ∀ q, observe rows w q = observe rows v q
  exact forall_congr' fun q => by rw [observe_steps rows left, observe_steps rows right]

namespace Examples

private def reports : Ledger (Nat × Nat)
  | "Dawn" => [("Rain", (1,0)), ("Wind", (0,1))]
  | "Dusk" => [("Rain", (0,1))]
  | _ => []

private def day := WMTerm.revise (.state "Dawn") (.state "Dusk")

example : observe reports day "Rain" = (1,1) := by decide
example : observe reports day "Wind" = (0,1) := by decide
example : observe reports (.revise day day) "Rain" = (2,2) := by decide
example : distinguish reports day (.revise (.state "Dusk") (.state "Dawn")) = none := by decide
example : distinguish reports day (.state "Dawn") = some "Rain" := by decide

end Examples

#print axioms distinguish_none_iff
#print axioms distinguish_after

end Mettapedia.OSLF.NativeTypes.Consumers.WorldObservations
