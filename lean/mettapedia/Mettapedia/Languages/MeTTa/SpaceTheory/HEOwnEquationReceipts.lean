module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEStoredEquationReceipts

/-!
# Own-space listings do not renumber original equation receipts

A listing exposes the suffix after the imported prefix. The original
lookup receipt still has its rank in the entire captured member.
Checking the suffix can certify an own occurrence, but a successful
check of that occurrence says nothing about unseen imported candidates.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEOwnEquationReceipts

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Steps (EquationWork)
open HEStoredEquationReceipts (scan results answer accepts accepts_iff scan_exact scan_append)

/-- The prefix is supplied by the actual entry, not by inspecting the
first successful offer. Every match uses its original rank for opening. -/
def check (avoid : List String) (own : List Atom) (imported : Nat) (q : Atom) (fuel : Nat)
    (w : EquationWork) : Bool :=
  if imported ≤ w.position then
    match own[w.position-imported]? with
    | none => false
    | some raw => (results avoid q fuel w.position raw).any fun v =>
        decide (ContextualData.equationWorkData v = ContextualData.equationWorkData w)
  else false

theorem check_exact (avoid : List String) (s : Space) (imported : Nat) (q : Atom) (fuel : Nat)
    (w : EquationWork) :
    check avoid (s.atoms.drop imported) imported q fuel w = true ↔
      imported ≤ w.position ∧ w ∈ scan avoid q fuel s.atoms := by
  by_cases inside : imported ≤ w.position
  · have index : imported + (w.position-imported) = w.position := by omega
    rw [check,ite_eq_left inside,List.getElem?_drop,index,← accepts_iff]
    exact ⟨fun yes => ⟨inside,yes⟩,And.right⟩
  · simp [check,inside]

theorem checked_binding_image (avoid : List String) (s : Space) (imported : Nat) (q : Atom)
    (fuel : Nat) (w : EquationWork)
    (verified : check avoid (s.atoms.drop imported) imported q fuel w = true) :
    answer w ∈ queryEquationsAvoiding avoid s q fuel := by
  rw [← scan_exact]
  exact List.mem_map_of_mem ((check_exact ..).mp verified).2

/-- This decomposes the declaration-order reference. A native traversal
may choose a distinct import scheduling policy, whose ordered observation
must be checked separately. Neither suffix alone proves completion. -/
theorem reference_parts (avoid : List String) (s : Space) (imported : Nat) (q : Atom)
    (fuel : Nat) (inRange : imported ≤ s.atoms.length) :
    scan avoid q fuel s.atoms =
      scan avoid q fuel (s.atoms.take imported) ++ scan avoid q fuel (s.atoms.drop imported) imported := by
  have sliced := scan_append avoid q fuel 0 (s.atoms.take imported) (s.atoms.drop imported)
  simpa [List.take_append_drop,List.length_take,Nat.min_eq_left inRange] using sliced

namespace Controls

def q := Atom.expression [.symbol "ask",.symbol "there"]
def output := Atom.symbol "equal-body"
def raw := Atom.expression [.symbol "=",q,output]
def both : Space := .ofList [raw,raw]
def w (i : Nat) : EquationWork := ⟨i,q,output,q,output,Bindings.empty⟩

/-- Equal clauses on opposite sides of the boundary do not license
using an own-space listing to certify the imported occurrence. -/
theorem equal_bodies_distinct_scope :
    accepts [] both q 12 (w 0) = true ∧
    check [] [raw] 1 q 12 (w 0) = false ∧
    check [] [raw] 1 q 12 (w 1) = true := by
  decide_cbv

end Controls

end Mettapedia.Languages.MeTTa.SpaceTheory.HEOwnEquationReceipts
