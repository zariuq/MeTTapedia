module

public import Mettapedia.OSLF.MeTTaIL.Engine
public import Mettapedia.Algebra.Collections.SupportObservation

/-!
# Pure collection-membership premises

This relation reads an explicit closed collection value without consuming an
element. Each premise enumerates the same value independently, so repeated
premises may select the same element. The ordinary premise-aware engine still
matches the requested schema and threads its bindings. No global table or
external proof authority is consulted.

The enumeration retains the collection's list order and duplicate occurrences.
An open rest is not a completed collection and supplies no relation rows.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.CollectionReadRelation

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine
open scoped BigOperators

def name : String := "collection-member"

def rows : List Pattern → List (List Pattern)
  | [whole@(.collection _ elements none), _] => elements.map fun element => [whole, element]
  | _ => []

def environment : RelationEnv where
  tuples := fun relation arguments => if relation = name then rows arguments else []

theorem member_iff (kind : CollType) (elements : List Pattern) (query element : Pattern) :
    [.collection kind elements none, element] ∈
      environment.tuples name [.collection kind elements none, query] ↔ element ∈ elements := by
  simp [environment, rows]

theorem row_iff (kind : CollType) (elements : List Pattern) (query : Pattern) (row : List Pattern) :
    row ∈ environment.tuples name [.collection kind elements none, query] ↔
      ∃ element ∈ elements, row = [.collection kind elements none, element] := by
  simp only [environment, ite_true, rows, List.mem_map]
  constructor
  · rintro ⟨element, member, rfl⟩
    exact ⟨element, member, rfl⟩
  · rintro ⟨element, member, rfl⟩
    exact ⟨element, member, rfl⟩

/-- Source tuple addresses are the addresses of the listed elements. -/
theorem tuple_at (kind : CollType) (elements : List Pattern) (query : Pattern)
    (position : Fin elements.length) :
    (environment.tuples name [.collection kind elements none, query])[position.val]? =
      some [.collection kind elements none, elements.get position] := by
  simp [environment, rows]

/-- Fix the values cited at the ports of a persistent membership query.
Its source choices project onto the tuple of values with the product of
their multiplicities. A set presents precisely one occurrence per class. -/
theorem card_membership_fibre {Port : Type*} [Fintype Port] [DecidableEq Port]
    (kind : CollType) (elements : List Pattern) (queries values : Port → Pattern) :
    Fintype.card {positions : Port → Fin elements.length // ∀ i,
      (environment.tuples name [.collection kind elements none, queries i])[(positions i).val]? =
        some [.collection kind elements none, values i]} = ∏ i, elements.count (values i) := by
  rw [← Mettapedia.Algebra.Collections.SupportObservation.card_read_fibre (fun _ : Port => elements) values]
  apply Fintype.card_congr
  exact Equiv.subtypeEquivRight fun positions => by simp only [tuple_at, Option.some.injEq, List.cons.injEq,
    true_and, and_true]

theorem unknown_relation (relation : String) (arguments : List Pattern) (different : relation ≠ name) :
    environment.tuples relation arguments = [] := by simp [environment, different]

theorem open_rest_is_not_completed (kind : CollType) (elements : List Pattern) (rest : String)
    (query : Pattern) :
    environment.tuples name [.collection kind elements (some rest), query] = [] := by
  simp [environment, rows]

theorem empty_has_no_rows (kind : CollType) (query : Pattern) :
    environment.tuples name [.collection kind [] none, query] = [] := by
  simp [environment, rows]

end Mettapedia.GSLT.LanguageDef.CollectionReadRelation
