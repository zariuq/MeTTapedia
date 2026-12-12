module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionBoundaryPlans

/-!
# Move one member across the outer-space boundary

The outer bag already consists of live occurrence IDs. Its member
is chosen by that ID and confirmed by value. Inside an atom, the
enclosing collection supplies the selector and the insertion law.
Neither direction constructs a term containing the outer space.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OuterCollectionMovement

open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (canon)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (wire)
open RuleDomains RulePositions Publication RuleDomains.Interchange
open RuleDomains.ClosedValues (ground)
open CollectionRoutes (Selector)
open CollectionMovement (Pick take place)
open CollectionMovement.Addressing (Site)
open CollectionBoundaryPlans

/-- An authored transfer and grant receive the chosen value and the
reached collection. The third grant argument is the delivered value. -/
abbrev Grant := Pattern → Pattern → Pattern → Bool

structure Arrival where
  delivered : Pattern
  destination : Pattern
  deriving DecidableEq

def receive (key : Pattern) (carry : Pattern → Option Pattern) (grant : Grant)
    (value inside : Pattern) (where_ : CollectionMovement.Placement) : Option Arrival := do
  if value.isWellScopedAt 0 && decide (canon value = canon key) then
    let delivered ← carry value
    if grant value inside delivered then
      (place inside where_ delivered).map (fun result => ⟨delivered,result⟩)
    else none
  else none

theorem receive_exact (key : Pattern) (carry : Pattern → Option Pattern) (grant : Grant)
    (value inside : Pattern) (where_ : CollectionMovement.Placement) (result : Arrival) :
    receive key carry grant value inside where_ = some result ↔
      value.isWellScopedAt 0 = true ∧ canon value = canon key ∧
      carry value = some result.delivered ∧ grant value inside result.delivered = true ∧
      place inside where_ result.delivered = some result.destination := by
  unfold receive
  split
  · rename_i matched
    have ⟨scope,keyEq⟩ := (Bool.and_eq_true _ _).mp matched
    constructor
    · intro step
      obtain ⟨sent,carried,done⟩ := Option.bind_eq_some_iff.mp step
      cases ok : grant value inside sent
      · simp [ok] at done
      · obtain ⟨_,placed_,rfl⟩ := Option.map_eq_some_iff.mp (by simpa [ok] using done)
        exact ⟨scope,of_decide_eq_true keyEq,carried,ok,placed_⟩
    · rintro ⟨_,_,carried,ok,placed_⟩
      exact Option.bind_eq_some_iff.mpr ⟨result.delivered,carried,by simp [ok,placed_]⟩
  · rename_i refused
    constructor
    · intro h
      cases h
    · rintro ⟨scope,keyEq,_,_,_⟩
      exact (refused (by simp [scope,keyEq])).elim

structure Departure where
  selected : Pick
  delivered : Pattern
  deriving DecidableEq

def depart (carry : Pattern → Option Pattern) (grant : Grant) (inside : Pattern) (choose : Selector) :
    List Departure :=
  (take inside choose).filterMap fun selected => do
    let delivered ← carry selected.value
    if delivered.isWellScopedAt 0 && grant selected.value inside delivered then
      some ⟨selected,delivered⟩
    else none

theorem depart_exact (carry : Pattern → Option Pattern) (grant : Grant)
    (inside : Pattern) (choose : Selector) (result : Departure) :
    result ∈ depart carry grant inside choose ↔
      result.selected ∈ take inside choose ∧
      carry result.selected.value = some result.delivered ∧
      result.delivered.isWellScopedAt 0 = true ∧ grant result.selected.value inside result.delivered = true := by
  simp only [depart,List.mem_filterMap,Option.bind_eq_bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨chosen,picked,sent,carried,done⟩
    split at done
    · obtain rfl := Option.some.inj done
      exact ⟨picked,carried, (Bool.and_eq_true _ _).mp ‹_›⟩
    · contradiction
  · rintro ⟨picked,carried,scope,ok⟩
    exact ⟨_,picked,_,carried,by simp [scope,ok]⟩

def receivingRules (key : Pattern) (carry : Pattern → Option Pattern) (grant : Grant)
    (where_ : CollectionMovement.Placement) : Rules Unit :=
  {clauses := { c | ∃ (value inside : Pattern) (m : Arrival),
    receive key carry grant value inside where_ = some m ∧
      c = LiteralTakePlan.clause [wire value,wire inside] [wire m.destination] [.atTake 1]}}

def departingRules (carry : Pattern → Option Pattern) (grant : Grant) (choose : Selector) : Rules Unit :=
  {clauses := { c | ∃ (inside : Pattern) (m : Departure), m ∈ depart carry grant inside choose ∧
    c = LiteralTakePlan.clause [wire inside] [wire m.selected.remaining,wire m.delivered] [.atTake 0,.fresh]}}

variable {O : Type} [DecidableEq O] {m : Policy} {s t : Store O}

theorem publish_in (src : O) {value inside : Pattern} (dst : Site m s inside)
    (present : src ∈ s.live) (read : s.label src = wire value) (apart : src ≠ dst.address.1)
    (key : Pattern) (carry : Pattern → Option Pattern) (grant : Grant) (where_ : CollectionMovement.Placement)
    {arrival : Arrival} (received : receive key carry grant value inside where_ = some arrival)
    (k : EquationStore Tree) (known : ground.Models (a:=()) (b:=()) () k) (can : Write O → Bool)
    (out : Batch can s [.erase src,.put dst.address (wire arrival.destination)] t) :
    Fires (E:=LiteralTakePlan.E) (.parts m (receivingRules key carry grant where_)) ground
      (state () k s) (state () (k++[(wire value,wire value),(wire inside,wire inside)]) t) can :=
  fire_inward (ds:=receivingRules key carry grant where_) m s t k known src dst _ _ present read apart
    ⟨value,inside,arrival,received,rfl⟩ can out

theorem publish_out {inside : Pattern} (src : Site m s inside) (dst : O) (fresh : dst ∉ s.live)
    (carry : Pattern → Option Pattern) (grant : Grant) (choose : Selector)
    {departure : Departure} (moved : departure ∈ depart carry grant inside choose) (k : EquationStore Tree)
    (known : ground.Models (a:=()) (b:=()) () k) (can : Write O → Bool)
    (out : Batch can s [.put src.address (wire departure.selected.remaining),.insert dst (wire departure.delivered)] t) :
    Fires (E:=LiteralTakePlan.E) (.parts m (departingRules carry grant choose)) ground
      (state () k s) (state () (k++[(wire inside,wire inside)]) t) can :=
  fire_outward (ds:=departingRules carry grant choose) m s t k known src dst _ _ fresh ⟨inside,departure,moved,rfl⟩ can out

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OuterCollectionMovement
