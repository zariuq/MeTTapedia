module

public import Mettapedia.Machines.TIsa.EquationCompiler.Records.Collection

/-!
# An external value is relative to its owner

The compacted heap preserves an external slot number verbatim.
The number denotes the same observation precisely when the two
owner tables agree on every external slot used by the payload.
This permits unrelated changes and rules out retaining a naked slot
number after reusing its table for another invocation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Records

namespace Owners

abbrev Table (A : Type) := BitVec 61 → Option A

inductive Value (A : Type) where
  | atom (a : Literal)
  | object (a : A)
  | tuple (xs : List (Value A))

inductive Uses : Payload → BitVec 61 → Prop where
  | ref (i) : Uses (.foreign i) i
  | child {xs : List Payload} (j : Fin xs.length) {i} :
      Uses (xs.get j) i → Uses (.tuple xs) i

variable {A : Type}

inductive Shows (owner : Table A) : Payload → Value A → Prop where
  | atom (a : Literal) : Shows owner (.atom a) (.atom a)
  | object {i a} : owner i = some a → Shows owner (.foreign i) (.object a)
  | tuple {xs : List Payload} {ys : List (Value A)} (len : xs.length = ys.length) :
      (∀ j : Fin xs.length, Shows owner (xs.get j) (ys.get (j.cast len))) →
      Shows owner (.tuple xs) (.tuple ys)

variable {first later : Table A} {x : Payload} {v : Value A}

theorem exact_footprint (seen : Shows first x v) :
    Shows later x v ↔ ∀ i, Uses x i → later i = first i := by
  induction seen with
  | atom a =>
    constructor
    · intro _ _ used;cases used
    · exact fun _ => .atom a
  | @object i a old =>
    constructor
    · intro got j used
      cases used
      cases got with
      | object fresh => exact fresh.trans old.symm
    · intro same
      exact .object ((same _ (.ref _)).trans old)
  | @tuple xs ys len _ ih =>
    constructor
    · intro got i used
      cases got with
      | tuple _ fields =>
        cases used with
        | child j found => exact (ih j).mp (fields j) i found
    · intro same
      exact .tuple len fun j => (ih j).mpr (fun i hit => same i (.child j hit))

def Describes (h : Heap) (owner : Table A) (w : Word) (v : Value A) :=
  ∃ x, Holds h w x ∧ Shows owner x v

open Mettapedia.Machines.ResourceOwnership (Roots)

theorem collected {K : Type} [DecidableEq K] {roots : Roots K Word} {key : K} {h : Heap}
    (well : Layout h) {w : Word} (listed : (key,w) ∈ roots)
    (encoded : Holds h w x) (seen : Shows first x v) :
    let plan := Compact.collect well roots
    Describes plan.image later (plan.forward w) v ↔
      ∀ i, Uses x i → later i = first i := by
  have kept := Compact.holder well listed encoded
  dsimp only
  constructor
  · rintro ⟨y,hit,display⟩
    obtain rfl := kept.unique hit
    exact (exact_footprint seen).mp display
  · exact fun eq => ⟨x,kept,(exact_footprint seen).mpr eq⟩

theorem reused_slot :
    let w := foreignWord 0
    Describes emptyHeap (fun _ => some true) w (.object true) ∧
    ¬Describes emptyHeap (fun _ => some false) w (.object true) ∧
    ¬Describes emptyHeap (fun _ => none) w (.object true) := by
  let stored : Holds emptyHeap (foreignWord 0) (.foreign 0) := .foreign _
  refine ⟨⟨_,stored,.object rfl⟩,?_,?_⟩
  · rintro ⟨x,eq,showing⟩
    obtain rfl := stored.unique eq
    cases showing with
    | object impossible => contradiction
  · rintro ⟨x,eq,showing⟩
    obtain rfl := stored.unique eq
    cases showing with
    | object impossible => contradiction

end Owners

end Mettapedia.Machines.TIsa.EquationCompiler.Records
