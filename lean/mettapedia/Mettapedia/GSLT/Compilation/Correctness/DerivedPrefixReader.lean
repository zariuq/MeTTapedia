module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedPrefixMachines

/-!
# Read a checked event word at proposed boundaries

Independent verification of each event precedes this operation. The
decoder checks adjacency and both boundaries. Its result has exactly
the supplied events in order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Mettapedia.GSLT.Control (Focus)
open Live (word substitutes)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

open Mettapedia.GSLT.Core.InteractionComposition (EventPath)

local instance : DecidableEq (State A) := inferInstanceAs (DecidableEq Pattern)

def traceAt (x y : State A) : List (Firing A) → Option (Trace A x y)
  | [] => if eq : x = y then some (eq ▸ EventPath.nil x) else none
  | e :: es =>
    letI : Decidable (e.val.start = x) := (inferInstance : DecidableEq Pattern) e.val.start x
    if h : e.val.start = x then
      (traceAt e.val.finish y es).map fun rest =>
        .cons (site := e) (middle := e.val.finish) ⟨Prod.ext h rfl⟩ rest
    else none

variable {x y : State A}

theorem content {es : List (Firing A)} {p : Trace A x y}
    (hit : traceAt x y es = some p) : word p = es.map Subtype.val := by
  induction es generalizing x with
  | nil =>
    rw [traceAt] at hit
    split at hit
    · rename_i h
      subst y
      cases hit
      rfl
    · contradiction
  | cons e es ih =>
    rw [traceAt] at hit
    split at hit
    · obtain ⟨p,found,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact congrArg (e.val :: ·) (ih found)
    · contradiction

theorem readable (es : List (Firing A)) (h : Live.joined x y (es.map Subtype.val)) :
    ∃ p, traceAt x y es = some p := by
  induction es generalizing x with
  | nil =>
    change x = y at h
    subst y
    simp [traceAt]
  | cons e es ih =>
    obtain ⟨left,right⟩ := h
    obtain ⟨p,ok⟩ := ih right
    rw [traceAt,dite_eq_left left,ok]
    exact ⟨_,rfl⟩

theorem trace_iff (es : List (Firing A)) (p : Trace A x y) :
    traceAt x y es = some p ↔ word p = es.map Subtype.val := by
  refine ⟨content,fun eq => ?_⟩
  have yes := (Live.reads p).1
  rw [eq] at yes
  obtain ⟨q,hit⟩ := readable es yes
  rw [hit,Live.injective q p ((content hit).trans eq.symm)]

def blockAt (x y : State A) (es : List (Firing A)) : Option (Block A x y) :=
  (traceAt x y es).bind fun p =>
    if h : 0 < p.pathLength _ then some ⟨p,h⟩ else none

theorem block_iff (es : List (Firing A)) (p : Block A x y) :
    blockAt x y es = some p ↔ word p.val = es.map Subtype.val := by
  rw [← trace_iff,blockAt]
  constructor
  · intro step
    obtain ⟨t,hit,eq⟩ := Option.bind_eq_some_iff.mp step
    split at eq
    · cases eq; exact hit
    · contradiction
  · intro h
    rw [h,Option.bind_some,dite_eq_left p.property]

theorem nonempty_word (p : Block A x y) : (word p.val).length > 0 := by
  rw [word,List.length_map,sites_length]
  exact p.property

theorem boundaries {xs : List Event} (ne : 0 < xs.length)
    {a b : Pattern} (h : Live.joined a b xs) :
    xs.head?.map Event.start = some a ∧ xs.getLast?.map Event.finish = some b := by
  induction xs generalizing a with
  | nil => contradiction
  | cons e es ih =>
    obtain ⟨first,tail⟩ := h
    refine ⟨congrArg some first,?_⟩
    cases es with
    | nil => exact congrArg some tail
    | cons d ds => exact (ih (Nat.succ_pos _) tail).2

def authentic (p : Trace A x y) : List (Firing A) := p.sites _

theorem same_endpoints {x y z w : State A} (p : Block A x y) (q : Block A z w)
    (words : word p.val = word q.val) : x = z ∧ y = w := by
  have first := boundaries (nonempty_word p) (Live.reads p.val).1
  have last := boundaries (nonempty_word q) (Live.reads q.val).1
  rw [words] at first
  exact ⟨Option.some.inj (first.1.symm.trans last.1),Option.some.inj (first.2.symm.trans last.2)⟩

theorem same_history (p q : History A) (words : word p.block.val = word q.block.val) : p = q := by
  obtain ⟨x,y,p⟩ := p
  obtain ⟨a,b,q⟩ := q
  obtain ⟨rfl,rfl⟩ := same_endpoints p q words
  exact congrArg (History.mk _ _) (Subtype.ext (Live.injective _ _ words))

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes
