module

public import Mettapedia.Machines.PrefixCollection

/-!
# Keeping the initial portion of an ordered term reader

A reader can leave old rows in place and compact just its later rows.
This requires every earlier row to survive at the same layout. For
nullary heads no argument offset is read. The result allows repeated
references and arbitrary ordering of records.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.RetainedReader

open ResourceOwnership
open ResourceOwnership.TraceWork
open PrefixCollection (resume)

universe u v w
variable {A : Type u}

/-- Equality of the final lists forces every skipped row to be
preserved, even in a list containing repeated equal values. -/
theorem fixed_iff (update : A → Option A) (rows : List A) :
    rows.filterMap update = rows ↔ ∀ r ∈ rows, update r = some r := by
  induction rows with
  | nil => simp
  | cons r rs ih =>
    rw [List.forall_mem_cons]
    cases h : update r with
    | none =>
      rw [List.filterMap_cons_none h]
      refine iff_of_false ?_ (fun h => nomatch h.1)
      intro bad
      have bound := List.length_filterMap_le update rs
      rw [bad,List.length_cons] at bound
      exact Nat.not_succ_le_self _ bound
    | some x => rw [List.filterMap_cons_some h,List.cons.injEq,ih,Option.some.injEq]

theorem skip_iff (update : A → Option A) (old later : List A) :
    old ++ later.filterMap update = (old ++ later).filterMap update ↔
      ∀ r ∈ old, update r = some r := by
  rw [List.filterMap_append,← fixed_iff]
  exact ⟨fun h => (List.append_cancel_right h).symm,fun h => by rw [h]⟩

/-- Pinning prevents death but does not by itself fix layout. -/
structure Row (Address : Type) where
  address : Address
  arity : Nat
  offset : Nat
  deriving DecidableEq

structure Span where
  start : Nat
  length : Nat

def aligned (span : Span) (n offset : Nat) :=
  n = 0 ∨ (n ≤ span.length ∧ offset = span.start + (span.length - n))

variable {Address : Type} [LinearOrder Address] {Owner : Type v} {Value : Type w}

def refresh (live : Finset Address) (whereAt : Address → Span)
    (r : Row Address) : Option (Row Address) :=
  if r.address ∉ live then none
  else if r.arity = 0 then some r
  else
    let s := whereAt r.address
    if r.arity ≤ s.length then some {r with offset := s.start + (s.length - r.arity)}
    else none

theorem row_iff (live : Finset Address) (whereAt : Address → Span) (r : Row Address) :
    refresh live whereAt r = some r ↔
      r.address ∈ live ∧ aligned (whereAt r.address) r.arity r.offset := by
  obtain ⟨a,n,o⟩ := r
  by_cases kept : a ∈ live
  · by_cases leaf : n = 0
    · simp [refresh,aligned,kept,leaf]
    · by_cases within : n ≤ (whereAt a).length
      · simp [refresh,aligned,kept,leaf,within,eq_comm]
      · simp [refresh,aligned,kept,leaf,within]
  · simp [refresh,kept]

variable [DecidableEq Owner]
    {before heap : Heap Address Value} {prior : Roots Owner Address}

/-- Derive the exact reader condition for an incremental collection.
A single shifted offset can prevent reuse even with unchanged roots. -/
theorem reuse_iff (good : ValidRoots before prior)
    (keep : (collect before prior).Extends heap) (added : Roots Owner Address)
    (whereAt : Address → Span) (old later : List (Row Address)) :
    let seen := (resume heap (trace before prior).final.seen added).final.seen
    old ++ later.filterMap (refresh seen whereAt) =
      (old ++ later).filterMap (refresh (trace heap (prior ∪ added)).final.seen whereAt) ↔
    ∀ r ∈ old, Live heap (prior ∪ added) r.address ∧
      aligned (whereAt r.address) r.arity r.offset := by
  dsimp only
  rw [PrefixCollection.append good keep,skip_iff,trace_eq_footprint]
  simp only [row_iff,mem_footprint]

/-- A preserved offset is needed only for a row with arguments. No
such condition is imposed on the rest of the buffer. -/
theorem retain (good : ValidRoots before prior)
    (keep : (collect before prior).Extends heap) (added : Roots Owner Address)
    (original whereAt : Address → Span) (old later : List (Row Address))
    (rows : ∀ r ∈ old, r.address ∈ (trace before prior).final.seen ∧
      aligned (original r.address) r.arity r.offset)
    (fixed : ∀ r ∈ old, r.arity ≠ 0 → whereAt r.address = original r.address) :
    old ++ later.filterMap (refresh
      (resume heap (trace before prior).final.seen added).final.seen whereAt) =
      (old ++ later).filterMap (refresh (trace heap (prior ∪ added)).final.seen whereAt) := by
  apply (reuse_iff good keep added whereAt old later).mpr
  intro r hit
  obtain ⟨present,layout⟩ := rows r hit
  rw [PrefixCollection.retained good keep,mem_footprint] at present
  refine ⟨live_mono heap Finset.subset_union_left present,?_⟩
  by_cases leaf : r.arity = 0
  · exact .inl leaf
  rw [fixed r hit leaf]
  exact layout

/-- The node's id did not change. The old arguments moved by one word. -/
theorem shifted :
    let row : Row Nat := ⟨7,2,10⟩
    let update := refresh {7} (fun _ => ⟨10,3⟩)
    [row] ++ [row].filterMap update ≠ [row,row].filterMap update := by decide

theorem unchanged_leaf :
    let row : Row Nat := ⟨7,0,10⟩
    let update := refresh {7} (fun _ => ⟨16,1⟩)
    [row] ++ [row].filterMap update = [row,row].filterMap update := by decide

theorem dropped :
    let row : Row Nat := ⟨7,2,10⟩
    let update := refresh ∅ (fun _ => ⟨9,3⟩)
    [row] ++ [row].filterMap update ≠ [row,row].filterMap update := by decide

end Mettapedia.Machines.RetainedReader
