module

public import Mettapedia.Machines.ReadOnlyQuery
public import Mathlib.Data.List.Nodup

/-!
# Updating a compiled list through a shared suffix

A table cell has a stable address, a payload, and the address of the
next cell. A cached bucket contains the payloads of an earlier chain.
A new chain may have that chain as a tail, may end earlier, or may
start afresh. Stop at the old head if it is encountered.

The cost counts inspections of unknown payloads. Given a shared tail
the algorithm is optimal even against adaptive queries. The general
correctness theorem also covers replacements and erasures.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SharedListDelta

open ReadOnlyQuery

variable {A R : Type} {next : A → Option A} {xs ys : List A}

/-- Two observations of an address have the same continuation. -/
inductive Chain (next : A → Option A) : List A → Prop
  | nil : Chain next []
  | cons {x : A} {rest : List A} :
      next x = rest.head? → Chain next rest → Chain next (x :: rest)

theorem Chain.same (left : Chain next xs) (right : Chain next ys)
    (head : xs.head? = ys.head?) : xs = ys := by
  induction left generalizing ys with
  | nil => cases right <;> first | rfl | contradiction
  | cons xh _ ih =>
    cases right with
    | nil => contradiction
    | cons yh tail =>
      obtain rfl := Option.some.inj head
      rw [ih tail (xh.symm.trans yh)]

theorem Chain.split {a : A} (valid : Chain next xs) (member : a ∈ xs) :
    ∃ ys, Chain next (a :: ys) ∧ (a :: ys).length ≤ xs.length := by
  induction valid with
  | nil => contradiction
  | cons head more ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨_, .cons head more, le_rfl⟩
    obtain ⟨tail, chain, bound⟩ := ih later
    exact ⟨tail, chain, bound.trans (Nat.le_succ _)⟩

theorem Chain.distinct (valid : Chain next xs) : xs.Nodup := by
  induction valid with
  | nil => exact List.nodup_nil
  | cons head more ih =>
    refine List.nodup_cons.mpr ⟨?_, ih⟩
    intro member
    obtain ⟨_, suffix, bound⟩ := more.split member
    rw [suffix.same (.cons head more) rfl, List.length_cons] at bound
    exact (Nat.not_succ_le_self _) bound

structure Edit (R : Type) where
  retain : Bool
  insertions : List R
  deriving DecidableEq, Repr

def Edit.install (e : Edit R) (old : List R) : List R :=
  e.insertions.foldl (fun rows row => row :: rows) (if e.retain then old else [])

theorem install_eq (es old : List R) (keep : Bool) :
    (Edit.mk keep es).install old = es.reverse ++ if keep then old else [] := by
  suffices ∀ base : List R, es.foldl (fun rows row => row :: rows) base =
      es.reverse ++ base from this _
  intro base
  induction es generalizing base with
  | nil => rfl
  | cons x xs ih => simp [ih]

variable [DecidableEq A]

/-- Schedule each new row exactly once, oldest first. -/
def scan (stop : Option A) (pending : List R) : List A → Program A R (Edit R)
  | [] => .pure ⟨stop.isNone, pending⟩
  | i :: rest =>
    if some i = stop then .pure ⟨true, pending⟩
    else .read i fun row => scan stop (row :: pending) rest

theorem exact_update (store : A → R) (old : Chain next ys) (live : Chain next xs)
    (pending : List R) :
    (run store (scan ys.head? pending xs)).answer.install (ys.map store) =
      pending.reverse ++ xs.map store := by
  induction live generalizing pending with
  | nil => cases old <;> simp [scan, ReadOnlyQuery.run, install_eq]
  | @cons i rest h t ih =>
    by_cases hit : some i = ys.head?
    · have eq := Chain.same (.cons h t) old hit
      simp only [scan, hit, ReadOnlyQuery.run, install_eq, ↓reduceIte]
      rw [eq]
    · simp [scan, hit, ReadOnlyQuery.run, ih]

theorem shared_reads (store : A → R) (pending : List R) (distinct : (xs ++ ys).Nodup) :
    (run store (scan ys.head? pending (xs ++ ys))).reads.map Prod.fst = xs := by
  induction xs generalizing pending with
  | nil => cases ys <;> simp [scan, ReadOnlyQuery.run]
  | cons x xs ih =>
    obtain ⟨absent, rest⟩ := List.nodup_cons.mp distinct
    have ne : some x ≠ ys.head? := by
      intro eq
      apply absent
      apply List.mem_append_right
      cases ys with
      | nil => contradiction
      | cons y ys =>
        obtain rfl := Option.some.inj eq
        exact List.mem_cons_self
    simp [scan, ne, ReadOnlyQuery.run, ih _ rest]

/-- The competing program can use the whole old result for free.
Only the values outside that result can be varied. -/
def Rebuilds (store : A → R) (old live : List A) (p : Program A R (List R)) :=
  ∀ s, old.map s = old.map store → (run s p).answer = live.map s

theorem necessary [Nontrivial R] (store : A → R) (p : Program A R (List R))
    (ok : Rebuilds store ys xs p) (a : A) (present : a ∈ xs) (absent : a ∉ ys) :
    a ∈ (run store p).reads.map Prod.fst := by
  by_contra miss
  obtain ⟨v, diff⟩ := exists_ne (store a)
  let changed := Function.update store a v
  have fixed : ys.map changed = ys.map store := by
    apply List.map_congr_left
    intro b mem
    exact Function.update_of_ne (by rintro rfl; contradiction) _ _
  have unchanged : run changed p = run store p := by
    apply run_eq_of_agrees
    intro pair found
    have ne : pair.1 ≠ a := fun eq => miss (List.mem_map.mpr ⟨pair, found, eq⟩)
    exact (Function.update_of_ne ne _ _).trans (run_agrees store p pair found)
  have values := ok changed fixed
  rw [unchanged, ok store rfl] at values
  have eq := List.map_inj_left.mp values a present
  exact diff (by simpa [changed] using eq.symm)

theorem minimum [Nontrivial R] (store : A → R)
    (live : Chain next (xs ++ ys)) (p : Program A R (List R))
    (ok : Rebuilds store ys (xs ++ ys) p) :
    (run store (scan ys.head? [] (xs ++ ys))).reads.length ≤ (run store p).reads.length := by
  have nd := live.distinct
  have mandatory : xs ⊆ (run store p).reads.map Prod.fst := by
    intro a present
    apply necessary store p ok a (List.mem_append_left _ present)
    exact List.disjoint_of_nodup_append nd present
  have bound := (List.nodup_append.mp nd).1.length_le_of_subset mandatory
  rw [← List.length_map (f := Prod.fst), shared_reads store [] nd]
  simpa only [List.length_map] using bound

/-- The scan followed by the same insertion operations used to populate
a bucket is itself an exact read-only query on the new payloads. -/
def update (base : List R) (stop : Option A) (live : List A) : Program A R (List R) :=
  ReadOnlyQuery.map (fun patch => patch.install base) (scan stop [] live)

theorem rebuilds (store : A → R) (old : Chain next ys) (live : Chain next xs) :
    Rebuilds store ys xs (update (ys.map store) ys.head? xs) := by
  intro s agreed
  rw [update, run_map]
  change (run s (scan ys.head? [] xs)).answer.install (ys.map store) = xs.map s
  rw [← agreed, exact_update s old live, List.reverse_nil, List.nil_append]

theorem optimal [Nontrivial R] (store : A → R) (old : Chain next ys)
    (live : Chain next (xs ++ ys)) :
    let program := update (ys.map store) ys.head? (xs ++ ys)
    Rebuilds store ys (xs ++ ys) program ∧
    ∀ p, Rebuilds store ys (xs ++ ys) p →
      (run store program).reads.length ≤ (run store p).reads.length := by
  refine ⟨rebuilds store old live, ?_⟩
  intro p valid
  rw [update, run_map]
  exact minimum store live p valid

namespace Controls

/-- Prepending keeps order and repeated payloads. An unrelated suffix
requires clearing the old bucket, even if the first payload agrees. -/
theorem same_payload :
    (run (fun _ : Nat => 7) (scan (some 1) [] [3, 2, 1])).answer = ⟨true, [7,7]⟩ ∧
    (run (fun _ : Nat => 7) (scan (some 1) [] [3, 2])).answer = ⟨false, [7,7]⟩ ∧
    (run id (scan (some 1) [] [3, 2, 1])).answer = ⟨true, [2,3]⟩ ∧
    (run id (scan (some 1) [] [])).answer = ⟨false, []⟩ := by
  decide +kernel

/-- Reusing an address for a different continuation would keep an
obsolete entry. The common-store hypothesis rules this out. -/
theorem reassigned :
    (run id (update [1,2] (some 1) [1,3])).answer ≠ [1,3] ∧
    ¬ ∃ pointers, Chain pointers [1,2] ∧ Chain pointers [1,3] := by
  refine ⟨by decide, ?_⟩
  rintro ⟨_, a, b⟩
  exact (by decide : [1,2] ≠ [1,3]) (a.same b rfl)

end Controls

end Mettapedia.Machines.SharedListDelta
