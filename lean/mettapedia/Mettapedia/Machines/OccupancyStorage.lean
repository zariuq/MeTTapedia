module

public import Mettapedia.Machines.OccupancyRoots

/-!
# Comparing slot enumeration methods across tentative updates

The full reference consults every slot. A dense list retains the
live identifiers in insertion order, with newest first. Its order
may differ from the reference. The hierarchical index preserves
the reference order. The three representations are kept together
only to prove agreement under the same updates.

A failed reservation or an out-of-range update aborts the whole
batch. The valid snapshot predating a batch remains usable. This
models an atomic publish point, independent of how a client provides
the storage and undo records.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SparseOccupancy

namespace Dense

def set (xs : List Nat) (i : Nat) (b : Bool) :=
  if b then if i ∈ xs then xs else i :: xs
  else xs.erase i

structure Exact (xs : List Nat) (f : Flags) : Prop where
  unique : xs.Nodup
  present : ∀ i, i ∈ xs ↔ f i = true

variable {xs : List Nat} {f : Flags} {x : Index} {n : Nat}

theorem fresh : Exact [] (fun _ => false) := by
  exact ⟨List.nodup_nil,by simp⟩

theorem Exact.set (h : Exact xs f) (i : Nat) (b : Bool) :
    Exact (Dense.set xs i b) (Function.update f i b) := by
  cases b with
  | false =>
    refine ⟨h.unique.erase i,?_⟩
    intro j
    rw [Dense.set,ite_eq_right (by decide),h.unique.mem_erase_iff,h.present]
    by_cases same : j = i <;> simp [same]
  | true =>
    rw [Dense.set,ite_eq_left rfl]
    split
    · rename_i old
      have yes := (h.present i).mp old
      rw [← yes,Function.update_eq_self]
      exact h
    · rename_i new
      refine ⟨List.nodup_cons.mpr ⟨new,h.unique⟩,?_⟩
      intro j
      rw [List.mem_cons,h.present]
      by_cases same : j = i <;> simp [same]

theorem Exact.agrees (h : Exact xs f) (ok : x.Valid n f) : xs.Perm (x.scan n) := by
  rw [List.perm_ext_iff_of_nodup h.unique (x.nodup _)]
  intro j
  rw [h.present,Index.mem ok.correct]
  exact ⟨fun hit => ⟨ok.clear j hit,hit⟩,And.right⟩

end Dense

namespace Storage

variable {A : Type}

structure Snapshot (A : Type) where
  size : Nat
  lookup : Nat → Option A
  index : Index
  dense : List Nat

open Retention

structure Valid (s : Snapshot A) : Prop where
  words : s.index.Valid s.size (active s.lookup)
  dense : Dense.Exact s.dense (active s.lookup)

def initial : Snapshot A := ⟨0,fun _ => none,Index.empty 0,[]⟩

def replace (s : Snapshot A) (i : Nat) (v : Option A) : Snapshot A :=
  ⟨s.size,Function.update s.lookup i v,s.index.set i v.isSome,Dense.set s.dense i v.isSome⟩

def append (s : Snapshot A) (v : Option A) : Snapshot A :=
  ⟨s.size+1,Function.update s.lookup s.size v,s.index.push s.size v.isSome,
    Dense.set s.dense s.size v.isSome⟩

inductive Edit (A : Type) where
  | write (i : Nat) (v : Option A)
  | reserve (granted : Bool) (v : Option A)
  | reset

def apply (s : Snapshot A) : Edit A → Option (Snapshot A)
  | .write i v => if i < s.size then some (replace s i v) else none
  | .reserve granted v => if granted then some (append s v) else none
  | .reset => some initial

def prepare (s : Snapshot A) : List (Edit A) → Option (Snapshot A)
  | [] => some s
  | e::es => (apply s e).bind fun next => prepare next es

def commit (s : Snapshot A) (changes : List (Edit A)) :=
  (prepare s changes).getD s

variable {s u : Snapshot A} {i : Nat} {changes : List (Edit A)}

theorem start : Valid (initial (A := A)) := ⟨Index.start 0,Dense.fresh⟩

theorem changed (read : Nat → Option A) (i : Nat) (v : Option A) :
    active (Function.update read i v) = Function.update (active read) i v.isSome := by
  funext j
  by_cases same : j = i <;> simp [same,active]

theorem Valid.replace (h : Valid s) (inside : i < s.size) (v : Option A) :
    Valid (Storage.replace s i v) := by
  constructor
  · simp only [Storage.replace,changed]
    exact h.words.overwrite inside _
  · simp only [Storage.replace,changed]
    exact h.dense.set _ _

theorem Valid.append (h : Valid s) (v : Option A) : Valid (Storage.append s v) := by
  constructor
  · simp only [Storage.append,changed]
    exact h.words.push _
  · simp only [Storage.append,changed]
    exact h.dense.set _ _

theorem Valid.prepare (h : Valid s) (yes : Storage.prepare s changes = some u) : Valid u := by
  induction changes generalizing s with
  | nil => cases yes; exact h
  | cons e more ih =>
    rw [Storage.prepare,Option.bind_eq_some_iff] at yes
    obtain ⟨next,ok,rest⟩ := yes
    apply ih _ rest
    cases e with
    | reset => cases ok; exact start
    | write i v =>
      rw [Storage.apply] at ok
      split at ok
      · cases ok
        exact h.replace (by assumption) _
      · contradiction
    | reserve allowed v =>
      cases allowed with
      | false => contradiction
      | true => cases ok; exact h.append _

theorem Valid.commit (h : Valid s) (updates : List (Edit A)) : Valid (Storage.commit s updates) := by
  unfold Storage.commit
  cases success : Storage.prepare s updates with
  | none => exact h
  | some => exact h.prepare success

theorem rollback (s : Snapshot A) (before after : List (Edit A)) (v : Option A) :
    commit s (before ++ .reserve false v :: after) = s := by
  have failed : ∀ s : Snapshot A, prepare s (before ++ .reserve false v :: after) = none := by
    induction before with
    | nil => intros; rfl
    | cons e es ih =>
      intro current
      rw [List.cons_append,prepare]
      cases apply current e
      · rfl
      · exact ih _
  rw [commit,failed]
  rfl

theorem Valid.scans (h : Valid s) :
    s.index.scan s.size = reference s.size (active s.lookup) ∧
    s.dense.Perm (s.index.scan s.size) :=
  ⟨Index.exact_scan h.words.correct _,h.dense.agrees h.words⟩

end Storage

end Mettapedia.Machines.SparseOccupancy
