module

public import Mettapedia.Machines.StagedPublication
public import Mettapedia.Machines.SpaceFileLaws

/-!
# Reordering an immutable batch by occurrence

A proposed traversal contains positions in the input, rather than
values. Equal payloads may be distinct occurrences. A single pass
marks each consumed position and checks that no position remains.
The same criterion applies to a side index and to staged declarations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.OccurrenceOrder

variable {α β : Type} {n i : Nat} {xs : List Nat}

def visit (n : Nat) (used : Nat → Bool) (remaining : Nat) : List Nat → Bool
  | [] => remaining == 0
  | i :: more =>
    decide (i < n) && !used i && decide (0 < remaining) &&
      visit n (fun j => j == i || used j) (remaining - 1) more

def accepts (n : Nat) (xs : List Nat) := visit n (fun _ => false) n xs

theorem visit_iff (used : Nat → Bool) (left : Nat) :
    visit n used left xs = true ↔
      xs.length = left ∧ xs.Nodup ∧ ∀ i ∈ xs, i < n ∧ used i = false := by
  induction xs generalizing used left with
  | nil => cases left <;> simp [visit]
  | cons i xs ih =>
    rw [visit]
    simp only [Bool.and_eq_true, decide_eq_true_eq,Bool.not_eq_true',ih,
      List.length_cons,List.nodup_cons,List.forall_mem_cons,Bool.or_eq_false_iff,
      beq_eq_false_iff_ne]
    constructor
    · rintro ⟨⟨⟨lt,unused⟩,positive⟩,len,unique,valid⟩
      exact ⟨by omega,⟨fun hit => (valid i hit).2.1 rfl,unique⟩,⟨lt,unused⟩,
        fun j h => ⟨(valid j h).1,(valid j h).2.2⟩⟩
    · rintro ⟨len,⟨absent,unique⟩,⟨lt,unused⟩,valid⟩
      refine ⟨⟨⟨lt,unused⟩,by omega⟩,by omega,unique,?_⟩
      intro j hit
      exact ⟨(valid j hit).1,fun eq => absent (eq ▸ hit),(valid j hit).2⟩

theorem accepts_iff : accepts n xs = true ↔ xs.Perm (List.range n) := by
  simp only [accepts,visit_iff, and_true]
  constructor
  · rintro ⟨len,unique,valid⟩
    rw [List.perm_ext_iff_of_nodup unique List.nodup_range]
    intro i
    refine ⟨fun h => List.mem_range.mpr (valid i h),?_⟩
    intro hit
    by_contra absent
    have more : (i :: xs).Nodup := List.nodup_cons.mpr ⟨absent,unique⟩
    have all : i :: xs ⊆ List.range n := by
      intro j mem
      rcases List.mem_cons.mp mem with rfl | m
      · exact hit
      · exact List.mem_range.mpr (valid _ m)
    have size := more.length_le_of_subset all
    simp [len] at size
  · intro order
    exact ⟨order.length_eq.trans List.length_range,order.symm.nodup List.nodup_range,
      fun i hit => List.mem_range.mp (order.subset hit)⟩

theorem duplicate (xs ys zs : List Nat) (i n : Nat) :
    accepts n (xs ++ i :: ys ++ i :: zs) = false := by
  apply Bool.eq_false_iff.mpr
  intro valid
  have unique := (accepts_iff.mp valid).symm.nodup List.nodup_range
  rw [List.append_assoc] at unique
  have rest := List.Nodup.of_append_right unique
  rw [List.cons_append,List.nodup_cons] at rest
  exact rest.1 (List.mem_append_right _ List.mem_cons_self)

theorem at_range (items : List α) (n : Nat) :
    (List.range n).filterMap (fun i => items[i]?) = items.take n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.filterMap_append,ih,List.take_add_one]
    cases hit : items[n]? <;> simp [hit]

def read (items : List α) (xs : List Nat) : Option (List α) :=
  if accepts items.length xs then some (xs.filterMap (fun i => items[i]?)) else none

theorem perm {items ys : List α} (ok : read items xs = some ys) : ys.Perm items := by
  rw [read] at ok
  split at ok
  · rename_i valid
    cases ok
    have order := (accepts_iff.mp valid).filterMap (fun i => items[i]?)
    rwa [at_range,List.take_length] at order
  · contradiction

theorem available (items : List α) :
    (read items xs).isSome = true ↔ xs.Perm (List.range items.length) := by
  simp [read,accepts_iff]

theorem preserves_multiplicity {items ys : List α} (ok : read items xs = some ys)
    [DecidableEq β] (key : α → β) (k : β) :
    (ys.map key).count k = (items.map key).count k :=
  ((perm ok).map key).count_eq k

theorem preserves_unique {items ys : List α} (ok : read items xs = some ys)
    (key : α → β) : (ys.map key).Nodup ↔ (items.map key).Nodup :=
  ((perm ok).map key).nodup_iff


/-- Sorting by an index can change position while preserving every
answer with its multiplicity. Ties need their own order contract. -/
theorem selected {items ys : List α} (ok : read items xs = some ys)
    (test : α → Option β) : (ys.filterMap test).Perm (items.filterMap test) :=
  (perm ok).filterMap test

section PublicationOrder

open SpeculativePublication
open FrozenPublication (Memory Authorize)
open StagedPublication (Predictions Plans binding entries rows batch sequential)

variable {Key Value Answer Reason Query Private Output : Type}
    (raw : Predictions Query Key Value) (request : Query → List Nat)

def issued : Predictions Query Key Value :=
  fun q => (read (raw q) (request q)).getD []

def cover (jobs : List (Job Query)) :=
  jobs.all fun j => accepts (raw j.query).length (request j.query)

theorem rearranged (jobs : List (Job Query)) (ok : cover raw request jobs = true) :
    (rows (issued raw request) jobs).Perm (rows raw jobs) := by
  induction jobs with
  | nil => exact List.Perm.nil
  | cons j rest ih =>
    rw [cover,List.all_cons,Bool.and_eq_true] at ok
    rw [rows,rows,List.flatMap_cons,List.flatMap_cons]
    refine List.Perm.append ?_ (ih ok.2)
    have use : read (raw j.query) (request j.query) =
        some (issued raw request j.query) := by simp [issued,read,ok.1]
    exact (perm use).map _

variable [DecidableEq Key] [DecidableEq Value]
    (program : Plans Query Key Value Answer Reason)
    (auth : Authorize Key Value Query Private Answer Output Reason)

/-- Check key freshness on the supplied data. Check positions on
the proposed traversal. Only an exact permutation can carry the
first check across to the rows that workers actually see. -/
def execute (enabled : Nat → Bool) (mode : Publication) (s : Memory Key Value Private)
    (jobs : List (Job Query)) :=
  finish mode s (if (FrozenPublication.names binding (rows raw jobs)).Nodup ∧
                    cover raw request jobs = true ∧ jobs.any (·.barrier) = false then
      batch (issued raw request) program auth enabled s jobs
    else sequential program auth 0 s jobs)

theorem execute_exact (enabled : Nat → Bool) (mode : Publication)
    (s : Memory Key Value Private) (jobs : List (Job Query)) :
    execute raw request program auth enabled mode s jobs =
      finish mode s (sequential program auth 0 s jobs) := by
  unfold execute
  split
  · next valid =>
      have order := rearranged raw request jobs valid.2.1
      have unique : (FrozenPublication.names binding (rows (issued raw request) jobs)).Nodup :=
        (order.map (fun j : Job (StagedPublication.Row Key Value) => j.query.1)).nodup_iff.mpr valid.1
      rw [StagedPublication.batch_exact _ _ _ _ _ _ unique]
  · rfl

end PublicationOrder

theorem equal_payloads :
    read ["first","same","same"] [2,0,1] = some ["same","first","same"] ∧
    read ["first","same","same"] [2,0,2] = none ∧
    read ([] : List Nat) [] = some [] := by decide +kernel

theorem uncovered :
    accepts 3 [2,1] = false ∧ accepts 3 [0,1,3] = false ∧
    accepts 3 [0,1,0,2] = false := by decide +kernel

open StagedPublication.Examples in
theorem earlier_refusal :
    let repeatLast : Request → List Nat
      | .family _ => [1,1]
      | _ => [0]
    let outcome := execute predicted repeatLast program authorize (fun _ => true)
      .ordered empty [insert, use, family false]
    outcome.outputs = [10] ∧ outcome.state.1 1 = some 10 ∧ outcome.fault = some (1,.refused 5) := by
  decide +kernel


namespace Packed

/-- Indexing by quotient and remainder works for any nonzero word width. -/
def bit (w : Nat) (words : Nat → Nat) (i : Nat) :=
  (words (i / w)).testBit (i % w)

def mark (w : Nat) (words : Nat → Nat) (i : Nat) :=
  Function.update words (i / w) (words (i / w) ||| 2 ^ (i % w))

theorem bounded {w : Nat} (positive : 0 < w) {words : Nat → Nat}
    (inside : ∀ q, words q < 2 ^ w) (i q : Nat) : mark w words i q < 2 ^ w := by
  by_cases same : q = i / w
  · rw [mark,same,Function.update_self]
    exact Nat.or_lt_two_pow (inside _) (Nat.pow_lt_pow_right (by decide) (Nat.mod_lt i positive))
  · rw [mark,Function.update_of_ne same]
    exact inside _

theorem read_after (w i : Nat) (words : Nat → Nat) :
    bit w (mark w words i) = fun j => j == i || bit w words j := by
  funext j
  unfold bit mark
  by_cases same : j / w = i / w
  · rw [same,Function.update_self,Nat.testBit_or,Nat.testBit_two_pow]
    have eq : i % w = j % w ↔ j = i := by
      refine ⟨?_,fun h => by rw [h]⟩
      intro r
      calc j = j % w + w * (j / w) := (Nat.mod_add_div j w).symm
           _ = i := by rw [← r,same,Nat.mod_add_div]
    by_cases h : j = i <;> simp [eq, h]
  · have ne : j ≠ i := fun h => same (congrArg (· / w) h)
    simp [Function.update_of_ne same,ne]

def scan (w n : Nat) (words : Nat → Nat) (left : Nat) : List Nat → Bool
  | [] => left == 0
  | i :: more =>
    decide (i < n) && !bit w words i && decide (0 < left) &&
      scan w n (mark w words i) (left - 1) more

theorem unpack (w n : Nat) (words : Nat → Nat) (left : Nat) (xs : List Nat) :
    scan w n words left xs = visit n (bit w words) left xs := by
  induction xs generalizing words left with
  | nil => rfl
  | cons i more ih => rw [scan,visit,ih,read_after]

theorem exact (w n : Nat) (xs : List Nat) :
    scan w n (fun _ => 0) n xs = true ↔ xs.Perm (List.range n) := by
  have empty : bit w (fun _ => 0) = fun _ => false := by funext; simp [bit]
  rw [unpack,empty]
  exact accepts_iff

end Packed

section File

open SpaceFileLaws

/-- A side traversal can use any order inside equal keys when the
observable result is a multiset. The index must use every position,
including those of repeated facts. -/
theorem lookup (facts : List Fact) (key : Nat) (indices : List Nat) (side : List (List Nat))
    (ok : read (encode facts).records indices = some side) :
    (fileLookup {encode facts with side := side} key).Perm (scanLookup facts key) := by
  refine List.Perm.trans ?_ (lookup_side_perm facts key)
  have rearranged : side.Perm (encode facts).side :=
    (perm ok).trans (List.mergeSort_perm _ _).symm
  unfold fileLookup
  dsimp only
  split
  · exact (rearranged.filter _).map _
  · exact List.Perm.nil

end File

end Mettapedia.Machines.OccurrenceOrder
