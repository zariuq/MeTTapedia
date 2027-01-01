module

public import Mettapedia.Machines.Step.StableRunsCost
public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.JoinedReads

/-!
# Indexing separate reads of a store

An occurrence can have many matches. An occurrence identifier is distinct
from its label, and neither a label nor a substitution identifies a row.
Keeping the occurrence on each row lets a deletion withdraw precisely its
own answers.

The input order of occurrences is a choice of enumeration. Sorting is
stable *within* a key. The equality to `found` is a bag equality. A client
observing order across keys needs a separate argument.

No assumption about the term theory is needed for building the runs.
The matcher is the original one, including its scope and equality discipline.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Sources.Indexed

open Mettapedia.Machines.Step.StableRuns

universe uO uV uP uT

variable {O : Type uO} {V : Type uV} {T : Type uT} {P : Type uP}

abbrev Row (O : Type uO) (V : Type uV) (T : Type uT) := O × Subst V T

/-- All answers of a single read, in the order offered by the store and matcher. -/
def scan (m : Matcher V T P) (label : O → T) (p : P) (xs : List O) : List (Row O V T) :=
  xs.flatMap fun o => (m p unbound (label o)).map (Prod.mk o)

variable (m : Matcher V T P) (label : O → T) (p : P)
variable (key : Subst V T → ℕ)

def index (xs : List O) : List (Row O V T) :=
  sort (fun r => key r.2) (scan m label p xs)

def rows (xs : List O) : List (Subst V T) :=
  (index m label p key xs).map Prod.snd

theorem scan_size (xs : List O) :
    (scan m label p xs).length = (xs.map (fun o => (m p unbound (label o)).length)).sum := by
  simp [scan, List.length_flatMap]

theorem size (xs : List O) :
    (rows m label p key xs).length = (xs.map (fun o => (m p unbound (label o)).length)).sum := by
  rw [rows, List.length_map, index, (perm _ _).length_eq, scan_size]

theorem once_per_occurrence [DecidableEq O] {xs : List O} (distinct : xs.Nodup) :
    (rows m label p key xs : Multiset (Subst V T)) = found m label xs.toFinset p := by
  have order := (perm (fun r : Row O V T => key r.2) (scan m label p xs)).map Prod.snd
  rw [rows, index, Multiset.coe_eq_coe.mpr order, found_eq, List.toFinset_val,
    List.dedup_eq_self.mpr distinct, Multiset.coe_bind]
  simp [scan, List.map_flatMap, Function.comp_def]

theorem ascends (xs : List O) :
    ((rows m label p key xs).map key).Pairwise (· ≤ ·) := by
  rw [List.pairwise_map, rows, List.pairwise_map]
  exact ordered _ _

/-- Re-use old rows by matching only the new occurrences. The equality
is exact even when the batches share keys and have unequal sizes. -/
theorem insert_batch (old more : List O) :
    index m label p key (old ++ more) =
      combine (fun r => key r.2) (index m label p key old) (index m label p key more) := by
  simp only [index, scan, List.flatMap_append, sort_append]

theorem old_group (old more : List O) (k : ℕ) :
    List.IsPrefix (group (fun r => key r.2) k (index m label p key old))
      (group (fun r => key r.2) k (index m label p key (old ++ more))) := by
  unfold index
  rw [group_sort, group_sort]
  simp only [scan, List.flatMap_append, group, List.filter_append]
  exact List.prefix_append _ _

theorem scan_delete (keep : O → Bool) (xs : List O) :
    scan m label p (xs.filter keep) = (scan m label p xs).filter (fun r => keep r.1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have cons : scan m label p (x :: xs) =
        (m p unbound (label x)).map (Prod.mk x) ++ scan m label p xs := rfl
    rw [List.filter_cons, cons, List.filter_append]
    by_cases h : keep x = true
    · have kept : ((m p unbound (label x)).map (Prod.mk x)).filter (fun r => keep r.1) =
          (m p unbound (label x)).map (Prod.mk x) := by
        apply List.filter_eq_self.mpr
        intro a ha
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
        exact h
      rw [ite_eq_left h, kept, ← ih]
      rfl
    · have gone : ((m p unbound (label x)).map (Prod.mk x)).filter (fun r => keep r.1) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro a ha
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
        simp [h]
      rw [ite_eq_right h, gone, List.nil_append]
      exact ih

theorem sorted_filter {A : Type*} (order : A → ℕ) (keep : A → Bool) (xs : List A) :
    sort order (xs.filter keep) = (sort order xs).filter keep := by
  apply eq_of_groups order (ordered order _) (List.Pairwise.sublist List.filter_sublist (ordered order _))
  intro k
  have exchange (ys : List A) :
      group order k (ys.filter keep) = (group order k ys).filter keep := by
    simp only [group, List.filter_filter, Bool.and_comm]
  rw [group_sort, exchange, exchange, group_sort]

/-- Retraction needs no replay of the retained matches. A single filter
on occurrence identities reproduces the full rebuild, including ties. -/
theorem delete (keep : O → Bool) (xs : List O) :
    index m label p key (xs.filter keep) =
      (index m label p key xs).filter (fun r => keep r.1) := by
  rw [index, scan_delete, sorted_filter, index]

/-- Change a theory as well as a store. Reuse requires equality of the
actual match lists on surviving occurrences, including the empty ones.
The labels, matcher and even the pattern may otherwise be different. -/
theorem update (next : Matcher V T P) (label' : O → T) (p' : P)
    (keep : O → Bool) (old more : List O)
    (unchanged : ∀ o ∈ old, keep o = true →
      next p' unbound (label' o) = m p unbound (label o)) :
    index next label' p' key (old.filter keep ++ more) =
      combine (fun r => key r.2)
        ((index m label p key old).filter (fun r => keep r.1))
        (index next label' p' key more) := by
  have stable : scan next label' p' (old.filter keep) = scan m label p (old.filter keep) := by
    apply List.flatMap_congr
    intro o ho
    obtain ⟨mem,yes⟩ := List.mem_filter.mp ho
    rw [unchanged o mem yes]
  rw [insert_batch, ← delete, index, stable]
  rfl

end Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Sources.Indexed
