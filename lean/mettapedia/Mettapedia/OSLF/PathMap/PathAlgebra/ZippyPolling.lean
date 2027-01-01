module

public import Mettapedia.GSLT.Compilation.BottomUp.CursorViews
public import Mettapedia.OSLF.PathMap.PathAlgebra.PathSpaceOps
public import Mettapedia.Data.List.EraseDups
public import Mettapedia.Data.List.FirstOccurrence

/-!
# Polling an idempotent path algebra

Zippy determines the finite set of paths. A provider for this set can
visit the paths in any order. If it visits each once, its adequacy for
a bag query has a sharp extra premise. For first success over arbitrary
path tests, the observable datum is the order of the first occurrences.
This differs both from set equality and from exact stream equality.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.PathMap.PathAlgebra.ZippyPolling

open Mettapedia.GSLT.Compilation
open AnswerSearch AnswerSearch.PortUse
open BottomUp.Cursor
open Mettapedia.Machines.Cursor.Polling

variable {A S : Type}

/-- Turn a finite source enumeration into the existing polling observation. -/
def offer (xs : List A) : Search A := answers (Snapshot.scan (fun _ => true)) xs

theorem offer_bag (xs ys : List A) :
    Preserves (offer xs) (offer ys) .bag ↔ xs.Perm ys := by
  simp [offer,bag_iff (Snapshot.live _) (Snapshot.live _)]

theorem offer_first (xs ys : List A) :
    Preserves (offer xs) (offer ys) .first ↔ xs.take 1 = ys.take 1 := by
  simp [offer,first_iff (Snapshot.live _) (Snapshot.live _)]

theorem offer_stream (xs ys : List A) :
    Preserves (offer xs) (offer ys) .stream ↔ xs = ys := by
  simp [offer,stream_iff (Snapshot.live _) (Snapshot.live _)]

variable [DecidableEq A] {xs ys : List A}

/-- A candidate provider visits each path only once, but it may take
arbitrary silent steps. Its support is compared with the source here. -/
theorem bag_admission {p : Pull S A} {rows : S → List A} {potential : S → Nat} {credit : Nat}
    (live : Live p rows potential credit) (s : S) (onceEach : (rows s).Nodup) :
    Preserves (offer xs) (answers p s) .bag ↔
      xs.Nodup ∧ xs.toFinset = (rows s).toFinset := by
  rw [offer,bag_iff (Snapshot.live _) live]
  simp only [List.filter_true]
  constructor
  · intro perm
    exact ⟨perm.symm.nodup onceEach,List.toFinset_eq_of_perm _ _ perm⟩
  · rintro ⟨unique,same⟩
    exact (List.perm_ext_iff_of_nodup unique onceEach).mpr
      (fun a => by rw [← List.mem_toFinset,← List.mem_toFinset,same])

theorem bag_of_support (onceEach : ys.Nodup) (same : ys.toFinset = xs.toFinset) :
    Preserves (offer xs) (offer ys) .bag ↔ xs.Nodup := by
  rw [offer_bag]
  constructor
  · exact fun perm => perm.symm.nodup onceEach
  · intro unique
    exact (List.perm_ext_iff_of_nodup unique onceEach).mpr
      (fun a => by rw [← List.mem_toFinset,← List.mem_toFinset,same])

/-- Test the candidates in source order. The first compatible path can
be separated from every other one by a Boolean test. -/
private theorem distinct_first (left : xs.Nodup) (right : ys.Nodup)
    (test : ∀ p : A → Bool, (xs.filter p).take 1 = (ys.filter p).take 1) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
    have h := test (fun _ => true)
    cases ys <;> simp_all
  | cons x xs ih =>
    have h := test (fun _ => true)
    cases ys with
    | nil => simp at h
    | cons y ys =>
      obtain rfl : x = y := by simpa using h
      obtain ⟨nleft,dleft⟩ := List.nodup_cons.mp left
      obtain ⟨nright,dright⟩ := List.nodup_cons.mp right
      refine congrArg (List.cons x) (ih dleft dright ?_)
      intro p
      let skip := fun z : A => !(z == x)
      have remove (as : List A) (miss : x ∉ as) : (x::as).filter skip = as := by
        have keep : as.filter skip = as := List.filter_eq_self.mpr fun z mem => by
          have ne : z ≠ x := fun eq => miss (eq ▸ mem)
          simp [skip,ne]
        simp [skip] at keep ⊢
        exact keep
      have eq := test (fun z => p z && skip z)
      rwa [← List.filter_filter,← List.filter_filter,remove xs nleft,remove ys nright] at eq

private theorem first_distinct (as : List A) : as.eraseDups.take 1 = as.take 1 := by
  cases as with
  | nil => rfl
  | cons x xs => rw [List.eraseDups_cons]; rfl

/-- All filtered first-answer tests determine exactly the order of
first occurrences, regardless of how often later paths repeat. -/
theorem all_first_iff (xs ys : List A) :
    (∀ p : A → Bool,
      Preserves (answers (Snapshot.scan p) xs) (answers (Snapshot.scan p) ys) .first) ↔
    xs.eraseDups = ys.eraseDups := by
  simp only [first_iff (Snapshot.live _) (Snapshot.live _)]
  constructor
  · intro h
    apply distinct_first (List.nodup_eraseDups _) (List.nodup_eraseDups _)
    intro p
    rw [List.FirstOccurrence.filter_eraseDups,List.FirstOccurrence.filter_eraseDups,
      first_distinct,first_distinct,h p]
  · intro h p
    rw [← first_distinct,← first_distinct (ys.filter p),
      ← List.FirstOccurrence.filter_eraseDups,← List.FirstOccurrence.filter_eraseDups,h]

theorem first_admission (onceEach : ys.Nodup) :
    (∀ p : A → Bool,
      Preserves (answers (Snapshot.scan p) xs) (answers (Snapshot.scan p) ys) .first) ↔
    xs.eraseDups = ys := by
  rw [all_first_iff,List.eraseDups_eq_self_of_nodup onceEach]

/-- With one occurrence per physical key, supporting both demands
for all tests already entails exact stream preservation. -/
theorem both_iff_ordered (onceEach : ys.Nodup) :
    (Preserves (offer xs) (offer ys) .bag ∧
      ∀ p : A → Bool,
        Preserves (answers (Snapshot.scan p) xs) (answers (Snapshot.scan p) ys) .first) ↔
    Preserves (offer xs) (offer ys) .stream := by
  rw [first_admission onceEach,offer_bag,offer_stream]
  constructor
  · rintro ⟨perm,same⟩
    rwa [List.eraseDups_eq_self_of_nodup (perm.symm.nodup onceEach)] at same
  · rintro rfl
    exact ⟨.refl _,List.eraseDups_eq_self_of_nodup onceEach⟩

end Mettapedia.OSLF.PathMap.PathAlgebra.ZippyPolling
