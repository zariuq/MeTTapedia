module

public import Mettapedia.Languages.MeTTa.SpaceTheory.ReachableIndex

/-!
# Replacing one summand of a live theory

A contribution to a space has its own identity. The same head can be
extended in other modules, even with textually identical clauses. To
update a contribution, replace it at its original place, including the
case of replacement by an empty list. This preserves the order as well
as the multiplicities of every other contribution.

There are two distinct tests for reuse. A bucket must keep its exact
ordered projection. An equation class can exchange presentations, but
each must respect the other's boundary, in every term context.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.Reachable

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery (run run_agrees run_eq_of_agrees)
open EquationalLookupProtection (ClosedClass SameClass class_append_iff)
open AtomEquations (Equivalent)

namespace Contributions

universe u v
variable {O : Type u} {X : Type v} [DecidableEq O]

/-- The order belongs to the space. Each owner's contribution is a bag
in the order of its authored occurrences. -/
def publish (order : List O) (rows : O → List X) : List X := order.flatMap rows

theorem untouched (order : List O) (rows : O → List X) (k : O) (now : List X)
    (other : k ∉ order) :
    publish order (Function.update rows k now) = publish order rows := by
  induction order with
  | nil => rfl
  | cons i order ih =>
    simp only [List.mem_cons, not_or] at other
    simp [publish, Function.update_of_ne (Ne.symm other.1), show
      order.flatMap (Function.update rows k now) = order.flatMap rows from ih other.2]

theorem replace (pre post : List O) (rows : O → List X) (k : O) (now : List X)
    (unique : (pre ++ k :: post).Nodup) :
    publish (pre ++ k :: post) (Function.update rows k now) =
      publish pre rows ++ now ++ publish post rows := by
  have h := List.nodup_append'.mp unique
  have notBefore : k ∉ pre := fun mem => h.2.2 mem List.mem_cons_self
  have notAfter := (List.nodup_cons.mp h.2.1).1
  change (pre ++ k :: post).flatMap _ = _
  rw [List.flatMap_append, List.flatMap_cons, Function.update_self, ← List.append_assoc]
  rw [show pre.flatMap _ = _ from untouched _ rows k now notBefore,
    show post.flatMap _ = _ from untouched _ rows k now notAfter]

theorem replay (order : List O) (rows : O → List X) (k : O) (temporary now : List X) :
    publish order (Function.update (Function.update rows k temporary) k now) =
      publish order (Function.update rows k now) := by
  simp [Function.update_idem]

theorem independent (order : List O) (rows : O → List X) {i j : O} (diff : i ≠ j)
    (xs ys : List X) :
    publish order (Function.update (Function.update rows i xs) j ys) =
      publish order (Function.update (Function.update rows j ys) i xs) := by
  congr 1
  funext k
  by_cases same : k = i
  · subst k
    simp [Function.update_of_ne diff]
  by_cases other : k = j
  · subst k
    simp [Function.update_of_ne same]
  simp [Function.update_of_ne same, Function.update_of_ne other]

omit [DecidableEq O] in
/-- Filtering first distributes over a join of modules. This is the
bucket decomposition used by an ordered per-owner index. -/
theorem index (order : List O) (rows : O → List X) (accept : X → Bool) :
    (publish order rows).filter accept =
      publish order (fun i => (rows i).filter accept) := by
  induction order with
  | nil => rfl
  | cons i order ih =>
    unfold publish at *
    rw [List.flatMap_cons, List.filter_append, ih, List.flatMap_cons]

end Contributions

namespace Replacement

theorem mutual_boundary (p q : List Atom) (t : Atom) :
    SameClass p q t ↔ ClosedClass p q t ∧ ClosedClass q p t := by
  have closed {xs ys : List Atom} (eq : SameClass xs ys t) : ClosedClass xs ys t := by
    intro ctx a b written
    have link := AtomEquations.fill_equivalent ctx (AtomEquations.authored written)
    exact (eq _).trans (Iff.trans
      ⟨fun h => .trans _ _ _ h link, fun h => .trans _ _ _ h (.symm _ _ link)⟩ (eq _).symm)
  constructor
  · intro eq
    exact ⟨closed eq, closed (fun a => (eq a).symm)⟩
  rintro ⟨pq, qp⟩ a
  exact ⟨fun h => ((class_append_iff _ _ _).mpr qp a).mpr
      (AtomEquations.monotone (List.subset_append_right _ _) h),
    fun h => ((class_append_iff _ _ _).mpr pq a).mpr
      (AtomEquations.monotone (List.subset_append_right _ _) h)⟩

/-- Only one owner's postings have to be compared for a row query.
For a class query use the two complete presentations. -/
def Preserves (before old now after : List Atom) : Request → Prop
  | .rows bucket => now.filter bucket.accepts = old.filter bucket.accepts
  | .classOf t =>
      ClosedClass (before ++ old ++ after) (before ++ now ++ after) t ∧
      ClosedClass (before ++ now ++ after) (before ++ old ++ after) t

variable (before old now after : List Atom)

theorem read_iff (key : Request) :
    read (before ++ now ++ after) key = read (before ++ old ++ after) key ↔
      Preserves before old now after key := by
  cases key with
  | rows b =>
    simp only [read, List.filter_append, Reply.rows.injEq, Preserves]
    exact ⟨fun eq => List.append_cancel_left (List.append_cancel_right eq),
      fun eq => by rw [eq]⟩
  | classOf t =>
    rw [read, read, Reply.classOf.injEq, Preserves, ← mutual_boundary]
    exact ⟨fun h a => iff_of_eq (congrFun h a).symm, fun h => funext fun a => propext (h a).symm⟩

theorem trace {A : Type} (q : Query A) :
    run (read (before ++ now ++ after)) q = run (read (before ++ old ++ after)) q ↔
      ∀ p ∈ (run (read (before ++ old ++ after)) q).reads, Preserves before old now after p.1 := by
  constructor
  · intro eq p hp
    have left := run_agrees (read (before ++ now ++ after)) q p (by rw [eq]; exact hp)
    exact (read_iff ..).mp (left.trans (run_agrees _ _ _ hp).symm)
  · intro keep
    exact run_eq_of_agrees _ _ _ fun p hp =>
      ((read_iff ..).mpr (keep p hp)).trans (run_agrees _ _ p hp)

variable {T S A E : Type}

/-- Check the changed contribution at precisely the requests the old
program can make. This is equivalent to equality of all its local
traces, including misses, for arbitrary replacements. -/
theorem stable_iff (d : Evaluator T S A E) (t : T) :
    d.SameSteps (before ++ old ++ after) (before ++ now ++ after) t ↔
      ∀ key, d.Reaches (before ++ old ++ after) t key → Preserves before old now after key := by
  constructor
  · rintro same key ⟨s, reached, value, h⟩
    exact (trace ..).mp (same s reached) (key,value) h
  · intro keep s reached
    apply (trace ..).mpr
    rintro ⟨key,value⟩ h
    exact keep key ⟨s,reached,value,h⟩

theorem indexed (d : Evaluator T S A E) (t : T)
    (keep : ∀ key, d.Reaches (before ++ old ++ after) t key → Preserves before old now after key) :
    (∀ b, d.Ends (before ++ now ++ after) t b ↔ d.Ends (before ++ old ++ after) t b) ∧
    (∀ n, d.prefixRun (before ++ now ++ after) t n = d.prefixRun (before ++ old ++ after) t n ∧
      d.work (before ++ now ++ after) t indexedPrice n =
        d.work (before ++ old ++ after) t indexedPrice n) ∧
    (∀ k, d.Reaches (before ++ now ++ after) t k ↔ d.Reaches (before ++ old ++ after) t k) := by
  have stable := (stable_iff ..).mpr keep
  exact ⟨stable.ends, stable.exact indexedPrice, stable.keys⟩

/-- A module update as seen by a suspended caller. Earlier and later
modules may both extend the same judgment as the changed one. -/
theorem resume {O : Type} [DecidableEq O] (pre post : List O) (rows : O → List Atom)
    (k : O) (next : List Atom) (unique : (pre ++ k :: post).Nodup)
    (d : Evaluator T S A E) (t : T) (n : ℕ) {state : Stage S A E}
    (seen : d.Reached (Contributions.publish (pre ++ k :: post) rows) t state)
    (keep : ∀ key, d.Reaches (Contributions.publish (pre ++ k :: post) rows) t key →
      Preserves (Contributions.publish pre rows) (rows k) next
        (Contributions.publish post rows) key) :
    let prior := Contributions.publish (pre ++ k :: post) rows
    let current := Contributions.publish (pre ++ k :: post) (Function.update rows k next)
    (d.machine current).runSlice n state = (d.machine prior).runSlice n state ∧
    (d.machine current).sliceCost (d.price current indexedPrice) n state =
      (d.machine prior).sliceCost (d.price prior indexedPrice) n state := by
  have same := Contributions.replace pre post rows k (rows k) unique
  rw [Function.update_eq_self] at same
  dsimp only
  rw [Contributions.replace pre post rows k next unique, same]
  rw [same] at seen keep
  exact ((stable_iff ..).mpr keep).resume indexedPrice n seen

end Replacement
end Mettapedia.Languages.MeTTa.SpaceTheory.Reachable
