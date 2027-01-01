module

public import Mettapedia.GSLT.Compilation.AnswerSearch.LiveFile
public import Mettapedia.GSLT.Contracts.LiveTheoryProjections

/-!
# Reusing a plan at live calls

A question may include the current cut and its world. Resuming at a
later cut is a new dispatch, even if the syntactic name is unchanged.
A source row can be found by a pure adaptive lookup, including import
resolution, alias reads, type declarations and empty buckets.

There are two sufficient tests. Compare the selected read replies, or
validate their stamps in the history. The tests concern a row's lookup,
not an evaluation of the row. A failed test uses the current row.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.LiveFile

universe u v
variable {Q : Type u} {V : Type v}

/-- Closed under all dispatches the mixed program might reach.
Unselected branches can only enlarge this conservative set. -/
inductive Reached (P : Equations Q V) (root : Q) : Q → Prop where
  | start : Reached P root root
  | next {q j} : Reached P root q → calls j (P q) → Reached P root j

private theorem within {S : Q → Prop} {c : Code Q V}
    (inside : ∀ i, calls i c → S i) : c.Within S := by
  induction c with
  | empty | quote => trivial
  | call q => exact inside q rfl
  | superpose a b left right =>
    exact ⟨left fun i h => inside i (.inl h),right fun i h => inside i (.inr h)⟩
  | once _ ih => exact ih inside
  | letE _ _ producer body | collapse _ _ producer body =>
    exact ⟨producer fun i h => inside i (.inl h),fun x => body x fun i h => inside i (.inr ⟨x,h⟩)⟩

def ValidAt (old current : Equations Q V) (passes : List (Pass Q)) (reuse : Q → Bool)
    (root : Q) :=
  ∀ q, Reached (plan old current passes reuse) root q → reuse q = true →
    ∀ i, needs old passes q i → old i = current i

variable {old current : Equations Q V} {passes : List (Pass Q)} {reuse : Q → Bool} {root : Q}

theorem Valid.at_root (ok : Valid old current passes reuse) (root : Q) :
    ValidAt old current passes reuse root :=
  fun i _ => ok i

theorem ValidAt.reports (ok : ValidAt old current passes reuse root) (o : Order) :
    (plan old current passes reuse).runs o root = current.runs o root := by
  let G := plan old current passes reuse
  refine Eq.trans ?_ (congrFun (plan_current current passes reuse o) root)
  refine Equations.replace_within G _ o (Reached G root)
    (fun q h => within fun _ hit => h.next hit) ?_ root .start
  intro i reached ρ
  unfold G plan
  split
  · rw [captured (ok i reached ‹_›)]
  · rfl

/-- In the absence of a *live* dispatch to a changed body, the mixed
program can see only the old behavior. This holds even with an invalid
plan, and does not assume the caller has the same body in both views. -/
theorem frozen (unchanged : ∀ i, Reached (plan old current passes reuse) root i →
    reuse i = false → old i = current i) (o : Order) :
    (plan old current passes reuse).runs o root = old.runs o root := by
  let G := plan old current passes reuse
  refine Eq.trans ?_ (congrFun (plan_current old passes reuse o) root)
  refine Equations.replace_within G _ o (Reached G root)
    (fun q h => within fun _ hit => h.next hit) ?_ root .start
  intro i reached ρ
  unfold G plan
  split
  · rfl
  · rw [unchanged i reached (by simpa using ‹¬reuse i = true›)]

/-- If an edit is observable at a root, either this plan is wrong,
or some reached dispatch actually consults a changed row. Rechecking
the entire file is unnecessary, but a stale copy cannot implement the
new behavior using only old equations and unchanged dependencies. -/
theorem wrong_or_live {o : Order} (changed : old.runs o root ≠ current.runs o root)
    (passes : List (Pass Q)) (reuse : Q → Bool) :
    (plan old current passes reuse).runs o root ≠ current.runs o root ∨
      ∃ i, Reached (plan old current passes reuse) root i ∧
        reuse i = false ∧ old i ≠ current i := by
  by_cases h : ∃ i, Reached (plan old current passes reuse) root i ∧
      reuse i = false ∧ old i ≠ current i
  · exact Or.inr h
  · have eq := frozen (old := old) (current := current) (root := root) (passes := passes)
      (reuse := reuse) (fun i seen live => Classical.byContradiction fun neq =>
        h ⟨i,seen,live,neq⟩) o
    exact Or.inl fun right => changed (eq.symm.trans right)

theorem ValidAt.must_dispatch (ok : ValidAt old current passes reuse root) {o : Order}
    (changed : old.runs o root ≠ current.runs o root) :
    ∃ i, Reached (plan old current passes reuse) root i ∧
      reuse i = false ∧ old i ≠ current i :=
  (wrong_or_live changed passes reuse).resolve_left fun wrong => wrong (ok.reports o)

section Lookups

open Mettapedia.Machines.ReadOnlyQuery (Program run checkReads validated_answer)
open Mettapedia.GSLT.Contracts.LiveTheoryProjections
open Mettapedia.GSLT.Contracts.ReadWindowCuts (Cut)
open Mettapedia.Machines.VersionedValidation (StampAgrees takeStamp)

abbrev Loader (S N R Q V : Type*) :=
  Q → Program (Port S N) (Reply S R) (Code Q V)

variable {S N R : Type*} [DecidableEq N]

def load (c : Classifier N R) (loader : Loader S N R Q V) (w : Q → World S R) :
    Equations Q V :=
  fun i => (run (read c (w i)) (loader i)).answer

variable [DecidableEq S] [DecidableEq R]
    (c : Classifier N R) (loader : Loader S N R Q V) (first now : Q → World S R)

/-- An implementation can supply a finite conservative footprint.
The read trace includes negative answers and the import path itself. -/
def reuseRows (footprint : Q → List Q) (q : Q) : Bool :=
  (footprint q).all fun i =>
    checkReads (read c (now i)) (run (read c (first i)) (loader i)).reads

theorem reuseRows_valid (footprint : Q → List Q)
    (covers : ∀ q i, needs (load c loader first) passes q i → i ∈ footprint q) :
    Valid (load c loader first) (load c loader now) passes
      (reuseRows c loader first now footprint) := by
  intro q accepted i h
  have good := List.all_eq_true.mp accepted i (covers q i h)
  exact (validated_answer _ _ _ good).symm

theorem rechecked (footprint : Q → List Q)
    (covers : ∀ q i, needs (load c loader first) passes q i → i ∈ footprint q) (o : Order) :
    (plan (load c loader first) (load c loader now) passes
      (reuseRows c loader first now footprint)).runs o = (load c loader now).runs o :=
  (reuseRows_valid c loader first now footprint covers).reports o

variable {m : Nat} (w : Cut m → World S R) (stored live : Q → Cut m)

/-- Calls in one program can see different cuts. A stamp is required
only for the inlined part of each reached, reused equation. -/
def Stamped (passes : List (Pass Q)) (reuse : Q → Bool) (root : Q) :=
  let cache := load c loader (w ∘ stored)
  let source := load c loader (w ∘ live)
  ∀ q, Reached (plan cache source passes reuse) root q → reuse q = true →
    ∀ i, needs cache passes q i →
      stored i ≤ live i ∧
        StampAgrees (revision c w) (live i) (takeStamp protects (revision c w) (stored i)
          (run (read c (w (stored i))) (loader i)).reads)

theorem stamped_valid (ok : Stamped c loader w stored live passes reuse root) :
    ValidAt (load c loader (w ∘ stored)) (load c loader (w ∘ live)) passes reuse root := by
  intro q reached yes i hit
  obtain ⟨later,fresh⟩ := ok q reached yes i hit
  exact congrArg (·.answer) (replay c w later (loader i) fresh).symm

theorem stamped_reports (ok : Stamped c loader w stored live passes reuse root) (o : Order) :
    (plan (load c loader (w ∘ stored)) (load c loader (w ∘ live)) passes reuse).runs o root =
      (load c loader (w ∘ live)).runs o root :=
  (stamped_valid c loader w stored live ok).reports o

end Lookups
end Mettapedia.GSLT.Compilation.AnswerSearch.LiveFile
