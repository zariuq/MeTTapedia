module

public import Mettapedia.Machines.TIsa.StoreInstructions.OccurrenceMask

/-!
# A common pruning law for symbolic observers

An index may omit any occurrence known impossible. Omission
preserves a positive witness, an absence proof, an exact count,
and the original identities of a determinate collection.
Omitting a merely possible occurrence is unsound, even if it
cannot itself furnish a certain witness.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.ObserverCandidateCover

open SolverGuardTrichotomy (Observation)
open IndexedGuard (Query)
open OccurrenceMask (mask identities)

variable {O I : Type*}

private theorem ignored (q : Query) (later : List Observation) :
    SymbolicGuardScan.scan Observation.must Observation.may q (.impossible :: later) =
      SymbolicGuardScan.scan Observation.must Observation.may q later := by
  cases q <;> rfl

theorem pruned_scan (tag : O → Observation) (keep : O → Bool) (input : List O) (q : Query)
    (cover : ∀ o ∈ input, keep o = false → tag o = .impossible) :
    SymbolicGuardScan.scan Observation.must Observation.may q ((input.filter keep).map tag) =
      SymbolicGuardScan.scan Observation.must Observation.may q (input.map tag) := by
  induction input generalizing q with
  | nil => rfl
  | cons first later ih =>
    have tail (query : Query) := ih query (fun o seen => cover o (List.mem_cons_of_mem _ seen))
    cases chosen : keep first
    · rw [List.filter_cons_of_neg (by simp [chosen]), List.map_cons, cover first List.mem_cons_self chosen, ignored]
      exact tail q
    · rw [List.filter_cons_of_pos (by exact chosen), List.map_cons, List.map_cons]
      cases q with
      | any =>
        have same : ((later.filter keep).map tag).any Observation.must = (later.map tag).any Observation.must := tail .any
        simp only [SymbolicGuardScan.scan, List.any_cons, same]
      | absent =>
        have same : ((later.filter keep).map tag).any Observation.may = (later.map tag).any Observation.may :=
          by simpa only [SymbolicGuardScan.scan, Bool.not_not] using congrArg Bool.not (tail .absent)
        simp only [SymbolicGuardScan.scan, List.any_cons, same]
      | count expected =>
        have counts (n : ℕ) :
            SymbolicGuardScan.countRemaining Observation.must Observation.may n ((later.filter keep).map tag) =
              SymbolicGuardScan.countRemaining Observation.must Observation.may n (later.map tag) := tail (.count n)
        cases tag first <;> cases expected <;>
          simp only [SymbolicGuardScan.scan, SymbolicGuardScan.countRemaining, Observation.must, Observation.may,
            Bool.false_eq_true, if_false, if_true, counts]

def gather (key : O → I) (tag : O → Observation) (input : List O) : Option (List I) :=
  (mask (input.map tag)).map (identities (input.map key))

theorem gather_cons (key : O → I) (tag : O → Observation) (first : O) (later : List O) :
    gather key tag (first :: later) =
      match tag first with
      | .impossible => gather key tag later
      | .assured => (gather key tag later).map (key first :: ·)
      | .possible => none := by
  unfold gather
  simp only [List.map_cons]
  cases state : tag first
  all_goals cases rest : mask (later.map tag) <;> simp [mask, identities, rest]

/-- The order of all selected identities is unchanged by
losslessly pruning observations that could never match. -/
theorem pruned_collect (key : O → I) (tag : O → Observation) (keep : O → Bool) (input : List O)
    (cover : ∀ o ∈ input, keep o = false → tag o = .impossible) :
    gather key tag (input.filter keep) = gather key tag input := by
  induction input with
  | nil => rfl
  | cons first later ih =>
    have tail := ih (fun o seen => cover o (List.mem_cons_of_mem _ seen))
    cases chosen : keep first
    · rw [List.filter_cons_of_neg (by simp [chosen]), gather_cons, cover first List.mem_cons_self chosen]
      exact tail
    · rw [List.filter_cons_of_pos (by exact chosen), gather_cons, gather_cons, tail]

open Mettapedia.Logic.LP

universe u p
variable {σ : LPSignature.{u,u,p,u}} [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

theorem source_collect (answer : Subst σ) (pattern : Term σ) (atoms : List (SymbolicExecution.Atom σ))
    (keep : SymbolicExecution.Atom σ → Bool)
    (cover : ∀ o ∈ atoms, keep o = false → SymbolicExecution.possible answer pattern o = false) :
    SymbolicExecution.collect answer (atoms.filter keep) pattern = SymbolicExecution.collect answer atoms pattern := by
  have closed : ∀ o ∈ atoms, keep o = false → OccurrenceMask.tag answer pattern o = .impossible := by
    intro o seen absent
    have impossible := (OccurrenceMask.may_eq answer pattern o).trans (cover o seen absent)
    cases h : OccurrenceMask.tag answer pattern o <;> simp_all [Observation.may]
  have same := pruned_collect Prod.fst (OccurrenceMask.tag answer pattern) keep atoms closed
  rw [← OccurrenceMask.collect_exact, ← OccurrenceMask.collect_exact]
  simpa only [gather, Option.map_map, Function.comp_def] using
    congrArg (fun selection : Option (List ℕ) => selection.map List.toFinset) same

namespace Examples

def keys : List (ℕ × Observation) := [(7, .assured), (8, .impossible), (9, .assured)]

theorem a_discarded_impossible_occurrence_keeps_both_equal_matches :
    gather Prod.fst Prod.snd (keys.filter (fun pair => pair.1 != 8)) = some [7, 9] := by decide +kernel

theorem dropping_a_possible_match_invents_a_collection :
    gather Prod.fst Prod.snd ([(7, .assured), (8, .possible)] : List (ℕ × Observation)) = none ∧
      gather Prod.fst Prod.snd ([(7, .assured)] : List (ℕ × Observation)) = some [7] := by decide +kernel

end Examples

end Mettapedia.Machines.TIsa.StoreInstructions.ObserverCandidateCover
