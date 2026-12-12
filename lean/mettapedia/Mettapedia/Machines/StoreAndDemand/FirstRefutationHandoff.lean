module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PrincipalPart
public import Mettapedia.Logic.LP.UnificationIdempotence
public import Mettapedia.Logic.LP.UnificationRenaming
public import Mettapedia.Machines.StoreAndDemand.FirstCandidateScan

/-!
# Borrowing only the refuted prefix of another reader

The compiled reader's variable coordinates need not be the owner's.
Renaming the query without changing the opened occurrence's private
variables preserves refutation. Only refutations can be handed back this
way; a matched occurrence with a silent body is not a refutation.

The catalog/readback premises describe a current pinned observation.
Neither an older open cursor nor an equality of its former hits implies
the current readback premise.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.StoreAndDemand.FirstRefutationHandoff

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.UnificationRenaming
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PrincipalPart

variable {σ : LPSignature} [DecidableEq σ.vars] [DecidableEq σ.constants]
  [DecidableEq σ.functionSymbols]

theorem refutation_of_renamed_query (query occurrence : Term σ) (permutation : Equiv.Perm σ.vars)
    (kept : ∀ v ∈ occurrence.freeVars, permutation v = v) :
    unifyTotal [(rename permutation query, occurrence)] = none ↔
      unifyTotal [(query, occurrence)] = none := by
  have fixed : rename permutation occurrence = occurrence := by
    calc
      rename permutation occurrence = rename id occurrence :=
        Subst.applyTerm_congr (fun v present => congrArg Term.var (kept v present))
      _ = occurrence := rename_id occurrence
  simpa only [equations, List.map_cons, List.map_nil, fixed] using
    rejection_iff permutation permutation.symm permutation.symm_apply_apply [(query, occurrence)]

/-- Observing the very same variable at two reached parts contradicts two
different rigid constants. A blocked ancestor is not a reached part. -/
theorem shared_parts_refute_distinct_constants
    (selector atom : Term σ) (left right : List Nat) (x y : σ.constants) (v : σ.vars)
    (leftKey : follow selector left = .hit (.const x))
    (rightKey : follow selector right = .hit (.const y))
    (leftAlias : follow atom left = .hit (.var v))
    (rightAlias : follow atom right = .hit (.var v)) (distinct : x ≠ y) :
    unifyTotal [(selector, atom)] = none := by
  apply (unifyTotal_none_iff_not_unifiable _).mpr
  rintro ⟨solved, witness⟩
  have same := witness _ List.mem_cons_self
  have leftValue := congrArg (fun term => follow term left) same
  have rightValue := congrArg (fun term => follow term right) same
  simp only [transport, leftKey, leftAlias, resume, Subst.applyTerm, View.hit.injEq] at leftValue
  simp only [transport, rightKey, rightAlias, resume, Subst.applyTerm, View.hit.injEq] at rightValue
  exact distinct (Term.const.inj (leftValue.trans rightValue.symm))

/-- In the flat case only the two actual child ports need to be compared. -/
theorem shared_ports_refute_distinct_constants
    (head : σ.functionSymbols) (selector atom : Fin (σ.functionArity head) → Term σ)
    (left right : Fin (σ.functionArity head)) (x y : σ.constants) (v : σ.vars)
    (leftKey : selector left = .const x) (rightKey : selector right = .const y)
    (leftAlias : atom left = .var v) (rightAlias : atom right = .var v)
    (distinct : x ≠ y) :
    unifyTotal [(Term.app head selector, Term.app head atom)] = none :=
  shared_parts_refute_distinct_constants (.app head selector) (.app head atom)
    [left] [right] x y v
    (by simpa only [follow, dite_eq_left left.isLt] using congrArg View.hit leftKey)
    (by simpa only [follow, dite_eq_left right.isLt] using congrArg View.hit rightKey)
    (by simpa only [follow, dite_eq_left left.isLt] using congrArg View.hit leftAlias)
    (by simpa only [follow, dite_eq_left right.isLt] using congrArg View.hit rightAlias) distinct

open FirstContinuation (Signal)

/-- Adopt the older reader's already-refuted slots, but use the owner's
matcher and continuation at the pending slot and everywhere after it.
The owner's index could otherwise offer a different set of refutations;
the reference is the whole ordered occurrence word of the current view. -/
theorem adopt_refuted_prefix
    {Slot Result Answer Event Reason : Type}
    (query : Term σ) (renamed : Equiv.Perm σ.vars) (catalog : Slot → Term σ)
    (matchOwned : Term σ → Except Reason (Option Result))
    (receive : Result → List (Signal Answer Event Reason))
    (checked : List Slot) (pending : Slot) (suffix : List Slot)
    (source : List (Term σ)) (keep : Term σ → Bool)
    (readback : (checked ++ pending :: suffix).map catalog = source.filter keep)
    (excluded : ∀ atom ∈ source, keep atom = false → matchOwned atom = .ok none)
    (refutes : ∀ atom, unifyTotal [(query, atom)] = none → matchOwned atom = .ok none)
    (apart : ∀ slot ∈ checked, ∀ v ∈ (catalog slot).freeVars, renamed v = v)
    (attempted : ∀ slot ∈ checked, unifyTotal [(rename renamed query, catalog slot)] = none) :
    FirstCandidateScan.scan catalog matchOwned receive (pending :: suffix) =
      FirstContinuation.run receive (FirstCandidateScan.offered matchOwned source) := by
  have prefixRejected (slot : Slot) (mem : slot ∈ checked) :
      matchOwned (catalog slot) = .ok none :=
    refutes _ ((refutation_of_renamed_query query _ renamed (apart slot mem)).mp
      (attempted slot mem))
  rw [← FirstCandidateScan.scan_after_refuted_prefix catalog matchOwned receive checked
    (pending :: suffix) prefixRejected]
  exact FirstCandidateScan.ordered_index_decision catalog matchOwned receive _ keep source
    readback excluded

namespace Controls

abbrev twoBranches : LPSignature where
  vars := Nat
  constants := Bool
  functionSymbols := Unit
  functionArity _ := 2
  relationSymbols := Empty
  relationArity := nofun

def keyTree (a b : Bool) : Term twoBranches :=
  .app () fun i => .app () fun _ => .const (if i.val = 0 then a else b)

def sharedTree : Term twoBranches :=
  .app () fun _ => .app () fun _ => .var 0

theorem nested_alias_refutes_distinct_literals :
    unifyTotal [(keyTree true false, sharedTree)] = none :=
  shared_parts_refute_distinct_constants _ _ [0, 0] [1, 0] true false 0
    rfl rfl rfl rfl (by decide)

theorem equal_literals_at_the_same_ports_are_compatible :
    ∃ θ, Unifies θ [(keyTree true true, sharedTree)] := by
  refine ⟨fun _ => .const true, ?_⟩
  intro pair present
  obtain rfl := List.mem_singleton.mp present
  simp [keyTree, sharedTree, Subst.applyTerm]

end Controls

end Mettapedia.Machines.StoreAndDemand.FirstRefutationHandoff
