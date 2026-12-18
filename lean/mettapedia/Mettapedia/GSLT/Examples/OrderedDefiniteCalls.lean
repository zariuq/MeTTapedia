module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.FrontierProposals
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.PrologOnTheStep

/-!
# Ordered alternatives in definite-clause search

The search space uses the existing leftmost rule and preserves clause
order. An address chooses among matching alternatives at each call.
The depth-first and breadth-first controls below distinguish occurrences,
including when they prove exactly the same atom.

The comparison with the logic programming kernel is for ground goals
and ground clauses. Its search space compares heads by equality.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Examples.OrderedDefiniteCalls

open Mettapedia.GSLT.Compilation.Hosting.Premises
open BranchReplay ReturnReplay
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open DialectsAsStrategies.ISOProlog
open Mettapedia.Logic

theorem definite {clauses : Program} {goals : List Nat} {policy fuel permit ms paid}
    (yes : inspect (sld clauses) policy fuel goals permit = .checked () ms paid) :
    (∀ a ∈ goals, Derivable clauses a) ∧
      (ms.filterMap Move.entry?,()) ∈ (sld clauses).Answers (.inr goals) := by
  have reached := (selected _ _ _ _ _ yes).2.1
  exact ⟨sld_sound clauses _ goals reached,reached⟩

/-- A longer first proof and an immediate second proof. -/
def alternatives : Program := [(0,[1]),(0,[]),(1,[])]

def delivered (clauses : Program) (policy : Search.Policy (List Nat × (Unit ⊕ List Nat)))
    (fuel : Nat) (allow : List Nat → Bool) : Option (List Nat × Nat) :=
  match inspect (sld clauses) policy fuel [0] allow with
  | .checked () ms paid => some (ms.filterMap Move.entry?,paid)
  | _ => none

theorem different_orders :
    delivered alternatives .dfs 8 (fun _ => true) = some ([0,0,0],10) ∧
    delivered alternatives .bfs 8 (fun _ => true) = some ([1,0],6) := by
  decide +kernel

/-- The two uses of atom 1 can choose different occurrences of the same
fact. Filtering tickets separately cannot distinguish their two orders. -/
def twice : Program := [(0,[1,1]),(1,[]),(1,[])]

theorem history_matters :
    delivered twice .dfs 16 (· == [0,0,1,0]) = some ([0,0,1,0],14) ∧
    delivered twice .dfs 16 (· == [0,1,0,0]) = some ([0,1,0,0],14) ∧
    ∀ keep : Nat → Bool, [0,0,1,0].all keep = [0,1,0,0].all keep := by
  refine ⟨by decide +kernel,by decide +kernel,fun keep => ?_⟩
  cases h : keep 0 <;> cases k : keep 1 <;> simp [h,k]

/-- At every budget the depth-first cursor has work remaining. A
failure to deliver a proof is consistent with a checked success. -/
theorem pending_with_answer :
    (∀ n, inspect (sld Controls.leftRecursive) .dfs n [0] (fun _ => true) =
      .refused .pending) ∧
    delivered Controls.leftRecursive .bfs 6 (fun _ => true) = some ([1,0],6) ∧
    (BranchReplay.program (sld Controls.leftRecursive)).leastModel [0] () := by
  refine ⟨fun n => ?_,by decide +kernel,(BranchReplay.answers_iff ..).mpr
    ⟨[1,0],Controls.depth_first_incomplete.2.1⟩⟩
  obtain ⟨w,rest,shape⟩ := Controls.dfs_shape n
  rw [inspect_eq,shape]
  rfl

section Ground

variable {σ : LP.LPSignature.{0,0,0,0}} {clauses : LP.Program σ} {goals : List (LP.Atom σ)}

open scoped Classical in
/-- Each kernel refutation has a finite address that can be isolated,
delivered and replayed. The budget and address are existential. -/
theorem ground_iff
    (ground : ∀ c ∈ clauses, c.head.isGround ∧ ∀ b ∈ c.body, b.isGround)
    (closed : ∀ a ∈ goals, a.isGround) :
    (∃ θ, LP.SLDTree clauses goals θ) ↔
      ∃ address fuel moves paid,
        inspect (lpSld clauses) .bfs fuel goals (fun a => decide (a = address)) =
          .checked () moves paid ∧
        moves.filterMap Move.entry? = address ∧
        replay (reader (lpSld clauses)) #[] (fun _ _ => 1) moves ⟨.call goals,[]⟩ =
          some (⟨.returned (),[]⟩,paid) := by
  constructor
  · intro refutation
    obtain ⟨path,found⟩ := (lp_factors ground closed).1.mp refutation
    obtain ⟨fuel,seen⟩ := fair (lpSld clauses) goals (w := path) (v := ()) found
    obtain ⟨address,ran⟩ := submitted (lpSld clauses) found
    exact ⟨path,fuel,_,_,seen,address,ran []⟩
  · rintro ⟨_,_,_,_,_,_,checked⟩
    obtain ⟨log,walk⟩ := replay_sound _ (empty (lpSld clauses)) _ checked
    have answer := ((BranchReplay.program (lpSld clauses)).leastModel_iff_derivable goals ()).mpr
      ⟨log,(CallReturn.walk_iff _).mp walk⟩
    exact (lp_factors ground closed).1.mpr ((BranchReplay.answers_iff ..).mp answer)

end Ground

#print axioms definite
#print axioms different_orders
#print axioms history_matters
#print axioms pending_with_answer
#print axioms ground_iff

end Mettapedia.GSLT.Examples.OrderedDefiniteCalls
