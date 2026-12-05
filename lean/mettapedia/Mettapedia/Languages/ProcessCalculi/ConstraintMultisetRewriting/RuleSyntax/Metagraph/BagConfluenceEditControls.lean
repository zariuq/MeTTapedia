import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagConfluenceSessions
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagConflictRetention
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.StoredBagConfluenceEdits

/-! # Catalogue edits that preserve, invalidate, or repair an overlap
The same fork survives deletion of a third rule that closed it. A
different route can repair that fork; losing one cached path alone
cannot certify nonconfluence. Only bag endpoints are observed here. -/
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagConfluenceEdits.Controls
open GroundBagConfluence BagJoinWitnesses
private def edge (x y : Nat) : GroundBagConfluence.Rule Nat := ([x],[y])
private def fork_ := [edge 0 1,edge 0 2]
private def finish3 := [edge 1 3,edge 2 3]
private def finish4 := [edge 1 4,edge 2 4]
private def rank_ : Nat → Nat
  | 0 => 2
  | 1 | 2 => 1
  | _ => 0
private def at_ (x : Nat) : Bag Nat := [x]
private def via3 : Proof (at_ 1) (at_ 2) :=
  ⟨[edge 1 3],[edge 2 3],at_ 3,by decide,by decide⟩
private def cache := [Entry.mk _ _ via3]

/-- Words must be runnable from the reported endpoints and agree at
their destination. Neither a disabled source nor a split target passes. -/
theorem witness_controls :
    (certify (at_ 1) (at_ 2) [edge 1 3] [edge 2 3]).isSome=true ∧
    (certify (at_ 1) (at_ 2) [edge 2 3] [edge 2 3]).isSome=false ∧
    (certify (at_ 1) (at_ 2) [edge 1 3] [edge 2 4]).isSome=false := by decide_cbv

theorem deletion_breaks_old_fork :
    let yes := fork_++finish3
    let no := fork_++[edge 2 3]
    checkBy rank_ yes=true ∧ via3.available yes=true ∧ via3.available no=false ∧
      repair no rank_ cache=false ∧ decreasesBy rank_ no=true := by
  dsimp only; rw [repair_eq_full]; decide +kernel

theorem failed_witness_is_not_a_conflict :
    via3.available (fork_++finish4)=false ∧
    ((refresh rank_ (fork_++finish4) (at_ 1) (at_ 2) (some via3)).map Proof.target)=some (at_ 4) ∧
    repair (fork_++finish4) rank_ cache=true := by
  rw [repair_eq_full]; decide +kernel

theorem negative_result_is_not_monotone :
    checkBy rank_ fork_=false ∧ checkBy rank_ (fork_++finish3)=true := by decide +kernel

/-- Deleting an irrelevant rule retains a counterexample; deleting a
fork arm destroys it. Adding joining tails requires a fresh decision. -/
theorem negative_repair :
    let before := fork_++[edge 3 4]
    let price := fun x : Nat => 5-x
    let bad := discover price before
    bad.isSome=true ∧ bad.any (fun c => c.kept fork_)=true ∧
    bad.any (fun c => c.kept [edge 0 1])=false ∧
    recheck price before [edge 0 1] bad []=true ∧
    recheck price before (fork_++finish3) bad []=true := by
  dsimp only; simp only [recheck_exact]; decide +kernel

theorem duplicate_membership :
    via3.available (finish3++finish3)=true ∧ via3.available finish3=true := by decide_cbv

/-- Starting with the two converging tails, add the two arms. The second
append succeeds only by using both tails in the enlarged catalogue. -/
theorem successive_checks :
    (((prepare finish3 rank_ []).bind (fun s => s.append [edge 0 1])).bind
      (fun s => s.append [edge 0 2])).isSome=true ∧
    ((prepare [edge 0 1] rank_ []).bind (fun s => s.append [edge 0 2])).isSome=false ∧
    ((prepare finish3 rank_ []).bind (fun s => s.append [edge 1 1])).isSome=false := by
  simp only [bind_append,prepare_exact]; decide +kernel

theorem rejected_ranking_is_not_nonconfluence :
    Mettapedia.Logic.Relation.Confluent (GroundBagConfluence.Step [edge 1 1]) ∧
    checkBy rank_ [edge 1 1]=false := by
  constructor
  · have loop {x y : Bag Nat} (h : GroundBagConfluence.Step [edge 1 1] x y) : x=y := by
      obtain ⟨r,mem,z,hx,hy⟩ := h; obtain rfl := List.mem_singleton.mp mem; exact hx.trans hy.symm
    have stays {x y : Bag Nat} (h : Relation.ReflTransGen (GroundBagConfluence.Step [edge 1 1]) x y) : x=y := by
      induction h with
      | refl => rfl
      | tail _ step ih => exact ih.trans (loop step)
    intro x l r toL toR; obtain rfl := stays toL; obtain rfl := stays toR
    exact ⟨_,.refl,.refl⟩
  · decide_cbv

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagConfluenceEdits.Controls
