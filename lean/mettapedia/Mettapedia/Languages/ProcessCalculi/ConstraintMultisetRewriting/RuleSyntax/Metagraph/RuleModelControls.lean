import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDirectoryHeap
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleSelfEditControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.JointConsistencyControl
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleSearchDispatcher
import Batteries.Tactic.OpenPrivate

/-! # Two important limits of reusing a rule
The same closed syntax can be interpreted by a non-identity solver. A
decoded body from another heap cannot be trusted just because the physical
slot number happens to agree. -/
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleModelControls
open RuleData (unit)
open RuleDomains RulePositions Publication RuleDomains.Interchange FixedRuleReflection
open RuleSelfEditControls (worker updated)

private def left := ForestAllocation.load [(RuleData.clause unit).write worker]
private def right := ForestAllocation.load [(RuleData.clause unit).write updated]
private def cached (i : Nat) : Option (Clause Unit) := if i = left.roots.target 0 then some worker else none

private theorem resident (c : Clause Unit) :
    let vs := [(RuleData.clause unit).write c]
    let w := ForestAllocation.load vs
    w.values[w.roots.target 0]? = some ((RuleData.clause unit).write c) := by
  intro vs w
  have inside : 0 ∈ w.roots.live := Finset.mem_range.mpr (by decide : 0 < 1)
  simpa [World.sees,Roots.read,inside,w,vs] using ForestAllocation.sees_load vs 0

theorem foreign_number_is_not_a_cache_key :
    RuleHeapDispatch.ValidCache unit left cached ∧ ¬RuleHeapDispatch.ValidCache unit right cached ∧
    left.roots.target 0 = right.roots.target 0 := by
  have number : left.roots.target 0 = right.roots.target 0 := by decide +kernel
  have key : cached (left.roots.target 0) = some worker := by simp [cached]
  refine ⟨?_,?_,number⟩
  · intro i c ok; unfold cached at ok; split at ok
    · subst i; cases ok; exact resident worker
    · contradiction
  · intro valid
    have old := valid _ _ key
    rw [number] at old
    have wrong := Option.some.inj (old.symm.trans (resident updated))
    have same := congrArg (RuleData.clause unit).read wrong
    rw [(RuleData.clause unit).read_write,(RuleData.clause unit).read_write] at same
    change some worker = some updated at same
    cases same

open JointControl (frames)
open private clause rs source event from Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.JointConsistencyControl

private theorem inventory : program [clause true,clause false] none = rs := by
  have same : (program [clause true,clause false] none).clauses = rs.clauses := by
    ext x; change x ∈ [clause true,clause false] ↔ ∃ b, clause b = x
    constructor
    · intro h; rcases List.mem_cons.mp h with rfl|h; exact ⟨true,rfl⟩
      obtain rfl := List.mem_singleton.mp h; exact ⟨false,rfl⟩
    · rintro ⟨b,rfl⟩; cases b <;> simp
  exact congrArg (fun cs => (⟨cs,none⟩ : Rules Unit)) same

/-- This instance is not the ground decision procedure: its frame action
lets the data occurrence's unknown solve to either colour. The two
stored clauses inherit exactly the two original, individually possible
firings; their combined tell has no model. -/
theorem stored_open_choice :
    (∀ b, Fixed (E := Extensions.identity.{0,0,0,0} frames) frames unit [clause true,clause false]
      top none (fun _ => true) (state () [] source) (state () (contribution frames top source (event b)) source)) ∧
    ¬ frames.Solvable (a := ()) (contribution frames top source (event true) ++ contribution frames top source (event false)) := by
  refine ⟨fun b => (fixed_step ..).mpr ?_,JointControl.no_joint_model⟩
  rw [inventory]; exact JointControl.separately_fire b

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleModelControls
