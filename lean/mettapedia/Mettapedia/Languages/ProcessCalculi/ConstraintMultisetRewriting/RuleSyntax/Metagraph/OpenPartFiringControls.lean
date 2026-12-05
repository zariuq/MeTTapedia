import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PortPossibility
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.JointPartWaiting
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.FiringPartProfile
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.IncrementalPartAdmission

/-! # Two captured ports, one caller variable
The step consumes a gate and produces a token only after admission. The
two inputs of the pair are different addresses but are not independent.
The check in the mixed rule is entailed after its own tell, not before. -/
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OpenPartFiringControls
open Mettapedia.Logic.LP PrincipalPart JointPartRequests JointPartAdmission FiringPartRequests
open OneFrame (frames Terms)
open FiniteOpeningObservation (FO)
private abbrev sig : LPSignature := ⟨Nat,Nat,Empty,Empty.elim,Unit,fun _ => 2⟩
private abbrev T := Term sig
private def pair (a b : T) : T := .app () (fun i => if i.val = 0 then a else b)
private def seed : S sig Nat := ⟨PUnit.unit,[],{0,1},
  fun i => if i = 0 then .const 8 else pair (.var 0) (.var 0)⟩
private def left : Port sig Nat := ⟨⟨1,[0],.const 1⟩,1⟩
private def right (n : Nat) : Port sig Nat := ⟨⟨1,[1],.const n⟩,2⟩
private def decl (ts qs : List (Port sig Nat)) : Rule (Terms T) :=
  ⟨PUnit.unit,⟨[.const 8],[pair (.var 1) (.var 2)],ts.map Port.tell,qs.map Port.check,[.const 9]⟩,[]⟩
private def sel (ts qs : List (Port sig Nat)) : F sig Nat ({decl ts qs} : Program (Terms T)) :=
  ⟨decl ts qs,Set.mem_singleton _,PUnit.unit,Subst.id sig,⟨[0],[1],[2]⟩,[]⟩
private abbrev X := frames (FO sig)
private instance : Nontrivial T := ⟨⟨.const 0,.const 1,by decide +kernel⟩⟩

private def issued (a : Outcome sig Nat) : Bool := match a with | .commit _ => true | _ => false
private theorem issued_iff (a : Outcome sig Nat) :
    issued a = true ↔ ∃ k, a = .commit k := by cases a <;> simp [issued]

private def test (timing : SetStore.AskTiming) (ts qs : List (Port sig Nat)) : Bool :=
  let f := sel ts qs
  FreshExchangeAdmission.shapes seed f && RootCommit.validate seed.present f.selection &&
    issued (run timing (data seed) (f.askInformation X seed) (ts.map Port.toRequest) (qs.map Port.toRequest))

private theorem test_iff (timing : SetStore.AskTiming) (ts qs : List (Port sig Nat))
    (ok : FiringPartProfile.accepts seed (sel ts qs) ts qs = true) :
    test timing ts qs = true ↔ logical timing seed (sel ts qs) := by
  have profile := (FiringPartProfile.exact_profile seed (sel ts qs) ts qs).mp ok
  rw [admission profile timing]
  simp [test,FreshExchangeAdmission.shapes_exact,RootCommit.validate_iff,issued_iff,and_assoc]

theorem before_after :
    logical .afterTells seed (sel [left] [right 1]) ∧ ¬ logical .beforeTells seed (sel [left] [right 1]) := by
  constructor
  · exact (test_iff _ _ _ (by decide +kernel)).mp (by decide +kernel)
  · exact fun h => (by decide +kernel : test .beforeTells [left] [right 1] ≠ true)
      ((test_iff _ _ _ (by decide +kernel)).mpr h)

theorem one_at_a_time_not_one_joint_solution :
    logical .afterTells seed (sel [left] []) ∧ logical .afterTells seed (sel [right 2] []) ∧
    ¬ logical .afterTells seed (sel [left,right 2] []) := by
  refine ⟨(test_iff _ _ _ (by decide +kernel)).mp (by decide +kernel),(test_iff _ _ _ (by decide +kernel)).mp (by decide +kernel),?_⟩
  exact fun h => (by decide +kernel : test .afterTells [left,right 2] [] ≠ true)
    ((test_iff _ _ _ (by decide +kernel)).mpr h)

theorem mixed_fires :
    RuleDomains.Fires (E := OneFrame.ext (FO sig)) (.roots {decl [left] [right 1]}) X seed
      ((sel [left] [right 1]).result X seed) (fun _ => true,fun _ _ _ => true) := by
  apply (RuleDomains.roots_exact ..).mpr
  exact ⟨sel [left] [right 1],before_after.1,rfl⟩

private def emptyWorld : JointPartRequests.World sig Nat := fun _ => some (.var 0)
private def q : Request sig Nat := ⟨0,[],.const 1⟩

/-- A pure ask still requires the current solution: the very same
occurrence and path can now have a different answer. -/
theorem unchecked_old_solution_changes_ask :
    issued (IncrementalPartAdmission.warm .beforeTells emptyWorld [(.var 0,.const 2)]
      (Subst.single 0 (.const 1)) [] [q]) = true ∧
    issued (run .beforeTells emptyWorld [(.var 0,.const 2)] [] [q]) = false := by decide +kernel

/-- Each child ask might be satisfied, but the conjunction has no future
solution on the same occurrence store. A waiting engine can retire it. -/
theorem individual_waits_joint_apart :
    JointPartWaiting.observe (data seed) [] [left.toRequest] = .undecided ∧
    JointPartWaiting.observe (data seed) [] [(right 2).toRequest] = .undecided ∧
    JointPartWaiting.observe (data seed) [] [left.toRequest,(right 2).toRequest] = .apart := by
  constructor
  · kernel_reflexivity
  · constructor <;> kernel_reflexivity

private theorem rootPrincipal : unifyTotalStructural ([] : Knowledge sig) = some (Subst.id sig) := by
  kernel_reflexivity

theorem two_blocked_paths_different_futures :
    PortPossibility.Possible ([] : Knowledge sig) (.var 0) [0,1] ∧
    ¬ PortPossibility.Possible ([] : Knowledge sig) (.var 0) [2] := by
  have covers := PortPossibility.maximal_covers (σ := sig) () (fun _ => le_rfl)
  exact ⟨(PortPossibility.mayReach_exact covers rootPrincipal (.var 0) [0,1]).mp (by decide +kernel),
    fun no => (by decide +kernel :
      PortPossibility.mayReach (σ := sig) [()] (follow ((Subst.id sig).applyTerm (.var 0)) [2]) ≠ true)
      ((PortPossibility.mayReach_exact covers rootPrincipal (.var 0) [2]).mpr no)⟩

theorem empty_catalogue_misses_possible_child :
    PortPossibility.mayReach (σ := sig) [] (follow (.var 0) [0,1]) = false ∧
    PortPossibility.Possible ([] : Knowledge sig) (.var 0) [0,1] :=
  ⟨by decide +kernel,two_blocked_paths_different_futures.1⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OpenPartFiringControls
