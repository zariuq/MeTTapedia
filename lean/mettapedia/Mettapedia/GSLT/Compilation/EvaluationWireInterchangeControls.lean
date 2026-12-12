module

public import Mettapedia.GSLT.Compilation.EvaluationWireInterchange
public import Mettapedia.GSLT.Compilation.EvaluationRegisteredControls
public import Mettapedia.GSLT.Compilation.EvaluationRuleWithdrawal

/-! # Two roots sharing a node and reading the same rule

The two data occurrences point to one actual heap address. With both
declarations live, contractions using the same declaration commute.
Withdrawing just that declaration makes both of its receipts stale while
an equal declaration continues to authorize its own receipt.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationWirePaths.Controls
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication
open EvaluationStoredEquation (Use Receipt)
open EvaluationStoredEquation.Controls (machine snap offered input result)
open EvaluationMachineLowering.SourceInventory (ordinarySourceCheck_iff)
open Mettapedia.GSLT.Compilation.EvaluationStoredEquation.Controls (separate)

protected def peer : Receipt Nat := {offered 0 with subject := 3}
open Mettapedia.GSLT.Compilation.EvaluationWirePaths.Controls (peer)

private theorem other_subject {o : Nat} {s i r} (u : Use machine RelationEnv.empty snap 2 s i r) :
    Use machine RelationEnv.empty snap o s i {r with subject := o} := by
  obtain ⟨k,ctx,red,b,ans,h,hit,rfl⟩ := u
  exact ⟨k,ctx,red,b,ans,h,hit,rfl⟩

private theorem aliased :
    ∃ w : World Nat, Holds snap w ∧ w.roots.target 2 = w.roots.target 3 ∧ w.sees 2 = some (wire input) ∧
      w.sees 3 = some (wire input) := by
  obtain ⟨w,table,v2,v3,_⟩ := two_declarations
  have two : 2 ∈ w.roots.live := by
    by_contra absent
    simp [World.sees,Roots.read,absent] at v2
  have three : 3 ∈ w.roots.live := by
    by_contra absent
    simp [World.sees,Roots.read,absent] at v3
  let roots := w.roots.retarget 3 (w.roots.target 2)
  have valid : ∀ q ∈ roots.live, roots.target q < w.values.length := by
    intro q live
    by_cases same : q = 3
    · simpa [same,roots,Roots.retarget] using w.valid 2 two
    · simpa [roots,Roots.retarget,same] using w.valid q live
  let newWorld : World Nat := {w with roots := roots, valid := valid}
  have away (q : Nat) (ne : q ≠ 3) : newWorld.sees q = w.sees q := by
    simp [newWorld,roots,Roots.retarget,World.sees,Roots.read,ne]
  refine ⟨newWorld,?_,by simp [newWorld,roots,Roots.retarget],(away 2 (by decide)).trans v2,?_⟩
  · intro j
    have lt : snap.occurrence j < 2 := j.isLt
    exact (away _ (by omega)).trans (table j)
  · simpa [newWorld,roots,Roots.retarget,World.sees,Roots.read,two,three] using v2

theorem shared_rule_square :
    ∃ w wa wb wab wba : World Nat, w.roots.target 2 = w.roots.target 3 ∧
      Executes machine snap (offered 0) w wa [] ∧ Executes machine snap peer wa wab (additions (offered 0)) ∧
      Executes machine snap peer w wb [] ∧ Executes machine snap (offered 0) wb wba (additions peer) ∧ Alike wab wba ∧
      publishAt? machine snap (withdraw w {0}) 2 (offered 0) (fun _ => true) = none ∧
      publishAt? machine snap (withdraw w {0}) 3 peer (fun _ => true) = none ∧
      publishAt? machine snap (withdraw w {0}) 2 (offered 1) (fun _ => true) = some (wire result) := by
  obtain ⟨w,held,shared,d2,d3⟩ := aliased
  obtain ⟨ordinary,fo⟩ := (ordinarySourceCheck_iff machine.language).mp (by decide_cbv)
  have uses (i : Fin 2) : ∃ j, Use machine RelationEnv.empty snap 2 input j (offered i) := by
    exact ((EvaluationStoredEquation.commit_iff_use machine ordinary fo RelationEnv.empty snap _ 2 input (offered i) _ _
      EvaluationStoredEquation.Controls.held (by decide) rfl separate).mp
      (EvaluationStoredEquation.Controls.two_firings i).1).1
  obtain ⟨j,u⟩ := uses 0
  have apart3 (j) : snap.occurrence j ≠ 3 := by have bound : snap.occurrence j < 2 := j.isLt; omega
  have a := (issue_iff machine ordinary fo RelationEnv.empty snap w 2 input (offered 0) held d2 separate).mpr ⟨j,u⟩
  have b := (issue_iff machine ordinary fo RelationEnv.empty snap w 3 input peer held d3 apart3).mpr ⟨j,other_subject u⟩
  obtain ⟨wa,wb,wab,wba,ea,eab,eb,eba,alike,_,_,_⟩ := occurrence_diamond ordinary fo w (by decide : 2 ≠ 3)
    held d2 d3 separate apart3 a b [] (fun _ h => nomatch h)
  refine ⟨w,wa,wb,wab,wba,shared,ea,eab,eb,eba,alike,?_,?_,?_⟩
  · exact (withdrawal_commit snap w {0} 2 (by decide) _ _).trans (ite_eq_left (by decide))
  · exact (withdrawal_commit snap w {0} 3 (by decide) _ _).trans (ite_eq_left (by decide))
  · rw [withdrawal_commit snap w {0} 2 (by decide),ite_eq_right (by decide)]
    exact (publish_iff machine ordinary fo RelationEnv.empty snap w 2 input (offered 1) _ _ held d2 separate).mpr ⟨uses 1,rfl,rfl⟩

/-- In the shared-node experiment the logs are equal even as lists, while
the selected-address observation distinguishes the two legal orders. -/
theorem shared_order_observations (k : EquationStore Mettapedia.Algorithms.Compression.FramedTree.Tree) :
    (k ++ additions (offered 0)) ++ additions peer = (k ++ additions peer) ++ additions (offered 0) ∧
    [(rawEvent (offered 0)).selection.taken,(rawEvent peer).selection.taken] ≠
      [(rawEvent peer).selection.taken,(rawEvent (offered 0)).selection.taken] :=
  ⟨(log_order ..).mpr ⟨rfl,rfl⟩,take_order (by decide)⟩

end Mettapedia.GSLT.Compilation.EvaluationWirePaths.Controls
