module

public import Mettapedia.GSLT.Compilation.EvaluationWireAllocatedCommit
public import Mettapedia.GSLT.Compilation.EvaluationStoredEquationControls

/-! # Execution on a loaded heap with duplicate declarations and data roots

The two declaration occurrences share one interned node; their receipts
retain distinct ordinal and read addresses. Publishing either receipt edits
one value-equal subject, preserves the other, and leaves both declarations
available. A second rule assembles an answer that was not preloaded.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationWirePaths.ExecutableControls
open Mettapedia.OSLF.MeTTaIL
open Syntax
open Control.AuthoredEvaluation (Machine)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication RuleDomains
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open EvaluationStoredEquation (Receipt)
open EvaluationMachineLowering.SourceInventory (ordinarySourceCheck_iff)
open EvaluationStoredEquation

def start := loadProgram Controls.machine [Controls.input,Controls.input]

theorem declared : Holds (directory Controls.machine) start := loadProgram_holds Controls.machine [Controls.input,Controls.input]
theorem input : start.sees 2 = some (wire Controls.input) := loadProgram_object Controls.machine [Controls.input,Controls.input] 0
theorem spectator : start.sees 3 = some (wire Controls.input) := loadProgram_object Controls.machine [Controls.input,Controls.input] 1

theorem equal_declaration_handles : start.roots.target 0 = start.roots.target 1 :=
  (loadProgram_duplicate Controls.machine [Controls.input,Controls.input] (⟨0,by decide⟩ : Fin 2) (⟨1,by decide⟩ : Fin 2) (fun eq => Nat.noConfusion (congrArg Fin.val eq)) rfl).2

protected theorem apart : ∀ i, (directory Controls.machine).occurrence i ≠ 2 := by
  change ∀ i : Fin 2,i.val ≠ 2
  exact fun i => Nat.ne_of_lt i.isLt
open Mettapedia.GSLT.Compilation.EvaluationWirePaths.ExecutableControls (apart)

theorem actual_issues (r : Receipt Nat) : r ∈ issueAt Controls.machine (directory Controls.machine) start 2 ↔ r = Controls.offered 0 ∨ r = Controls.offered 1 := by
  obtain ⟨ordinary,fo⟩ := (ordinarySourceCheck_iff Controls.machine.language).mp (by decide_cbv)
  rw [issue_iff Controls.machine ordinary fo Engine.RelationEnv.empty _ _ _ _ _ declared input apart]
  have source := EvaluationStoredEquation.issued_all_iff Controls.machine ordinary fo Engine.RelationEnv.empty Controls.snap Controls.st 2 Controls.input r
    Controls.held (by decide) rfl (show ∀ i, Controls.snap.occurrence i ≠ 2 from apart)
  change (∃ i, EvaluationStoredEquation.Use Controls.machine Engine.RelationEnv.empty Controls.snap 2 Controls.input i r) ↔ _
  rw [←source,Controls.two_receipts]; simp

theorem firing (i : Fin 2) :
    ∃ out, commitAllocated? Controls.machine (directory Controls.machine) start 2 (Controls.offered i) (fun _ => true) = some out ∧
      out.sees 2 = some (wire Controls.result) ∧ out.sees 3 = some (wire Controls.input) ∧ Holds (directory Controls.machine) out := by
  obtain ⟨ordinary,fo⟩ := (ordinarySourceCheck_iff Controls.machine.language).mp (by decide_cbv)
  have issued := (actual_issues (Controls.offered i)).mpr (by fin_cases i <;> simp)
  have use := (issue_iff Controls.machine ordinary fo Engine.RelationEnv.empty _ _ _ _ _ declared input apart).mp issued
  have yes := (allocated_admission ordinary fo Engine.RelationEnv.empty declared input apart (Controls.offered i) (fun _ => true)).mpr ⟨use,rfl⟩
  obtain ⟨out,found⟩ := Option.isSome_iff_exists.mp yes
  obtain ⟨_,result,other,keep,_⟩ := allocated_fires ordinary fo Engine.RelationEnv.empty declared input apart found [] (fun _ h => nomatch h)
  exact ⟨out,found,result,(other 3 (by decide)).trans spectator,keep⟩

theorem wrong_declaration_refused :
    commitAllocated? Controls.machine (directory Controls.machine) start 2 {Controls.offered 0 with declaration := 1} (fun _ => true) = none := by
  have absent : {Controls.offered 0 with declaration := 1} ∉ issueAt Controls.machine (directory Controls.machine) start 2 := by
    rw [actual_issues]; decide +kernel
  simp [commitAllocated?,guard,absent]

theorem denied :
    commitAllocated? Controls.machine (directory Controls.machine) start 2 (Controls.offered 0) (fun _ => false) = none := by
  simp [commitAllocated?,guard]

open Mettapedia.GSLT.Control.AuthoredEvaluation (model boolLanguage)
protected def repeatRule : RewriteRule :=
  {name := "Repeat",typeContext := [("y",.base "Exp")],premises := [],left := Controls.lhs,right := Controls.both Controls.rhs Controls.rhs}
open Mettapedia.GSLT.Compilation.EvaluationWirePaths.ExecutableControls (repeatRule)
protected def repeatLanguage := {boolLanguage with «rewrites» := [repeatRule]}
open Mettapedia.GSLT.Compilation.EvaluationWirePaths.ExecutableControls (repeatLanguage)
def repeatMachine : Machine := model repeatLanguage ⟨["True","False","Boom"],[⟨"And",[0]⟩]⟩
  (by decide_cbv) (by decide_cbv) (by decide_cbv) (by decide_cbv)
def repeatStart := loadProgram repeatMachine [Controls.redex]
def newValue := Controls.both Controls.ff_ Controls.ff_

/-- A compact executable probe for the ordinary load/issue/commit path.
The Boolean fields record absence of the answer before the request,
readback after publication, and preservation of the live declaration. -/
def freshAnswerProbe : Option (Bool × Bool × Bool) := do
  let before := repeatStart
  let r ← (issueAt repeatMachine (directory repeatMachine) before 1).head?
  let out ← commitAllocated? repeatMachine (directory repeatMachine) before 1 r (fun _ => true)
  let ans ← out.sees 1
  let rule ← out.sees 0
  return (!before.values.any (fun t => readWire t == some newValue),readWire ans == some newValue,
    equation? rule == some (repeatRule.left,repeatRule.right))

#print axioms firing
#print axioms wrong_declaration_refused
end Mettapedia.GSLT.Compilation.EvaluationWirePaths.ExecutableControls
