module

public import Mettapedia.GSLT.Compilation.EvaluationWireCodeProposal
public import Mettapedia.GSLT.Compilation.EvaluationWireCodeReflectionOrder
public import Mettapedia.GSLT.Compilation.EvaluationWireExecutableControls
public meta import Mettapedia.GSLT.Compilation.EvaluationStoredEquationControls
public meta import Mettapedia.GSLT.Compilation.EvaluationWireExecutableControls
public meta import Mettapedia.GSLT.Compilation.EvaluationWireInstallation
public meta import Mettapedia.GSLT.Compilation.EvaluationWirePaths
public meta import Mettapedia.GSLT.Compilation.EvaluationWireCodeReflection
public meta import Mettapedia.GSLT.Compilation.EvaluationWireCodeProposal
public meta import Mettapedia.GSLT.Compilation.EvaluationWireCodeReflectionOrder

/-! # Equal residuals with independently selectable source declarations

The two stored equations share a value handle. Their distinct issue
positions can produce an identical physical successor under distinct
declaration read grants and the same destination write grant.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationWirePaths.CodeReflection.Controls
open Mettapedia.OSLF.MeTTaIL
open Mettapedia.Algorithms.Compression.FramedTree (encode)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication RuleDomains
open ClosedValues (ground)
open FixedRuleReflection (root)
open EvaluationStoredEquation.Controls (machine input offered result)
open EvaluationStoredEquation (Receipt writeAt)
open EvaluationMachineLowering.SourceInventory (ordinarySourceCheck_iff)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths.ExecutableControls (apart)

abbrev receipts := issueAt machine (directory machine) ExecutableControls.start 2
private abbrev E := Extensions.identity.{0,0,0,0} ground

def listed (grant : Nat → Bool) : List Nat :=
  let ctx := history receipts grant (fun _ => true)
  let s := worldState ExecutableControls.start []
  (LiveRuleDispatch.entries ctx.frames (ctx.repository s) (ctx.authority s) (ctx.sites s)).map fun pair => pair.1.1

#guard receipts == [offered 0,offered 1]
#guard listed (fun _ => true) == [0,1]
#guard listed (· == 1) == [1]
#guard listed (· == 0) == [0]
#guard listed (fun _ => false) == []

private def replay (i : Nat) (can : Write Nat → Bool) : Option (List Bool) := do
  let r ← receipts[i]?
  let st ← RuleDispatch.issue? ground RulePositions.anywhere can (worldState ExecutableControls.start []) (residual r) (proposal r)
  return [readWire (st.label 2) == some result,readWire (st.label 3) == some input,
    encode (st.label 0) == encode (st.label 1),(proposal r).selection.read == [.site (i,[])],st.knowledge.length == 2]

#guard replay 0 (writeAt (2,route [0])) == some (List.replicate 5 true)
#guard replay 1 (writeAt (2,route [0])) == some (List.replicate 5 true)
#guard replay 1 (writeAt (3,route [0])) == none
#guard replay 1 (writeAt (2,route [1])) == none
#guard replay 0 (fun _ => false) == none

private def withdrawn := withdraw ExecutableControls.start {0}

#guard (issueAt machine (directory machine) withdrawn 2).map Receipt.declaration == [1]
#guard (publishAt? machine (directory machine) withdrawn 2 (offered 0) (fun _ => true)).isNone
#guard (publishAt? machine (directory machine) withdrawn 2 (offered 1) (fun _ => true)).bind readWire == some result

/-- Forgetting occurrences collapses these two equal clauses in the fixed
program. The permission-sensitive histories below still distinguish them. -/
theorem same_program :
    FixedRuleReflection.program [residual (offered 0),residual (offered 1)] none =
      FixedRuleReflection.program [residual (offered 0)] none := by
  apply congrArg (fun cl : Set (Clause Unit) => (⟨cl,none⟩ : Rules Unit))
  change {x | x ∈ [residual (offered 0),residual (offered 0)]} = _
  ext x
  simp

/-- All four choices of source-code read grant use the same physical pair
of endpoint states and the same destination grant. -/
theorem distinct_selections :
    let ds := receipts
    let d := residual (offered 0)
    let can := writeAt (2,route [0])
    let from_ := worldState ExecutableControls.start []
    ∃ (i j : Nat) (dest : RuleHistory.Data Unit Nat), i ≠ j ∧ ds[i]? = some (offered 0) ∧ ds[j]? = some (offered 1) ∧
      ∀ allowed : Nat → Bool,
        (RuleHistory.Selected (E := E) ground (history ds allowed can) from_ (root i,d) dest ↔ allowed 0 = true) ∧
        (RuleHistory.Selected (E := E) ground (history ds allowed can) from_ (root j,d) dest ↔ allowed 1 = true) := by
  intro ds d can from_
  have mem (i : Fin 2) : offered i ∈ ds :=
    (ExecutableControls.actual_issues (offered i)).mpr (by fin_cases i <;> simp)
  obtain ⟨i,left⟩ := List.mem_iff_getElem?.mp (mem 0)
  obtain ⟨j,right⟩ := List.mem_iff_getElem?.mp (mem 1)
  have different : i ≠ j := by
    rintro rfl
    have same := Option.some.inj (left.symm.trans right)
    exact Nat.noConfusion (congrArg Receipt.declaration same)
  obtain ⟨ordinary,fo⟩ := (ordinarySourceCheck_iff machine.language).mp (by decide_cbv)
  let st := physicalStore ExecutableControls.start
  let out : Store Nat := {st with label := Function.update st.label 2 (wire (offered 0).result)}
  have possible := physical_outputs machine ordinary fo Engine.RelationEnv.empty (directory machine)
    ExecutableControls.start 2 input (offered 0) ExecutableControls.declared ExecutableControls.input
    apart (mem 0) [] (fun _ empty => nomatch empty) out
  obtain ⟨k',fire⟩ := possible.mpr rfl
  let dest := Interchange.state () k' out
  refine ⟨i,j,dest,different,left,right,?_⟩
  intro allowed
  exact ⟨(selected_iff ds allowed can left from_ dest).trans (and_iff_left fire),
    (selected_iff ds allowed can right from_ dest).trans (and_iff_left fire)⟩

#print axioms distinct_selections
end Mettapedia.GSLT.Compilation.EvaluationWirePaths.CodeReflection.Controls
