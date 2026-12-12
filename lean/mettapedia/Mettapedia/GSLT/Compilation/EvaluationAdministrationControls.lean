module

public import Mettapedia.GSLT.Compilation.EvaluationContractionSelection
public meta import Mettapedia.GSLT.Compilation.EvaluationContractionSelection
public import Mettapedia.GSLT.Control.AuthoredEvaluationExamples
public meta import Mettapedia.GSLT.Control.AuthoredEvaluationExamples
public import Mettapedia.GSLT.Compilation.ModuleMoveQuery
public meta import Mettapedia.GSLT.Compilation.ModuleMoveQuery
public import Mettapedia.GSLT.Core.PrefixVerdicts
public meta import Mettapedia.GSLT.Core.PrefixVerdicts

/-! # Right-to-left descent and the boundary of a raw return

The emitted right-to-left program descends first to argument one; its
left-to-right counterpart descends to argument zero. Its resume schema
accepts a typed, externally supplied return of a nonvalue. A semantic
return also requires a value witness.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.Administration.Controls
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.Control.AuthoredEvaluation
open Examples

private def rtl := "(evaluation (values \"Lam\" \"Ok\") (strict \"App\" 1 0))"
private def lhs := node "Ok"
private def rhs := Pattern.apply "App" [lhs,lhs]
private def subject := Pattern.apply "App" [lhs,rhs]

private def checkOrder (strategy : String) : Option (Bool × Bool × List Bool × List PrefixVerdicts.Verdict) := do
  let m ← (deriveModule [] CallByValue.module strategy).toOption
  let c ← (emit m).toOption
  let entry ← (ModuleProgram.read [] c.module_).toOption
  let out ← (entry.compileAt (.base c.sort) []).toOption
  let n := c.layout
  let outer := node (n.halt "Term")
  let init := load n "Term" subject
  let leftFirst := Pattern.apply (n.eval "Term") [lhs,packFrame n "App" 0 [rhs] outer]
  let rightFirst := Pattern.apply (n.eval "Term") [rhs,packFrame n "App" 0 [lhs] outer]
  let fake := Pattern.apply (n.ret "Term") [rhs,packFrame n "App" 0 [lhs] outer]
  let resumed := Pattern.apply (n.eval "Term") [lhs,packFrame n "App" 1 [rhs] outer]
  let lam := Pattern.apply "Lam" [.lambda none (.bvar 0)]
  let inputLam := load n "Term" lam
  let returnLam := Pattern.apply (n.ret "Term") [lam,outer]
  let otherLam := Pattern.apply (n.ret "Term") [.apply "Lam" [.lambda none lhs],outer]
  let l := entry.language.eraseBinderMetadata
  let typed := LanguageDef.WellSorted.checkOpenPatternWellSorted l
    LanguageDef.WellSorted.FreeTypeContext.empty [] (.base c.sort)
  guard ([init,leftFirst,rightFirst,fake,resumed,inputLam,returnLam,otherLam].all typed && !m.spec.declaration.isValue rhs)
  let focus := ControlShape.first (n.eval "Term") "App"
  let resume_ := ControlShape.second (n.ret "Term") (n.frame "App" 0)
  let val_ := ControlShape.first (n.eval "Term") "Lam"
  guard ((focus.select? l).map RewriteRule.name == some (n.stem ++ "Focus_App"))
  guard ((resume_.select? l).map RewriteRule.name == some (n.stem ++ "Resume_App_0"))
  guard ((val_.select? l).map RewriteRule.name == some (n.stem ++ "Value_Lam"))
  let focusRow ← focus.select? l
  guard ((focus.select? {l with rewrites := l.rewrites ++ [focusRow]}).isNone)
  let raw := rawRows c
  let sameArity := raw.length == l.rewrites.length
  let checked := sameArity && (List.range raw.length).all (fun i =>
    (rereadAt? c entry i).isSome || ((raw[i]?.bind (fun a =>
        l.rewrites[i]?.map (readsArrowPair n "Term" "Lam" a))).getD false))
  let src : OperandView 2 := .whole (n.eval "Term") "App"
  let focusAt : Fin 2 → OperandView 2 := fun i => .focused (n.eval "Term") (n.frame "App" 0) i
  let retAt : Fin 2 → OperandView 2 := fun i => .focused (n.ret "Term") (n.frame "App" 0) i
  let nextAt : Fin 2 → OperandView 2 := fun i => .focused (n.eval "Term") (n.frame "App" 1) i
  let labels := [selectsLayout l (n.stem ++ "Focus_App") src (focusAt 0),
    selectsLayout l (n.stem ++ "Focus_App") src (focusAt 1),
    selectsLayout l (n.stem ++ "Resume_App_0") (retAt 0) (nextAt 1),
    selectsLayout l (n.stem ++ "Resume_App_0") (retAt 1) (nextAt 0)]
  let ask := fun s t => out.askMove RelationEnv.empty [] s t 30
  return (readerPreserves c entry,checked,labels,
    [ask init leftFirst,ask init rightFirst,ask fake resumed,ask inputLam returnLam,ask inputLam otherLam])

-- Elaboration changes the lambda rule. Its checked arrow interpretation
-- and the six literal readings account for every rule in both tables.
#guard checkOrder cbv == some (false,true,[true,false,true,false],[.yes,.no,.yes,.yes,.no])
#guard checkOrder rtl == some (false,true,[false,true,false,true],[.no,.yes,.yes,.yes,.no])

private def nondeterministic : Option (Bool × Bool × List PrefixVerdicts.Verdict) := do
  let m ← (deriveModule [] FairAlternatives.module "(evaluation (values \"Answer\"))").toOption
  let c ← (emit m).toOption
  let entry ← (ModuleProgram.read [] c.module_).toOption
  let out ← (entry.compileAt (.base c.sort) []).toOption
  let n := c.layout
  let source := m.language
  let target := entry.language.eraseBinderMetadata
  let changed := {target with rewrites := target.rewrites.filter (·.name != n.stem ++ "Contract_2_Goal")}
  let current := Pattern.apply (n.reduce "Goal") [node "Start",node (n.halt "Goal")]
  let reduct := fun head => Pattern.apply (n.eval "Goal") [node head,node (n.halt "Goal")]
  let asks := fun h => out.askMove RelationEnv.empty [] current (reduct h) 30
  return (contractionTable n source target "Goal" "Start",contractionTable n source changed "Goal" "Start",
    [asks "Spin",asks "Answer",asks "Start"])

-- Dropping the second clause which returns Answer changes the ordered
-- table even though membership queries still have the same possible values.
#guard nondeterministic == some (true,false,[.yes,.yes,.no])

#print axioms step_contract_iff
#print axioms step_layout_iff
#print axioms step_focus_iff
#print axioms step_advance_iff
#print axioms step_finish_iff
#print axioms step_arrow_iff
#print axioms ControlShape.step_iff
#print axioms arrow_pair_agrees
#print axioms typed_arrow_argument
#print axioms focus_inspection
#print axioms advance_resumption
#print axioms finish_resumption
#print axioms contraction_fires_iff
#print axioms emitted_contraction
#print axioms Fires.reread_step

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.Administration.Controls
