module

import Mettapedia.GSLT.Compilation.EvaluationGuardedOrderedGuard
import Mettapedia.GSLT.Compilation.EvaluationGuardedRootEmission

/-! # Ordered root occurrences and a named continuation -/

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ClosedPremises.Reference.OrderControls
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open EvaluationStructuralValues (NativeTable.layout)
open Installation (childReceipt emitHit guardRow)
open Correctness.PresentedCalls (explore code unchanged)

private def x := Pattern.apply "X" []
private def y := Pattern.apply "Y" []
private def k := Pattern.lambda (some "ret") (.bvar 0)
private def pair (s t : Pattern) := Pattern.apply "Pair" [s,t]
private def start (t : Pattern) := Pattern.apply "Stage" [pair x t,k]
private def leaf (name : String) (t : Pattern) : RewriteRule := ⟨name,[],[],t,y,none⟩
private def twice : RewriteRule :=
  ⟨"Twice",[],[.congruence (.fvar "x") (.fvar "y"),.congruence (.fvar "x") (.fvar "y")],
    pair (.fvar "x") (.fvar "x"),.fvar "y",none⟩
private def branching := LanguageDef.Source.ofRows "Closed" [] [] []
  ([leaf "A" x,leaf "B" x,leaf "C" y] ++ (arm? twice).toList.map (emitHit "Stage" "Obj"))

private def receipt (e : Witness × Pattern) :=
  ((childReceipt e).1.map (fun w => match w with | .rule i _ _ => some i | _ => none), e.2)

/-- The children choose independently even when the second reply is
constrained by the first. Distinct inputs that both reduce to the same
value still cannot match the repeated input. -/
private theorem occurrences :
    (menu .empty branching (start x)).map receipt =
      [[0,0],[0,1],[1,0],[1,1]].map (fun ws =>
        (ws.map some, Pattern.apply (NativeTable.layout.eval "Obj") [y,k])) ∧
    menu .empty branching (start y) = [] := by
  decide +kernel

private def row := guardRow "Stage" "Obj" "Pair" ["Obj","Obj"]
private def guarded := LanguageDef.Source.ofRows "Guard" [] [] [] [row]
private def echo : Engine.RelationEnv := ⟨fun _ args => [args]⟩

private theorem guard_word (env : Engine.RelationEnv) (enabled : Bool)
    (tuples : env.tuples (Wire.relationName "Obj") [pair x y] = if enabled then [[pair x y]] else []) :
    (menu env guarded (start y)).map childReceipt =
      if enabled then [([],.apply (NativeTable.layout.ret "Obj") [pair x y,k])] else [] := by
  change (explore (code env guarded) unchanged [] (2+1) (start y)).map childReceipt = _
  rw [explore_select env guarded 2 (start y) (fun _ => true) (fun _ _ _ => rfl)]
  change ([(row,0)].flatMap (fun e => scopedRow (readAt env guarded 2) (start y) e.2 e.1)).map childReceipt = _
  rw [List.flatMap_singleton]
  exact (congrArg (List.map childReceipt)
    (ordered_guard env guarded "Stage" "Obj" "Pair" ["Obj","Obj"] [x,y] k 2 0 enabled tuples)).trans
    (guard_answers env guarded (stepsAt env guarded 2) "Stage" "Obj" "Pair" ["Obj","Obj"] [x,y] rfl k 0 enabled tuples)

/-- A successful guard keeps the actual continuation and contributes
one return. Absence of the tuple leaves the same state blocked. -/
private theorem guards :
    (menu echo guarded (start y)).map childReceipt =
      [([],.apply (NativeTable.layout.ret "Obj") [pair x y,k])] ∧
    menu .empty guarded (start y) = [] :=
  ⟨guard_word echo true rfl, List.map_eq_nil_iff.mp (guard_word .empty false rfl)⟩

#print axioms occurrences
#print axioms guards

end Mettapedia.GSLT.Compilation.ClosedPremises.Reference.OrderControls
