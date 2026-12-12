module

public import Mettapedia.GSLT.Compilation.EvaluationAddressedClausesControls
public import Mettapedia.GSLT.Compilation.EvaluationPremiseDescent

import all Mettapedia.GSLT.Compilation.EvaluationAddressedClausesControls
import all Mettapedia.GSLT.Compilation.EvaluationPremiseDescent
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-! # Ordered child proofs at the public addressed machine -/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAddressedClauses.PremiseControls
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open scoped LanguageDef.ModuleSource.Commands
#module_file "../../../../../metta/gslt/examples/evaluation/BranchingPremises.module"

#module_file "../../../../../metta/gslt/examples/evaluation/NonDescendingRequest.module"

private def refused := do
  let entry ← (ModuleProgram.read [] NonDescendingRequest.module).toOption
  return admissionIssues (EvaluationAuthoredScopedRule.effective entry.language)
#guard refused == some [.refused 0 (.base "Term") .premises]

private def atom (head : String) := Pattern.apply head []
private def wrap (s : Pattern) := Pattern.apply "Wrap" [s]
private def result (s : Pattern) := Pattern.apply "Result" [s]
private def launch (s : Pattern) := Pattern.apply "Run" [s]

mutual
private def rules : Witness → List Nat
  | .rule i _ ps => i :: children ps
  | .premiseStep w .. => rules w
  | .forAll ps => children ps
  | .base _ => []
private def children : List Witness → List Nat
  | [] => []
  | w :: ws => rules w ++ children ws
end

private def check : Option (List Bool) := do
  let p ← (compile [] BranchingPremises.module "(evaluation (values \"Leaf\" \"Result\"))").toOption
  let leaf := atom "Leaf"
  let ok := atom "Ok"
  let other := atom "Other"
  let a := launch (wrap (wrap leaf))
  let b := Pattern.apply "Both" [leaf,leaf]
  let w ← p.load? [(.base "Term",a),(.base "Term",b),(.base "Term",leaf),(.base "Term",launch other)]
  let allow := fun _ => true
  let first := w.offers 0 allow
  let next := w.offers 1 allow
  let word := [result (wrap (wrap ok)),result (wrap (wrap ok)),result (wrap (wrap other))]
  return [first.map (·.answer) == word, first.filterMap (fun h => h.derivation.map rules) == [[4,3,3,0],[4,3,3,1],[4,3,3,2]],
    next.filterMap (fun h => h.derivation.map rules) == [[5,0,0],[5,0,1],[5,1,0],[5,1,1],[5,2,2]],
    w.ask 0 allow .all 2 == ⟨word,.exhausted⟩, w.ask 0 allow (.take 2) 2 == ⟨word.take 2,.satisfied⟩,
    w.ask 0 allow .all 1 == ⟨[],.pending⟩, (w.offers 0 (fun _ => false)).isEmpty,
    (w.offers 2 allow).isEmpty, w.ask 2 allow .all 1 == ⟨[leaf],.exhausted⟩,
    w.ask 3 allow .all 1 == ⟨[],.exhausted⟩]
#guard check == some (List.replicate 10 true)

end Mettapedia.GSLT.Compilation.EvaluationAddressedClauses.PremiseControls

end
