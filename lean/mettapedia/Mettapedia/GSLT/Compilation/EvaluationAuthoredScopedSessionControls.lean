module

public import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedSession
public import Mettapedia.GSLT.Compilation.EvaluationTextualScopedUse
public meta import Mettapedia.GSLT.Compilation.EvaluationTextualScopedUse
public meta import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedMachine
public meta import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedSession

/-! # Two strategies choose different physical ports of the same stored pair -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule.SessionControls
open Mettapedia.OSLF.MeTTaIL
open Syntax LanguageDef.ModuleSource
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication RuleDomains
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open scoped LanguageDef.ModuleSource.Commands
local instance : DecidableEq Tree := Interchange.Ground.structuralEq
#module_file "../../../../../metta/gslt/examples/evaluation/ConstructedPairs.module"
open DeclaredRewriteRuleControls (start)
open EvaluationAuthoredScopedRule.Controls (compoundValue)

private def lib : ModuleProgram.Library := [("ConstructedUse.module",TextControls.ConstructedUse.module)]
private def pair (a b : Pattern) := Pattern.apply "Pair" [a,b]
private def src := pair start start
private def sort := TypeExpr.base "Proc"
private def strategy (right : Bool) :=
  if right then "(evaluation (values \"Nu\" \"Result\") (strict \"Pair\" 1 0))"
  else "(evaluation (values \"Nu\" \"Result\") (strict \"Pair\" 0 1))"

private def checks (right : Bool) : Option (List Nat × List Bool) := do
  let p ← (compile lib ConstructedPairs.module (strategy right)).toOption
  let w ← p.load? [(sort,src),(sort,src)]
  let path := if right then [1] else [0]
  let first := if right then pair start compoundValue else pair compoundValue start
  let [(hit,z)] := w.advance 0 (fun _ => true) | none
  let [(again,v)] := z.advance 0 (fun _ => true) | none
  let writes := hit.event.writePort
  let exactGrant : Write Nat → Bool := fun
    | .put (o,q) _ => o == 0 && q == writes
    | _ => false
  let broadRoot : Write Nat → Bool := fun
    | .put (_,q) _ => q.isEmpty
    | _ => false
  let original := w.store.label 1
  let base ← WorldObjects.object? (effective p.machine.language) sort first
  return (writes,[p.rows.length == 1,select p.machine src == .redex path start,hit.ordinal == 0,
    hit.event.answer == first,!writes.isEmpty,hit.event.writePort.isPrefixOf hit.event.readPort,hit.event.readPort != writes,
    z.objects == [(sort,first),(sort,src)],z.knowledge.length == 2,decide (z.store.label 0 = WorldObjects.tree w.table base),
    decide (z.store.label 1 = original),again.event.writePort != writes,again.event.answer == pair compoundValue compoundValue,
    v.knowledge.length == 4,(v.offers 0 (fun _ => true)).isEmpty,(w.offers 0 exactGrant).length == 1,
    (w.offers 0 broadRoot).isEmpty,(w.offers 8 (fun _ => true)).isEmpty])

#guard checks false == some ([1,1],List.replicate 18 true)
#guard checks true == some ([1,2,1],List.replicate 18 true)
end Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule.SessionControls
