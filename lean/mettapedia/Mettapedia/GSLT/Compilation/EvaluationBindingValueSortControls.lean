module

public import Mettapedia.GSLT.Compilation.EvaluationBindingReturnSorts
public import Mettapedia.GSLT.Control.EvaluationObservationControls
public meta import Mettapedia.GSLT.Compilation.EvaluationBindingReturnSorts
public meta import Mettapedia.GSLT.Compilation.EvaluationMachineLowering
public meta import Mettapedia.GSLT.Control.EvaluationObservationControls
public meta import Mettapedia.GSLT.Control.ReferenceEvaluationMachine
-- decide_cbv evaluates the generated layout and register names (String.startsWith, Nat.repr and helpers are not exposed upstream)
import all Init.Data.ByteArray.Lex
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Order.Factories
import all Init.Data.Repr
import all Init.Data.String.Defs
import all Init.Data.String.Pattern.String
import all Init.Data.String.TakeDrop
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Slice

/-! # Body sort, binder domain, and continuation in the actual value row -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.ValueSorts.Controls
open Mettapedia.OSLF.MeTTaIL
open Syntax CoreReduction
open Control.AuthoredEvaluation (Spec deriveModule)
open LanguageDef.ModuleSource
open LanguageDef.EquationSortInference
open LanguageDef.SchemaSortInference (pairOccurrences)
open LanguageDef.WellSorted
open SourceInventory
open ValueDeclaration (row)

protected def domain := TypeExpr.base "Name"
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.ValueSorts.Controls (domain)
protected def codomain := TypeExpr.base "Body"
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.ValueSorts.Controls (codomain)
protected def parameter := TermParam.abstractionNamed (some "bound") "contents" (.arrow domain codomain)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.ValueSorts.Controls (parameter)
protected def closureCtor := constructorRow "Close" "Expr" [parameter]
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.ValueSorts.Controls (closureCtor)
protected def grammar : LanguageDef.Source :=
  { name := "BindingValueExample", types := ["Name","Body","Expr"].map TypeDecl.plain,
    terms := [closureCtor,constructorRow "operand0" "Name" [],constructorRow "continuation" "Expr" []], equations := [], rewrites := [] }
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.ValueSorts.Controls (grammar)
protected def strategy : Spec := ⟨["Close"],[]⟩
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.ValueSorts.Controls (strategy)
protected def sig := rowPresentation grammar strategy
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.ValueSorts.Controls (sig)
protected def n := layout grammar
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.ValueSorts.Controls (n)
protected def x := register n.forbidden 1 (argName 0)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.ValueSorts.Controls (x)
protected def k := register n.forbidden 1 "continuation"
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.ValueSorts.Controls (k)
protected def name := n.stem ++ "Value_Close"
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.ValueSorts.Controls (name)

private theorem checked : grammar.validate = [] := by decide_cbv

/-- All three roles have different sorts. Both generated register spellings
also need changing because the author used their preferred names as atoms. -/
theorem distinct_roles :
    x ≠ k ∧ x ≠ "operand0" ∧ k ≠ "continuation" ∧
    domain ≠ codomain ∧ codomain ≠ .base (n.kont "Expr") ∧ domain ≠ .base (n.kont "Expr") := by decide_cbv

theorem incoming_positions :
    pairOccurrences sig (emittedInput n "Expr" "Close").left (emittedInput n "Expr" "Close").right (.base n.state) =
      [⟨x,[domain],codomain⟩,⟨k,[],.base (n.kont "Expr")⟩,⟨x,[domain],codomain⟩,⟨k,[],.base (n.kont "Expr")⟩] := by
  let guest : closureCtor ∈ grammar.terms := List.mem_cons_self
  exact congrArg₂ List.append
    (side_locations strategy checked (target := sig) rfl guest (p := parameter) rfl (dom := domain) (cod := codomain) rfl
      (h := n.eval "Expr") List.mem_cons_self x k)
    (side_locations strategy checked (target := sig) rfl guest (p := parameter) rfl (dom := domain) (cod := codomain) rfl
      (h := n.ret "Expr") (List.mem_cons_of_mem _ List.mem_cons_self) x k)

theorem inferred_heterogeneous :
    inferRuleSort sig [] (emittedInput n "Expr" "Close") = .ok (sortedValue n "Expr" "Close" codomain) :=
  infer_emitted strategy checked (target := sig) rfl (g := closureCtor) List.mem_cons_self (p := parameter) rfl (dom := domain) rfl []

/-- A declaration claiming that the continuation is a Name is rejected with
both the supplied and expected sort, even though Name is a declared sort. -/
theorem wrong_continuation :
    inferRuleSort sig [] (input name (n.eval "Expr") (n.ret "Expr") "Close" x k domain) =
      .error (.ruleSort name (.illSorted k domain (.base (n.kont "Expr")))) := by
  have law := infer_input strategy checked (target := sig) rfl (g := closureCtor) List.mem_cons_self
    (p := parameter) rfl (dom := domain) (cod := codomain) rfl distinct_roles.1 name domain []
  change inferRuleSort sig [] _ = (if domain = TypeExpr.base (n.kont "Expr") then _ else _) at law
  have bad : domain ≠ .base ((layout grammar).kont "Expr") := by decide_cbv
  simpa only [closureCtor,constructorRow,n,bad,ite_false] using law

protected def noDemand : Spec := ⟨[],[]⟩
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.ValueSorts.Controls (noDemand)
protected def demandBinder : Spec := ⟨[],[⟨"Close",[0]⟩]⟩
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.ValueSorts.Controls (demandBinder)

theorem binder_cannot_be_demanded : ¬ BaseSlotsFor grammar demandBinder := by
  intro base
  have none := order_empty base (g := closureCtor) List.mem_cons_self (p := parameter) rfl rfl
  change [0] = [] at none
  cases none

theorem demanding_binder_refused : emitFor grammar demandBinder false = .error (.focusSlot "Close" 0) := by rfl

/-- Read the emitted control for an unmarked binding constructor. The
positive result checks both its target head and the inferred body sort. -/
def readyProbe : Option (String × String × List (String × TypeExpr) × Bool × Bool) := do
  let c ← (emitFor grammar noDemand false).toOption
  let repr ← (withEntry [] c.module_ CheckedViews.rows).toOption
  let src ← repr.rewrites.find? fun r => r.name == Exit.ready.label n "Close"
  let inferred ← (inferRuleSort repr [] src).toOption
  let ctx ← (LanguageDef.SchemaSortInference.inferRuleTypeContext (canonicalGrammar repr) [] inferred).toOption
  let .apply head _ := src.right | none
  return (src.name,head,ctx,src == emittedFor .ready n "Expr" "Close",inferred == sortedFor .ready n "Expr" "Close" codomain)

#guard readyProbe == some ("CekReady_Close","CekReduce_Expr",[(k,.base (n.kont "Expr")),(x,codomain)],true,true)

/-- Audit the production Lambda source through public strategy derivation,
emission, represented row lookup and the second canonical sort pass. -/
def authoredLambda : Option (List (String × TypeExpr) × List (String × TypeExpr) × Bool × Bool) := do
  let m ← (deriveModule [] Control.AuthoredEvaluation.Examples.CallByValue.module Control.AuthoredEvaluation.Examples.cbn).toOption
  let c ← (emit m).toOption
  let represented ← (withEntry [] c.module_ CheckedViews.rows).toOption
  let source ← represented.rewrites.find? fun r => r.name == (layout m.language).stem ++ "Value_Lam"
  let inferred ← (inferRuleSort represented [] source).toOption
  let again ← (LanguageDef.SchemaSortInference.inferRuleTypeContext (canonicalGrammar represented) [] inferred).toOption
  return (source.typeContext,inferred.typeContext,again == inferred.typeContext,
    source == emittedInput (layout m.language) "Term" "Lam" && inferred == sortedValue (layout m.language) "Term" "Lam" (.base "Term"))

#guard authoredLambda == some ([("continuation",.base "CekKont_Term")],[("continuation",.base "CekKont_Term"),("operand0",.base "Term")],true,true)

#print axioms inferred_heterogeneous
#print axioms wrong_continuation
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.ValueSorts.Controls
