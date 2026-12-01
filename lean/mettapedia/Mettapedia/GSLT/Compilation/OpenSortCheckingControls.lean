import Mettapedia.GSLT.Compilation.SortCheckingPolicies
import Mettapedia.GSLT.Corpus.Rho
import Mettapedia.GSLT.Compilation.CertifiedCallChecking

/-! # Open sort checking on the authored ρ grammar

An index below a local input binder and an index outside it can designate
the same ambient slot. The two occurrences must agree even if their raw
de Bruijn numbers differ.
-/

namespace Mettapedia.GSLT.Compilation.OpenSortChecking.Controls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.Corpus (rho)
open LanguageDef.WellSorted (FreeTypeContext)
open SortCheckingPolicies

private def proc : TypeExpr := .base "Proc"
private def channel : TypeExpr := .base "Name"
private def zero : Pattern := .apply "PZero" []
private def quoteZero : Pattern := .apply "NQuote" [zero]
private def dropOn (n : Pattern) : Pattern := .apply "PDrop" [n]
private def input (body : Pattern) : Pattern := .apply "PInput" [quoteZero, .lambda none body]
private def par (first second : Pattern) : Pattern := .collection .hashBag [first,second] none

theorem bag_under_binder :
    directAnswer? .checkOpen rho FreeTypeContext.empty []
      (par (dropOn (.bvar 0)) (input (dropOn (.bvar 1)))) proc = some true ∧
    directAnswer? .checkWhenScoped rho FreeTypeContext.empty []
      (par (dropOn (.bvar 0)) (input (dropOn (.bvar 1)))) proc = none := by decide_cbv

/-- In the second component the same ambient slot would have to be a
process and a channel. -/
theorem conflicting_outer_index :
    directAnswer? .checkOpen rho FreeTypeContext.empty []
      (par (dropOn (.bvar 0)) (input (.bvar 1))) proc = some false := by decide_cbv

theorem repeated_free_name :
    accepts rho [] (par (dropOn (.fvar "x")) (dropOn (.fvar "x"))) proc = true ∧
    accepts rho [] (par (dropOn (.fvar "x")) (.fvar "x")) proc = false := by decide_cbv

theorem sparse_index_witness :
    ((inferContext? rho [] (.bvar 4) channel).map fun env => (env.2.length,env.2[4]?)) =
      some (5,some channel) := by decide_cbv

/-- A free channel and an ambient process can be assigned independently. -/
theorem independent_keys :
    accepts rho [] (par (dropOn (.fvar "0")) (.bvar 0)) proc = true := by decide_cbv

/-- A client that knows x is a process must retain that binding. The
compiler's existential query is free to assign x the channel sort. -/
theorem preassigned_name :
    acceptsFrom [(.free "x",proc)] rho [] (dropOn (.fvar "x")) proc = false ∧
    accepts rho [] (dropOn (.fvar "x")) proc = true := by decide_cbv

/-- Schema-only syntax still goes to the general inference policy. -/
theorem nonobject_fallback :
    directAnswer? .checkOpen rho FreeTypeContext.empty [] (.subst (.bvar 0) zero) proc = none ∧
    directAnswer? .checkOpen rho FreeTypeContext.empty [] (.collection .hashBag [] (some "r")) proc = none := by decide_cbv

private def bagDecl (label : String) (element : TypeExpr) : GrammarRule :=
  { label, category := "Proc", params := [.simple "items" (.collection .hashBag element)], syntaxPattern := [] }

private def pairDecl : GrammarRule :=
  { label := "Pair", category := "Proc", params := [.simple "left" proc,.simple "right" proc], syntaxPattern := [] }

private def alternatives (bags : List GrammarRule) : LanguageDef :=
  { rho with terms := bags ++ [pairDecl], rewrites := [], equations := [] }

private def ambiguous : Pattern := .apply "Pair" [.collection .hashBag [.fvar "x"] none,.fvar "x"]

/-- The first declaration can turn the first argument into a bag of
channels. Its assignment conflicts with the second argument; the subsequent
bag-of-processes reading succeeds. Both grammars pass source validation. -/
theorem bare_bag_alternatives :
    let names := bagDecl "Channels" channel
    let procs := bagDecl "Processes" proc
    (alternatives [names,procs]).validate = [] ∧ (alternatives [names]).validate = [] ∧
    accepts (alternatives [names,procs]) [] ambiguous proc = true ∧
      accepts (alternatives [names]) [] ambiguous proc = false := by decide_cbv

/-- A proposed decoded call is validated against its actual encoded input;
a proposal for another binder context must defer to ordinary resolution. -/
theorem checked_call_boundary :
    let call : CertifiedCallChecking.SortCall := ⟨[],dropOn (.bvar 0),proc⟩
    let other : CertifiedCallChecking.SortCall := {call with bound := [proc]}
    let typed := Uniform.TypingClauses.typedRelation
    CertifiedCallChecking.openChecker rho (fun _ => some call) typed call.input (.sym 0) = some true ∧
      CertifiedCallChecking.openChecker rho (fun _ => some call) typed other.input (.sym 0) = none ∧
      CertifiedCallChecking.openChecker rho (fun _ => some other) typed other.input (.sym 0) = some false := by decide_cbv

/-- A failed grammar alternative must not poison the assignment for
a later alternative. -/
theorem backtrack_over_grammar_choices :
    let x := Key.free "x"
    let q := Constraint.both (.either (.hasSort x channel) (.hasSort x proc)) (.hasSort x proc)
    q.solve [] = [[(x,proc)]] := by decide

end Mettapedia.GSLT.Compilation.OpenSortChecking.Controls
