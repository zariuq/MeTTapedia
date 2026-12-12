module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.EtaBindingReader
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.EtaBindingReader
public import Mettapedia.GSLT.Compilation.EvaluationBindingSourceReadControls
public meta import Mettapedia.GSLT.Compilation.EvaluationBindingSourceReadControls

/-! # Public reader boundaries for moved and unchanged occurrence declarations

The short unary binder changes the address on both sides. A full entered
binder and a continuation sibling keep their original addresses. An explicit
empty dependency list and inference from the anonymous binder accept
different bodies, even when both pass the public row installer.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.EtaControls
open Mettapedia.OSLF.MeTTaIL
open Syntax CoreReduction RuleBinding
open LanguageDef.ModuleSource EtaOccurrenceAddresses
open DeclaredRewriteRuleControls (body)

private def exchangeMachine := Control.AuthoredEvaluation.deriveModule []
  DeclaredRewriteRuleControls.PermutingRule.module "(evaluation (values \"Result\" \"Nu\"))"

private def shortRule : RewriteRule :=
  let short := Pattern.apply "Nu" [.fvar "p"]
  let spec : RuleBindingSpec := ⟨[("p",[])],[⟨"p",.left,[0,0],[]⟩,⟨"p",.right,[0,0],[]⟩]⟩
  RewriteRule.mk "Short" [("p",.base "Proc")] [] (.apply "Start" [short]) (.apply "Result" [short]) (some spec)

private def moved : Option (List Bool) := do
  let m ← exchangeMachine.toOption
  let l := {m.language.eraseBinderMetadata with «rewrites» := [shortRule]}
  let c ← (emitFor l m.spec false).toOption
  let n := c.layout
  let k := n.wrapperName shortRule
  let w := contractionRule n shortRule 0 "Proc" k
  let spec ← w.bindings
  let repr ← (withEntry [] c.module_ CheckedViews.rows).toOption
  let observed ← repr.rewrites.find? (·.name == w.name)
  let transported ← relocateSpec? repr w spec
  let read := CheckedBindingRead.rewrite [] (canonicalGrammar repr)
  let explicit ← (read {observed with bindings := some transported}).toOption
  let inferred ← (read {observed with bindings := none}).toOption
  let fwd := fun side p => (forward? repr w side p).map (fun pair => pair.2.occurrence.path)
  let back := fun side p => (backward? repr w side p).map (fun pair => pair.1.occurrence.path)
  let inserted := [0,0,0,0]
  let original := [0,0,0]
  let atTerm := fun name payload => Pattern.apply name [.apply "Nu" [.lambda none payload]]
  let subject := fun payload => Pattern.apply (n.reduce "Proc") [atTerm "Start" payload,.bvar 5]
  let result := fun payload => Pattern.apply (n.eval "Proc") [atTerm "Result" payload,.bvar 5]
  let outputs := fun r input => (ReferenceStep.matchRule r input).filterMap (ReferenceStep.ruleReduct? r)
  let usesOuter := Pattern.apply "Out" [.bvar 0,.bvar 0]
  let independent := body 0 1
  return [admittedFor w spec,!admittedFor observed spec,admittedFor observed transported,
    fwd .left original == some inserted,fwd .right original == some inserted,
    back .left inserted == some original,back .right inserted == some original,
    fwd .left [1] == some [1],fwd .right [1] == some [1],
    observed == etaLongRule repr w,explicit.bindings == some transported,
    (namedTransport? repr w spec (canonicalGrammar repr) [] {observed with bindings := none}).isNone,
    outputs explicit (subject independent) == [result independent],
    outputs inferred (subject independent) == [result independent],
    outputs explicit (subject usesOuter) == [],outputs inferred (subject usesOuter) == [result usesOuter]]

#guard moved == some (List.replicate 16 true)

/-- The dependency on the old surrounding variable becomes index one,
since the slot adds a new innermost binder. A multi-binder unfolding adds
child edges without changing the enclosing de Bruijn levels. -/
private def binderCases : Option (List Bool) := do
  let m ← exchangeMachine.toOption
  let l := m.language
  let s := Pattern.lambda none (.apply "Nu" [.fvar "p"])
  let row : RewriteRule := {name := "Nested",typeContext := [("p",.base "Proc")],premises := [],left := s,right := s}
  let source : MetavariableOccurrence := ⟨"p",.right,[0,0],[.bvar 0]⟩
  let dest ← relocate? l row source
  let dbl := constructorRow "Double" "Proc" [.abstractionNamed none "f" (.arrow (.base "Name") (.arrow (.base "Name") (.base "Proc")))]
  let grammar := {l with terms := dbl :: l.terms}
  let twice := Pattern.apply "Double" [.multiLambda 2 ["a","b"] (.fvar "p")]
  let multi := {row with left := twice,right := twice}
  let old : MetavariableOccurrence := ⟨"p",.left,[0,0],[.bvar 1,.bvar 0]⟩
  let split ← relocate? grammar multi old
  let exchange ← l.rewrites.head?
  let decl ← exchange.bindings
  let fixed ← relocateSpec? l exchange decl
  return [dest.path == [0,0,0],dest.arguments == [.bvar 1],
    split.path == [0,0,0],split.arguments == old.arguments,fixed == decl,
    namedTransport? l exchange decl (canonicalGrammar l) [] {exchange with bindings := none} == some (some decl)]

#guard binderCases == some (List.replicate 6 true)
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.EtaControls
