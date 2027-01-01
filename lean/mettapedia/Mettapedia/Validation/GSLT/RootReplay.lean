module

public import Mettapedia.GSLT.Compilation.PrivateCalls.Source.ScopedPremises
public import Mettapedia.Tools.Formats.GSLT.ScopedEvaluationWire
public import Mettapedia.OSLF.MeTTaIL.CanonicalBags

/-! # Replay of a scoped root receipt

The receipt selects an authored rule, its contextual captures, and the
ordered proofs of its step premises. A premise proof reopens in the same
binding context as its source. Replay recovers a reference witness and
checks the captures, the source step, and the returned term.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.RootReplay

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Mettapedia.GSLT
open LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration (sourceHeight)
open LanguageDef.WellSorted (HasType FreeTypeContext checkHasType checkHasType_sound)
open Mettapedia.GSLT.Compilation.PrivateCalls.Source
open ScopedRootRules (captureOperands lower)
open Mettapedia.Tools.Formats.GSLT
open ScopedEvaluationWire (wire wireList)

structure Checked (language : LanguageDef.Source) (env : Engine.RelationEnv)
    (subject : Pattern) (sort : TypeExpr) (free : FreeTypeContext := .empty)
    (bound : List TypeExpr := []) where
  target : Pattern
  witness : Witness
  inputTyped : HasType language free bound subject.eraseBinderMetadata sort
  outputTyped : HasType language free bound target.eraseBinderMetadata sort
  step : StepValid env language subject witness target

private def openPort : Nat → Pattern → Except String Pattern
  | 0, proof => pure proof
  | n+1, .apply "PcBinder" [body] => openPort n body
  | _+1, _ => throw "a premise proof is missing its scope"

private def readPremises (language : LanguageDef.Source) (env : Engine.RelationEnv) (sites : Pattern) (bound : List TypeExpr)
    (replay : List TypeExpr → TypeExpr → Pattern → Pattern → Except String (Pattern × Witness)) :
    List Premise → List ScopedPremises.Call → List Pattern → Bindings → Except String (List Witness)
  | [], [], [], _ => pure []
  | premise :: more, .step call :: calls, .apply "PcPremise" [port] :: ports, bindings => do
    let some (input, output) := stepEndpoints premise | throw "expected a step premise"
    let depth := stepDepth sites premise
    unless call.context.length == depth do throw "the premise has the wrong scope"
    let some subject := applyBindingsMoved? sites bindings depth input
      | throw "the premise input does not fit its context"
    let proof ← openPort depth port
    let (result, witness) ← replay (call.context ++ bound) call.sort subject proof
    for matched in matchPattern output result do
      if let some extended := mergeBindings bindings matched then
        if let .ok rest := readPremises language env sites bound replay more calls ports extended then
          return .premiseStep witness result matched extended :: rest
    throw "the ordered premise replies do not match the source rule"
  | .relationQuery relation arguments :: more, .member _ :: calls,
      .apply "PcRelation" fields :: ports, bindings
  | .relationQuery relation arguments :: more, .relation _ :: calls,
      .apply "PcRelation" fields :: ports, bindings => do
    let tuple ← fields.mapM (ScopedEvaluationWire.term language ·)
    let request := arguments.map (applyBindings bindings)
    let tuples := Engine.builtinRelationTuples language relation request ++ env.tuples relation request
    unless tuple ∈ tuples do throw "the declared relation has no such tuple"
    for extension in Engine.matchRelationArgs bindings arguments tuple do
      if let some extended := mergeBindings bindings extension then
        if let .ok rest := readPremises language env sites bound replay more calls ports extended then
          return .base extended :: rest
    throw "the relation reply does not match the source rule"
  | _, _, _, _ => throw "the receipt has the wrong premise ports"

private def readReceipt (language : LanguageDef.Source) (env : Engine.RelationEnv) (free : FreeTypeContext)
    (relations : List LogicRelationDecl) :
    Nat → (bound : List TypeExpr) → (sort : TypeExpr) → (subject receipt : Pattern) →
      Except String (Checked language env subject sort free bound)
  | 0, _, _, _, _ => throw "invalid receipt structure"
  | depth+1, bound, sort, subject, receipt => do
    let (ordinal, fields) ← ScopedEvaluationWire.readProof receipt
    let some source := language.rewrites[ordinal]? | throw "the receipt names a missing rule"
    let plan ← ScopedPremises.compile language source false relations
    unless plan.origin.sort == sort do throw "the rule has the wrong result sort"
    if inputTyped : checkHasType language free bound subject.eraseBinderMetadata sort = true then
      let captures := fields.take plan.origin.captures.length
      let ports := fields.drop plan.origin.captures.length
      for candidate in matchRule source subject do
        if let .ok expected := captureOperands language source plan.origin.captures candidate free bound >>= wireList then
          if captures == expected then
            let replay := fun context type input proof => do
              let child ← readReceipt language env free relations depth context type input proof
              return (child.target, child.witness)
            if let .ok premises := readPremises language env (captureSites source) bound replay
                source.premises plan.calls ports candidate then
              let witness := .rule ordinal candidate premises
              match checked : checkStep env language subject witness with
              | some target =>
                if outputTyped : checkHasType language free bound target.eraseBinderMetadata sort = true then
                  return ⟨target, witness, checkHasType_sound inputTyped, checkHasType_sound outputTyped,
                    (checkStep_eq_some_iff env language witness).mp checked⟩
              | none => pure ()
      throw "the receipt does not justify a source step"
    else throw "the subject has the wrong sort"

private def wireCarriers : Pattern → Pattern
  | .apply "set" elements => .collection .hashSet (elements.attach.map fun x => wireCarriers x.val) none
  | .apply head fields => .apply head (fields.attach.map fun x => wireCarriers x.val)
  | term => term
termination_by pattern => sizeOf pattern
decreasing_by
  all_goals
    have small := List.sizeOf_lt_of_mem x.property
    simp_wf
    omega

@[no_expose] def check (language : LanguageDef.Source) (env : Engine.RelationEnv) (sort : TypeExpr)
    (subject value receipt : Pattern) (free : FreeTypeContext := .empty)
    (relations : List LogicRelationDecl := []) :
    Except String (Checked language env subject sort free) := do
  let step ← readReceipt language env free relations (sourceHeight receipt + 1) [] sort subject receipt
  let output ← lower language .object free [] sort [] step.target
  let expected ← wire output.term
  unless CanonicalBags.canon (wireCarriers value) == CanonicalBags.canon (wireCarriers expected) do
    throw "the result differs from the checked reduct"
  return step

theorem checked_step {language : LanguageDef.Source} {env : Engine.RelationEnv} {subject : Pattern}
    {sort : TypeExpr} {free : FreeTypeContext} (receipt : Checked language env subject sort free) :
    Step env language subject receipt.target :=
  ⟨receipt.witness,receipt.step⟩

theorem checked_reference {language : LanguageDef.Source} {env : Engine.RelationEnv} {subject : Pattern}
    {sort : TypeExpr} {free : FreeTypeContext} (receipt : Checked language env subject sort free) :
    checkStep env language subject receipt.witness = some receipt.target :=
  (checkStep_eq_some_iff env language receipt.witness).mpr receipt.step

end Mettapedia.Validation.GSLT.RootReplay
