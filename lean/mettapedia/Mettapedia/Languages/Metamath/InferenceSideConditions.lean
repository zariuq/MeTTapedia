module

public import Mettapedia.Languages.Metamath.InferenceSideConditions.RuleKernel

@[expose] public section

namespace Mettapedia.Languages.Metamath.InferenceSideConditions

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.InferenceChecker
open Mettapedia.Languages.Metamath.InferenceEncoding
open Mettapedia.Languages.Metamath.InferenceEncoding.Builder

/-! ## Concrete proof trees and mutation boundaries -/

protected def proofNode (rule : String) (arguments : List Pattern)
    (children : List RawProof := []) : RawProof :=
  .node { ruleId := rid rule, arguments } children
open Mettapedia.Languages.Metamath.InferenceSideConditions (proofNode)

local macro "side_core" : tactic =>
  `(tactic|
    simp [checkRaw, checkRawChildren, validatedSideDefinition,
      sideDefinition, sideCalculus, sideRules, appendNilRule, appendConsRule,
      lookupHereRule, lookupThereRule, substBodyNilRule, substBodyConstRule,
      substBodyVarRule, applySubstFormulaRule, varsNilRule, varsConstRule,
      varsVarRule, memberHereRule, memberThereRule, dvRelForwardRule,
      dvRelReverseRule, allWithNilRule, allWithConsRule, allPairsNilRule,
      allPairsConsRule, dvListsNilRule, dvListsConsRule, dvOKRule,
      instantiateRule?, CalculusLanguageDef.lookupRule?, argumentsValidAt,
      argumentValidAt, instantiateSchemas?, instantiateSchemasAt?,
      instantiateSchema?, instantiateSchemaAt?, lookupArgumentAt?,
      append, lookup, substBody, applySubst, vars, member, dvRel, allWith,
      allPairs, dvLists, dvOK, appendHead, lookupHead, substBodyHead,
      applySubstHead, varsHead, memberHead, dvRelHead, allWithHead,
      allPairsHead, dvListsHead, dvOKHead, proofNode, rid, mv, formal,
      encodeString, Builder.rawString, Builder.encodedString, Builder.nil,
      Builder.cons, Builder.constSym, Builder.varSym, Builder.formula,
      Builder.dvPair, Builder.frame, Builder.binding, Builder.substitution,
      stringHead, nilHead, consHead, constSymHead, varSymHead, formulaHead,
      dvPairHead, frameHead, bindingHead, substitutionHead,
      Pattern.isGroundAt, Pattern.isGroundListAt,
      Pattern.hasCanonicalBinderMetadata,
      Pattern.hasCanonicalBinderMetadataList])

protected def name (value : String) : Pattern := encodeString value
open Mettapedia.Languages.Metamath.InferenceSideConditions (name)
protected def singleton (value : Pattern) : Pattern :=
  Builder.cons value Builder.nil

protected def aSym : Pattern := Builder.constSym (name "A")
open Mettapedia.Languages.Metamath.InferenceSideConditions (aSym)
protected def bSym : Pattern := Builder.constSym (name "B")
open Mettapedia.Languages.Metamath.InferenceSideConditions (bSym)
protected def xSym : Pattern := Builder.varSym (name "x")
open Mettapedia.Languages.Metamath.InferenceSideConditions (xSym)
protected def ySym : Pattern := Builder.varSym (name "y")
open Mettapedia.Languages.Metamath.InferenceSideConditions (ySym)

protected def appendLeft : Pattern :=
  Builder.cons aSym (InferenceSideConditions.singleton xSym)
open Mettapedia.Languages.Metamath.InferenceSideConditions (appendLeft)

protected def appendRight : Pattern := InferenceSideConditions.singleton bSym
open Mettapedia.Languages.Metamath.InferenceSideConditions (appendRight)

protected def appendResult : Pattern :=
  Builder.cons aSym (Builder.cons xSym appendRight)
open Mettapedia.Languages.Metamath.InferenceSideConditions (appendResult)

def appendExampleProof : RawProof :=
  proofNode "$mm.append.cons"
    [aSym, InferenceSideConditions.singleton xSym, appendRight, Builder.cons xSym appendRight]
    [proofNode "$mm.append.cons"
      [xSym, Builder.nil, appendRight, appendRight]
      [proofNode "$mm.append.nil" [appendRight]]]

def appendOmittedChildProof : RawProof :=
  proofNode "$mm.append.cons"
    [aSym, InferenceSideConditions.singleton xSym, appendRight, Builder.cons xSym appendRight]

def appendExtraChildProof : RawProof :=
  proofNode "$mm.append.nil" [appendRight]
    [proofNode "$mm.vars.nil" []]

theorem append_example_accepts :
    checkRaw validatedSideDefinition
      (append appendLeft appendRight appendResult) appendExampleProof = true := by
  simp [appendExampleProof, appendLeft, appendRight, appendResult,
    InferenceSideConditions.singleton, aSym, bSym, xSym, name]
  side_core

theorem append_omitted_child_rejects :
    checkRaw validatedSideDefinition
      (append appendLeft appendRight appendResult) appendOmittedChildProof = false := by
  simp [appendOmittedChildProof, appendLeft, appendRight, appendResult,
    InferenceSideConditions.singleton, aSym, bSym, xSym, name]
  side_core

theorem append_extra_child_rejects :
    checkRaw validatedSideDefinition
      (append Builder.nil appendRight appendRight) appendExtraChildProof = false := by
  simp [appendExtraChildProof, appendRight, InferenceSideConditions.singleton, bSym, name]
  side_core

/-! ### Substitution with variable splicing -/

protected def tc : Pattern := name "|-"
open Mettapedia.Languages.Metamath.InferenceSideConditions (tc)
protected def vName : Pattern := name "v"
open Mettapedia.Languages.Metamath.InferenceSideConditions (vName)
protected def wName : Pattern := name "w"
open Mettapedia.Languages.Metamath.InferenceSideConditions (wName)

protected def imageBody : Pattern :=
  Builder.cons aSym (InferenceSideConditions.singleton xSym)
open Mettapedia.Languages.Metamath.InferenceSideConditions (imageBody)

protected def substitutionBindings : Pattern :=
  InferenceSideConditions.singleton (Builder.binding vName (Builder.formula tc imageBody))
open Mettapedia.Languages.Metamath.InferenceSideConditions (substitutionBindings)

protected def exampleSubstitution : Pattern :=
  Builder.substitution substitutionBindings

protected def sourceTail : Pattern := InferenceSideConditions.singleton bSym
open Mettapedia.Languages.Metamath.InferenceSideConditions (sourceTail)
protected def sourceBody : Pattern :=
  Builder.cons (Builder.varSym vName) sourceTail
open Mettapedia.Languages.Metamath.InferenceSideConditions (sourceBody)
protected def substitutedBody : Pattern :=
  Builder.cons aSym (Builder.cons xSym sourceTail)
open Mettapedia.Languages.Metamath.InferenceSideConditions (substitutedBody)

protected def lookupVProof : RawProof :=
  proofNode "$mm.lookup.here" [vName, tc, imageBody, Builder.nil]
open Mettapedia.Languages.Metamath.InferenceSideConditions (lookupVProof)

protected def tailSubstProof : RawProof :=
  proofNode "$mm.subst-body.const"
    [InferenceSideConditions.exampleSubstitution, name "B", Builder.nil, Builder.nil]
    [proofNode "$mm.subst-body.nil" [InferenceSideConditions.exampleSubstitution]]
open Mettapedia.Languages.Metamath.InferenceSideConditions (tailSubstProof)

protected def imageAppendProof : RawProof :=
  proofNode "$mm.append.cons"
    [aSym, InferenceSideConditions.singleton xSym, sourceTail, Builder.cons xSym sourceTail]
    [proofNode "$mm.append.cons"
      [xSym, Builder.nil, sourceTail, sourceTail]
      [proofNode "$mm.append.nil" [sourceTail]]]
open Mettapedia.Languages.Metamath.InferenceSideConditions (imageAppendProof)

protected def substBodyVarProof : RawProof :=
  proofNode "$mm.subst-body.var"
    [ InferenceSideConditions.exampleSubstitution, vName, tc, imageBody, sourceTail, sourceTail
    , substitutedBody ]
    [lookupVProof, tailSubstProof, imageAppendProof]
open Mettapedia.Languages.Metamath.InferenceSideConditions (substBodyVarProof)

def substitutionExampleProof : RawProof :=
  proofNode "$mm.apply-subst.formula"
    [InferenceSideConditions.exampleSubstitution, tc, sourceBody, substitutedBody]
    [substBodyVarProof]

def substitutionSwappedChildrenProof : RawProof :=
  proofNode "$mm.apply-subst.formula"
    [InferenceSideConditions.exampleSubstitution, tc, sourceBody, substitutedBody]
    [proofNode "$mm.subst-body.var"
      [ InferenceSideConditions.exampleSubstitution, vName, tc, imageBody, sourceTail, sourceTail
      , substitutedBody ]
      [tailSubstProof, lookupVProof, imageAppendProof]]

def substitutionMissingLookupProof : RawProof :=
  proofNode "$mm.apply-subst.formula"
    [InferenceSideConditions.exampleSubstitution, tc, sourceBody, substitutedBody]
    [proofNode "$mm.subst-body.var"
      [ InferenceSideConditions.exampleSubstitution, vName, tc, imageBody, sourceTail, sourceTail
      , substitutedBody ]
      [tailSubstProof, imageAppendProof]]

def substitutionWrongTypecodeProof : RawProof :=
  proofNode "$mm.apply-subst.formula"
    [InferenceSideConditions.exampleSubstitution, tc, sourceBody, substitutedBody]
    [proofNode "$mm.subst-body.var"
      [ InferenceSideConditions.exampleSubstitution, vName, tc, imageBody, sourceTail, sourceTail
      , substitutedBody ]
      [ proofNode "$mm.lookup.here"
          [vName, name "wff", imageBody, Builder.nil]
      , tailSubstProof, imageAppendProof ]]

def substitutionWrongBodyProof : RawProof :=
  proofNode "$mm.apply-subst.formula"
    [InferenceSideConditions.exampleSubstitution, tc, sourceBody, substitutedBody]
    [proofNode "$mm.subst-body.var"
      [ InferenceSideConditions.exampleSubstitution, vName, tc, imageBody, sourceTail, sourceTail
      , substitutedBody ]
      [ proofNode "$mm.lookup.here"
          [vName, tc, InferenceSideConditions.singleton ySym, Builder.nil]
      , tailSubstProof, imageAppendProof ]]

theorem substitution_with_variable_splicing_accepts :
    checkRaw validatedSideDefinition
      (applySubst InferenceSideConditions.exampleSubstitution (Builder.formula tc sourceBody)
        (Builder.formula tc substitutedBody))
      substitutionExampleProof = true := by
  simp [substitutionExampleProof, substBodyVarProof, lookupVProof,
    tailSubstProof, imageAppendProof, InferenceSideConditions.exampleSubstitution,
    substitutionBindings, sourceBody, sourceTail, substitutedBody, imageBody,
    tc, vName, aSym, bSym, xSym, InferenceSideConditions.singleton, name]
  side_core

theorem substitution_swapped_children_rejects :
    checkRaw validatedSideDefinition
      (applySubst InferenceSideConditions.exampleSubstitution (Builder.formula tc sourceBody)
        (Builder.formula tc substitutedBody))
      substitutionSwappedChildrenProof = false := by
  simp [substitutionSwappedChildrenProof, lookupVProof, tailSubstProof,
    imageAppendProof, InferenceSideConditions.exampleSubstitution, substitutionBindings, sourceBody,
    sourceTail, substitutedBody, imageBody, tc, vName, aSym, bSym, xSym,
    InferenceSideConditions.singleton, name]
  side_core

theorem substitution_missing_lookup_rejects :
    checkRaw validatedSideDefinition
      (applySubst InferenceSideConditions.exampleSubstitution (Builder.formula tc sourceBody)
        (Builder.formula tc substitutedBody))
      substitutionMissingLookupProof = false := by
  simp [substitutionMissingLookupProof, tailSubstProof, imageAppendProof,
    InferenceSideConditions.exampleSubstitution, substitutionBindings, sourceBody, sourceTail,
    substitutedBody, imageBody, tc, vName, aSym, bSym, xSym,
    InferenceSideConditions.singleton, name]
  side_core

theorem substitution_wrong_typecode_rejects :
    checkRaw validatedSideDefinition
      (applySubst InferenceSideConditions.exampleSubstitution (Builder.formula tc sourceBody)
        (Builder.formula tc substitutedBody))
      substitutionWrongTypecodeProof = false := by
  simp [substitutionWrongTypecodeProof, tailSubstProof, imageAppendProof,
    InferenceSideConditions.exampleSubstitution, substitutionBindings, sourceBody, sourceTail,
    substitutedBody, imageBody, tc, vName, aSym, bSym, xSym,
    InferenceSideConditions.singleton, name]
  side_core

theorem substitution_wrong_body_rejects :
    checkRaw validatedSideDefinition
      (applySubst InferenceSideConditions.exampleSubstitution (Builder.formula tc sourceBody)
        (Builder.formula tc substitutedBody))
      substitutionWrongBodyProof = false := by
  simp [substitutionWrongBodyProof, tailSubstProof, imageAppendProof,
    InferenceSideConditions.exampleSubstitution, substitutionBindings, sourceBody, sourceTail,
    substitutedBody, imageBody, tc, vName, aSym, bSym, xSym, ySym,
    InferenceSideConditions.singleton, name]
  side_core

/-! ### Duplicate-key lookup boundary -/

protected def firstDuplicateBody : Pattern := InferenceSideConditions.singleton aSym
open Mettapedia.Languages.Metamath.InferenceSideConditions (firstDuplicateBody)
protected def secondDuplicateBody : Pattern := InferenceSideConditions.singleton bSym
open Mettapedia.Languages.Metamath.InferenceSideConditions (secondDuplicateBody)
protected def duplicateBindings : Pattern :=
  Builder.cons (Builder.binding vName (Builder.formula tc firstDuplicateBody))
    (InferenceSideConditions.singleton
      (Builder.binding vName (Builder.formula tc secondDuplicateBody)))
open Mettapedia.Languages.Metamath.InferenceSideConditions (duplicateBindings)
protected def duplicateSubstitution : Pattern :=
  Builder.substitution duplicateBindings
open Mettapedia.Languages.Metamath.InferenceSideConditions (duplicateSubstitution)

protected def duplicateFirstProof : RawProof :=
  proofNode "$mm.lookup.here"
    [vName, tc, firstDuplicateBody,
      InferenceSideConditions.singleton
        (Builder.binding vName (Builder.formula tc secondDuplicateBody))]
open Mettapedia.Languages.Metamath.InferenceSideConditions (duplicateFirstProof)

protected def duplicateSecondProof : RawProof :=
  proofNode "$mm.lookup.there"
    [ InferenceSideConditions.singleton
        (Builder.binding vName (Builder.formula tc secondDuplicateBody))
    , vName, tc, secondDuplicateBody, vName, tc, firstDuplicateBody ]
    [proofNode "$mm.lookup.here"
      [vName, tc, secondDuplicateBody, Builder.nil]]
open Mettapedia.Languages.Metamath.InferenceSideConditions (duplicateSecondProof)

/-- Relational lookup deliberately exposes ambiguity on duplicate keys.  The
runtime bridge may use neither result until its source-generated `NoDup` key
invariant has been proved. -/
theorem duplicate_lookup_exposes_both_results :
    checkRaw validatedSideDefinition
        (lookup duplicateSubstitution vName tc firstDuplicateBody)
        duplicateFirstProof = true ∧
      checkRaw validatedSideDefinition
        (lookup duplicateSubstitution vName tc secondDuplicateBody)
        duplicateSecondProof = true := by
  constructor
  · simp [duplicateFirstProof, duplicateSubstitution, duplicateBindings,
      firstDuplicateBody, secondDuplicateBody, vName, tc, aSym, bSym,
      InferenceSideConditions.singleton, name]
    side_core
  · simp [duplicateSecondProof, duplicateSubstitution, duplicateBindings,
      firstDuplicateBody, secondDuplicateBody, vName, tc, aSym, bSym,
      InferenceSideConditions.singleton, name]
    side_core

/-! ### A nonempty disjoint-variable proof -/

protected def callerPair : Pattern := Builder.dvPair (name "x") (name "y")
open Mettapedia.Languages.Metamath.InferenceSideConditions (callerPair)
protected def callerDV : Pattern := InferenceSideConditions.singleton callerPair
open Mettapedia.Languages.Metamath.InferenceSideConditions (callerDV)
protected def calleePair : Pattern := Builder.dvPair vName wName
open Mettapedia.Languages.Metamath.InferenceSideConditions (calleePair)
protected def calleeDV : Pattern := InferenceSideConditions.singleton calleePair
open Mettapedia.Languages.Metamath.InferenceSideConditions (calleeDV)
protected def xBody : Pattern := InferenceSideConditions.singleton xSym
open Mettapedia.Languages.Metamath.InferenceSideConditions (xBody)
protected def yBody : Pattern := InferenceSideConditions.singleton ySym
open Mettapedia.Languages.Metamath.InferenceSideConditions (yBody)

protected def dvBindingsTail : Pattern :=
  InferenceSideConditions.singleton (Builder.binding wName (Builder.formula tc yBody))
open Mettapedia.Languages.Metamath.InferenceSideConditions (dvBindingsTail)
protected def dvBindings : Pattern :=
  Builder.cons (Builder.binding vName (Builder.formula tc xBody)) dvBindingsTail
open Mettapedia.Languages.Metamath.InferenceSideConditions (dvBindings)
protected def dvSubstitution : Pattern := Builder.substitution dvBindings
open Mettapedia.Languages.Metamath.InferenceSideConditions (dvSubstitution)

protected def callerHyps : Pattern :=
  encodeListWith encodeString ["caller-hyp"]
open Mettapedia.Languages.Metamath.InferenceSideConditions (callerHyps)
protected def calleeHyps : Pattern :=
  encodeListWith encodeString ["callee-hyp"]
open Mettapedia.Languages.Metamath.InferenceSideConditions (calleeHyps)
protected def callerFrame : Pattern := Builder.frame callerDV callerHyps
open Mettapedia.Languages.Metamath.InferenceSideConditions (callerFrame)
protected def calleeFrame : Pattern := Builder.frame calleeDV calleeHyps
open Mettapedia.Languages.Metamath.InferenceSideConditions (calleeFrame)

protected def dvLookupVProof : RawProof :=
  proofNode "$mm.lookup.here" [vName, tc, xBody, dvBindingsTail]
open Mettapedia.Languages.Metamath.InferenceSideConditions (dvLookupVProof)

protected def dvLookupWProof : RawProof :=
  proofNode "$mm.lookup.there"
    [dvBindingsTail, wName, tc, yBody, vName, tc, xBody]
    [proofNode "$mm.lookup.here" [wName, tc, yBody, Builder.nil]]
open Mettapedia.Languages.Metamath.InferenceSideConditions (dvLookupWProof)

protected def varsXProof : RawProof :=
  proofNode "$mm.vars.var" [name "x", Builder.nil, Builder.nil]
    [proofNode "$mm.vars.nil" []]
open Mettapedia.Languages.Metamath.InferenceSideConditions (varsXProof)

protected def varsYProof : RawProof :=
  proofNode "$mm.vars.var" [name "y", Builder.nil, Builder.nil]
    [proofNode "$mm.vars.nil" []]
open Mettapedia.Languages.Metamath.InferenceSideConditions (varsYProof)

protected def allPairsProofFor (targetDV : Pattern) : RawProof :=
  proofNode "$mm.all-pairs.cons"
    [targetDV, name "x", Builder.nil, InferenceSideConditions.singleton (name "y")]
    [ proofNode "$mm.all-with.cons"
        [targetDV, name "x", name "y", Builder.nil]
        [ proofNode "$mm.dv-rel.forward" [targetDV, name "x", name "y"]
            [proofNode "$mm.member.here" [callerPair, Builder.nil]]
        , proofNode "$mm.all-with.nil" [targetDV, name "x"] ]
    , proofNode "$mm.all-pairs.nil" [targetDV, InferenceSideConditions.singleton (name "y")] ]
open Mettapedia.Languages.Metamath.InferenceSideConditions (allPairsProofFor)

protected def dvListsProofFor (targetDV : Pattern) : RawProof :=
  proofNode "$mm.dv-lists.cons"
    [ dvSubstitution, targetDV, vName, wName, Builder.nil
    , tc, xBody, tc, yBody, InferenceSideConditions.singleton (name "x")
    , InferenceSideConditions.singleton (name "y") ]
    [ dvLookupVProof, dvLookupWProof, varsXProof, varsYProof
    , allPairsProofFor targetDV
    , proofNode "$mm.dv-lists.nil" [dvSubstitution, targetDV] ]
open Mettapedia.Languages.Metamath.InferenceSideConditions (dvListsProofFor)

def dvExampleProof : RawProof :=
  proofNode "$mm.dv-ok.frames"
    [dvSubstitution, callerDV, callerHyps, calleeDV, calleeHyps]
    [dvListsProofFor callerDV]

protected def missingPairCallerFrame : Pattern :=
  Builder.frame Builder.nil callerHyps
open Mettapedia.Languages.Metamath.InferenceSideConditions (missingPairCallerFrame)

def dvMissingPairProof : RawProof :=
  proofNode "$mm.dv-ok.frames"
    [dvSubstitution, Builder.nil, callerHyps, calleeDV, calleeHyps]
    [dvListsProofFor Builder.nil]

theorem nonempty_dv_example_accepts :
    checkRaw validatedSideDefinition
      (dvOK dvSubstitution callerFrame calleeFrame) dvExampleProof = true := by
  simp [dvExampleProof, dvListsProofFor, allPairsProofFor, dvLookupVProof,
    dvLookupWProof, varsXProof, varsYProof, dvSubstitution, dvBindings,
    dvBindingsTail, callerFrame, calleeFrame, callerDV, calleeDV, callerPair,
    calleePair, callerHyps, calleeHyps, xBody, yBody, vName, wName, tc,
    xSym, ySym, InferenceSideConditions.singleton, name, encodeListWith]
  side_core

theorem missing_caller_dv_pair_rejects :
    checkRaw validatedSideDefinition
      (dvOK dvSubstitution missingPairCallerFrame calleeFrame)
      dvMissingPairProof = false := by
  simp [dvMissingPairProof, dvListsProofFor, allPairsProofFor, dvLookupVProof,
    dvLookupWProof, varsXProof, varsYProof, dvSubstitution, dvBindings,
    dvBindingsTail, missingPairCallerFrame, calleeFrame, calleeDV, callerPair,
    calleePair, callerHyps, calleeHyps, xBody, yBody, vName, wName, tc,
    xSym, ySym, InferenceSideConditions.singleton, name, encodeListWith]
  side_core

end Mettapedia.Languages.Metamath.InferenceSideConditions
