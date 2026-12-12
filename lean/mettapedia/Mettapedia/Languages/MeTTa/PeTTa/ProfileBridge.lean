module

public import MeTTailCore
public import Mettapedia.OSLF.MeTTaIL.Syntax
public import Mettapedia.OSLF.MeTTaIL.CoreSyntaxBridge

/-!
# PeTTa Pattern profile conversion

Convert between the runtime-side `MeTTailCore` Pattern syntax and the
`Mettapedia.OSLF` Pattern syntax used by the selected-rewrite view. This
is a syntax conversion for that profile; PeTTa's whole-program semantics
uses `OSLFCore.Atom` in the core modules.

The round-trip theorems below cover the runtime format. Rule-local bindings
and premises that the runtime format cannot retain are rejected.
-/

@[expose] public section

namespace Mettapedia.Languages.MeTTa.PeTTa.ProfileBridge

open Mettapedia.OSLF.MeTTaIL.CoreSyntaxBridge (specToCoreCollType specToCoreTypeExpr)

abbrev CCollType := MeTTailCore.MeTTaIL.Syntax.CollType
abbrev SCollType := Mettapedia.OSLF.MeTTaIL.Syntax.CollType

abbrev CTypeExpr := MeTTailCore.MeTTaIL.Syntax.TypeExpr
abbrev STypeExpr := Mettapedia.OSLF.MeTTaIL.Syntax.TypeExpr

abbrev CPattern := MeTTailCore.MeTTaIL.Syntax.Pattern
abbrev SPattern := Mettapedia.OSLF.MeTTaIL.Syntax.Pattern

abbrev CFreshness := MeTTailCore.MeTTaIL.Syntax.FreshnessCondition
abbrev SFreshness := Mettapedia.OSLF.MeTTaIL.Syntax.FreshnessCondition

abbrev CPremise := MeTTailCore.MeTTaIL.Syntax.Premise
abbrev SPremise := Mettapedia.OSLF.MeTTaIL.Syntax.Premise

abbrev CRewriteRule := MeTTailCore.MeTTaIL.Syntax.RewriteRule
abbrev SRewriteRule := Mettapedia.OSLF.MeTTaIL.Syntax.RewriteRule

def coreToSpecCollType : CCollType → SCollType
  | .vec => .vec
  | .hashBag => .hashBag
  | .hashSet => .hashSet

def coreToSpecTypeExpr : CTypeExpr → STypeExpr
  | .base s => .base s
  | .arrow a b => .arrow (coreToSpecTypeExpr a) (coreToSpecTypeExpr b)
  | .multiBinder t => .multiBinder (coreToSpecTypeExpr t)
  | .collection ct t => .collection (coreToSpecCollType ct) (coreToSpecTypeExpr t)

def coreToSpecPattern : CPattern → SPattern
  | .bvar n => .bvar n
  | .fvar x => .fvar x
  | .apply c args => .apply c (args.map coreToSpecPattern)
  | .lambda body => .lambda none (coreToSpecPattern body)
  | .multiLambda n body => .multiLambda n [] (coreToSpecPattern body)
  | .subst body repl => .subst (coreToSpecPattern body) (coreToSpecPattern repl)
  | .collection ct elems rest =>
      .collection (coreToSpecCollType ct) (elems.map coreToSpecPattern) rest

def specToCorePattern : SPattern → CPattern
  | .bvar n => .bvar n
  | .fvar x => .fvar x
  | .apply c args => .apply c (args.map specToCorePattern)
  | .lambda _ body => .lambda (specToCorePattern body)
  | .multiLambda n _ body => .multiLambda n (specToCorePattern body)
  | .subst body repl => .subst (specToCorePattern body) (specToCorePattern repl)
  | .collection ct elems rest =>
      .collection (specToCoreCollType ct) (elems.map specToCorePattern) rest

def coreToSpecFreshness (fc : CFreshness) : SFreshness :=
  { varName := fc.varName
    term := coreToSpecPattern fc.term }

def specToCoreFreshness (fc : SFreshness) : CFreshness :=
  { varName := fc.varName
    term := specToCorePattern fc.term }

def coreToSpecPremise : CPremise → SPremise
  | .freshness fc => .freshness (coreToSpecFreshness fc)
  | .congruence a b => .congruence (coreToSpecPattern a) (coreToSpecPattern b)
  | .relationQuery rel args => .relationQuery rel (args.map coreToSpecPattern)

def specToCorePremise : SPremise → Except String CPremise
  | .freshness fc => .ok (.freshness (specToCoreFreshness fc))
  | .congruence a b => .ok (.congruence (specToCorePattern a) (specToCorePattern b))
  | .scopedStep _ =>
      throw "Cannot lower a scoped step premise to PeTTa core; core has no scoped premise form."
  | .relationQuery rel args => .ok (.relationQuery rel (args.map specToCorePattern))
  | .forAll collection _ _ =>
      throw s!"Cannot lower forAll premise over collection `{collection}` to PeTTa core; core has no quantified premise form."

def coreToSpecRewriteRule (r : CRewriteRule) : SRewriteRule :=
  { name := r.name
    typeContext := r.typeContext.map (fun (x, t) => (x, coreToSpecTypeExpr t))
    premises := r.premises.map coreToSpecPremise
    left := coreToSpecPattern r.left
    right := coreToSpecPattern r.right }

def specToCoreRewriteRule (r : SRewriteRule) : Except String CRewriteRule := do
  Mettapedia.OSLF.MeTTaIL.CoreSyntaxBridge.checkFlatBindings
    "rewrite" r.name r.bindings
  let premises ← r.premises.mapM specToCorePremise
  pure
    { name := r.name
      typeContext := r.typeContext.map (fun (x, t) => (x, specToCoreTypeExpr t))
      premises := premises
      left := specToCorePattern r.left
      right := specToCorePattern r.right }

theorem collType_roundTrip (ct : CCollType) :
    specToCoreCollType (coreToSpecCollType ct) = ct := by
  cases ct <;> rfl

theorem typeExpr_roundTrip (t : CTypeExpr) :
    specToCoreTypeExpr (coreToSpecTypeExpr t) = t := by
  induction t with
  | base s =>
      rfl
  | arrow a b ihA ihB =>
      simp [coreToSpecTypeExpr, specToCoreTypeExpr, ihA, ihB]
  | multiBinder t ih =>
      simp [coreToSpecTypeExpr, specToCoreTypeExpr, ih]
  | collection ct t ih =>
      cases ct <;> simp [coreToSpecTypeExpr, specToCoreTypeExpr, ih, collType_roundTrip]

mutual

theorem pattern_roundTrip : (p : CPattern) →
    specToCorePattern (coreToSpecPattern p) = p
  | .bvar n =>
      by simp [coreToSpecPattern, specToCorePattern]
  | .fvar x =>
      by simp [coreToSpecPattern, specToCorePattern]
  | .apply c args => by
      simp [coreToSpecPattern, specToCorePattern, pattern_list_roundTrip]
  | .lambda body => by
      simp [coreToSpecPattern, specToCorePattern, pattern_roundTrip body]
  | .multiLambda n body => by
      simp [coreToSpecPattern, specToCorePattern, pattern_roundTrip body]
  | .subst body repl => by
      simp [coreToSpecPattern, specToCorePattern, pattern_roundTrip body, pattern_roundTrip repl]
  | .collection ct elems rest => by
      cases ct <;> simp [coreToSpecPattern, specToCorePattern, pattern_list_roundTrip, collType_roundTrip]

theorem pattern_list_roundTrip : (ps : List CPattern) →
    ps.map (specToCorePattern ∘ coreToSpecPattern) = ps
  | [] =>
      rfl
  | p :: ps => by
      simp [Function.comp, pattern_roundTrip p, pattern_list_roundTrip ps]

end

theorem freshness_roundTrip (fc : CFreshness) :
    specToCoreFreshness (coreToSpecFreshness fc) = fc := by
  cases fc
  simp [coreToSpecFreshness, specToCoreFreshness, pattern_roundTrip]

theorem premise_roundTrip (prem : CPremise) :
    specToCorePremise (coreToSpecPremise prem) = .ok prem := by
  cases prem with
  | freshness fc =>
      simp [coreToSpecPremise, specToCorePremise, freshness_roundTrip]
  | congruence a b =>
      simp [coreToSpecPremise, specToCorePremise, pattern_roundTrip]
  | relationQuery rel args =>
      simp [coreToSpecPremise, specToCorePremise, pattern_list_roundTrip]

theorem premise_list_roundTrip (premises : List CPremise) :
    premises.mapM (fun prem => specToCorePremise (coreToSpecPremise prem)) = .ok premises := by
  simp only [premise_roundTrip]
  induction premises with
  | nil => rfl
  | cons a as ih => rw [List.mapM_cons]; rw [ih]; rfl

theorem rewriteRule_roundTrip (r : CRewriteRule) :
    specToCoreRewriteRule (coreToSpecRewriteRule r) = .ok r := by
  cases r with
  | mk name typeContext premises left right =>
      have hTypes :
          typeContext.map
              ((fun x => (x.fst, specToCoreTypeExpr x.snd)) ∘
                fun x => (x.fst, coreToSpecTypeExpr x.snd)) = typeContext := by
        induction typeContext with
        | nil =>
            rfl
        | cons x xs ih =>
            cases x
            simp [Function.comp, typeExpr_roundTrip, ih]
      have hPremises :
          premises.mapM (fun prem => specToCorePremise (coreToSpecPremise prem)) = .ok premises := by
        simpa using premise_list_roundTrip premises
      have hPremises' :
          premises.mapM (specToCorePremise ∘ coreToSpecPremise) = .ok premises := by
        simpa [Function.comp_def] using hPremises
      simp [coreToSpecRewriteRule, specToCoreRewriteRule,
        Mettapedia.OSLF.MeTTaIL.CoreSyntaxBridge.checkFlatBindings,
        hTypes, pattern_roundTrip]
      rw [hPremises']

theorem rewriteRule_list_roundTrip (rs : List CRewriteRule) :
    rs.mapM (fun r => specToCoreRewriteRule (coreToSpecRewriteRule r)) = .ok rs := by
  simp only [rewriteRule_roundTrip]
  induction rs with
  | nil => rfl
  | cons a as ih => rw [List.mapM_cons]; rw [ih]; rfl

end Mettapedia.Languages.MeTTa.PeTTa.ProfileBridge
