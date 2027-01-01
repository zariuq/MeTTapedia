module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.BagJudgmentPremises
public import Mettapedia.GSLT.LanguageDef.CaptureAlignment
public import Mettapedia.GSLT.Compilation.Uniform.WellFormedCheck

/-!
# The judgment premises of a sorted rule read at their captures

The front door's `BagForms.judgmentPremiseAt` admits a judgment premise only where its source uses each metavariable at its capture, so
that the capture convention moves no value in it. On a sorted rule whose quantified collections are captured the
condition always holds: a judgment step's source is a term, so it steps at depth zero and is typed at the root, where it
uses each metavariable exactly as deep as the binding sites capture it (`judgmentPremiseAt_of_sorted`). The condition
refuses only premises of rules that are not well-formed (`Controls.checkUnder_not_wellFormed`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Uniform.SortedJudgmentPremises

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (captureSites bodySites)
open Mettapedia.OSLF.NativeTypes.GeneratedLogic.BagForms (judgmentPremiseAt judgmentPremise judgmentStep
  judgmentStep_shape)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (BinderScope)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (MatchSorted PremiseTyping collectionsCaptured
  capturedAtScope_bodySites ScopedHasType.keepsCaptures_of_captured)

/-- **On a sorted rule, a premise is admitted at the binding sites exactly when it is a judgment premise**, when the
collections its premises quantify over are captured. -/
theorem judgmentPremiseAt_of_sorted {signatures : List LogicRelationDecl} {language : LanguageDef.Source}
    {free : FreeTypeContext} {contexts : Set (List TypeExpr)} {rule : RewriteRule} {scope : BinderScope}
    {type : TypeExpr} (sorted : MatchSorted signatures language free contexts rule scope type)
    (collections : rule.premises.all (collectionsCaptured (captureSites rule)) = true) :
    ∀ premise ∈ rule.premises, judgmentPremiseAt (captureSites rule) premise = judgmentPremise premise := by
  intro premise inside
  obtain ⟨binders, typed, -, atDepth⟩ := sorted.premisesTyped premise inside
  have captured := sorted.capturedAtScope
  have collected := List.all_eq_true.mp collections premise inside
  cases typed with
  | @congruence _ _ source target _ stepTyped =>
      simp only [judgmentPremiseAt, judgmentPremise]
      cases judged : judgmentStep source target with
      | false => rfl
      | true =>
          obtain ⟨label, arguments, rfl, -, -⟩ := judgmentStep_shape judged
          have empty : binders = [] := List.eq_nil_of_length_eq_zero (atDepth _ rfl)
          subst empty
          simp [stepTyped.sourceTyped.keepsCaptures_of_captured captured]
  | @forAll _ _ collection parameter body _ _ _ sameScope bodyTyped =>
      cases bodyTyped with
      | @congruence _ _ source target _ stepTyped =>
          simp only [collectionsCaptured, Bool.and_eq_true] at collected
          simp only [judgmentPremiseAt, judgmentPremise]
          cases judged : judgmentStep source target with
          | false => rfl
          | true =>
              obtain ⟨label, arguments, rfl, -, -⟩ := judgmentStep_shape judged
              have empty : binders = [] := List.eq_nil_of_length_eq_zero (atDepth _ rfl)
              subst empty
              simp [stepTyped.sourceTyped.keepsCaptures_of_captured
                (capturedAtScope_bodySites captured sameScope collected.1)]
      | _ => rfl
  | _ => rfl

/-- **A well-formed presentation admits every judgment premise of its rules at their binding sites**, when the
collections their premises quantify over are captured. -/
theorem judgmentPremiseAt_of_wellFormed {signatures : List LogicRelationDecl} {language : LanguageDef.Source}
    (wellFormed : Totality.WellFormed signatures language)
    {rule : RewriteRule} (inside : rule ∈ language.rewrites)
    (collections : rule.premises.all (collectionsCaptured (captureSites rule)) = true) :
    ∀ premise ∈ rule.premises, judgmentPremiseAt (captureSites rule) premise = judgmentPremise premise := by
  obtain ⟨scope, type, sorted⟩ := (wellFormed.rules rule inside).sorted
  exact judgmentPremiseAt_of_sorted sorted collections

namespace Controls

def ty : TypeExpr := .base "T"

def declare (name : String) (param : Option TypeExpr) : GrammarRule :=
  { label := name, category := "T",
    params := param.toList.map (TermParam.simple "item"),
    syntaxPattern := [.terminal name] ++ param.toList.map (fun _ => .nonTerminal "item"),
    collectionRepresentation := .wrapped }

/-- `Guard(x) ~> Pass(x)` when `Check(x) ~> Yes`. -/
def guarded : RewriteRule where
  name := "guarded"
  typeContext := [("x", ty)]
  premises := [.congruence (.apply "Check" [.fvar "x"]) (.apply "Yes" [])]
  left := .apply "Guard" [.fvar "x"]
  right := .apply "Pass" [.fvar "x"]

def guarding : LanguageDef.Source :=
  { LanguageDef.Source.empty "guarding" with
    types := [{ name := "T" }],
    terms := [declare "Guard" (some ty), declare "Pass" (some ty), declare "Check" (some ty), declare "Yes" none],
    rewrites := [guarded] }

/-- **Positive**: the presentation is well-formed, so its judgment premise is admitted at the binding sites. -/
theorem guarded_admitted :
    Totality.WellFormed [] guarding ∧
      judgmentPremise (.congruence (.apply "Check" [.fvar "x"]) (.apply "Yes" [])) = true ∧
      judgmentPremiseAt (captureSites guarded) (.congruence (.apply "Check" [.fvar "x"]) (.apply "Yes" [])) = true := by
  have wellFormed := WellFormedCheck.wellFormed_of_check
    (signatures := []) (language := guarding) (by decide_cbv)
  have judged : judgmentPremise (.congruence (.apply "Check" [.fvar "x"]) (.apply "Yes" [])) = true := by decide_cbv
  refine ⟨wellFormed, judged, ?_⟩
  rw [judgmentPremiseAt_of_wellFormed wellFormed List.mem_cons_self (by decide_cbv) _ List.mem_cons_self]
  exact judged

/-- `Abs(λ.Guard(t)) ~> Abs(λ.Pass(t))` when `Check(t) ~> Yes`: the judgment reads `t` at the root. -/
def checkUnder : RewriteRule where
  name := "checkUnder"
  typeContext := [("t", ty)]
  premises := [.congruence (.apply "Check" [.fvar "t"]) (.apply "Yes" [])]
  left := .apply "Abs" [.lambda none (.apply "Guard" [.fvar "t"])]
  right := .apply "Abs" [.lambda none (.apply "Pass" [.fvar "t"])]

def absRule : GrammarRule :=
  { label := "Abs", category := "T", params := [.abstraction "body" (.arrow ty ty)], syntaxPattern := [] }

def checkingUnder : LanguageDef.Source :=
  { guarding with name := "checkingUnder", terms := absRule :: guarding.terms, rewrites := [checkUnder] }

/-- **Negative**: the judgment reads `t` at the root, above its capture under `Abs`'s binder, so it is a judgment
premise not admitted at the binding sites; by `judgmentPremiseAt_of_wellFormed` the presentation is therefore not
well-formed, against any relation signatures. -/
theorem checkUnder_not_wellFormed (signatures : List LogicRelationDecl) :
    judgmentPremise (.congruence (.apply "Check" [.fvar "t"]) (.apply "Yes" [])) = true ∧
      judgmentPremiseAt (captureSites checkUnder) (.congruence (.apply "Check" [.fvar "t"]) (.apply "Yes" [])) =
        false ∧
      ¬ Totality.WellFormed signatures checkingUnder := by
  have judged : judgmentPremise (.congruence (.apply "Check" [.fvar "t"]) (.apply "Yes" [])) = true := by decide_cbv
  have refused : judgmentPremiseAt (captureSites checkUnder)
      (.congruence (.apply "Check" [.fvar "t"]) (.apply "Yes" [])) = false := by decide_cbv
  refine ⟨judged, refused, fun wellFormed => ?_⟩
  have admitted := judgmentPremiseAt_of_wellFormed wellFormed List.mem_cons_self (by decide_cbv) _ List.mem_cons_self
  rw [refused, judged] at admitted
  cases admitted

end Controls

end Mettapedia.GSLT.Compilation.Uniform.SortedJudgmentPremises

#print axioms Mettapedia.GSLT.Compilation.Uniform.SortedJudgmentPremises.judgmentPremiseAt_of_sorted
#print axioms Mettapedia.GSLT.Compilation.Uniform.SortedJudgmentPremises.judgmentPremiseAt_of_wellFormed
#print axioms Mettapedia.GSLT.Compilation.Uniform.SortedJudgmentPremises.Controls.guarded_admitted
#print axioms Mettapedia.GSLT.Compilation.Uniform.SortedJudgmentPremises.Controls.checkUnder_not_wellFormed
