module

public import Mettapedia.Validation.GSLT.ComparisonReplay
public import Mettapedia.Languages.Megalodon.ComparisonProof
public import Mettapedia.Tools.Formats.Megalodon.ComparisonTrace

@[expose] public section

/-! Check the reported equations and ranked definitions against the authored
theory. The conversion checker verifies the directed proof obtained from
those events. -/

set_option autoImplicit false

namespace Mettapedia.Validation.Megalodon.ComparisonEvidence

open Lean (Json)
open Mettapedia.GSLT.Compilation
open Mettapedia.Validation.GSLT
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern TypeExpr)
open EvaluationComparison (Theory)
open Mettapedia.Tools.Formats.Megalodon
open Mettapedia.Languages.Megalodon ComparisonText
open AuthoredTerms (Spelling)
open AuthoredConversion (Places)
open RuleModuleBindings (Tm)
open RuleModuleLazyConv (TermTrie)

def checkEvent (S : Theory) : ComparisonTrace.Event → Except String Explanation.Event
  | .rewrite ordinal source target => do
    let some rule := S.program.presentation.rewrites[ordinal]? | throw "unknown authored rewrite"
    unless rule.right.eraseBinderMetadata == AuthoredConversion.betaRight && rule.premises.isEmpty do
      throw "expected a primitive beta rewrite"
    let left := rule.left.eraseBinderMetadata
    let kind ← if left == AuthoredConversion.betaLeft then pure ConversionEvidence.MegRule.beta
      else if left == AuthoredConversion.typeBetaLeft then pure .tbeta
      else throw "expected a term or type beta rewrite"
    return ⟨kind,source,target⟩
  | .unfold source rank target => do
    unless S.waiting source == some (rank,target) do
      throw "the definition differs from the read view"
    return ⟨.unfold,source,target⟩
  | .equation ordinal head value => do
    let some law := S.extension.equations[ordinal]? | throw "unknown authored equation"
    let equationForm := (law.left,law.right,law.premises)
    let kind ← if equationForm = AuthoredConversion.eta then pure ConversionEvidence.MegRule.eta
      else if equationForm = AuthoredConversion.typeEta then pure .teta
      else throw "expected a primitive eta equation"
    let .inr (.value key _) := S.back value [] | throw "expected an eta value constructor"
    let some view := S.viewBy key head law | throw "the authored eta view does not apply"
    return ⟨kind,(key.form view).eraseBinderMetadata,head⟩

def events {S : Theory} {free : FreeTypeContext} {sort : TypeExpr} {a b : Pattern}
    (result : ComparisonReplay.Checked S free sort a b) : Except String (List Explanation.Event) := do
  let claims ← ComparisonTrace.read S.program.presentation result.nodes result.traceRef result.wireNodes
  claims.mapM (checkEvent S)

/-- A positive comparison proposes a positional proof. The Tier-0 replay
checks its meaning against the original endpoints and definitions. -/
def certifyChecked {S : Theory} {free : FreeTypeContext} (s : Spelling) (tt : TermTrie) (w : Places) (a b : Tm)
    (checked : ComparisonReplay.Checked S free (.base "Tm") (w.write s a) (w.write s b)) :
    Except String (Recording.Certified tt a b) := do
  unless checked.verdict do throw "a negative comparison has no conversion proof"
  let some uses := Explanation.derive (← events checked) (w.write s a) (w.write s b)
    | throw "the native events do not explain the endpoints"
  match delivered : Recording.checkUses s tt w a b uses with
  | none => throw "the primitive proof did not replay"
  | some result => return ⟨result,Recording.checkUses_sound delivered⟩

def certify (S : Theory) (s : Spelling) (tt : TermTrie) (w : Places) (a b : Tm)
    (free : FreeTypeContext) (owner revision : Nat) (packet : Json) : Except String (Recording.Certified tt a b) := do
  let checked ← ComparisonReplay.check S free (.base "Tm") (w.write s a) (w.write s b) owner revision packet
  certifyChecked s tt w a b checked

end Mettapedia.Validation.Megalodon.ComparisonEvidence
