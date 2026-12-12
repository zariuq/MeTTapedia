module

public import Mettapedia.GSLT.Parsing.SourceScanSegments
public import Batteries.Tactic.OpenPrivate
public import Mettapedia.GSLT.Parsing.SourceLexSegments
public import Mettapedia.GSLT.Parsing.SExprTokenRoundTrip

/-! Source admission through the existing scanner, lexer and token parser. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Parsing.SourceSExprAdmission

open Algorithms.MeTTa.Simple.Parser
open SExprTokenRoundTrip
open Algorithms.MeTTa.Simple.Parser
  (tokenizeWith parserDialectOf parseSingleSExprWith parseSExprOne splitProgramForms)

theorem single_of_tokens (source : String) (expression : SExpr) (valid : safe expression)
    (lexed : tokenizeWith (parserDialectOf MeTTailCore.MeTTaSyntax.petta) source =
      tokens expression) :
    parseSingleSExprWith (parserDialectOf MeTTailCore.MeTTaSyntax.petta) source =
      .ok expression := by
  have nonempty : (tokens expression).isEmpty = false := by
    cases equal : tokens expression with
    | nil =>
        have positive := tokens_positive expression
        rw [equal] at positive
        simp at positive
    | cons token rest => rfl
  unfold parseSingleSExprWith
  rw [lexed]
  simp only [nonempty, Bool.false_eq_true, ↓reduceIte]
  unfold parseSExprOne
  rw [parse_tokens_whole expression valid]
  rfl

theorem parsed_of_forms (source : String) (expression : SExpr)
    (forms : splitProgramForms (parserDialectOf MeTTailCore.MeTTaSyntax.petta) source =
      .ok [(1, source)])
    (single : parseSingleSExprWith (parserDialectOf MeTTailCore.MeTTaSyntax.petta) source =
      .ok expression) :
    parseSExprWithDetailed MeTTailCore.MeTTaSyntax.petta source = .ok expression := by
  exact parseSExprWithDetailed_of_sourceForm forms single

end Mettapedia.GSLT.Parsing.SourceSExprAdmission
