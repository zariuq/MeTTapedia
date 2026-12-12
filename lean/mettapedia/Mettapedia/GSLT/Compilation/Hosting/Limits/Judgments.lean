module

public import Mettapedia.GSLT.LanguageDef.RewritingUniversality
public import Mettapedia.GSLT.Compilation.ModuleProgram

/-!
# A module of judgments that the uniform compiler accepts

The inference rules of partial recursive functions (`PartialRecursive.rules`), each read as a rewrite
(`RewritingUniversality.judgmentRule`): its conclusion steps to `true` when its metavariables are generated values of
their sorts and every premise steps to `true`; with the rules that generate the numerals and the codes
(`RewritingUniversality.generatorRules`). These are the rules of `RewritingUniversality.universal` without the rule of
a code's relation.

As a module (`judgmentModule`) it declares the sorts and constructors of `PartialRecursive.language` and three
constants: `true` of the sort of judgments, `numerals` of the sort of numerals and `codes` of the sort of codes. The
compiler `ModuleProgram.compileAt` accepts it at the sort of judgments (`judgment_compiled`); the presentation it
reads has the left-hand sides, premises and right-hand sides of these rules, in order (the elaboration infers the
sorts of their metavariables), the declared constructors, and no equation.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Limits

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.PartialRecursive
open Mettapedia.GSLT.LanguageDef.RewritingUniversality

/-- The constructors: those of partial recursive functions, with `true`, `numerals` and `codes`. -/
def judgmentTerms : List GrammarRule :=
  language.terms ++ [former "true" "wff" [], former "numerals" "nat" [], former "codes" "code" []]

/-- The rules: the generators of numerals and codes, and the inference rules of partial recursive functions. -/
def judgmentRewrites : List RewriteRule := generatorRules ++ rules.map judgmentRule

/-- The theory of judgments, as a module entry. -/
def judgmentTheory : ModuleSource.Theory where
  name := "Judgments"
  params := []
  body := .extend none [.types language.types, .terms judgmentTerms, .rewrites judgmentRewrites]

/-- **The module of judgments.** -/
def judgmentModule : ModuleSource.Module where
  imports := []
  name := "Judgments"
  theories := [judgmentTheory]
  entry := some (["Judgments"], [])

/-- The sort of judgments. -/
abbrev judgmentSort : TypeExpr := .base "wff"

/-- What a step by a rule reads of it: its left-hand side, its premises and its right-hand side. -/
def ruleCore (rule : RewriteRule) : Pattern × List Premise × Pattern := (rule.left, rule.premises, rule.right)

/-- What the compiler's output at the sort of judgments says of the presentation it read. -/
def judgmentCheck : Bool :=
  match ModuleProgram.compileAt [] judgmentModule judgmentSort [] with
  | .ok out =>
      decide (out.entry.language.eraseBinderMetadata.rewrites.map ruleCore = judgmentRewrites.map ruleCore) &&
        decide (out.entry.language.eraseBinderMetadata.terms = judgmentTerms) &&
        out.entry.language.eraseBinderMetadata.isEquationFree
  | .error _ => false

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 65536 in
set_option cbv.maxSteps 100000000 in
theorem judgmentCheck_eq : judgmentCheck = true := by decide_cbv

/-- **The compiler accepts the module of judgments at the sort of judgments.** The presentation it reads has the left
-hand sides, premises and right-hand sides of `judgmentRewrites`, in order, the constructors `judgmentTerms`, and no
equation. -/
theorem judgment_compiled :
    ∃ out : ModuleProgram.Output judgmentSort, ModuleProgram.compileAt [] judgmentModule judgmentSort [] = .ok out ∧
      out.entry.language.eraseBinderMetadata.rewrites.map ruleCore = judgmentRewrites.map ruleCore ∧
      out.entry.language.eraseBinderMetadata.terms = judgmentTerms ∧
      out.entry.language.eraseBinderMetadata.isEquationFree = true := by
  have checked := judgmentCheck_eq
  unfold judgmentCheck at checked
  cases compiled : ModuleProgram.compileAt [] judgmentModule judgmentSort [] with
  | error _ => rw [compiled] at checked; cases checked
  | ok out =>
      rw [compiled] at checked
      simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
      exact ⟨out, rfl, checked.1.1, checked.1.2, checked.2⟩

#print axioms judgmentCheck_eq
#print axioms judgment_compiled

end Mettapedia.GSLT.Compilation.Hosting.Limits
