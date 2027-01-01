module

public import Mettapedia.OSLF.MeTTaIL.PlainRuleValidation

/-! Successful source validation forbids a premise-free rewrite from
inventing output captures, even when a variable has a constructor's spelling.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.Syntax.LanguageDef.Source

theorem validated_premise_free_bound (language : LanguageDef.Source) (rule : RewriteRule)
    (valid : language.validate = []) (member : rule ∈ language.rewrites) (premiseFree : rule.premises = []) :
    ∀ name ∈ rule.right.freeFvarNames, name ∈ rule.left.freeFvarNames := by
  have rowChecked := validateRewrite_eq_nil_of_validate_eq_nil language valid rule member
  have patterns : validateRulePatterns s!"rewrite {rule.name}" (language.terms.map GrammarRule.label)
      rule.typeContext rule.premises rule.left rule.right = [] := by
    unfold validateRewrite at rowChecked
    simp only [List.append_eq_nil_iff] at rowChecked
    exact rowChecked.2
  intro name present
  have bound := right_supplied patterns (x := name) (by simpa only [patternFvarNames_nil] using present)
  simpa [patternFvarNames_nil,premiseFree] using bound

#print axioms validated_premise_free_bound

end Mettapedia.OSLF.MeTTaIL.Syntax.LanguageDef.Source
