module

public import Mettapedia.OSLF.MeTTaIL.Syntax

/-!
# Recognizing a bag context

The test looks only at a rewrite's patterns and its one premise. It
can be used before choosing an interpretation of the resulting step.
Membership in a particular language and typing are separate questions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Soup.LanguageSteps

open Mettapedia.OSLF.MeTTaIL.Syntax

/-- **The congruence of a bag**: `if S ~> T then {S, ...rest} ~> {T, ...rest}`, under any three names. -/
structure Congruence (rule : RewriteRule) : Prop where
  names : ∃ source target rest, source ≠ target ∧ source ≠ rest ∧ target ≠ rest ∧
    rule.premises = [.congruence (.fvar source) (.fvar target)] ∧
    rule.left = .collection .hashBag [.fvar source] (some rest) ∧
    rule.right = .collection .hashBag [.fvar target] (some rest)

/-- A bare `S ~> S` premise is weaker. Nor may the remainder be tied to
the selected or the returned term. -/
def bagCongruence (rule : RewriteRule) : Bool :=
  match rule.premises, rule.left with
  | [.congruence (.fvar s) (.fvar t)], .collection .hashBag [.fvar x] (some r) =>
    s == x && s != t && s != r && t != r &&
      rule.right == .collection .hashBag [.fvar t] (some r)
  | _, _ => false

theorem bagCongruence_iff {rule : RewriteRule} :
    bagCongruence rule = true ↔ Congruence rule := by
  constructor
  · intro test
    unfold bagCongruence at test
    split at test
    · rename_i s t x r premises left
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at test
      obtain ⟨⟨⟨⟨rfl, different⟩, src⟩, dst⟩, right⟩ := test
      exact ⟨s, t, r, different, src, dst, premises, left, right⟩
    · contradiction
  · rintro ⟨s, t, r, neq, src, dst, premises, left, right⟩
    simp [bagCongruence, premises, left, right, neq, src, dst]

theorem same_name_is_not_congruence {rule : RewriteRule} {s : String}
    (shared : rule.premises = [.congruence (.fvar s) (.fvar s)]) : ¬ Congruence rule := by
  rintro ⟨_, _, _, different, _, _, premises, _⟩
  rw [shared] at premises
  simp at premises
  exact different (premises.1.symm.trans premises.2)

end Mettapedia.GSLT.Compilation.Hosting.Soup.LanguageSteps
