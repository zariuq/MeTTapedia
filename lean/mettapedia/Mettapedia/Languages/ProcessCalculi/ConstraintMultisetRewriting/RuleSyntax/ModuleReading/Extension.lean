module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge

/-!
# Reusing structural checks when a rule list grows

A clause is indexed by the labels of its program. Appending rules
changes that index type, even for an original clause. Its argument
variables and the variables supplied by its premises are independent
of the labels. Hence a previously checked prefix retains its shape
and range restriction in the longer list.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern RewriteRule)

variable {A B : Type}

private theorem application (name : String) (ts : List (FTerm A)) :
    termVars (mkApp name ts) = (ts.map termVars).flatten := by
  simp only [mkApp, termVars]
  congr 1
  apply List.ext_get (by simp [Head.arity])
  intro n h₁ h₂
  simp only [List.get_eq_getElem, List.getElem_ofFn, List.getElem_map]
  rfl

private theorem goal (name : String) (ts : List (FTerm A)) :
    atomVars (mkAtom name ts) = (ts.map termVars).flatten := by
  unfold mkAtom atomVars
  congr 1
  apply List.ext_get (by simp [readingSignature, foSignature])
  intro n h₁ h₂
  simp only [List.get_eq_getElem, List.getElem_ofFn, List.getElem_map]

mutual
private theorem term (env : List String) : ∀ p x, patToTerm? (L := A) env p = some x →
    ∃ y : FTerm B, patToTerm? env p = some y ∧ termVars y = termVars x
  | .fvar a, _, accepted => by
    simp only [patToTerm?, Option.some.injEq] at accepted
    subst_vars
    exact ⟨_, rfl, rfl⟩
  | .apply op args, _, accepted => by
    simp only [patToTerm?, Option.map_eq_some_iff] at accepted
    obtain ⟨xs, ok, rfl⟩ := accepted
    obtain ⟨ys, ok', same⟩ := terms env args xs ok
    exact ⟨mkApp op ys, by simp [patToTerm?, ok'], by rw [application, application, same]⟩
  | .bvar _, _, accepted | .lambda .., _, accepted | .multiLambda .., _, accepted
  | .subst .., _, accepted | .collection .., _, accepted => by contradiction

private theorem terms (env : List String) : ∀ ps xs, patToTermList? (L := A) env ps = some xs →
    ∃ ys : List (FTerm B), patToTermList? env ps = some ys ∧ ys.map termVars = xs.map termVars
  | [], _, accepted => by
    simp only [patToTermList?, Option.some.injEq] at accepted
    subst_vars
    exact ⟨[], rfl, rfl⟩
  | p :: ps, _, accepted => by
    simp only [patToTermList?, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at accepted
    obtain ⟨x, hx, xs, hxs, rfl⟩ := accepted
    obtain ⟨y, hy, same⟩ := term env p x hx
    obtain ⟨ys, hys, rest⟩ := terms env ps xs hxs
    exact ⟨y :: ys, by simp [patToTermList?, hy, hys], by simp [same, rest]⟩
end

private def ports : FPremise A → List ℕ × List ℕ
  | .call request reply => (termVars request, termVars reply)
  | .query relation => ([], atomVars relation)

private theorem premise (env : List String) (p : OSLF.MeTTaIL.Syntax.Premise) (x : FPremise A)
    (accepted : premToPrem? env p = some x) :
    ∃ y : FPremise B, premToPrem? env p = some y ∧ ports y = ports x := by
  cases p <;> try contradiction
  · rename_i s t
    simp only [premToPrem?, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at accepted
    obtain ⟨l, hl, r, hr, rfl⟩ := accepted
    obtain ⟨l', hl', left⟩ := term (B := B) env s l hl
    obtain ⟨r', hr', right⟩ := term (B := B) env t r hr
    exact ⟨.call l' r', by simp [premToPrem?, hl', hr'], by simp [ports, left, right]⟩
  · rename_i rel args
    simp only [premToPrem?, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at accepted
    obtain ⟨xs, ok, rfl⟩ := accepted
    obtain ⟨ys, ok', same⟩ := terms (B := B) env args xs ok
    exact ⟨.query (mkAtom rel ys), by simp [premToPrem?, ok'], by simp [ports, goal, same]⟩

private theorem premises (env : List String) (ps : List OSLF.MeTTaIL.Syntax.Premise)
    (xs : List (FPremise A)) (accepted : premsToPrems? env ps = some xs) :
    ∃ ys : List (FPremise B), premsToPrems? env ps = some ys ∧ ys.map ports = xs.map ports := by
  induction ps generalizing xs with
  | nil =>
    simp only [premsToPrems?, Option.some.injEq] at accepted
    subst xs
    exact ⟨[], rfl, rfl⟩
  | cons p ps ih =>
    simp only [premsToPrems?, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at accepted
    obtain ⟨x, hx, rest, hr, rfl⟩ := accepted
    obtain ⟨y, hy, left⟩ := premise (B := B) env p x hx
    obtain ⟨ys, hys, right⟩ := ih rest hr
    exact ⟨y :: ys, by simp [premsToPrems?, hy, hys], by simp [left, right]⟩

private def check (rhs : List ℕ) : List ℕ → List (List ℕ × List ℕ) → Bool
  | known, [] => rhs.all known.contains
  | known, (need, give) :: rest => need.all known.contains && check rhs (known ++ give) rest

private theorem bound (r : FTerm A) (known : List ℕ) (ps : List (FPremise A)) :
    boundOkBool known ps r = check (termVars r) known (ps.map ports) := by
  induction ps generalizing known with
  | nil => rfl
  | cons p ps ih => cases p <;> simp [boundOkBool, ports, check, ih]

/-- A successful reading at any one label type reads at every other.
Its variable dependencies, and thus the check result, are unchanged. -/
theorem reindex_rule (r : RewriteRule) {x : FModuleRule A}
    (accepted : rewriteRuleToModuleRule? r = some x) :
    ∃ y : FModuleRule B, rewriteRuleToModuleRule? r = some y ∧
      rangeRestrictedBool y = rangeRestrictedBool x := by
  unfold rewriteRuleToModuleRule? at accepted ⊢
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard, Option.pure_def] at accepted
  obtain ⟨_, ok, accepted⟩ := accepted
  split at accepted
  · next _ _ lhs =>
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at accepted
    obtain ⟨l, hl, ps, hp, t, ht, rfl⟩ := accepted
    obtain ⟨l', hl', left⟩ := term (B := B) _ _ _ hl
    obtain ⟨ps', hp', middle⟩ := premises (B := B) _ _ _ hp
    obtain ⟨t', ht', right⟩ := term (B := B) _ _ _ ht
    refine ⟨⟨l', ps', t'⟩, ?_, ?_⟩
    · simp [guard, lhs] at ok hl' ⊢
      simp_all
    · simp only [rangeRestrictedBool, bound, left, middle, right]
  · contradiction

private theorem validated_at (P : RewriteRule → Bool) (rules : List RewriteRule)
    (shape : rules.all (fun r =>
      (rewriteRuleToModuleRule? (L := Fin rules.length) r).isSome && P r) = true)
    (restricted : allRangeRestrictedBool rules = true) (r : RewriteRule) (hr : r ∈ rules) :
    ((rewriteRuleToModuleRule? (L := B) r).isSome && P r) = true ∧
      rangeRestrictedBool ((rewriteRuleToModuleRule? (L := B) r).getD fallbackRule) = true := by
  have accepted := List.all_eq_true.mp shape r hr
  simp only [Bool.and_eq_true, Option.isSome_iff_exists] at accepted
  obtain ⟨⟨x, hx⟩, check⟩ := accepted
  have original := List.all_eq_true.mp restricted r hr
  obtain ⟨y, hy, same⟩ := reindex_rule (B := B) r hx
  simp only [hx, Option.getD_some] at original
  simp [hy, check, same, original]

/-- Structural checks compose over concatenation. The parameter `P`
allows an application to impose additional conditions on each source rule. -/
theorem checked_append (P : RewriteRule → Bool) (left right : List RewriteRule)
    (leftShape : left.all (fun r =>
      (rewriteRuleToModuleRule? (L := Fin left.length) r).isSome && P r) = true)
    (leftRange : allRangeRestrictedBool left = true)
    (rightShape : right.all (fun r =>
      (rewriteRuleToModuleRule? (L := Fin right.length) r).isSome && P r) = true)
    (rightRange : allRangeRestrictedBool right = true) :
    (left ++ right).all (fun r =>
      (rewriteRuleToModuleRule? (L := Fin (left ++ right).length) r).isSome && P r) = true ∧
      allRangeRestrictedBool (left ++ right) = true := by
  have both (r : RewriteRule) (hr : r ∈ left ++ right) :
      ((rewriteRuleToModuleRule? (L := Fin (left ++ right).length) r).isSome && P r) = true ∧
        rangeRestrictedBool
          ((rewriteRuleToModuleRule? (L := Fin (left ++ right).length) r).getD fallbackRule) = true := by
    rcases List.mem_append.mp hr with l | r'
    · exact validated_at P left leftShape leftRange r l
    · exact validated_at P right rightShape rightRange r r'
  exact ⟨List.all_eq_true.mpr (fun r h => (both r h).1),
    List.all_eq_true.mpr (fun r h => (both r h).2)⟩

#print axioms reindex_rule
#print axioms checked_append

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
