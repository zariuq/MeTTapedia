module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.WorldAllocation
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.PermutationPresentations
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.LocalModalSearch
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.Hints

/-!
# Asking about worlds with a supplied atom service

The relation supplied here is part of the reading. The scoped rule
search still performs matching and instantiation, so a fresh allocation
can return other data, consume several occurrences, or open a continuation.
Plain bag questions also use this procedure when no rule-based shortcut
is licensed. Exhausting either the orderings or the local proof search
cannot justify a negative answer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.WorldAllocation

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Engine (RelationEnv)

def bagAnswer (env : RelationEnv) (lang : LanguageDef.Source) (fuel : ℕ) (f : Formula 0) (t : Pattern)
    (budget : ℕ) : Answer :=
  if empty : lang.equations = [] then
    if plain : lang.hasAlgebraDeclarations = false then
      let forms := PermutationPresentations.forms env empty plain budget fuel
      let decide := LocalModalSearch.bounded (LocalModalSearch.compact forms.canonical (ownSuccessors forms))
        (namedDecider forms.canon forms.domain forms.canonical) budget
      askWith env (signatureOf lang) lang fuel f t decide none budget (some forms)
    else askFound env lang fuel f t 0 budget
  else askFound env lang fuel f t 0 budget

private theorem bag_spec {env : RelationEnv} {lang : LanguageDef.Source} {fuel : ℕ}
    {f : Formula 0} {t : Pattern} {budget : ℕ} {e : Evidence} :
    (bagAnswer env lang fuel f t budget = .proved e →
      (referenceStructure env lang .syntax).sat Env.closed f t) ∧
    (bagAnswer env lang fuel f t budget = .refuted e →
      ¬ (referenceStructure env lang .syntax).sat Env.closed f t) := by
  unfold bagAnswer
  split_ifs
  · rename_i empty plain
    have compatible : FormsFor (some (PermutationPresentations.forms env empty plain budget fuel)) .syntax := rfl
    exact ⟨fun answer => askWith_proved compatible answer,fun answer => askWith_refuted compatible answer⟩
  all_goals exact ⟨fun answer => askFound_proved answer,fun answer => askFound_refuted answer⟩

theorem bag_proved {env : RelationEnv} {lang : LanguageDef.Source} {fuel : ℕ}
    {f : Formula 0} {t : Pattern} {budget : ℕ} {e : Evidence}
    (answered : bagAnswer env lang fuel f t budget = .proved e) :
    (referenceStructure env lang .syntax).sat Env.closed f t := bag_spec.1 answered

theorem bag_refuted {env : RelationEnv} {lang : LanguageDef.Source} {fuel : ℕ}
    {f : Formula 0} {t : Pattern} {budget : ℕ} {e : Evidence}
    (answered : bagAnswer env lang fuel f t budget = .refuted e) :
    ¬ (referenceStructure env lang .syntax).sat Env.closed f t := bag_spec.2 answered

/-- All free atoms of the initial subject remain reserved even if the
first world mentions only some of them. -/
def answer (base : RelationEnv) (relation : String) (lang : LanguageDef.Source) (fuel : ℕ)
    (f : Formula 0) (t : Pattern) (budget : ℕ) : Answer :=
  bagAnswer (service (Substitution.freeVars t) relation base) lang fuel f t budget

theorem answer_proved {base : RelationEnv} {relation : String} {lang : LanguageDef.Source} {fuel : ℕ}
    {f : Formula 0} {t : Pattern} {budget : ℕ} {e : Evidence}
    (answered : answer base relation lang fuel f t budget = .proved e) :
    (referenceStructure (service (Substitution.freeVars t) relation base) lang .syntax).sat Env.closed f t :=
  bag_proved answered

theorem answer_refuted {base : RelationEnv} {relation : String} {lang : LanguageDef.Source} {fuel : ℕ}
    {f : Formula 0} {t : Pattern} {budget : ℕ} {e : Evidence}
    (answered : answer base relation lang fuel f t budget = .refuted e) :
    ¬ (referenceStructure (service (Substitution.freeVars t) relation base) lang .syntax).sat Env.closed f t :=
  bag_refuted answered

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.WorldAllocation
