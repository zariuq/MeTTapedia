module

public import Mettapedia.GSLT.Compilation.Correctness.OpenTypingSearch
public import Mettapedia.OSLF.MeTTaIL.Substitution

/-!
# The level-zero fragment of open typing search

Only explicit substitutions need a guessed domain type. Every
other branch of the search reads the expected sort or a declared
parameter. This includes raw schemas with open collection tails.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.VerifiedAssignments

open Mettapedia.OSLF.MeTTaIL Syntax
open Substitution (noExplicitSubst allNoExplicitSubst)
open Mettapedia.GSLT.LanguageDef.WellSorted
open OpenTypingSearch Test

variable {l : LanguageDef.Source} {F : FreeTypeContext} {Γ : List TypeExpr}
    {x : Pattern} {xs : List Pattern} {t : TypeExpr} {ps : List TermParam}
    {p : TermParam} {r : GrammarRule} {k : CollType} {n : Nat}

private theorem cases_some {A B : Type} {v : Option A} {a : A} (ok : v = some a)
    (absent : v = none → B) (present : ∀ b, v = some b → B) :
    Option.casesOn (motive := fun w => v = w → B) v absent present rfl = present a ok := by
  subst v
  rfl

private theorem transported_run {A : Type} {a b : A} (P : A → Prop) (h : a = b)
    (test : b = a → Test (P a)) (eq : b = b) :
    (Eq.ndrec (motive := fun c => b = c → Test (P c)) test h eq).run =
      (test h.symm).run := by
  cases h
  rfl

theorem parameter_now {E : TypeExpr → Prop} {test : ∀ t, Test (E t)}
    (repr : MatchesParameterRepresentation p x) (ok : parameterType? p = some t)
    (value : (test t).run n) : (parameter p x E test).run n := by
  unfold parameter
  rw [cases_some ok,transported_run (fun y => ∃ a, MatchesParameterRepresentation p x ∧ y = some a ∧ E a) ok.symm]
  simp [via,both,exactTest,repr,value]

theorem declared_now {E : TypeExpr → Prop} {test : ∀ t, Test (E t)}
    {s : TypeExpr} (ok : bareCollectionElementType? r k s = some t)
    (value : (test t).run n) : (declared r k s E test).run n := by
  unfold declared
  rw [cases_some ok,transported_run (fun y => ∃ a, y = some a ∧ E a) ok.symm]
  exact value

mutual
theorem typed_now {Γ : List TypeExpr} {x : Pattern} {t : TypeExpr} (n : Nat) (h : HasType l F Γ x t) (plain : noExplicitSubst x) :
    (typed l F Γ x t).run n := by
  cases h with
  | bvar atSlot => simp [typed,via,exactTest,atSlot]
  | fvar atName => simp [typed,via,exactTest,atName]
  | @constructor _ rule _ member notBare children =>
    rw [typed]
    simp only [via,among,both,exactTest,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨rule,member,⟨rfl,rfl,fun hit => notBare ((usesBareCollection?_eq_true_iff _).mp hit)⟩,
      arguments_now n children (by simpa only [noExplicitSubst] using plain)⟩
  | lambda body =>
    rw [typed]
    exact (typed_now n body (by simpa only [noExplicitSubst] using plain) : (typed _ _ _ _ _).run n = true)
  | multiLambda body =>
    rw [typed]
    exact (typed_now n body (by simpa only [noExplicitSubst] using plain) : (typed _ _ _ _ _).run n = true)
  | subst => simp [noExplicitSubst] at plain
  | collection children =>
    rw [typed]
    simp only [via,either,Bool.or_eq_true]
    left
    simp [direct,via,both,exactTest,
      elements_now n children (by simpa only [noExplicitSubst] using plain)]
  | @collectionConstructor _ rule _ _ _ _ _ member shape children =>
    rw [typed]
    simp only [via,either,among,Bool.or_eq_true,List.any_eq_true]
    right
    refine ⟨rule,member,declared_now ?_ (elements_now n children ?_)⟩
    · exact (bareCollectionElementType?_eq_some_iff _ _ _ _).mpr ⟨rfl,_,shape⟩
    · simpa only [noExplicitSubst] using plain

theorem arguments_now {Γ : List TypeExpr} {xs : List Pattern} {ps : List TermParam}
    (n : Nat) (h : ArgumentsHaveTypes l F Γ xs ps)
    (plain : allNoExplicitSubst xs) : (arguments l F Γ xs ps).run n := by
  cases h with
  | nil => rfl
  | cons repr ok head tail =>
    simp only [allNoExplicitSubst,Bool.and_eq_true] at plain
    rw [arguments]
    exact Bool.and_eq_true_iff.mpr ⟨parameter_now repr ok (typed_now n head plain.1),
      arguments_now n tail plain.2⟩

theorem elements_now {Γ : List TypeExpr} {xs : List Pattern} {t : TypeExpr}
    (n : Nat) (h : ElementsHaveType l F Γ xs t)
    (plain : allNoExplicitSubst xs) : (elements l F Γ xs t).run n := by
  cases h with
  | nil => rfl
  | cons head tail =>
    simp only [allNoExplicitSubst,Bool.and_eq_true] at plain
    rw [elements]
    exact Bool.and_eq_true_iff.mpr ⟨typed_now n head plain.1,elements_now n tail plain.2⟩
end

theorem at_zero (plain : noExplicitSubst x) :
    (typed l F Γ x t).run 0 ↔ HasType l F Γ x t :=
  ⟨(typed l F Γ x t).sound 0,fun h => typed_now 0 h plain⟩

#print axioms at_zero

end Mettapedia.GSLT.Compilation.Correctness.VerifiedAssignments
