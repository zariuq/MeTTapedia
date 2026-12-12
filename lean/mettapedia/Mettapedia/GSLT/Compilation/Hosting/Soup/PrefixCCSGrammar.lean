module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.PrefixCCSLanguage

/-!
# Prefix CCS: the sorted closed patterns are the grammar's

The converse of `Ccs.admissible_of_isProc`. With no free variable typed, a pattern typed at a sort of prefix CCS,
with no pending substitution and no open collection tail, is a pattern of the grammar (`Ccs.kinds_of_typed`):

* `Ccs.isProc_iff_admissible` and `Ccs.isName_iff_admissible`: the processes and the names are exactly the sorted
  closed patterns of their sorts;
* `Ccs.hosted_iff_admissible`: the classes the hosting of the language relates are exactly the classes of sorted
  closed patterns of sort `Proc`.

Each hypothesis is needed: a free variable typed `Proc` is sorted and is no process (`Ccs.fvar_admissible`,
`Ccs.fvar_not_proc`); a bag with an open tail is typed `Proc` and is no process (`Ccs.openTail_typed`,
`Ccs.openTail_not_proc`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Soup

open Mettapedia.GSLT
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.ContextualStep (BasePremiseEvaluator)
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.BagNormalForm
open Mettapedia.GSLT.Compilation.BagRewritesOnTheStep (bag)

namespace Ccs

/-! ## Inversion of typing -/

section Inversion

variable {free : FreeTypeContext} {bound : List TypeExpr}

theorem sizeOf_lt_apply {label : String} {arguments : List Pattern} {x : Pattern} (inside : x ∈ arguments) :
    sizeOf x < sizeOf (Pattern.apply label arguments) := by
  have smaller := List.sizeOf_lt_of_mem inside
  simp only [Pattern.apply.sizeOf_spec]
  omega

theorem sizeOf_lt_collection {kind : CollType} {elements : List Pattern} {rest : Option String} {x : Pattern}
    (inside : x ∈ elements) : sizeOf x < sizeOf (Pattern.collection kind elements rest) := by
  have smaller := List.sizeOf_lt_of_mem inside
  simp only [Pattern.collection.sizeOf_spec]
  omega

theorem arguments_one {arguments : List Pattern} {n : String} {t : TypeExpr}
    (typed : ArgumentsHaveTypes ccsPrefix free bound arguments [.simple n t]) :
    ∃ a, arguments = [a] ∧ HasType ccsPrefix free bound a t := by
  cases typed with
  | cons _ expected first rest =>
      cases rest
      simp only [parameterType?, Option.some.injEq] at expected
      subst expected
      exact ⟨_, rfl, first⟩

theorem arguments_two {arguments : List Pattern} {n₁ n₂ : String} {t₁ t₂ : TypeExpr}
    (typed : ArgumentsHaveTypes ccsPrefix free bound arguments [.simple n₁ t₁, .simple n₂ t₂]) :
    ∃ a b, arguments = [a, b] ∧ HasType ccsPrefix free bound a t₁ ∧ HasType ccsPrefix free bound b t₂ := by
  cases typed with
  | cons _ expected₁ first rest =>
      cases rest with
      | cons _ expected₂ second rest =>
          cases rest
          simp only [parameterType?, Option.some.injEq] at expected₁ expected₂
          subst expected₁ expected₂
          exact ⟨_, _, rfl, first, second⟩

end Inversion

/-! ## The converse of `admissible_of_isProc` -/

/-- **A typed closed object pattern of a sort of prefix CCS is a pattern of the grammar**: a process at `Proc`, a
name at `Name`. -/
theorem kinds_of_typed {free : FreeTypeContext} (closed : ∀ name, free name = none) (p : Pattern)
    {type : TypeExpr} (typed : HasType ccsPrefix free [] p type) (object : isObjectPattern p = true) :
    (type = .base "Proc" → IsProc p) ∧ (type = .base "Name" → IsName p) := by
  suffices bounded : ∀ (n : ℕ) (p : Pattern), sizeOf p < n → ∀ {type : TypeExpr},
      HasType ccsPrefix free [] p type → isObjectPattern p = true →
        (type = .base "Proc" → IsProc p) ∧ (type = .base "Name" → IsName p) from
    bounded _ p (Nat.lt_succ_self _) typed object
  intro n
  induction n with
  | zero => exact fun _ small => absurd small (Nat.not_lt_zero _)
  | succ n ih =>
      intro p small type typed object
      have recurse : ∀ (x : Pattern) {t : TypeExpr}, sizeOf x < sizeOf p → HasType ccsPrefix free [] x t →
          isObjectPattern x = true → (t = .base "Proc" → IsProc x) ∧ (t = .base "Name" → IsName x) :=
        fun x _ smaller => ih x (by omega)
      cases p with
      | bvar _ =>
          cases typed with
          | bvar found => simp at found
      | fvar _ =>
          cases typed with
          | fvar found => simp [closed] at found
      | apply label arguments =>
          simp only [isObjectPattern, isObjectPatternList_iff] at object
          cases typed with
          | constructor member bare args =>
              simp only [ccsPrefix, List.mem_cons, List.mem_nil_iff, or_false] at member
              rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · cases args
                exact ⟨fun _ => .nil, fun same => by simp at same⟩
              · exact absurd ⟨_, _, _, rfl⟩ bare
              · obtain ⟨a, q, rfl, typedA, typedQ⟩ := arguments_two args
                exact ⟨fun _ => .act
                    ((recurse a (sizeOf_lt_apply (by simp)) typedA (object a (by simp))).2 rfl)
                    ((recurse q (sizeOf_lt_apply (by simp)) typedQ (object q (by simp))).1 rfl),
                  fun same => by simp at same⟩
              · obtain ⟨a, q, rfl, typedA, typedQ⟩ := arguments_two args
                exact ⟨fun _ => .coact
                    ((recurse a (sizeOf_lt_apply (by simp)) typedA (object a (by simp))).2 rfl)
                    ((recurse q (sizeOf_lt_apply (by simp)) typedQ (object q (by simp))).1 rfl),
                  fun same => by simp at same⟩
              · obtain ⟨q, rfl, typedQ⟩ := arguments_one args
                exact ⟨fun _ => .tau ((recurse q (sizeOf_lt_apply (by simp)) typedQ (object q (by simp))).1 rfl),
                  fun same => by simp at same⟩
              · cases args
                exact ⟨fun same => by simp at same, fun _ => .zero⟩
              · obtain ⟨a, rfl, typedA⟩ := arguments_one args
                exact ⟨fun same => by simp at same,
                  fun _ => .next ((recurse a (sizeOf_lt_apply (by simp)) typedA (object a (by simp))).2 rfl)⟩
      | lambda _ _ =>
          cases typed
          exact ⟨nofun, nofun⟩
      | multiLambda _ _ _ =>
          cases typed
          exact ⟨nofun, nofun⟩
      | subst _ _ => simp [isObjectPattern] at object
      | collection _ elements rest =>
          simp only [isObjectPattern, Bool.and_eq_true, Option.isNone_iff_eq_none, isObjectPatternList_iff]
            at object
          obtain ⟨rfl, objects⟩ := object
          cases typed with
          | collection _ => exact ⟨nofun, nofun⟩
          | collectionConstructor member bare elementsTyped =>
              simp only [ccsPrefix, List.mem_cons, List.mem_nil_iff, or_false] at member
              rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · simp [GrammarRule.bareParams] at bare
              · simp only [GrammarRule.bareParams, List.cons.injEq, TermParam.simple.injEq,
                  TypeExpr.collection.injEq, and_true] at bare
                obtain ⟨-, rfl, rfl⟩ := bare
                refine ⟨fun _ => IsProc.par fun element inside => ?_, fun same => by simp at same⟩
                exact (recurse element (sizeOf_lt_collection inside)
                  (elementsHaveType_iff.mp elementsTyped element inside) (objects element inside)).1 rfl
              all_goals simp [GrammarRule.bareParams] at bare

/-- **The processes are the sorted closed patterns of sort `Proc`.** -/
theorem isProc_iff_admissible {free : FreeTypeContext} (closed : ∀ name, free name = none) {p : Pattern} :
    IsProc p ↔ Admissible ccsPrefix free [] (.base "Proc") p :=
  ⟨admissible_of_isProc, fun sorted => (kinds_of_typed closed p sorted.typed sorted.object).1 rfl⟩

/-- **The names are the sorted closed patterns of sort `Name`.** -/
theorem isName_iff_admissible {free : FreeTypeContext} (closed : ∀ name, free name = none) {a : Pattern} :
    IsName a ↔ Admissible ccsPrefix free [] (.base "Name") a :=
  ⟨admissible_of_isName, fun sorted => (kinds_of_typed closed a sorted.typed sorted.object).2 rfl⟩

/-- The empty context types no free variable. -/
theorem empty_closed : ∀ name, FreeTypeContext.empty name = none := fun _ => rfl

/-- **The classes hosted are exactly the classes of the sorted closed patterns of sort `Proc`.** -/
theorem hosted_iff_admissible (base : BasePremiseEvaluator) (a : (ownSource base).Term) :
    (∃ t, (hostingOfLanguage base).related a t) ↔
      ∃ p, Admissible ccsPrefix FreeTypeContext.empty [] (.base "Proc") p ∧ classOfPattern base p = a := by
  constructor
  · rintro ⟨t, related⟩
    obtain ⟨p, holds, rfl⟩ := related_isProc base related
    exact ⟨p, admissible_of_isProc holds, rfl⟩
  · rintro ⟨p, sorted, rfl⟩
    obtain ⟨u, -, related⟩ := hosts_every_process base ((isProc_iff_admissible empty_closed).mpr sorted)
    exact ⟨_, related⟩

/-! ## Each hypothesis is needed -/

/-- A free context that types `x` as a process. -/
def typesX : FreeTypeContext := fun name => if name = "x" then some (.base "Proc") else none

/-- **Negative**: with `x` typed `Proc`, the pattern `x` is sorted at `Proc`, -/
theorem fvar_admissible : Admissible ccsPrefix typesX [] (.base "Proc") (.fvar "x") :=
  ⟨HasType.fvar (by simp [typesX]), rfl, rfl⟩

/-- and it is no process. -/
theorem fvar_not_proc : ¬ IsProc (.fvar "x") := fun holds => by cases holds

/-- **Negative**: a bag with an open tail is typed `Proc`, -/
theorem openTail_typed : HasType ccsPrefix FreeTypeContext.empty [] (.collection .hashBag [] (some "rest"))
    (.base "Proc") :=
  HasType.collectionConstructor (rule := parRule) (List.getElem_mem _) rfl (.nil _ _)

/-- and it is no process. -/
theorem openTail_not_proc : ¬ IsProc (.collection .hashBag [] (some "rest")) := fun holds => by cases holds

end Ccs

#print axioms Ccs.kinds_of_typed
#print axioms Ccs.isProc_iff_admissible
#print axioms Ccs.isName_iff_admissible
#print axioms Ccs.hosted_iff_admissible
#print axioms Ccs.fvar_admissible
#print axioms Ccs.fvar_not_proc
#print axioms Ccs.openTail_typed
#print axioms Ccs.openTail_not_proc

end Mettapedia.GSLT.Compilation.Hosting.Soup
