module

public import Mettapedia.GSLT.LanguageDef.ConstructorLaws.Definitions
public import Mettapedia.GSLT.LanguageDef.CollectionPartsControls

import all Mathlib.Data.List.Sort
import all Batteries.Data.List.Basic

/-!
# Lists of steps: examples

*The list is computed from the term:*

* In the ρ-calculus `@0?.{*x}` and `@(*(@0))!(0)` communicate, although the names are written in two ways
  (`Rho.two_ways`). With two different names nothing happens. This follows from the empty list, for all the infinitely
  many ways to write the names (`Rho.waits`).
* A left side can contain a constructor that has a law. `{@(p)!(q) | ...rest} ~> {p | ...rest}` takes `@0!(0)` to `0`
  and to `*(@0)`, because `@0` is also `@(*(@0))` (`Rho.unquoted`).
* Contexts can stand anywhere, also below binders. With `{a | b} ~> c`, which needs two members of three,
  `new(^x.f({a | b | d}))` goes to `new(^x.f({c | d}))` (`Contexts.below`).

*With an equation that does not cancel*, `a = b`, and `b ~> c`, the term `a` is equal to one other term. Its step is in
the list of this one (`Renamed.all_steps`). If a term is equal to infinitely many, see `EndlessClasses`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ConstructorLaws.Controls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.MeTTaIL.DerivedContexts
open LayeredDefinition (local_engine)
open CollectionParts (StepIn EqualIn)

/-- No condition of these definitions is answered from outside. -/
abbrev base : BasePremiseEvaluator := engineBasePremises RelationEnv.empty

/-! ## The ρ-calculus -/

namespace Rho

open Mettapedia.GSLT.Corpus (rho)

/-- `@` cancels `*`, and `0` is the unit of the composition. -/
abbrev laws : Laws := Laws.declared rho

theorem searchable : Searchable base rho laws := searchable_of_check (local_engine _) (by decide +kernel)

abbrev zero : Pattern := .apply "PZero" []
abbrev quote (process : Pattern) : Pattern := .apply "NQuote" [process]
abbrev drop (name : Pattern) : Pattern := .apply "PDrop" [name]

/-- `name?.{body}`. -/
abbrev listen (name body : Pattern) : Pattern := .apply "PInput" [name, .lambda none body]

/-- `name!(message)`. -/
abbrev send (name message : Pattern) : Pattern := .apply "POutput" [name, message]

abbrev bag (terms : List Pattern) : Pattern := .collection .hashBag terms none

/-- **`{@0?.{*x} | @(*(@0))!(0)}` has one step**, to `*(@0)`: both names are one. -/
theorem two_ways : laws.steps base rho
    (bag [listen (quote zero) (drop (.bvar 0)), send (quote (drop (quote zero))) zero]) = [drop (quote zero)] := by
  decide +kernel

/-- **`{@0?.{*x} | @(@0!(0))!(0)}` has no step**: no two ways to write the names are the same. -/
theorem waits {bound : List TypeExpr} {type : TypeExpr} (next : Pattern) : ¬ StepIn base rho bound type
    (bag [listen (quote zero) (drop (.bvar 0)), send (quote (send (quote zero) zero)) zero]) next :=
  no_step searchable (by decide +kernel) next

/-- `{@(p)!(q) | ...rest} ~> {p | ...rest}`. -/
def takeQuote : RewriteRule where
  name := "TakeQuote"
  typeContext := [("p", .base "Proc"), ("q", .base "Proc"), ("rest", .collection .hashBag (.base "Proc"))]
  premises := []
  left := .collection .hashBag [.apply "POutput" [.apply "NQuote" [.fvar "p"], .fvar "q"]] (some "rest")
  right := .collection .hashBag [.fvar "p"] (some "rest")

/-- The terms and the equation of the ρ-calculus with this rewrite. -/
def quoting : LanguageDef.Source := { rho with rewrites := [takeQuote] }

/-- **Both readings of a name are found**: `@0!(0)` goes to `0`, and as `@(*(@0))!(0)` to `*(@0)`. -/
theorem unquoted : laws.check quoting = true ∧
    laws.steps base quoting (send (quote zero) zero) = [zero, drop (quote zero)] := by
  constructor <;> decide +kernel

end Rho

/-! ## Contexts elsewhere -/

namespace Contexts

open CollectionParts.Controls (toy takes through a b c d f bag)

/-- `if S ~> T then f(S) ~> f(T)`. -/
def inside : RewriteRule where
  name := "Inside"
  typeContext := [("S", .base "P"), ("T", .base "P")]
  premises := [.congruence (.fvar "S") (.fvar "T")]
  left := .apply "f" [.fvar "S"]
  right := .apply "f" [.fvar "T"]

/-- `if S ~> T then new(^x.S) ~> new(^x.T)`. -/
def under : RewriteRule where
  name := "Under"
  typeContext := [("S", .base "P"), ("T", .base "P")]
  premises := [.congruence (.fvar "S") (.fvar "T")]
  left := .apply "new" [.lambda none (.fvar "S")]
  right := .apply "new" [.lambda none (.fvar "T")]

/-- `{a | b} ~> c`, and steps go through collections, `f` and `new`. -/
def nested : LanguageDef.Source := toy .hashBag [through .hashBag, inside, under, takes .hashBag [a, b] none c]

abbrev laws : Laws := Laws.declared nested

theorem searchable : Searchable base nested laws := searchable_of_check (local_engine _) (by decide +kernel)

abbrev new (body : Pattern) : Pattern := .apply "new" [.lambda none body]

/-- **A part of two members, below other constructors and binders.** -/
theorem below : laws.steps base nested (new (f (bag [a, b, d]))) = [new (f (bag [c, d]))] := by decide_cbv

/-- Nothing is found where `b` is missing. -/
theorem nothing {bound : List TypeExpr} {type : TypeExpr} (next : Pattern) :
    ¬ StepIn base nested bound type (new (f (bag [a, d, a]))) next := no_step searchable (by decide +kernel) next

end Contexts

/-! ## Another equation, and finitely many equal terms -/

namespace Renamed

open CollectionParts.Controls (constant a b c)
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (orientedRule)
open Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution (applyBindingsForRule_eq_syntactic)
open EquationSemantics WellSorted SortedRewriting

/-- `a = b`. -/
def same : Equation where
  name := "Same"
  typeContext := []
  premises := []
  left := a
  right := b

/-- `b ~> c`. -/
def go : RewriteRule where
  name := "Go"
  typeContext := []
  premises := []
  left := b
  right := c

/-- The constants `a`, `b` and `c`, with `a = b` and `b ~> c`. -/
def renamed : LanguageDef.Source where
  name := "Renamed"
  types := ["P"]
  terms := [constant "a", constant "b", constant "c"]
  equations := [same]
  rewrites := [go]

abbrev laws : Laws := Laws.declared renamed

theorem readable : Readable base renamed laws where
  unordered := by decide +kernel
  apart := by decide +kernel
  reads := by decide +kernel
  answers := local_engine _
  respects := by
    intro rewrite listed condition inside
    simp only [renamed, List.mem_singleton] at listed
    subst listed
    cases inside

/-- The equation leads from `a` to `b` and back, and nowhere else. -/
theorem uses_of_equation {first second : Pattern}
    (step : SortedEquationContextStep base renamed [] (.base "P") first second) :
    (first = a ∧ second = b) ∨ (first = b ∧ second = a) ∨
      (∃ body replacement, first = .subst body replacement) ∧ ∃ body replacement, second = .subst body replacement := by
  have constants : ∀ rule ∈ renamed.terms, rule.params = [] ∧ rule.algebra? = none := by
    intro rule listed
    simp only [renamed, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have untyped : ∀ {rule : GrammarRule} {kind : CollType} {terms : List Pattern}, rule ∈ renamed.terms →
      ¬ CollectionTypedAt renamed rule kind terms := by
    rintro rule kind terms listed ⟨_, member, _⟩
    rw [(constants rule listed).1] at member
    cases member
  have undeclared : ∀ {rule : GrammarRule} {kind : CollType} {algebra : CollectionAlgebra},
      ¬ AlgebraRule renamed rule kind algebra := fun declared => by
    have := declared.declared
    rw [(constants _ declared.authored).2] at this
    cases this
  cases step with
  | inContext context selected _ law =>
    generalize sort : TypeExpr.base "P" = type at selected
    cases selected with
    | here _ =>
      rcases law with ⟨_, law⟩ | derived
      · cases law with
        | @oriented equation orientation _ _ _ _ _ listed _ _ matched premises _ _ _ made =>
          obtain rfl : equation = same := by simpa [renamed] using (show equation ∈ renamed.equations from listed)
          rw [applyBindingsForRule_eq_syntactic] at made
          cases orientation with
          | forward =>
            simp only [orientedRule, same] at matched made
            cases matchPattern_sound matched with
            | apply one _ =>
              cases one
              exact .inl ⟨rfl, by rw [OneHoleContext.fill, ← made]; simp [applyRuleBindings]⟩
          | reverse =>
            simp only [orientedRule, same] at matched made
            cases matchPattern_sound matched with
            | apply one _ =>
              cases one
              exact .inr (.inl ⟨rfl, by rw [OneHoleContext.fill, ← made]; simp [applyRuleBindings]⟩)
        | @declared equation _ _ _ _ _ _ listed raw _ _ _ _ _ _ _ _ =>
          obtain rfl : equation = same := by simpa [renamed] using (show equation ∈ renamed.equations from listed)
          exact absurd raw (by decide +kernel)
      · cases derived with
        | bagPerm listed typed _ | setPerm listed typed _ | setDedup listed typed =>
          exact absurd typed (untyped listed)
        | flatten declared _ _ | singleton declared _ _ | unitElim declared _ _ | emptyUnit declared _ =>
          exact absurd declared undeclared
    | application listed _ _ split _ _ _ => simp [(constants _ listed).1] at split
    | collectionConstructor listed shape _ _ =>
      unfold GrammarRule.bareParams at shape
      rw [(constants _ listed).1] at shape
      split at shape <;> cases shape
    | substBody _ _ | substReplacement _ _ => exact .inr (.inr ⟨⟨_, _, rfl⟩, _, _, rfl⟩)
    | lambda _ | multiLambda _ | collection _ _ => cases sort

/-- **The step of `a` is in the list of `b`**, and each step of `a` ends at a term that is equal to `c`. -/
theorem all_steps : laws.steps base renamed a = [] ∧ laws.steps base renamed b = [c] ∧
    ∀ next, StepIn base renamed [] (.base "P") a next →
      ∃ target, laws.canonical target = c ∧ EqualIn base renamed [] (.base "P") target next := by
  refine ⟨by decide +kernel, by decide +kernel, fun next step => ?_⟩
  have constant : ∀ {term : Pattern}, term ∈ [a, b] → ∀ body replacement,
      laws.canonical (.subst body replacement) ≠ laws.canonical term := by
    intro term inside body replacement
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl <;> simp [Laws.canonical, Laws.cancel, Laws.canonicalList]
  obtain ⟨term, inside, target, listed, done⟩ := class_listed readable (by decide +kernel) (terms := [a, b]) (by
      intro term inside one two known step
      rcases step with step | step <;>
        rcases uses_of_equation step with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨⟨_, _, left⟩, _, _, right⟩
      · exact ⟨b, by simp, rfl⟩
      · exact ⟨a, by simp, rfl⟩
      · subst left; exact absurd known (constant inside _ _)
      · exact ⟨a, by simp, rfl⟩
      · exact ⟨b, by simp, rfl⟩
      · subst right; exact absurd known (constant inside _ _)) ⟨a, by simp, rfl⟩ step
  refine ⟨target, ?_, done⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl
  · rw [show laws.steps base renamed a = [] by decide +kernel] at listed
    cases listed
  · rw [show laws.steps base renamed b = [c] by decide +kernel] at listed
    exact List.mem_singleton.mp listed

end Renamed

end Mettapedia.GSLT.LanguageDef.ConstructorLaws.Controls
