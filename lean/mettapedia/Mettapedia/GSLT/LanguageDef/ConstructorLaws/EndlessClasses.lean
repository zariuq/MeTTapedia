module

public import Mettapedia.GSLT.LanguageDef.ConstructorLaws.Definitions

/-!
# When finitely many attempts show nothing

If the equations of a definition do more than cancel constructors, a term can be equal to infinitely many terms that no
law makes smaller. Then no fixed number of uses of the equations is enough. In the definition

`c(X, Y) = c(s(X), Y)` and `c(X, X) ~> done`

the term `c(0, n)` has a step for every number `n`, because it is equal to `c(n, n)`. But of all terms that fewer than
`n` uses of the equation reach, none has one (`late`). A search that stops earlier has found nothing, and there is
something. So it must not say that there is no step.

For some definitions with such equations no algorithm can tell at all whether one term goes to another in a step
(`stepModulo_not_decidable` in `Languages.PartrecMachine.UndecidableEquivalence`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ConstructorLaws.EndlessClasses

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.MeTTaIL.DerivedContexts
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (Orientation orientedRule)
open Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution (applyBindingsForRule_eq_syntactic)
open EquationSemantics
open WellSorted
open SortedRewriting
open CollectionParts (EqualIn StepIn Formed)

/-- A constructor with these parameters. -/
def constructor (label category : String) (params : List TermParam) : GrammarRule where
  label := label
  category := category
  params := params
  syntaxPattern := []

/-- `c(X, Y) = c(s(X), Y)`. -/
def climb : Equation where
  name := "Climb"
  typeContext := [("X", .base "N"), ("Y", .base "N")]
  premises := []
  left := .apply "c" [.fvar "X", .fvar "Y"]
  right := .apply "c" [.apply "s" [.fvar "X"], .fvar "Y"]

/-- `c(X, X) ~> done`. -/
def meet : RewriteRule where
  name := "Meet"
  typeContext := [("X", .base "N")]
  premises := []
  left := .apply "c" [.fvar "X", .fvar "X"]
  right := .apply "done" []

/-- Numbers `z` and `s(n)`, pairs of numbers `c(m, n)`, and `done`. -/
def climbing : LanguageDef.Source where
  name := "Climbing"
  types := ["N", "C"]
  terms := [constructor "z" "N" [], constructor "s" "N" [.simple "n" (.base "N")],
    constructor "c" "C" [.simple "m" (.base "N"), .simple "n" (.base "N")], constructor "done" "C" []]
  equations := [climb]
  rewrites := [meet]

/-- The number `n`. -/
def number : ℕ → Pattern
  | 0 => .apply "z" []
  | n + 1 => .apply "s" [number n]

/-- `c(m, n)`. -/
def pair (m n : ℕ) : Pattern := .apply "c" [number m, number n]

section Terms

variable {base : BasePremiseEvaluator}

theorem number_injective : ∀ {m n : ℕ}, number m = number n → m = n
  | 0, 0, _ => rfl
  | 0, _ + 1, same | _ + 1, 0, same => by simp [number] at same
  | m + 1, n + 1, same => by
      simp only [number, Pattern.apply.injEq, List.cons.injEq, and_true, true_and] at same
      rw [number_injective same]

theorem formed_number (n : ℕ) : Formed climbing [] (.base "N") (number n) := by
  have facts : HasType climbing FreeTypeContext.empty [] (number n) (.base "N") ∧
      (number n).hasCanonicalBinderMetadata = true ∧ isObjectPattern (number n) = true := by
    induction n with
    | zero =>
      refine ⟨.constructor (rule := constructor "z" "N" []) (by simp [climbing]) ?_ .nil, rfl, rfl⟩
      simp [UsesBareCollection, GrammarRule.bareParams, constructor]
    | succ n earlier =>
      refine ⟨.constructor (rule := constructor "s" "N" [.simple "n" (.base "N")]) (by simp [climbing]) ?_
        (.cons (expected := .base "N") trivial rfl earlier.1 .nil), ?_, ?_⟩
      · simp [UsesBareCollection, GrammarRule.bareParams, constructor]
      · simp [number, Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList, earlier.2.1]
      · simp [number, isObjectPattern, isObjectPatternList, earlier.2.2]
  exact ⟨facts.1, facts.2.1, facts.2.2, facts.1.isWellScopedAt⟩

theorem formed_pair (m n : ℕ) : Formed climbing [] (.base "C") (pair m n) := by
  obtain ⟨one, one', one'', _⟩ := formed_number m
  obtain ⟨two, two', two'', _⟩ := formed_number n
  have typed : HasType climbing FreeTypeContext.empty [] (pair m n) (.base "C") := by
    refine .constructor (rule := constructor "c" "C" [.simple "m" (.base "N"), .simple "n" (.base "N")])
      (by simp [climbing]) ?_ (.cons (expected := .base "N") trivial rfl one (.cons (expected := .base "N") trivial rfl
        two .nil))
    simp [UsesBareCollection, GrammarRule.bareParams, constructor]
  refine ⟨typed, ?_, ?_, typed.isWellScopedAt⟩
  · simp [pair, Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList, one', two']
  · simp [pair, isObjectPattern, isObjectPatternList, one'', two'']

/-- **One use of the equation** makes the first number one larger. -/
theorem climb_step (m n : ℕ) :
    SortedEquationContextStep base climbing [] (.base "C") (pair m n) (pair (m + 1) n) := by
  refine .inContext .hole (.here (formed_pair m n).1) (representationCompatible_of_not_binder _ (by simp) (by simp))
    (.inl ⟨0, ?_⟩)
  refine .oriented (equation := climb) (orientation := .forward) (scope := fun _ => [])
    (initialBindings := [("Y", number n), ("X", number m)]) (finalBindings := [("Y", number n), ("X", number m)])
    (.head _) (by decide +kernel) (formed_pair m n) ?_ (.nil _) (ruleTyping_of_check (by decide +kernel)) ?_ ?_ ?_
  · exact matchPattern_iff_matchRel.mpr (.apply (.cons .fvar (.cons .fvar .nil rfl) (by simp [mergeBindings])) rfl)
  · intro name type member
    have member : (name, type) ∈ climb.typeContext := (List.mem_filter.mp (List.mem_filter.mp member).1).1
    simp only [climb, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at member
    rcases member with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa [applyBindings] using formed_number m
    · simpa [applyBindings] using formed_number n
  · intro name member
    simp [orientedRule, climb, restNames, restNamesList] at member
  · rw [applyBindingsForRule_eq_syntactic]
    simp [applyRuleBindings, orientedRule, climb, applyBindings, number]

theorem equal_pairs (m n : ℕ) : EqualIn base climbing [] (.base "C") (pair 0 n) (pair m n) := by
  induction m with
  | zero => exact .refl _
  | succ m earlier => exact .trans _ _ _ earlier (.rel _ _ (climb_step m n))

/-! ## What the equation reaches -/

/-- No number contains a pair. -/
theorem no_pair_in_number {arguments : List Pattern} : ∀ (n : ℕ) (context : OneHoleContext),
    context.fill (.apply "c" arguments) ≠ number n
  | 0, .hole => by simp [OneHoleContext.fill, number]
  | 0, .apply _ before inner after => by simp [OneHoleContext.fill, number]
  | n + 1, .hole => by simp [OneHoleContext.fill, number]
  | n + 1, .apply label before inner after => by
      intro same
      simp only [OneHoleContext.fill, number, Pattern.apply.injEq] at same
      obtain ⟨_, same⟩ := same
      cases before with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at same
        exact no_pair_in_number n inner same.1
      | cons _ before => simp at same
  | 0, .lambda _ _ | 0, .multiLambda _ _ _ | 0, .substBody _ _ | 0, .substReplacement _ _
  | 0, .collection _ _ _ _ _ | _ + 1, .lambda _ _ | _ + 1, .multiLambda _ _ _ | _ + 1, .substBody _ _
  | _ + 1, .substReplacement _ _ | _ + 1, .collection _ _ _ _ _ => by simp [OneHoleContext.fill, number]

/-- A pair stands only at the top of a pair of numbers. -/
theorem pair_at_top {arguments : List Pattern} {m n : ℕ} {context : OneHoleContext}
    (same : context.fill (.apply "c" arguments) = pair m n) : context = .hole := by
  cases context with
  | hole => rfl
  | apply label before inner after =>
    simp only [OneHoleContext.fill, pair, Pattern.apply.injEq] at same
    have inside : inner.fill (.apply "c" arguments) ∈ [number m, number n] := by
      rw [← same.2]; exact List.mem_append_right _ List.mem_cons_self
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with inside | inside
    · exact absurd inside (no_pair_in_number m inner)
    · exact absurd inside (no_pair_in_number n inner)
  | _ => simp [OneHoleContext.fill, pair] at same

/-- The two sides of the equation, put together with some terms, in one order or the other. -/
theorem instance_shape {bound : List TypeExpr} {type : TypeExpr} {first second : Pattern}
    (law : SortedEquationGenerator base climbing bound type first second) : ∃ one two : Pattern,
      (first = .apply "c" [one, two] ∧ second = .apply "c" [.apply "s" [one], two]) ∨
        (first = .apply "c" [.apply "s" [one], two] ∧ second = .apply "c" [one, two]) := by
  rcases law with ⟨_, law⟩ | derived
  · cases law with
    | @oriented equation orientation _ initial final _ _ listed _ _ matched premises _ _ _ made =>
      obtain rfl : equation = climb := by simpa [climbing] using (show equation ∈ climbing.equations from listed)
      cases premises
      rw [applyBindingsForRule_eq_syntactic] at made
      cases orientation with
      | forward =>
        simp only [orientedRule, climb] at matched made
        cases matchPattern_sound matched with
        | apply one _ =>
          cases one with
          | cons here rest merged =>
            cases here
            cases rest with
            | cons here rest merged' =>
              cases here
              cases rest
              obtain rfl := Option.some.inj ((RestMatching.merge_nil _).symm.trans merged')
              simp [mergeBindings] at merged
              subst merged
              refine ⟨_, _, .inl ⟨rfl, ?_⟩⟩
              rw [← made]
              simp [applyRuleBindings, applyBindings]
      | reverse =>
        simp only [orientedRule, climb] at matched made
        cases matchPattern_sound matched with
        | apply one _ =>
          cases one with
          | cons here rest merged =>
            cases here with
            | apply inner _ =>
              cases inner with
              | cons here' rest' merged'' =>
                cases here'
                cases rest'
                obtain rfl := Option.some.inj ((RestMatching.merge_nil _).symm.trans merged'')
                cases rest with
                | cons here rest merged' =>
                  cases here
                  cases rest
                  obtain rfl := Option.some.inj ((RestMatching.merge_nil _).symm.trans merged')
                  simp [mergeBindings] at merged
                  subst merged
                  refine ⟨_, _, .inr ⟨rfl, ?_⟩⟩
                  rw [← made]
                  simp [applyRuleBindings, applyBindings]
    | @declared equation _ _ _ _ _ _ listed raw _ _ _ _ _ _ _ _ =>
      obtain rfl : equation = climb := by simpa [climbing] using (show equation ∈ climbing.equations from listed)
      exact absurd raw (by decide +kernel)
  · -- The definition has no collections.
    have plain : ∀ rule ∈ climbing.terms, rule.algebra? = none ∧
        ∀ parameter ∈ rule.params, ∀ kind, parameter.typeExpr.mentionsCollection kind = false := by
      intro rule listed
      simp only [climbing, List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl | rfl | rfl <;>
        simp [constructor, TermParam.typeExpr, TypeExpr.mentionsCollection]
    have untyped : ∀ {rule : GrammarRule} {kind : CollType} {terms : List Pattern}, rule ∈ climbing.terms →
        ¬ CollectionTypedAt climbing rule kind terms := by
      intro rule kind terms listed typed
      obtain ⟨parameter, member, mentions⟩ := typed.mentions
      rw [(plain rule listed).2 parameter member kind] at mentions
      cases mentions
    have undeclared : ∀ {rule : GrammarRule} {kind : CollType} {algebra : CollectionAlgebra},
        ¬ AlgebraRule climbing rule kind algebra := fun declared => by
      have := declared.declared
      rw [(plain _ declared.authored).1] at this
      cases this
    cases derived with
    | bagPerm listed typed _ | setPerm listed typed _ | setDedup listed typed => exact absurd typed (untyped listed)
    | flatten declared _ _ | singleton declared _ _ | unitElim declared _ _ | emptyUnit declared _ =>
      exact absurd declared undeclared

/-- **A use of the equation, in either direction**, leads from a pair to a pair with the same second number. The first
number grows by one at most. -/
theorem use_shape {m n : ℕ} {other : Pattern}
    (step : SortedEquationContextStep base climbing [] (.base "C") (pair m n) other ∨
      SortedEquationContextStep base climbing [] (.base "C") other (pair m n)) :
    ∃ m', m' ≤ m + 1 ∧ other = pair m' n := by
  -- What a pair with the first number `m` becomes.
  have moved : ∀ {one two : Pattern} {first second : Pattern},
      ((first = .apply "c" [one, two] ∧ second = .apply "c" [.apply "s" [one], two]) ∨
        (first = .apply "c" [.apply "s" [one], two] ∧ second = .apply "c" [one, two])) → first = pair m n →
          ∃ m', m' ≤ m + 1 ∧ second = pair m' n := by
    rintro one two first second (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) same
    · simp only [pair, Pattern.apply.injEq, List.cons.injEq, and_true, true_and] at same
      obtain ⟨rfl, rfl⟩ := same
      exact ⟨m + 1, le_rfl, rfl⟩
    · simp only [pair, Pattern.apply.injEq, List.cons.injEq, and_true, true_and] at same
      obtain ⟨same, rfl⟩ := same
      cases m with
      | zero => simp [number] at same
      | succ m =>
        simp only [number, Pattern.apply.injEq, List.cons.injEq, and_true, true_and] at same
        subst same
        exact ⟨m, by omega, rfl⟩
  rcases step with step | step
  · generalize start : pair m n = first at step
    cases step with
    | inContext context _ _ law =>
      obtain ⟨one, two, shape⟩ := instance_shape law
      have head : ∃ arguments, _ = Pattern.apply "c" arguments := shape.elim (fun both => ⟨_, both.1⟩)
        fun both => ⟨_, both.1⟩
      obtain ⟨arguments, head⟩ := head
      rw [head] at start
      obtain rfl := pair_at_top start.symm
      exact moved shape (by rw [head]; exact start.symm)
  · generalize start : pair m n = second at step
    cases step with
    | inContext context _ _ law =>
      obtain ⟨one, two, shape⟩ := instance_shape law
      have head : ∃ arguments, _ = Pattern.apply "c" arguments := shape.elim (fun both => ⟨_, both.2⟩)
        fun both => ⟨_, both.2⟩
      obtain ⟨arguments, head⟩ := head
      rw [head] at start
      obtain rfl := pair_at_top start.symm
      exact moved (shape.symm.imp And.symm And.symm) (by rw [head]; exact start.symm)

/-- What so many uses of the equations and laws reach, in either direction. -/
inductive Within (base : BasePremiseEvaluator) : ℕ → Pattern → Pattern → Prop where
  | start (term : Pattern) : Within base 0 term term
  | use {uses : ℕ} {term middle other : Pattern} (earlier : Within base uses term middle)
      (step : SortedEquationContextStep base climbing [] (.base "C") middle other ∨
        SortedEquationContextStep base climbing [] (.base "C") other middle) : Within base (uses + 1) term other

theorem within_shape {uses n : ℕ} {other : Pattern} (reached : Within base uses (pair 0 n) other) :
    ∃ m, m ≤ uses ∧ other = pair m n := by
  generalize start : pair 0 n = term at reached
  induction reached with
  | start => exact ⟨0, le_rfl, start.symm⟩
  | use _ step earlier =>
    obtain ⟨m, small, rfl⟩ := earlier start
    obtain ⟨m', small', rfl⟩ := use_shape step
    exact ⟨m', by omega, rfl⟩

/-- **Two different numbers do not meet.** -/
theorem apart {m n : ℕ} (different : m ≠ n) (next : Pattern) : ¬ Step base climbing (pair m n) next := by
  rintro ⟨fuel, step⟩
  cases fuel with
  | zero => cases step
  | succ fuel =>
    obtain ⟨rewrite, listed, _, _, matched, _, _⟩ := CollectionParts.stepAt_iff.mp step
    obtain rfl : rewrite = meet := by simpa [climbing] using listed
    simp only [meet, pair] at matched
    cases matched with
    | apply one _ =>
      cases one with
      | cons here rest merged =>
        cases here
        cases rest with
        | cons here rest merged' =>
          cases here
          cases rest
          obtain rfl := Option.some.inj ((RestMatching.merge_nil _).symm.trans merged')
          refine different (number_injective ?_)
          by_contra other
          simp [mergeBindings, other] at merged

/-- **The step is there, and fewer uses of the equation do not find it.** -/
theorem late (n : ℕ) : (∃ next, StepIn base climbing [] (.base "C") (pair 0 n) next) ∧
    ∀ uses < n, ∀ other, Within base uses (pair 0 n) other → ∀ next, ¬ Step base climbing other next := by
  constructor
  · refine ⟨.apply "done" [], pair n n, .apply "done" [], equal_pairs n n, ⟨1, ?_⟩, .refl _⟩
    refine CollectionParts.stepAt_iff.mpr ⟨meet, .head _, [("X", number n)], [("X", number n)], ?_, .nil _, ?_⟩
    · exact .apply (.cons .fvar (.cons .fvar .nil rfl) (by simp [mergeBindings])) rfl
    · simp [applyRuleBindings, meet]
  · intro uses few other reached
    obtain ⟨m, small, rfl⟩ := within_shape reached
    exact apart (by omega)

end Terms

end Mettapedia.GSLT.LanguageDef.ConstructorLaws.EndlessClasses
