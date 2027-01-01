module

public import Mettapedia.GSLT.LanguageDef.EquationSemantics
public import Mettapedia.OSLF.MeTTaIL.MatchSpec

/-!
# Quantities the static equivalence preserves

Two terms are shown inequivalent by a quantity that every equation step
preserves and that differs on them.  This module supplies the general
principle, and one family of quantities: the weight of a term, the sum of a
chosen weight over its constructor occurrences.

A weight is preserved by the equivalence of a presentation when

* each authored equation, under every substitution, has sides of equal
  weight;
* the presentation has no set collection, whose idempotence law deletes an
  element;
* each declared unit and each retained operation removed by an algebra law has weight zero.

Authored equations are reduced to their two sides under one substitution when
they carry no premise and their sides are matched exactly.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.Syntax.Pattern

open Mettapedia.OSLF.MeTTaIL.DerivedContexts

mutual
  /-- The sum of a weight over the constructor occurrences of a pattern. -/
  def weigh (weight : String → Nat) : Pattern → Nat
    | .bvar _ => 0
    | .fvar _ => 0
    | .apply label arguments => weight label + weighList weight arguments
    | .lambda _ body => weigh weight body
    | .multiLambda _ _ body => weigh weight body
    | .subst body replacement => weigh weight body + weigh weight replacement
    | .collection _ elements _ => weighList weight elements

  /-- The total weight of a list of patterns. -/
  def weighList (weight : String → Nat) : List Pattern → Nat
    | [] => 0
    | pattern :: patterns => weigh weight pattern + weighList weight patterns
end

@[simp] theorem weighList_append (weight : String → Nat) (first second : List Pattern) :
    weighList weight (first ++ second) = weighList weight first + weighList weight second := by
  induction first with
  | nil => simp [weighList]
  | cons head tail recurse => simp [weighList, recurse, Nat.add_assoc]

/-- Weight does not see the order of a list. -/
theorem weighList_perm (weight : String → Nat) {first second : List Pattern}
    (permutation : List.Perm first second) :
    weighList weight first = weighList weight second := by
  induction permutation with
  | nil => rfl
  | cons head _ recurse => simp [weighList, recurse]
  | swap first second tail => simp [weighList]; omega
  | trans _ _ firstStep secondStep => exact firstStep.trans secondStep

/-- Weight is compositional: a context sees only the weight of what fills
its hole. -/
theorem weigh_fill_congr (weight : String → Nat) :
    ∀ (context : OneHoleContext) {first second : Pattern},
      weigh weight first = weigh weight second →
        weigh weight (context.fill first) = weigh weight (context.fill second)
  | .hole, _, _, same => same
  | .apply label before inner after, _, _, same => by
      simp [OneHoleContext.fill, weigh, weighList, weigh_fill_congr weight inner same]
  | .lambda _ inner, _, _, same => by
      simp [OneHoleContext.fill, weigh, weigh_fill_congr weight inner same]
  | .multiLambda _ _ inner, _, _, same => by
      simp [OneHoleContext.fill, weigh, weigh_fill_congr weight inner same]
  | .substBody inner replacement, _, _, same => by
      simp [OneHoleContext.fill, weigh, weigh_fill_congr weight inner same]
  | .substReplacement body inner, _, _, same => by
      simp [OneHoleContext.fill, weigh, weigh_fill_congr weight inner same]
  | .collection _ before inner after _, _, _, same => by
      simp [OneHoleContext.fill, weigh, weighList, weigh_fill_congr weight inner same]

end Mettapedia.OSLF.MeTTaIL.Syntax.Pattern

namespace Mettapedia.GSLT.LanguageDef.EquationSemantics

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.MeTTaIL.DerivedContexts

variable {base : BasePremiseEvaluator} {language : LanguageDef.Source}

/-- **Invariants.**  A quantity that contexts respect and every generator of
the equation theory preserves is equal on equivalent terms. -/
theorem equationEquiv_invariant {α : Type*} (measure : Pattern → α)
    (contexts : ∀ (context : OneHoleContext) (first second : Pattern),
      measure first = measure second →
        measure (context.fill first) = measure (context.fill second))
    (generators : ∀ source target, EquationGenerator base language source target →
      measure source = measure target)
    {left right : Pattern} (equivalent : EquationEquiv base language left right) :
    measure left = measure right := by
  induction equivalent with
  | rel left right step =>
      cases step with
      | inContext context generator =>
          exact contexts context _ _ (generators _ _ generator)
  | refl pattern => rfl
  | symm left right _ recurse => exact recurse.symm
  | trans left middle right _ _ first second => exact first.trans second

/-- The authored equations carry no premise, are matched exactly, and are read by plain substitution: each keeps its
places (`keepsPlace`). -/
def PlainEquations (language : LanguageDef.Source) : Prop :=
  ∀ equation : Equation, List.Mem equation language.equations →
    equation.premises = [] ∧ Pattern.isMatchCorrect equation.left = true ∧
      Pattern.isMatchCorrect equation.right = true ∧ keepsPlace equation = true

/-- An instance of a plain equation is its two sides under one substitution,
read in one of the two directions. -/
theorem equationInstance_sides (plain : PlainEquations language)
    {source target : Pattern}
    (authored : EquationInstance base language source target) :
    ∃ equation : Equation, List.Mem equation language.equations ∧
      ∃ bindings : Bindings,
        (source = applyBindings bindings equation.left ∧
            target = applyBindings bindings equation.right) ∨
          (source = applyBindings bindings equation.right ∧
            target = applyBindings bindings equation.left) := by
  obtain ⟨fuel, authored⟩ := authored
  cases authored with
  | @forward equation _ _ initial final membership _ matched premises applied =>
      obtain ⟨premiseFree, leftCorrect, -, -⟩ := plain equation membership
      rw [premiseFree] at premises
      cases premises
      exact ⟨equation, membership, initial,
        Or.inl ⟨(matchPattern_correct matched leftCorrect).symm, applied.symm⟩⟩
  | @reverse equation _ _ initial final membership _ matched premises applied =>
      obtain ⟨premiseFree, -, rightCorrect, -⟩ := plain equation membership
      rw [premiseFree] at premises
      cases premises
      exact ⟨equation, membership, initial,
        Or.inr ⟨(matchPattern_correct matched rightCorrect).symm, applied.symm⟩⟩
  | @declared equation _ _ _ _ membership notRaw _ =>
      exact absurd (readsRaw_of_keepsPlace (plain equation membership).2.2.2) (by simp [notRaw])
  | @moving equation _ _ _ _ _ membership notPlain _ _ _ _ =>
      exact absurd (plain equation membership).2.2.2 (by simp [notPlain])

/-- A unit can disappear and so can a retained operation head. Only
declarations that can remove a head constrain its weight. -/
def NeutralAlgebras (language : LanguageDef.Source) (weight : String → Nat) : Prop :=
  ∀ r ∈ language.terms, ∀ a, r.algebra? = some a →
    (∀ unit, a.unit = some unit → weight unit = 0) ∧
    (r.collectionRepresentation = .wrapped → a.flatten ∨ a.unit.isSome → weight r.label = 0)

/-- Check neutrality on the finite declarations, including the heads of
the operations that may disappear. -/
theorem neutralAlgebras_of_check {weight : String → Nat}
    (checked : language.terms.all (fun r => r.algebra?.all fun a =>
      a.unit.all (fun unit => weight unit == 0) &&
      decide (r.collectionRepresentation = .wrapped → a.flatten ∨ a.unit.isSome →
        weight r.label = 0)) = true) :
    NeutralAlgebras language weight := by
  intro r member a declared
  have yes := List.all_eq_true.mp checked _ member
  rw [declared, Option.all_some, Bool.and_eq_true, decide_eq_true_eq] at yes
  refine ⟨fun unit found => ?_, yes.2⟩
  simpa only [found, Option.all_some, beq_iff_eq] using yes.1

theorem AlgebraRule.weigh {weight : String → Nat} (neutral : NeutralAlgebras language weight)
    {r : GrammarRule} {k : CollType} {a : CollectionAlgebra} (h : AlgebraRule language r k a)
    (active : a.flatten ∨ a.unit.isSome) (xs : List Pattern) :
    (collectionValue r k xs).weigh weight = Pattern.weighList weight xs := by
  cases mode : r.collectionRepresentation with
  | bare => simp [collectionValue,mode,Pattern.weigh]
  | wrapped =>
    have zero := (neutral r h.authored a h.declared).2 mode active
    simp [collectionValue,mode,Pattern.weigh,Pattern.weighList,zero]

/-- Permutations preserve total weight. Set contraction in general does
not, and the symbols removed by algebra laws have weight zero. -/
theorem derivedInstance_weigh (weight : String → Nat)
    (noSets : language.usesCollection .hashSet = false)
    (neutral : NeutralAlgebras language weight)
    {source target : Pattern} (derived : DerivedInstance language source target) :
    source.weigh weight = target.weigh weight := by
  cases derived with
  | bagPerm _ _ permutation =>
      simp [Pattern.weigh, Pattern.weighList_perm weight permutation]
  | setPerm declaration typed _ =>
      have uses := usesCollection_eq_true_of_collectionTypedAt declaration typed
      rw [noSets] at uses
      cases uses
  | setDedup declaration typed =>
      have uses := usesCollection_eq_true_of_collectionTypedAt declaration typed
      rw [noSets] at uses
      cases uses
  | flatten law flat _ =>
      simp [law.weigh neutral (.inl flat), Pattern.weighList]
  | singleton law flat _ =>
      simp [law.weigh neutral (.inl flat), Pattern.weighList]
  | unitElim algebraRule declaredUnit _ =>
      have weightless :=
        (neutral _ algebraRule.authored _ algebraRule.declared).1 _ declaredUnit
      simp [algebraRule.weigh neutral (.inr (by simp [declaredUnit])), Pattern.weigh,
        Pattern.weighList, weightless]
  | emptyUnit algebraRule declaredUnit _ =>
      have weightless :=
        (neutral _ algebraRule.authored _ algebraRule.declared).1 _ declaredUnit
      simp [algebraRule.weigh neutral (.inr (by simp [declaredUnit])), Pattern.weigh,
        Pattern.weighList, weightless]

/-- **A weight the equations preserve separates terms.**  Equivalent terms
have equal weight. -/
theorem equationEquiv_weigh (weight : String → Nat)
    (plain : PlainEquations language)
    (noSets : language.usesCollection .hashSet = false)
    (neutral : NeutralAlgebras language weight)
    (laws : ∀ equation : Equation, List.Mem equation language.equations →
      ∀ bindings : Bindings,
        (applyBindings bindings equation.left).weigh weight =
          (applyBindings bindings equation.right).weigh weight)
    {left right : Pattern} (equivalent : EquationEquiv base language left right) :
    left.weigh weight = right.weigh weight := by
  apply equationEquiv_invariant (Pattern.weigh weight)
    (fun context _ _ same => Pattern.weigh_fill_congr weight context same) _ equivalent
  rintro source target (authored | derived)
  · obtain ⟨equation, membership, bindings, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ :=
      equationInstance_sides plain authored
    · exact laws equation membership bindings
    · exact (laws equation membership bindings).symm
  · exact derivedInstance_weigh weight noSets neutral derived

end Mettapedia.GSLT.LanguageDef.EquationSemantics
