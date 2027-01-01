module

public import Mettapedia.GSLT.Dynamics.RuleChange.Sequences
public import Mettapedia.GSLT.Causality.ResourceInteraction
public import Mettapedia.GSLT.Compilation.BagRewritesOnTheStep

/-!
# Rules that take facts out of a bag and put others in

The state is a bag of facts. A rule takes some of them out and puts others in, and the rest of the bag stays as it is. A
**table** says for each rule what it takes and what it makes for that, one row for each way to fire (`Table`), and
`Table.book` is the book of these rules.

Two kinds of systems are of this form, and all that is said about books holds of them:

* the resource systems of the library, in which a rule may also read facts that it leaves there (`ofSystem`,
  `step_ofSystem_iff`);
* the languages whose rewrites are written `{p₁, …, pₘ, ...rest} ~> {q₁, …, qₙ, ...rest}`. The rules of the language are
  the rules of the book (`step_authored_iff`).

A rule must not look at the other rules. A rewrite with a premise that asks for a reduction of the language itself does:
what it can do changes when another rule is added. Such rewrites are left out here.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.RuleChange

universe u v w

/-- **A table of rules on bags of facts**: what each rule takes, and what it makes for that. -/
abbrev Table (Rule : Type u) (Fact : Type v) := Rule → Multiset Fact → Multiset Fact → Prop

namespace Table

variable {Rule : Type u} {Fact : Type v} (table : Table Rule Fact)

/-- The rules of the table on whole bags: the rest of the bag stays. -/
def book : Book Rule (Multiset Fact) := fun r s t =>
  ∃ takes makes rest, table r takes makes ∧ s = takes + rest ∧ t = makes + rest

variable {table} {A : Set Rule} {s t : Multiset Fact}

/-- What a rule can do it can do beside other facts. -/
theorem book_frame {r : Rule} (fired : table.book r s t) (more : Multiset Fact) :
    table.book r (s + more) (t + more) := by
  obtain ⟨takes, makes, rest, row, rfl, rfl⟩ := fired
  exact ⟨takes, makes, rest + more, row, add_assoc _ _ _, add_assoc _ _ _⟩

/-- What a theory can do it can do beside other facts. -/
theorem reach_frame (run : table.book.Reach A s t) (more : Multiset Fact) :
    table.book.Reach A (s + more) (t + more) := by
  induction run with
  | refl => exact .refl
  | tail _ step ih =>
      obtain ⟨r, inA, fired⟩ := step
      exact ih.tail ⟨r, inA, book_frame fired more⟩

/-- To keep an invariant is a question about the rows of the table. -/
theorem keeps_iff {I : Multiset Fact → Prop} : table.book.Keeps A I ↔
    ∀ r ∈ A, ∀ takes makes, table r takes makes → ∀ rest, I (takes + rest) → I (makes + rest) :=
  ⟨fun keeps r inA takes makes row rest => keeps r inA ⟨takes, makes, rest, row, rfl, rfl⟩,
    fun keeps r inA _ _ ⟨takes, makes, rest, row, before, after⟩ inside =>
      after ▸ keeps r inA takes makes row rest (before ▸ inside)⟩

/-- To lower a measure is a question about the rows of the table. -/
theorem lowers_iff {W : Type w} [Preorder W] {μ : Multiset Fact → W} {I P : Multiset Fact → Prop} :
    table.book.Lowers A I P μ ↔ ∀ r ∈ A, ∀ takes makes, table r takes makes → ∀ rest, I (takes + rest) →
      ¬ P (takes + rest) → I (makes + rest) ∧ μ (makes + rest) < μ (takes + rest) := by
  constructor
  · exact fun lowers r inA takes makes row rest => lowers r inA ⟨takes, makes, rest, row, rfl, rfl⟩
  · rintro lowers r inA _ _ ⟨takes, makes, rest, row, rfl, rfl⟩
    exact lowers r inA takes makes row rest

end Table

/-! ## Weights -/

section Weights

variable {Fact : Type v}

/-- The weight of a bag, when each fact has one. -/
def total (weight : Fact → ℕ) (s : Multiset Fact) : ℕ := (s.map weight).sum

variable {weight : Fact → ℕ}

@[simp] theorem total_zero : total weight 0 = 0 := by simp [total]

@[simp] theorem total_add (s t : Multiset Fact) : total weight (s + t) = total weight s + total weight t := by
  simp [total]

@[simp] theorem total_cons (f : Fact) (s : Multiset Fact) : total weight (f ::ₘ s) = weight f + total weight s := by
  simp [total]

@[simp] theorem total_singleton (f : Fact) : total weight {f} = weight f := by simp [total]

theorem weight_le_total {f : Fact} {s : Multiset Fact} (inS : f ∈ s) : weight f ≤ total weight s := by
  obtain ⟨rest, rfl⟩ := Multiset.exists_cons_of_mem inS
  simp

theorem exists_of_total_pos {s : Multiset Fact} (positive : 0 < total weight s) : ∃ f ∈ s, 0 < weight f := by
  by_contra none
  push Not at none
  have : total weight s = 0 := by
    simp only [total, Multiset.sum_eq_zero_iff, Multiset.mem_map]
    rintro _ ⟨f, inS, rfl⟩
    exact Nat.le_zero.mp (none f inS)
  omega

end Weights

/-! ## Resource systems -/

section Systems

open Mettapedia.GSLT.Causality.ResourceInteraction

variable {R : Type u}

/-- **A resource system as a table.** To read a fact is to take it and put it back. -/
def ofSystem (S : System.{u, v} R) : Table S.Site R := fun site takes makes =>
  ∃ i : S.Instance site, takes = S.consume i + S.read i ∧ makes = S.produce i + S.read i

variable [DecidableEq R] (S : System.{u, v} R)

theorem ofSystem_fires_iff {site : S.Site} {M N : Multiset R} :
    (ofSystem S).book site M N ↔ ∃ i : S.Instance site, S.Enables M i ∧ N = S.fire M i := by
  have fires : ∀ (i : S.Instance site) (rest : Multiset R),
      S.produce i + S.read i + rest = S.fire (S.consume i + S.read i + rest) i := by
    intro i rest
    have left : S.consume i + S.read i + rest - S.consume i = S.read i + rest := by
      rw [add_assoc, add_tsub_cancel_left]
    rw [System.fire, left]
    abel
  constructor
  · rintro ⟨_, _, rest, ⟨i, rfl, rfl⟩, rfl, rfl⟩
    exact ⟨i, Multiset.le_add_right _ _, fires i rest⟩
  · rintro ⟨i, enabled, rfl⟩
    obtain ⟨rest, rfl⟩ := Multiset.le_iff_exists_add.mp enabled
    exact ⟨_, _, rest, ⟨i, rfl, rfl⟩, rfl, (fires i rest).symm⟩

/-- **The theory of all rules is the theory of the system.** -/
theorem step_ofSystem_iff {M N : Multiset R} : (ofSystem S).book.Step Set.univ M N ↔ S.theory.Step M N :=
  ⟨fun ⟨site, _, fired⟩ => ⟨site, (ofSystem_fires_iff S).mp fired⟩,
    fun ⟨site, fired⟩ => ⟨site, trivial, (ofSystem_fires_iff S).mpr fired⟩⟩

end Systems

/-! ## Authored languages -/

section Authored

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.MeTTaIL.Substitution (freeVars)
open Mettapedia.OSLF.Framework.PredFiniteSufficient
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Presentation.Schematic
open Mettapedia.GSLT.Compilation.BagRewritesOnTheStep

/-- **Authored bag rewrites as a table**: a row of the rewrite `{p₁, …, ...rest} ~> {q₁, …, ...rest}` for each way to
fill its variables in. -/
def authored : Table RewriteRule Pattern := fun rule takes makes =>
  ∃ (left right : List Pattern) (rest : String) (bindings : Bindings),
    rule.left = .collection .hashBag left (some rest) ∧ rule.right = .collection .hashBag right (some rest) ∧
      takes = (left.map (applyBindings bindings) : List Pattern) ∧
      makes = (right.map (applyBindings bindings) : List Pattern)

/-- What the matcher finds for one rule is what the table says of it, however the bags are written. -/
theorem authored_iff {rule : RewriteRule} {lowered : SRule} (origin : Origin rule lowered) {s t : Multiset Pattern} :
    authored.book rule s t ↔ ∃ members members' : List Pattern, (members : Multiset Pattern) = s ∧
      (members' : Multiset Pattern) = t ∧ ∃ bindings ∈ matchPattern rule.left (bag members),
        applyBindings bindings rule.right = bag members' := by
  obtain ⟨takes, makes, rest, taken, made, -, -, left, right, restFresh, takesLowered, makesLowered, bound⟩ := origin
  constructor
  · rintro ⟨_, _, remainder, ⟨_, _, _, bindings, left', right', rfl, rfl⟩, rfl, rfl⟩
    simp only [left, right, Pattern.collection.injEq, true_and, Option.some.injEq] at left' right'
    obtain ⟨rfl, rfl⟩ := left'
    obtain ⟨rfl, -⟩ := right'
    obtain ⟨others, rfl⟩ := Quot.exists_rep remainder
    obtain ⟨arranged, arrangedPerm, complete⟩ := matchBag_complete_instance bindings rest takes
      (takes.map (applyBindings bindings) ++ others) others (matchCorrect_of_lowerEach takesLowered) (List.Perm.refl _)
    let chosen : Bindings := (rest, bag arranged) :: bindings
    have keeps : ∀ name, name ≠ rest → lookupOrFvar chosen name = lookupOrFvar bindings name := by
      intro name different
      simp [chosen, lookupOrFvar, applyBindings, Ne.symm different]
    have takesSame : takes.map (applyBindings chosen) = takes.map (applyBindings bindings) :=
      List.map_congr_left fun pattern inside =>
        applyBindings_eq_of_agree_isMatchCorrect (matchCorrect_of_lowerEach takesLowered pattern inside)
          fun name occurs => keeps name fun same =>
            restFresh (same ▸ List.mem_flatMap.mpr ⟨pattern, inside, occurs⟩)
    obtain ⟨found, matched, -, covers⟩ := complete chosen takesSame (by simp [chosen, applyBindings])
    obtain ⟨foundTakes, foundRest⟩ := covers found (extends_refl _)
    have foundAgrees : ∀ name ∈ takes.flatMap freeVars, lookupOrFvar found name = lookupOrFvar bindings name := by
      intro name occurs
      obtain ⟨pattern, inside, inPattern⟩ := List.mem_flatMap.mp occurs
      exact applyBindings_injective_isMatchCorrect (matchCorrect_of_lowerEach takesLowered pattern inside)
        (List.map_inj_left.mp (foundTakes.trans takesSame) pattern inside) name inPattern
    have makesSame : makes.map (applyBindings found) = makes.map (applyBindings bindings) :=
      List.map_congr_left fun pattern inside =>
        applyBindings_eq_of_agree_isMatchCorrect (matchCorrect_of_lowerEach makesLowered pattern inside)
          fun name occurs => foundAgrees name (bound name (List.mem_flatMap.mpr ⟨pattern, inside, occurs⟩))
    refine ⟨takes.map (applyBindings bindings) ++ others, makes.map (applyBindings bindings) ++ arranged, rfl,
      Multiset.coe_eq_coe.mpr (arrangedPerm.append_left _), found, ?_, ?_⟩
    · rw [left]
      exact matchPattern_iff_matchRel.mpr (.collection (by decide) matched)
    · rw [right, applyBindings_withRest foundRest, makesSame]
  · rintro ⟨members, members', rfl, rfl, bindings, matched, result⟩
    rw [left] at matched
    cases matchPattern_sound matched with
    | collection _ bagMatched =>
        obtain ⟨remainder, holds⟩ := matchBag_sound_instance (matchCorrect_of_lowerEach takesLowered) bagMatched
        obtain ⟨perm, restBound⟩ := holds bindings (extends_refl _)
        rw [right, applyBindings_withRest restBound] at result
        simp only [bag, Pattern.collection.injEq, true_and, and_true] at result
        subst result
        exact ⟨_, _, (remainder : Multiset Pattern), ⟨takes, makes, rest, bindings, left, right, rfl, rfl⟩,
          (Multiset.coe_eq_coe.mpr perm).symm, rfl⟩

/-- **An authored bag language is a theory of this book**, and its rules are the rules of the theory. -/
theorem step_authored_iff {relEnv : RelationEnv} {language : LanguageDef.Source} {program : List SRule}
    (compiled : compile language = .ok program) {s t : Multiset Pattern} :
    authored.book.Step {rule | rule ∈ language.rewrites} s t ↔ BagStep relEnv language s t := by
  constructor
  · rintro ⟨rule, member, fired⟩
    obtain ⟨lowered, _, origin⟩ := exists_lowered (compile_origins compiled) member
    obtain ⟨members, members', rfl, rfl, found⟩ := (authored_iff origin).mp fired
    exact ⟨members, members', rfl, rfl, (step_iff_exists_match (compile_plain compiled)).mpr ⟨rule, member, found⟩⟩
  · rintro ⟨members, members', rfl, rfl, step⟩
    obtain ⟨rule, member, found⟩ := (step_iff_exists_match (compile_plain compiled)).mp step
    obtain ⟨lowered, _, origin⟩ := exists_lowered (compile_origins compiled) member
    exact ⟨rule, member, (authored_iff origin).mpr ⟨members, members', rfl, rfl, found⟩⟩

/-- The same as an equation of rewrite theories. -/
theorem sourceSystem_eq {relEnv : RelationEnv} {language : LanguageDef.Source} {program : List SRule}
    (compiled : compile language = .ok program) :
    (⟨sourceSystem relEnv language⟩ : OperationalTheory) = authored.book.theory {rule | rule ∈ language.rewrites} := by
  have same : BagStep relEnv language = authored.book.Step {rule | rule ∈ language.rewrites} :=
    funext fun _ => funext fun _ => propext (step_authored_iff compiled).symm
  exact congrArg (fun step => (⟨equalityGSLT (Multiset Pattern) step⟩ : OperationalTheory)) same

end Authored

#print axioms step_authored_iff
#print axioms Table.lowers_iff
#print axioms step_ofSystem_iff

end Mettapedia.GSLT.Dynamics.RuleChange
