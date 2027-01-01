module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.Compiler
public import Mettapedia.GSLT.Compilation.Hosting.SourceSemantics
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions.WeakLift

/-!
# Rules that ask nothing are hosted strictly

A clause of the compiled step relation asks a question when one of its goals asks a relation (`Goal.ask`): the relation
of steps for a step premise, a pick for an element of a bag or a set, a lift or an instantiation for a name used under
more binders than it was matched under or in an explicit substitution, an unwrap for a rest. On the run rule by rule, a
rule whose clause asks nothing moves in one firing (`Compiler.perRule_direct`), and one whose clause asks starts an
instance that stays in the store after its answer.

**The compiled criterion** (`asksNothing`): every clause of the step relation of the compiled program has only
conditions as goals (`asksNothing_iff`).

* In an equation-free language whose compiled clauses ask nothing, every clause that the run rule by rule hosts asks
  nothing (`perRule_asksNothing_of`), and that run is a strict weak correspondence on bags, related exactly at images
  (`perRule_strict_of`).
* **At the compiler's sorted terms, on the step of the program at one frame** (`compileAt_perRule_strict_of`): every
  presentation that `ModuleProgram.compileAt` accepts, equation-free with compiled clauses that ask nothing, is hosted
  strictly by its run rule by rule, in every context with no variable of a collection type; a state is related to a term
  exactly when it reads as one atom, the term at its place marked current. The bag correspondence is carried to the
  step by `ComputedConditions.liftWeak`, which keeps strictness (`strict_liftWeak`), and to the sorted terms by
  `SourceSemantics.restrictWeak`.

**A criterion on the source** (`firstOrderRule`): both sides of the rule are first-order patterns, made of variables,
indices and constructors (the patterns that `RootRewritesOnTheStep.lower?` lowers), and every premise is a relation
query whose arguments are first-order or a freshness condition on a first-order term (`computedPremise`).

* A first-order pattern is matched (`matchRow_firstOrder`), instantiated at depth zero (`buildRow_firstOrder`) and read
  as a query's request (`requestRow_firstOrder`) with no goal.
* The goals of computed premises are conditions (`premiseGoals_conditions`), so the clause of a first-order rule asks
  nothing (`tripleClause_asksNothing`, `rule_asksNothing`), and the compiled clauses of a first-order language ask
  nothing (`asksNothing_of_firstOrder`). Hence `perRule_strict` and `compileAt_perRule_strict`.
* Every rule of a language that the flat root compiler accepts is first-order (`flatRoot_rules`), in the canonical
  presentation too (`flatRoot_firstOrder`). So a presentation that both compilers accept and that is equation-free is
  hosted strictly by the uniform compiler's run rule by rule (`flatRoot_perRule_strict` on bags,
  `compileAt_flatRoot_perRule_strict` on the step), as by the root compiler's program
  (`SourceSemantics.rootSortedWeak`).

Controls (`Controls`), each a clause computed by the kernel:
* a rule with a relation query over first-order arguments has one condition and asks nothing (`query_asksNothing`);
* a rule with a binder whose name is used at the depth where it is matched asks nothing, though it is not first-order:
  the compiled criterion is wider than the source criterion (`sameDepth_asksNothing`);
* a rule whose left side matches an element of a bag asks a pick (`bag_asks`);
* a rule whose right side uses a matched name under a binder asks a lift (`binder_asks`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.FirstOrder

open Mettapedia.GSLT
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting
  (WeakCorrespondence)
open NamesOnTheStep (Expr)
open RuleSyntax
open RuleSyntax.Presentation.Schematic
open RuleSyntax.Machines
open RuleSyntax.ComputedConditions (Relations Condition)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open Mettapedia.GSLT.Compilation.Uniform
open Mettapedia.GSLT.Compilation.Uniform.DemandTransformation
open RootRewritesOnTheStep (lower? lowerList?)
open CollectionMatching (matchRow matchRows)
open Instantiation (buildRow buildRows lifted)
open Requests (requestRow? requestRows?)
open DemandRules (premiseGoal premiseGoals tripleClause)
open Mettapedia.GSLT.Compilation.Hosting.Premises.PerRule (conditionsOf)
open Mettapedia.GSLT.Compilation.Hosting.Premises.Compiler (perRuleProgram hostedIndices perRuleRules
  mem_hostedClauses found_hosted perRule_covers)

/-! ## The criterion -/

/-- **A premise the compiler reads as a computed condition**: a relation query whose arguments are first-order, or a
freshness condition on a first-order term. -/
def computedPremise : Premise → Bool
  | .relationQuery _ arguments => (lowerList? arguments).isSome
  | .freshness condition => (lower? condition.term).isSome
  | _ => false

/-- **A first-order rule with computed premises**: both sides are first-order and every premise is computed. -/
def firstOrderRule (rule : RewriteRule) : Bool :=
  (lower? rule.left).isSome && (lower? rule.right).isSome && rule.premises.all computedPremise

/-- **Goals that are all conditions ask nothing.** -/
theorem conditionsOf_ne_none : ∀ {goals : List Goal}, (∀ g ∈ goals, ∃ k, g = .query k) → conditionsOf goals ≠ none
  | [], _ => by simp [conditionsOf]
  | g :: goals, queries => by
      obtain ⟨k, rfl⟩ := queries g List.mem_cons_self
      have rest := conditionsOf_ne_none (goals := goals) fun g' inside => queries g' (List.mem_cons_of_mem _ inside)
      simpa [conditionsOf] using rest

/-! ## First-order patterns have no goals -/

section Patterns

variable (rests avoid : List String)

mutual
  /-- **A first-order pattern is matched with no goal.** -/
  theorem matchRow_firstOrder : ∀ (p : Pattern) {lowered : Tm} {next next' : ℕ} {t : Tm} {goals : List Goal},
      lower? p = some lowered → matchRow rests avoid next p = some (t, goals, next') → goals = []
    | .fvar _, _, _, _, _, _, _, matched => by
        simp only [matchRow, Option.some.injEq, Prod.mk.injEq] at matched
        obtain ⟨-, rfl, -⟩ := matched
        rfl
    | .bvar _, _, _, _, _, _, _, matched => by
        simp only [matchRow, Option.some.injEq, Prod.mk.injEq] at matched
        obtain ⟨-, rfl, -⟩ := matched
        rfl
    | .apply _ arguments, _, _, _, _, _, lowered, matched => by
        simp only [lower?, Option.map_eq_some_iff] at lowered
        obtain ⟨_, argumentsLowered, -⟩ := lowered
        simp only [matchRow, Option.map_eq_some_iff, Prod.mk.injEq] at matched
        obtain ⟨⟨_, _, _⟩, found, -, rfl, -⟩ := matched
        exact matchRows_firstOrder arguments argumentsLowered found
    | .lambda _ _, _, _, _, _, _, lowered, _ => by simp [lower?] at lowered
    | .multiLambda _ _ _, _, _, _, _, _, lowered, _ => by simp [lower?] at lowered
    | .subst _ _, _, _, _, _, _, lowered, _ => by simp [lower?] at lowered
    | .collection _ _ _, _, _, _, _, _, lowered, _ => by simp [lower?] at lowered

  /-- First-order patterns as one list are matched with no goal. -/
  theorem matchRows_firstOrder : ∀ (ps : List Pattern) {lowered : Tm} {next next' : ℕ} {close t : Tm}
      {goals : List Goal}, lowerList? ps = some lowered → matchRows rests avoid next ps close = some (t, goals, next') →
        goals = []
    | [], _, _, _, _, _, _, _, matched => by
        simp only [matchRows, Option.some.injEq, Prod.mk.injEq] at matched
        obtain ⟨-, rfl, -⟩ := matched
        rfl
    | p :: ps, _, _, _, _, _, _, lowered, matched => by
        simp only [lowerList?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at lowered
        obtain ⟨_, firstLowered, _, othersLowered, -⟩ := lowered
        simp only [matchRows, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at matched
        obtain ⟨⟨_, _, _⟩, head, ⟨_, _, _⟩, tail, -, rfl, -⟩ := matched
        simp [matchRow_firstOrder p firstLowered head, matchRows_firstOrder ps othersLowered tail]
end

open Mettapedia.OSLF.MeTTaIL.Match (binderFree binderFreeList)

mutual
  /-- What lowers has no binder. -/
  theorem binderFree_of_lower : ∀ {p : Pattern} {lowered : Tm}, lower? p = some lowered → binderFree p = true
    | .fvar _, _, _ => by simp [binderFree]
    | .bvar _, _, _ => by simp [binderFree]
    | .apply _ arguments, _, lowered => by
        simp only [lower?, Option.map_eq_some_iff] at lowered
        obtain ⟨_, argumentsLowered, -⟩ := lowered
        simpa [binderFree] using binderFreeList_of_lower argumentsLowered
    | .lambda _ _, _, lowered => by simp [lower?] at lowered
    | .multiLambda _ _ _, _, lowered => by simp [lower?] at lowered
    | .subst _ _, _, lowered => by simp [lower?] at lowered
    | .collection _ _ _, _, lowered => by simp [lower?] at lowered

  theorem binderFreeList_of_lower : ∀ {ps : List Pattern} {lowered : Tm}, lowerList? ps = some lowered →
      binderFreeList ps = true
    | [], _, _ => by simp [binderFreeList]
    | p :: ps, _, lowered => by
        simp only [lowerList?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at lowered
        obtain ⟨_, firstLowered, _, othersLowered, -⟩ := lowered
        simp [binderFreeList, binderFree_of_lower firstLowered, binderFreeList_of_lower othersLowered]
end

/-- Lists of patterns without a binder, appended, have none (as `HostEvaluation.binderFreeList_append`, which this
module does not import). -/
private theorem binderFreeList_append : ∀ (xs ys : List Pattern),
    binderFreeList (xs ++ ys) = (binderFreeList xs && binderFreeList ys)
  | [], _ => by simp [binderFreeList]
  | x :: xs, ys => by simp [binderFreeList, binderFreeList_append xs ys, Bool.and_assoc]

/-- **The binding sites of a first-order side and computed premises hold no binder**: a computed premise adds the
first-order arguments of its query, or nothing. -/
theorem binderFreeList_premiseSites : ∀ (premises : List Premise) (sites : List Pattern),
    premises.all computedPremise = true → binderFreeList sites = true →
    binderFreeList (premises.foldl (fun sites premise => sites ++
      Mettapedia.OSLF.MeTTaIL.ReferenceStep.premiseSites sites premise) sites) = true
  | [], _, _, free => free
  | premise :: premises, sites, computed, free => by
      simp only [List.all_cons, Bool.and_eq_true] at computed
      simp only [List.foldl_cons]
      refine binderFreeList_premiseSites premises _ computed.2 ?_
      rw [binderFreeList_append, free, Bool.true_and]
      cases premise with
      | relationQuery _ arguments =>
          obtain ⟨_, lowered⟩ := Option.isSome_iff_exists.mp
            (show (lowerList? arguments).isSome = true by simpa [computedPremise] using computed.1)
          exact binderFreeList_of_lower lowered
      | freshness _ => rfl
      | _ => simp [computedPremise] at computed

/-- At depth zero a name captured at the root, or nowhere, moves by nothing. -/
theorem moveOf_zero {sites : Pattern}
    (zero : ∀ name depth, Mettapedia.OSLF.MeTTaIL.Match.captureDepth name 0 sites = some depth → depth = 0)
    (list : Bool) (name : String) : (Instantiation.moveOf list sites name 0).2 = 0 := by
  unfold Instantiation.moveOf
  split
  · rename_i depth captured
    obtain rfl := zero name depth captured
    simp
  · rfl

variable (sites : Pattern)

mutual
  /-- **A first-order pattern is instantiated at depth zero with no goal**, where its sites capture every name at the
  root. -/
  theorem buildRow_firstOrder
      (zero : ∀ name depth, Mettapedia.OSLF.MeTTaIL.Match.captureDepth name 0 sites = some depth → depth = 0) :
      ∀ (p : Pattern) {lowered : Tm} {next next' : ℕ} {t : Tm} {goals : List Goal},
      lower? p = some lowered → buildRow rests avoid sites 0 next p = some (t, goals, next') → goals = []
    | .fvar _, _, _, _, _, _, _, built => by
        simp only [buildRow, Option.some.injEq, Prod.mk.injEq] at built
        obtain ⟨-, rfl, -⟩ := built
        simp [Instantiation.moved, lifted, moveOf_zero zero]
    | .bvar _, _, _, _, _, _, _, built => by
        simp only [buildRow, Option.some.injEq, Prod.mk.injEq] at built
        obtain ⟨-, rfl, -⟩ := built
        rfl
    | .apply _ arguments, _, _, _, _, _, lowered, built => by
        simp only [lower?, Option.map_eq_some_iff] at lowered
        obtain ⟨_, argumentsLowered, -⟩ := lowered
        simp only [buildRow, Option.map_eq_some_iff, Prod.mk.injEq] at built
        obtain ⟨⟨_, _, _⟩, found, -, rfl, -⟩ := built
        exact buildRows_firstOrder zero arguments argumentsLowered found
    | .lambda _ _, _, _, _, _, _, lowered, _ => by simp [lower?] at lowered
    | .multiLambda _ _ _, _, _, _, _, _, lowered, _ => by simp [lower?] at lowered
    | .subst _ _, _, _, _, _, _, lowered, _ => by simp [lower?] at lowered
    | .collection _ _ _, _, _, _, _, _, lowered, _ => by simp [lower?] at lowered

  /-- First-order patterns as one list are instantiated at depth zero with no goal. -/
  theorem buildRows_firstOrder
      (zero : ∀ name depth, Mettapedia.OSLF.MeTTaIL.Match.captureDepth name 0 sites = some depth → depth = 0) :
      ∀ (ps : List Pattern) {lowered : Tm} {next next' : ℕ} {close t : Tm}
      {goals : List Goal}, lowerList? ps = some lowered →
        buildRows rests avoid sites 0 next ps close = some (t, goals, next') → goals = []
    | [], _, _, _, _, _, _, _, built => by
        simp only [buildRows, Option.some.injEq, Prod.mk.injEq] at built
        obtain ⟨-, rfl, -⟩ := built
        rfl
    | p :: ps, _, _, _, _, _, _, lowered, built => by
        simp only [lowerList?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at lowered
        obtain ⟨_, firstLowered, _, othersLowered, -⟩ := lowered
        simp only [buildRows, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at built
        obtain ⟨⟨_, _, _⟩, head, ⟨_, _, _⟩, tail, -, rfl, -⟩ := built
        simp [buildRow_firstOrder zero p firstLowered head, buildRows_firstOrder zero ps othersLowered tail]
end

variable (bound : List String)

mutual
  /-- **A first-order pattern is read as a query's request with no goal.** -/
  theorem requestRow_firstOrder : ∀ (p : Pattern) {lowered : Tm} {next next' : ℕ} {t : Tm} {goals : List Goal},
      lower? p = some lowered → requestRow? rests avoid bound next p = some (t, goals, next') → goals = []
    | .fvar _, _, _, _, _, _, _, requested => by
        simp only [requestRow?, Option.some.injEq, Prod.mk.injEq] at requested
        obtain ⟨-, rfl, -⟩ := requested
        rfl
    | .bvar _, _, _, _, _, _, _, requested => by
        simp only [requestRow?, Option.some.injEq, Prod.mk.injEq] at requested
        obtain ⟨-, rfl, -⟩ := requested
        rfl
    | .apply _ arguments, _, _, _, _, _, lowered, requested => by
        simp only [lower?, Option.map_eq_some_iff] at lowered
        obtain ⟨_, argumentsLowered, -⟩ := lowered
        simp only [requestRow?, Option.map_eq_some_iff, Prod.mk.injEq] at requested
        obtain ⟨⟨_, _, _⟩, found, -, rfl, -⟩ := requested
        exact requestRows_firstOrder arguments argumentsLowered found
    | .lambda _ _, _, _, _, _, _, lowered, _ => by simp [lower?] at lowered
    | .multiLambda _ _ _, _, _, _, _, _, lowered, _ => by simp [lower?] at lowered
    | .subst _ _, _, _, _, _, _, lowered, _ => by simp [lower?] at lowered
    | .collection _ _ _, _, _, _, _, _, lowered, _ => by simp [lower?] at lowered

  /-- First-order patterns as one list are read as a request with no goal. -/
  theorem requestRows_firstOrder : ∀ (ps : List Pattern) {lowered : Tm} {next next' : ℕ} {close t : Tm}
      {goals : List Goal}, lowerList? ps = some lowered →
        requestRows? rests avoid bound next ps close = some (t, goals, next') → goals = []
    | [], _, _, _, _, _, _, _, requested => by
        simp only [requestRows?, Option.some.injEq, Prod.mk.injEq] at requested
        obtain ⟨-, rfl, -⟩ := requested
        rfl
    | p :: ps, _, _, _, _, _, _, lowered, requested => by
        simp only [lowerList?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at lowered
        obtain ⟨_, firstLowered, _, othersLowered, -⟩ := lowered
        simp only [requestRows?, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at requested
        obtain ⟨⟨_, _, _⟩, head, ⟨_, _, _⟩, tail, -, rfl, -⟩ := requested
        simp [requestRow_firstOrder p firstLowered head, requestRows_firstOrder ps othersLowered tail]
end

end Patterns

/-! ## Computed premises and first-order rules -/

section Premises

variable (rests avoid : List String) (sites : Pattern)

/-- **The goals of a computed premise are conditions.** -/
theorem premiseGoal_conditions (bound : List String) (next : ℕ) :
    ∀ (premise : Premise) {found : List Goal × ℕ}, computedPremise premise = true →
      premiseGoal rests avoid sites bound next premise = some found → ∀ g ∈ found.1, ∃ k, g = .query k
  | .relationQuery _ arguments, _, computed, goals => by
      simp only [computedPremise, Option.isSome_iff_exists] at computed
      obtain ⟨_, argumentsLowered⟩ := computed
      simp only [premiseGoal, Option.bind_eq_some_iff, Option.map_eq_some_iff] at goals
      obtain ⟨⟨_, _, _⟩, requested, ⟨_, _, _⟩, matched, rfl⟩ := goals
      have noRequest := requestRows_firstOrder rests avoid bound arguments argumentsLowered requested
      have noMatch := matchRows_firstOrder rests avoid arguments argumentsLowered matched
      intro g inside
      simp only [noRequest, noMatch, List.map_nil, List.nil_append, List.mem_singleton] at inside
      exact ⟨_, inside⟩
  | .freshness condition, _, computed, goals => by
      simp only [computedPremise, Option.isSome_iff_exists] at computed
      obtain ⟨_, termLowered⟩ := computed
      simp only [premiseGoal, Option.map_eq_some_iff] at goals
      obtain ⟨⟨_, _, _⟩, requested, rfl⟩ := goals
      have noRequest := requestRow_firstOrder rests avoid bound condition.term termLowered requested
      intro g inside
      simp only [noRequest, List.map_nil, List.nil_append, List.mem_singleton] at inside
      exact ⟨_, inside⟩
  | .congruence _ _, _, computed, _ => by simp [computedPremise] at computed
  | .scopedStep _, _, computed, _ => by simp [computedPremise] at computed
  | .forAll _ _ _, _, computed, _ => by simp [computedPremise] at computed

/-- **The goals of computed premises are conditions.** -/
theorem premiseGoals_conditions :
    ∀ (bound : List String) (next : ℕ) (premises : List Premise) {found : List Goal × ℕ},
      premises.all computedPremise = true → premiseGoals rests avoid sites bound next premises = some found →
        ∀ g ∈ found.1, ∃ k, g = .query k
  | _, _, [], _, _, goals => by
      simp only [premiseGoals, Option.some.injEq] at goals
      subst goals
      simp
  | bound, next, premise :: premises, _, computed, goals => by
      simp only [List.all_cons, Bool.and_eq_true] at computed
      simp only [premiseGoals, Option.bind_eq_some_iff, Option.map_eq_some_iff] at goals
      obtain ⟨_, here, _, later, rfl⟩ := goals
      intro g inside
      rcases List.mem_append.mp inside with inHere | inLater
      · exact premiseGoal_conditions rests avoid sites bound next premise computed.1 here g inHere
      · exact premiseGoals_conditions _ _ premises computed.2 later g inLater

end Premises

/-- **The clause of a first-order rule with computed premises asks nothing**: its goals are the conditions of its
premises. -/
theorem tripleClause_asksNothing {relation : ℕ} {left right : Pattern} {premises : List Premise} {c : Clause}
    (leftFirst : (lower? left).isSome = true) (rightFirst : (lower? right).isSome = true)
    (computed : premises.all computedPremise = true) (lowered : tripleClause relation left right premises = some c) :
    conditionsOf c.body ≠ none := by
  obtain ⟨_, leftLowered⟩ := Option.isSome_iff_exists.mp leftFirst
  obtain ⟨_, rightLowered⟩ := Option.isSome_iff_exists.mp rightFirst
  simp only [tripleClause, Option.bind_eq_some_iff, Option.map_eq_some_iff] at lowered
  obtain ⟨⟨_, _, _⟩, matched, ⟨_, _⟩, body, ⟨_, _, _⟩, built, rfl⟩ := lowered
  have noMatch := matchRow_firstOrder _ _ left leftLowered matched
  have free : Mettapedia.OSLF.MeTTaIL.Match.binderFreeList (premises.foldl (fun sites premise => sites ++
      Mettapedia.OSLF.MeTTaIL.ReferenceStep.premiseSites sites premise) [left]) = true :=
    binderFreeList_premiseSites premises [left] computed
      (by simp [Mettapedia.OSLF.MeTTaIL.Match.binderFreeList, binderFree_of_lower leftLowered])
  have noBuild := buildRow_firstOrder _ _ _ (fun name depth captured =>
    Mettapedia.OSLF.MeTTaIL.Match.captureDepth_of_binderFree name 0 _ (by simpa
      [Mettapedia.OSLF.MeTTaIL.Match.binderFree, Mettapedia.OSLF.MeTTaIL.ReferenceStep.captureSitesOf] using free)
      depth captured) right rightLowered built
  apply conditionsOf_ne_none
  intro g inside
  simp only [noMatch, noBuild, List.map_nil, List.nil_append, List.append_nil] at inside
  exact premiseGoals_conditions _ _ _ _ _ premises computed body g inside

/-- **The clause of a first-order rule asks nothing.** -/
theorem rule_asksNothing {rule : RewriteRule} (first : firstOrderRule rule = true) {c : Clause}
    (lowered : tripleClause DemandRules.stepRelation rule.left rule.right rule.premises = some c) :
    conditionsOf c.body ≠ none := by
  simp only [firstOrderRule, Bool.and_eq_true] at first
  exact tripleClause_asksNothing first.1.1 first.1.2 first.2 lowered

/-- **A program whose clauses of the step relation ask nothing**, read on the compiled clauses: each has only
conditions as goals. -/
def asksNothing (program : List Clause) : Bool :=
  program.all fun c => c.relation != DemandRules.stepRelation || (conditionsOf c.body).isSome

theorem asksNothing_iff {program : List Clause} :
    asksNothing program = true ↔
      ∀ c ∈ program, c.relation = DemandRules.stepRelation → conditionsOf c.body ≠ none := by
  simp only [asksNothing, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, Option.isSome_iff_ne_none]
  exact forall₂_congr fun _ _ => or_iff_not_imp_left.trans (by simp only [not_not])

/-! ## The run rule by rule of a first-order language -/

section Compiled

variable {language : LanguageDef.Source} {supply : List String} {program : List Clause}

/-- **The compiled clauses of a first-order language ask nothing.** -/
theorem asksNothing_of_firstOrder (computed : EquationRules.clausesOf language supply = .ok program)
    (rules : ∀ rule ∈ language.rewrites, firstOrderRule rule = true) : asksNothing program = true :=
  asksNothing_iff.mpr fun d member isStep => by
    obtain ⟨rule, inRules, lowered⟩ := (EquationRules.clausesOf_spec computed).1.onlyRules d member isStep
    have leftFirst : (lower? rule.left).isSome = true := by
      have first := rules rule inRules
      simp only [firstOrderRule, Bool.and_eq_true] at first
      exact first.1.1
    obtain ⟨_, leftLowered⟩ := Option.isSome_iff_exists.mp leftFirst
    rw [DemandRules.readTriple_of_offPairs
      (StepPremises.offPairs_eq_nil_of_binderFree (binderFree_of_lower leftLowered))] at lowered
    exact rule_asksNothing (rules rule inRules) lowered

/-- **Every hosted clause asks nothing**: in an equation-free language whose compiled clauses of the step relation ask
nothing, every clause that the run rule by rule hosts asks nothing. -/
theorem perRule_asksNothing_of (free : language.isEquationFree = true) (asks : asksNothing program = true) :
    ∀ index ∈ hostedIndices language program, ∀ c, (perRuleProgram language program)[index]? = some c →
      conditionsOf c.body ≠ none := by
  intro index inTop c found
  rcases mem_hostedClauses.mp (found_hosted inTop found) with ⟨d, member, isStep, rfl⟩ | ⟨notFree, -⟩
  · exact asksNothing_iff.mp asks d member isStep
  · rw [free] at notFree
    cases notFree

/-- **Every hosted clause of a first-order language asks nothing.** -/
theorem perRule_asksNothing (computed : EquationRules.clausesOf language supply = .ok program)
    (free : language.isEquationFree = true) (rules : ∀ rule ∈ language.rewrites, firstOrderRule rule = true) :
    ∀ index ∈ hostedIndices language program, ∀ c, (perRuleProgram language program)[index]? = some c →
      conditionsOf c.body ≠ none :=
  perRule_asksNothing_of free (asksNothing_of_firstOrder computed rules)

/-- **The run rule by rule is strict where nothing is asked**: in an equation-free language whose compiled clauses of
the step relation ask nothing, the run rule by rule is a strict weak correspondence with the moves, related exactly at
images. -/
theorem perRule_strict_of (R : Relations) (computed : EquationRules.clausesOf language supply = .ok program)
    (free : language.isEquationFree = true) (asks : asksNothing program = true) :
    ∃ C : WeakCorrespondence (equalityGSLT Expr (Moves R (perRuleProgram language program) EquationRules.moves))
        (bagSystem R (perRuleRules language program)),
      Strict C ∧ ∀ x bag, C.related x bag ↔ bag = ({current x} : Multiset Expr) :=
  ⟨PerRule.directWeak R (perRuleProgram language program) (perRule_asksNothing_of free asks)
      (perRule_covers computed),
    PerRule.directWeak_strict _ _, fun _ _ => Iff.rfl⟩

/-- **The run rule by rule of a first-order language is strict**: in an equation-free language whose rules are
first-order, the run rule by rule is a strict weak correspondence with the moves, related exactly at images. -/
theorem perRule_strict (R : Relations) (computed : EquationRules.clausesOf language supply = .ok program)
    (free : language.isEquationFree = true) (rules : ∀ rule ∈ language.rewrites, firstOrderRule rule = true) :
    ∃ C : WeakCorrespondence (equalityGSLT Expr (Moves R (perRuleProgram language program) EquationRules.moves))
        (bagSystem R (perRuleRules language program)),
      Strict C ∧ ∀ x bag, C.related x bag ↔ bag = ({current x} : Multiset Expr) :=
  perRule_strict_of R computed free (asksNothing_of_firstOrder computed rules)

end Compiled

/-! ## The flat root compiler's languages -/


/-- **The flat root compiler accepts first-order rules only**: every rule of a language that
`RootRewritesOnTheStep.compile` accepts is first-order and premise-free. -/
theorem flatRoot_rules {language : LanguageDef.Source} {schemas : List (Tm × Tm)}
    (compiled : RootRewritesOnTheStep.compile language = .ok schemas) :
    ∀ rule ∈ language.rewrites, firstOrderRule rule = true := by
  intro rule member
  obtain ⟨schema, -, origin⟩ :=
    RootRewritesOnTheStep.exists_schema (RootRewritesOnTheStep.compile_origins compiled) member
  simp [firstOrderRule, origin.left, origin.right, origin.premiseFree]

/-- **The same, in the canonical presentation**: every rule of the canonical presentation of a language that
`RootRewritesOnTheStep.compile` accepts is first-order and premise-free. -/
theorem flatRoot_firstOrder {language : LanguageDef.Source} {schemas : List (Tm × Tm)}
    (compiled : RootRewritesOnTheStep.compile language = .ok schemas) :
    ∀ rule ∈ language.eraseBinderMetadata.rewrites, firstOrderRule rule = true := by
  intro rule member
  simp only [LanguageDef.Source.eraseBinderMetadata, List.mem_map] at member
  obtain ⟨original, inOriginal, rfl⟩ := member
  obtain ⟨schema, -, origin⟩ :=
    RootRewritesOnTheStep.exists_schema (RootRewritesOnTheStep.compile_origins compiled) inOriginal
  have leftSame := Pattern.eraseBinderMetadata_of_binderFree (binderFree_of_lower origin.left)
  have rightSame := Pattern.eraseBinderMetadata_of_binderFree (binderFree_of_lower origin.right)
  simp [firstOrderRule, RewriteRule.eraseBinderMetadata, leftSame, rightSame, origin.left, origin.right,
    origin.premiseFree]

/-- **A language that both compilers accept is hosted strictly rule by rule**: when the flat root compiler accepts a
language and the uniform compiler compiles its canonical presentation, which is equation-free, the run rule by rule is a
strict weak correspondence with the moves, related exactly at images. -/
theorem flatRoot_perRule_strict (R : Relations) {language : LanguageDef.Source} {schemas : List (Tm × Tm)}
    (compiled : RootRewritesOnTheStep.compile language = .ok schemas) {supply : List String}
    {program : List Clause} (computed : EquationRules.clausesOf language.eraseBinderMetadata supply = .ok program)
    (free : language.eraseBinderMetadata.isEquationFree = true) :
    ∃ C : WeakCorrespondence (equalityGSLT Expr
          (Moves R (perRuleProgram language.eraseBinderMetadata program) EquationRules.moves))
        (bagSystem R (perRuleRules language.eraseBinderMetadata program)),
      Strict C ∧ ∀ x bag, C.related x bag ↔ bag = ({current x} : Multiset Expr) :=
  perRule_strict R computed free (flatRoot_firstOrder compiled)

/-! ## On the step of the program at one frame, at the compiler's sorted terms -/

section Sorted

open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (ObjectTerm collectionFreeContexts)
open Mettapedia.GSLT.LanguageDef.ModuleSource (Module ApplicationPolicy)
open RuleSyntax.ComputedConditions (programSystem relationEvaluation specialized rows relationGraph liftWeak
  liftWeak_potential RuleWithCondition)
open Presentation.Schematic (isGuard)
open DemandRules (premiseRelations)
open QueryPremises (DataRows)
open TypedEquations (ObjectMove)
open Mettapedia.GSLT.Compilation.Hosting.Premises.Compiler (perRule_moves perRule_moded)

variable {O : Type} [DecidableEq O] [Infinite O]

/-- **Lifting a strict correspondence to the step keeps it strict**: the potential of the lift is the potential at the
bag a state reads as (`ComputedConditions.liftWeak_potential`). -/
theorem strict_liftWeak {source : GSLT} {R : Relations} {P : Set (RuleWithCondition ℕ Tm)}
    {noCollect : ∀ ρ ∈ P, ρ.rule.collect = []} {guards : ∀ ρ ∈ P, ρ.rule.body.checks.all isGuard = true}
    {restricted : ∀ ρ ∈ P, ρ.RangeRestrictedWith} {C : WeakCorrespondence source (relationEvaluation R P)}
    (strict : Strict C) : Strict (liftWeak (O := O) noCollect guards restricted C) := by
  rintro a s ⟨M, related, reads⟩
  rw [liftWeak_potential reads]
  exact strict related

variable {library : ModuleProgram.Library} {m : Module} {type : TypeExpr} {supply : List String}
  {policy : ApplicationPolicy} {out : ModuleProgram.Output type}

/-- **A presentation whose compiled clauses ask nothing is hosted strictly by its run rule by rule.** Every
presentation that `ModuleProgram.compileAt` accepts, equation-free and with compiled clauses of the step relation that
ask nothing, is hosted by a strict weak correspondence from the object terms of its sort with the moves of the sorted
GSLT, in every context with no variable of a collection type, to the step of its run rule by rule at one frame; a state
is related to a term exactly when it reads as one atom, the term at its place marked current. -/
theorem compileAt_perRule_strict_of (emitted : ModuleProgram.compileAt library m type supply policy = .ok out)
    (env : RelationEnv) (envRows : out.entry.SortedRows env) (data : DataRows env out.entry.language)
    {bound : List TypeExpr} (legal : bound ∈ collectionFreeContexts FreeTypeContext.empty)
    (free : out.entry.language.eraseBinderMetadata.isEquationFree = true) (asks : asksNothing out.clauses = true) :
    ∃ C : WeakCorrespondence
        (equalityGSLT (ObjectTerm out.entry.language.eraseBinderMetadata bound type)
          (ObjectMove env out.entry.language.eraseBinderMetadata bound type))
        (programSystem O (specialized rows
          (relationGraph (premiseRelations env out.entry.language.eraseBinderMetadata))
          {ρ | ρ ∈ perRuleRules out.entry.language.eraseBinderMetadata out.clauses})),
      Strict C ∧ ∀ s state, C.related s state ↔
        ReadsBag state ({current (EquationRules.placeRow bound type s.1)} : Multiset Expr) := by
  have computed := ((ModuleProgram.compileAt_iff (policy := policy) ..).mp emitted).2.2
  have injective : Function.Injective fun s : ObjectTerm out.entry.language.eraseBinderMetadata bound type =>
      EquationRules.placeRow bound type s.1 :=
    fun _ _ same => Subtype.ext (EquationRules.placeRow_inj same).2.2
  have movesIff : ∀ (a : ObjectTerm out.entry.language.eraseBinderMetadata bound type) (w : Expr),
      Moves (premiseRelations env out.entry.language.eraseBinderMetadata)
          (perRuleProgram out.entry.language.eraseBinderMetadata out.clauses) EquationRules.moves
          (EquationRules.placeRow bound type a.1) w ↔
        ∃ b : ObjectTerm out.entry.language.eraseBinderMetadata bound type,
          w = EquationRules.placeRow bound type b.1 ∧
            ObjectMove env out.entry.language.eraseBinderMetadata bound type a b :=
    fun a w => (perRule_moves computed).trans (by
      obtain ⟨⟨program, computed', -, runs⟩, -⟩ := ModuleProgram.correct emitted env envRows data
      obtain rfl := Except.ok.inj (computed'.symm.trans computed)
      exact (runs legal).1 a w)
  have plain := PerRule.composedRules_plain
    (program := perRuleProgram out.entry.language.eraseBinderMetadata out.clauses) []
    (hostedIndices out.entry.language.eraseBinderMetadata out.clauses)
  let lifted := liftWeak (O := O) (fun ρ inside => (plain ρ inside).1)
    (fun ρ inside => by rw [(plain ρ inside).2]; rfl)
    (PerRule.composedRules_restricted (perRule_moded computed) [] _)
    (PerRule.directWeak (premiseRelations env out.entry.language.eraseBinderMetadata)
      (perRuleProgram out.entry.language.eraseBinderMetadata out.clauses) (perRule_asksNothing_of free asks)
      (perRule_covers computed))
  refine ⟨SourceSemantics.restrictWeak lifted (fun s => EquationRules.placeRow bound type s.1) injective
      (fun a b => ⟨fun moved => (movesIff a _).mpr ⟨b, rfl, moved⟩, fun moved => by
        obtain ⟨b', same, moved'⟩ := (movesIff a _).mp moved
        obtain rfl := injective same
        exact moved'⟩)
      (fun a y moved => by
        obtain ⟨b, rfl, -⟩ := (movesIff a y).mp moved
        exact ⟨b, rfl⟩),
    SourceSemantics.restrictWeak_strict (strict_liftWeak (PerRule.directWeak_strict _ _)), fun s state => ?_⟩
  constructor
  · rintro ⟨bag, same, reads⟩
    change bag = ({current (EquationRules.placeRow bound type s.1)} : Multiset Expr) at same
    exact same ▸ reads
  · intro reads
    exact ⟨_, rfl, reads⟩

/-- **A first-order presentation is hosted strictly by its run rule by rule**: the case of
`compileAt_perRule_strict_of` whose rules are first-order with computed premises. -/
theorem compileAt_perRule_strict (emitted : ModuleProgram.compileAt library m type supply policy = .ok out)
    (env : RelationEnv) (envRows : out.entry.SortedRows env) (data : DataRows env out.entry.language)
    {bound : List TypeExpr} (legal : bound ∈ collectionFreeContexts FreeTypeContext.empty)
    (free : out.entry.language.eraseBinderMetadata.isEquationFree = true)
    (rules : ∀ rule ∈ out.entry.language.eraseBinderMetadata.rewrites, firstOrderRule rule = true) :
    ∃ C : WeakCorrespondence
        (equalityGSLT (ObjectTerm out.entry.language.eraseBinderMetadata bound type)
          (ObjectMove env out.entry.language.eraseBinderMetadata bound type))
        (programSystem O (specialized rows
          (relationGraph (premiseRelations env out.entry.language.eraseBinderMetadata))
          {ρ | ρ ∈ perRuleRules out.entry.language.eraseBinderMetadata out.clauses})),
      Strict C ∧ ∀ s state, C.related s state ↔
        ReadsBag state ({current (EquationRules.placeRow bound type s.1)} : Multiset Expr) :=
  compileAt_perRule_strict_of emitted env envRows data legal free
    (asksNothing_of_firstOrder ((ModuleProgram.compileAt_iff (policy := policy) ..).mp emitted).2.2 rules)

/-- **A presentation that both compilers accept is hosted strictly by the uniform compiler's run rule by rule**: when
the flat root compiler accepts the canonical presentation of an accepted, equation-free presentation, its run rule by
rule hosts it strictly on the step at one frame, as the root compiler's program does
(`SourceSemantics.rootSortedWeak`). -/
theorem compileAt_flatRoot_perRule_strict {schemas : List (Tm × Tm)}
    (emitted : ModuleProgram.compileAt library m type supply policy = .ok out)
    (env : RelationEnv) (envRows : out.entry.SortedRows env) (data : DataRows env out.entry.language)
    {bound : List TypeExpr} (legal : bound ∈ collectionFreeContexts FreeTypeContext.empty)
    (free : out.entry.language.eraseBinderMetadata.isEquationFree = true)
    (rootCompiled : RootRewritesOnTheStep.compile out.entry.language.eraseBinderMetadata = .ok schemas) :
    ∃ C : WeakCorrespondence
        (equalityGSLT (ObjectTerm out.entry.language.eraseBinderMetadata bound type)
          (ObjectMove env out.entry.language.eraseBinderMetadata bound type))
        (programSystem O (specialized rows
          (relationGraph (premiseRelations env out.entry.language.eraseBinderMetadata))
          {ρ | ρ ∈ perRuleRules out.entry.language.eraseBinderMetadata out.clauses})),
      Strict C ∧ ∀ s state, C.related s state ↔
        ReadsBag state ({current (EquationRules.placeRow bound type s.1)} : Multiset Expr) :=
  compileAt_perRule_strict emitted env envRows data legal free (flatRoot_rules rootCompiled)

end Sorted

/-! ## Controls -/

namespace Controls

/-- The step relation's clause of a rule, and whether it asks something. -/
def asks (left right : Pattern) (premises : List Premise) : Option Bool :=
  (tripleClause DemandRules.stepRelation left right premises).map fun c => (conditionsOf c.body).isNone

/-- The number of conditions of the step relation's clause of a rule that asks nothing. -/
def conditionCount (left right : Pattern) (premises : List Premise) : Option (Option ℕ) :=
  (tripleClause DemandRules.stepRelation left right premises).map fun c => (conditionsOf c.body).map List.length

/-- `f(x) ⇝ g(y) if r(x, y)`. -/
def queryRule : RewriteRule where
  name := "query"
  typeContext := []
  premises := [.relationQuery "r" [.fvar "x", .fvar "y"]]
  left := .apply "f" [.fvar "x"]
  right := .apply "g" [.fvar "y"]

/-- **Positive control**: `f(x) ⇝ g(y) if r(x, y)` is first-order with a computed premise; its clause has one
condition, the query, and asks nothing. -/
theorem query_asksNothing :
    firstOrderRule queryRule = true ∧
      conditionCount queryRule.left queryRule.right queryRule.premises = some (some 1) :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- **Negative control**: `{x, ...rest} ⇝ x` matches an element of a bag, so its clause asks a pick. -/
theorem bag_asks :
    asks (.collection .hashBag [.fvar "x"] (some "rest")) (.fvar "x") [] = some true := by
  decide +kernel

/-- `f(λ. x) ⇝ g(λ. x)`: a name matched under a binder, used under the same binder. -/
def sameDepthRule : RewriteRule where
  name := "sameDepth"
  typeContext := []
  premises := []
  left := .apply "f" [.lambda none (.fvar "x")]
  right := .apply "g" [.lambda none (.fvar "x")]

/-- **Positive control, beyond the first-order class**: `f(λ. x) ⇝ g(λ. x)` has a binder, so it is not first-order,
yet its clause asks nothing, since `x` is used at the depth where it is matched. The compiled criterion `asksNothing`
is wider than `firstOrderRule`. -/
theorem sameDepth_asksNothing :
    firstOrderRule sameDepthRule = false ∧
      asks sameDepthRule.left sameDepthRule.right sameDepthRule.premises = some false :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- **Negative control**: `f(x) ⇝ λ. x` uses the matched `x` under a binder, so its clause asks a lift. -/
theorem binder_asks :
    asks (.apply "f" [.fvar "x"]) (.lambda none (.fvar "x")) [] = some true := by
  decide +kernel

end Controls

end Mettapedia.GSLT.Compilation.Hosting.Premises.FirstOrder

#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.FirstOrder.asksNothing_iff
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.FirstOrder.asksNothing_of_firstOrder
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.FirstOrder.perRule_asksNothing_of
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.FirstOrder.perRule_asksNothing
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.FirstOrder.perRule_strict_of
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.FirstOrder.perRule_strict
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.FirstOrder.flatRoot_firstOrder
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.FirstOrder.flatRoot_perRule_strict
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.FirstOrder.strict_liftWeak
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.FirstOrder.compileAt_perRule_strict_of
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.FirstOrder.compileAt_perRule_strict
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.FirstOrder.compileAt_flatRoot_perRule_strict
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.FirstOrder.Controls.query_asksNothing
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.FirstOrder.Controls.sameDepth_asksNothing
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.FirstOrder.Controls.bag_asks
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.FirstOrder.Controls.binder_asks
