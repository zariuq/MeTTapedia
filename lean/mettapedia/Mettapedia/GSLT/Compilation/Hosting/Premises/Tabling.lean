module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.Saturation

/-!
# The tables of a composed run: saturation read from the clauses

A composed run of clauses (`PerRule.composedRules`) hosts some clauses at the current term and asks the questions of
the others by demand. On the set store it hosts the terms with no infinite run at their images exactly when the least
closure of each image, under the rules that take nothing, is finite (`Saturation.hosted_iff_saturates`). This module
reads that closure from the clauses and their least model, with no rule and no run:

* `Called x relation input`: **the calls from a term**. A seeded relation is called at the term, and an instance of a
  clause rooted at the term calls the question of each goal it reaches, at every instance whose goals before it hold.
* `Rooted x index c θ`: an instance of a clause is **rooted** at a term when the clause is hosted at the term and asks,
  its input being the term, or when the clause's relation is called from the term at the instance's input.
* `Instances x index c passed`: the rooted instances of a clause whose first `passed` goals hold, as the values of the
  unknowns bound so far.
* `Answers x index c`: the input and output of the rooted instances of a clause whose goals all hold.

**The closure at the image of a term is its tables** (`closure_eq_tables`): the current atom, the demands of the
calls, the rooted instances after each goal, and the answers. So it is finite exactly when there are finitely many
calls and each clause has finitely many instances after each goal and finitely many answers (`closure_finite_iff`).
This is the termination condition of tabled evaluation, stated at the source; the instances count because a given
relation can hold at infinitely many values. When each clause binds its output by its input and goals, the answers
are a function of the instances that passed every goal, and finitely many calls and instances suffice
(`finiteTables_iff_of_outputs`). With `Saturation.hosted_iff_saturates`, a composed run hosts the terms with no
infinite run at their images exactly when the tables at each are finite (`hosted_iff_finiteTables`).

Controls (`Controls`):
* `a ⇝ b` with `c ⇝ y if a ⇝ y`, hosted: the one call from `c` is `a` (`calls_from_c`), and the tables are finite at
  every term (`askA_finiteTables`).
* `x ⇝ y if s(x) ⇝ y` at `a`: the calls `sⁿ(a)` for every `n ≥ 1` (`grow_calls_infinite`), so the tables at `a` are
  infinite, read at the source (`grow_not_finiteTables`).
* **No condition follows from the other two.** A seeded clause `a ⇝ b if z ⇝₁ w`, whose question's input nothing
  binds, calls relation `1` at every value, with finitely many instances and answers (`unmoded_tables`). A seeded
  clause `a ⇝ b if k(v)`, under a relation `k` that holds at every value, has one call and one answer and infinitely
  many instances after its condition (`choice_tables`). A seeded clause `a ⇝ y`, which nothing binds `y` in, has one
  call and one instance and infinitely many answers (`free_tables`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.Tabling

open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting
  (WeakCorrespondence)
open NamesOnTheStep (Expr)
open RootRewritesOnTheStep (symTerm appTerm)
open RuleSyntax
open RuleSyntax.Presentation.Schematic
open RuleSyntax.Machines
open RuleSyntax.ComputedConditions (RuleWithCondition Condition Relations setEvaluation)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open Mettapedia.GSLT.Compilation.Uniform
open Mettapedia.GSLT.Compilation.Uniform.DemandTransformation
open Mettapedia.GSLT.Compilation.Hosting.DemandSaturation (Ground consequence)
open Mettapedia.GSLT.Compilation.Hosting.Premises.PerRule
open Mettapedia.GSLT.Compilation.Hosting.Premises.Saturation

/-! ## The tables of a term -/

section Tables

variable (R : Relations) (program : List Clause) (seeded top : List ℕ)

/-- **The calls from a term**: the relations a run at the term asks, each with its input. -/
inductive Called (x : Expr) : ℕ → Expr → Prop
  /-- A seeded relation is called at the term. -/
  | seed {relation : ℕ} : relation ∈ seeded → Called x relation x
  /-- An instance of a clause hosted at the term that asks, with the term as its input, calls the question of each
  goal it reaches. -/
  | hosted {index : ℕ} {c : Clause} {passed relation : ℕ} {input output : Tm} {θ : ℕ → Expr} :
      index ∈ top → program[index]? = some c → conditionsOf c.body = none → inst θ c.input = x →
      c.body[passed]? = some (.ask relation input output) →
      (∀ g ∈ c.body.take passed, goalHolds R (Derives R program) θ g) → Called x relation (inst θ input)
  /-- An instance of a clause whose relation is called at the instance's input calls the question of each goal it
  reaches. -/
  | called {index : ℕ} {c : Clause} {passed relation : ℕ} {input output : Tm} {θ : ℕ → Expr} :
      program[index]? = some c → Called x c.relation (inst θ c.input) →
      c.body[passed]? = some (.ask relation input output) →
      (∀ g ∈ c.body.take passed, goalHolds R (Derives R program) θ g) → Called x relation (inst θ input)

/-- **An instance of a clause rooted at a term**: the clause is hosted at the term and asks, and the instance's input is
the term; or the clause's relation is called from the term at the instance's input. -/
def Rooted (x : Expr) (index : ℕ) (c : Clause) (θ : ℕ → Expr) : Prop :=
  (index ∈ top ∧ conditionsOf c.body = none ∧ inst θ c.input = x) ∨
    Called R program seeded top x c.relation (inst θ c.input)

/-- **The instances of a clause rooted at a term that passed its first goals**, as the values of the unknowns bound so
far. -/
def Instances (x : Expr) (index : ℕ) (c : Clause) (passed : ℕ) : Set Expr :=
  {values | ∃ θ : ℕ → Expr, Rooted R program seeded top x index c θ ∧
    (∀ g ∈ c.body.take passed, goalHolds R (Derives R program) θ g) ∧ values = inst θ (valuesTerm (boundAt c passed))}

/-- **The answers of a clause at a term**: the input and output of its rooted instances whose goals all hold. -/
def Answers (x : Expr) (index : ℕ) (c : Clause) : Set (Expr × Expr) :=
  {pair | ∃ θ : ℕ → Expr, Rooted R program seeded top x index c θ ∧
    (∀ g ∈ c.body, goalHolds R (Derives R program) θ g) ∧ pair = (inst θ c.input, inst θ c.output)}

/-- **The tables of a term**: its current atom, the demands of its calls, the rooted instances of the clauses after each
of their goals, and their answers. -/
def tables (x : Expr) : Set Expr :=
  {current x} ∪ (fun call : ℕ × Expr => demand call.1 call.2) '' {call | Called R program seeded top x call.1 call.2} ∪
    {a | ∃ index c, program[index]? = some c ∧ ∃ passed ≤ c.body.length,
      ∃ values ∈ Instances R program seeded top x index c passed, a = supplementary (Nat.pair index passed) values} ∪
    {a | ∃ index c, program[index]? = some c ∧
      ∃ pair ∈ Answers R program seeded top x index c, a = answer c.relation pair.1 pair.2}

/-- **Finite tables at a term**: finitely many calls, and each clause has finitely many rooted instances after each of
its goals and finitely many answers. -/
def FiniteTables (x : Expr) : Prop :=
  {call : ℕ × Expr | Called R program seeded top x call.1 call.2}.Finite ∧
    ∀ index c, program[index]? = some c →
      (∀ passed ≤ c.body.length, (Instances R program seeded top x index c passed).Finite) ∧
        (Answers R program seeded top x index c).Finite

end Tables

/-! ## Instances and calls -/

section Instances

variable {R : Relations} {program : List Clause} {seeded top : List ℕ}

/-- **A rooted instance calls the question of each goal it reaches.** -/
theorem Called.ask {x : Expr} {index : ℕ} {c : Clause} {θ : ℕ → Expr} (found : program[index]? = some c)
    (rooted : Rooted R program seeded top x index c θ) {passed relation : ℕ} {input output : Tm}
    (goalFound : c.body[passed]? = some (.ask relation input output))
    (before : ∀ g ∈ c.body.take passed, goalHolds R (Derives R program) θ g) :
    Called R program seeded top x relation (inst θ input) := by
  rcases rooted with ⟨inTop, asks, at_⟩ | called
  · exact .hosted inTop found asks at_ goalFound before
  · exact .called found called goalFound before

/-- Whether an instance is rooted depends only on the values of its input's unknowns. -/
theorem rooted_congr {x : Expr} {index : ℕ} {c : Clause} {θ θ' : ℕ → Expr}
    (agree : ∀ y ∈ unknowns c.input, θ y = θ' y) (rooted : Rooted R program seeded top x index c θ) :
    Rooted R program seeded top x index c θ' := by
  unfold Rooted at rooted ⊢
  rw [← inst_agree c.input agree]
  exact rooted

/-- The goals before the next one, and the next one, are the goals before the one after. -/
theorem passed_succ {c : Clause} {passed : ℕ} {goal : Goal} (goalFound : c.body[passed]? = some goal)
    {θ : ℕ → Expr} (before : ∀ g ∈ c.body.take passed, goalHolds R (Derives R program) θ g)
    (here : goalHolds R (Derives R program) θ goal) :
    ∀ g ∈ c.body.take (passed + 1), goalHolds R (Derives R program) θ g := by
  rw [take_succ_goals goalFound]
  intro g inside
  rcases List.mem_append.mp inside with earlier | now
  · exact before g earlier
  · rw [List.mem_singleton.mp now]
    exact here

end Instances

/-! ## Reading the tables -/

section Reading

variable {R : Relations} {program : List Clause} {seeded top : List ℕ}

theorem current_mem_tables (x : Expr) : current x ∈ tables R program seeded top x :=
  Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_singleton _)))

theorem demand_mem_tables {x : Expr} {relation : ℕ} {v : Expr} (called : Called R program seeded top x relation v) :
    demand relation v ∈ tables R program seeded top x :=
  Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_right _ ⟨(relation, v), called, rfl⟩))

theorem instance_mem_tables {x : Expr} {index passed : ℕ} {c : Clause} (found : program[index]? = some c)
    (within : passed ≤ c.body.length) {θ : ℕ → Expr} (rooted : Rooted R program seeded top x index c θ)
    (goals : ∀ g ∈ c.body.take passed, goalHolds R (Derives R program) θ g) :
    supplementary (Nat.pair index passed) (inst θ (valuesTerm (boundAt c passed))) ∈ tables R program seeded top x :=
  Set.mem_union_left _ (Set.mem_union_right _ ⟨index, c, found, passed, within, _, ⟨θ, rooted, goals, rfl⟩, rfl⟩)

theorem answer_mem_tables {x : Expr} {index : ℕ} {c : Clause} (found : program[index]? = some c) {θ : ℕ → Expr}
    (rooted : Rooted R program seeded top x index c θ) (goals : ∀ g ∈ c.body, goalHolds R (Derives R program) θ g) :
    answer c.relation (inst θ c.input) (inst θ c.output) ∈ tables R program seeded top x :=
  Set.mem_union_right _ ⟨index, c, found, _, ⟨θ, rooted, goals, rfl⟩, rfl⟩

/-- The one current atom of the tables of a term is the term's. -/
theorem current_of_tables {x y : Expr} (inside : current y ∈ tables R program seeded top x) : y = x := by
  rcases inside with ((same | ⟨_, _, same⟩) | ⟨_, _, _, _, _, _, _, same⟩) | ⟨_, _, _, _, _, same⟩
  · exact current_inj.mp (Set.mem_singleton_iff.mp same)
  · simp [demand, current] at same
  · simp [supplementary, current] at same
  · simp [answer, current] at same

/-- A demand in the tables of a term is a call from it. -/
theorem called_of_tables {x : Expr} {relation : ℕ} {v : Expr} (inside : demand relation v ∈ tables R program seeded top x) :
    Called R program seeded top x relation v := by
  rcases inside with ((same | ⟨⟨relation', v'⟩, called, same⟩) | ⟨_, _, _, _, _, _, _, same⟩) | ⟨_, _, _, _, _, same⟩
  · simp [demand, current] at same
  · simp only [demand, Expr.app.injEq, Expr.sym.injEq, true_and] at same
    obtain ⟨rfl, rfl⟩ := same
    exact called
  · simp [demand, supplementary] at same
  · simp [demand, answer] at same

/-- **An instance in the tables of a term, read at an assignment**, is rooted at the term and its goals so far hold. -/
theorem instance_of_tables {x : Expr} {index passed : ℕ} {c : Clause} (found : program[index]? = some c)
    {θ : ℕ → Expr}
    (inside : supplementary (Nat.pair index passed) (inst θ (valuesTerm (boundAt c passed))) ∈
      tables R program seeded top x) :
    passed ≤ c.body.length ∧ Rooted R program seeded top x index c θ ∧
      ∀ g ∈ c.body.take passed, goalHolds R (Derives R program) θ g := by
  rcases inside with ((same | ⟨_, _, same⟩) |
    ⟨index', c', found', passed', within, values, ⟨θ', rooted, goals, rfl⟩, same⟩) | ⟨_, _, _, _, _, same⟩
  · simp [supplementary, current] at same
  · simp [demand, supplementary] at same
  · obtain ⟨key, valuesSame⟩ := supplementary_inj.mp same
    obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.mp key
    obtain rfl : c = c' := Option.some.inj (found.symm.trans found')
    have agree := values_agree valuesSame
    exact ⟨within, rooted_congr (fun y inY => (agree y (input_bound c passed y inY)).symm) rooted,
      fun g inside => goalHolds_congr g (fun y inY => (agree y (goal_bound inside y inY)).symm) (goals g inside)⟩
  · simp [answer, supplementary] at same

/-- **An answer in the tables of a term holds in the least model.** -/
theorem answer_of_tables {x : Expr} {relation : ℕ} {v y : Expr}
    (inside : answer relation v y ∈ tables R program seeded top x) : Derives R program relation v y := by
  rcases inside with ((same | ⟨_, _, same⟩) | ⟨_, _, _, _, _, _, _, same⟩) |
    ⟨index, c, found, pair, ⟨θ, -, goals, rfl⟩, same⟩
  · simp [answer, current] at same
  · simp [answer, demand] at same
  · simp [answer, supplementary] at same
  · obtain ⟨rfl, rfl, rfl⟩ := answer_inj.mp same
    exact derives_of_clause (List.mem_of_getElem? found) θ goals

end Reading

/-! ## The closure at an image is the tables -/

section Closure

variable {R : Relations} {program : List Clause} {seeded top : List ℕ}

theorem read_mem {rules : List (RuleWithCondition ℕ Tm)} (g : Ground R rules) {q : Tm}
    (inside : q ∈ g.rule.rule.body.read) : inst g.assignment q ∈ ((consequence R rules g).read : Set Expr) :=
  Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.mem_map.mpr ⟨q, inside, rfl⟩))

theorem made_cases {rules : List (RuleWithCondition ℕ Tm)} (g : Ground R rules) {a : Expr}
    (made : a ∈ ((consequence R rules g).made : Set Expr)) :
    ∃ q ∈ g.rule.rule.body.produce, a = inst g.assignment q := by
  obtain ⟨q, inside, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_coe.mp made))
  exact ⟨q, inside, rfl⟩

/-- **The tables of a term are closed** under the rules of the run that take nothing, so the closure at the image of
the term lies in them. -/
theorem closure_subset_tables (x : Expr) :
    closure R (composedRules program seeded top) {current x} ⊆ tables R program seeded top x := by
  refine closure_le (fun a inside => ?_) fun g enabled => ?_
  · rw [Finset.coe_singleton, Set.mem_singleton_iff] at inside
    rw [inside]
    exact current_mem_tables x
  have reads : ∀ q ∈ g.rule.rule.body.read, inst g.assignment q ∈ tables R program seeded top x :=
    fun q inside => enabled (read_mem g inside)
  have holds := g.conditions
  suffices produced : ∀ q ∈ g.rule.rule.body.produce, inst g.assignment q ∈ tables R program seeded top x by
    intro a inside
    obtain ⟨q, inProduce, rfl⟩ := made_cases g inside
    exact produced q inProduce
  rcases quiet_cases g.member g.takesNothing with ⟨relation, inSeeded, isRule⟩ |
    ⟨index, inTop, c, found, asks, isRule⟩ | inDemand
  · rw [isRule] at reads ⊢
    have read := reads (currentRow (.var 0)) (List.mem_singleton_self _)
    rw [inst_currentRow] at read
    have here : g.assignment 0 = x := current_of_tables read
    intro q inside
    obtain rfl := List.mem_singleton.mp inside
    rw [inst_demandRow, inst_unknown, here]
    exact demand_mem_tables (.seed inSeeded)
  · rw [isRule] at reads ⊢
    have read := reads (currentRow c.input) (List.mem_singleton_self _)
    rw [inst_currentRow] at read
    intro q inside
    obtain rfl := List.mem_singleton.mp inside
    rw [inst_supplementaryRow]
    exact instance_mem_tables found (Nat.zero_le _) (Or.inl ⟨inTop, asks, current_of_tables read⟩) (by simp)
  · obtain ⟨index, c, found, isRule | isRule | ⟨passed, goal, goalFound, inGoal⟩⟩ := mem_demandRules inDemand
    · rw [isRule] at reads ⊢
      have read := reads (demandRow c.relation c.input) (List.mem_singleton_self _)
      rw [inst_demandRow] at read
      intro q inside
      obtain rfl := List.mem_singleton.mp inside
      rw [inst_supplementaryRow]
      exact instance_mem_tables found (Nat.zero_le _) (Or.inr (called_of_tables read)) (by simp)
    · rw [isRule] at reads ⊢
      have read := reads (supplementaryRow index c.body.length (valuesTerm (boundAt c c.body.length)))
        (List.mem_singleton_self _)
      rw [inst_supplementaryRow] at read
      obtain ⟨-, rooted, goals⟩ := instance_of_tables found read
      rw [List.take_length] at goals
      intro q inside
      obtain rfl := List.mem_singleton.mp inside
      rw [inst_answerRow]
      exact answer_mem_tables found rooted goals
    · have within : passed + 1 ≤ c.body.length := (List.getElem?_eq_some_iff.mp goalFound).1
      cases goal with
      | query condition =>
          rw [goalRules, List.mem_singleton] at inGoal
          rw [inGoal] at reads holds ⊢
          have read := reads (supplementaryRow index passed (valuesTerm (boundAt c passed)))
            (List.mem_singleton_self _)
          rw [inst_supplementaryRow] at read
          obtain ⟨-, rooted, before⟩ := instance_of_tables found read
          have here : goalHolds R (Derives R program) g.assignment (.query condition) :=
            holds condition (List.mem_singleton_self _)
          intro q inside
          obtain rfl := List.mem_singleton.mp inside
          rw [inst_supplementaryRow]
          exact instance_mem_tables found within rooted (passed_succ goalFound before here)
      | ask relation input output =>
          simp only [goalRules, List.mem_cons, List.not_mem_nil, or_false] at inGoal
          rcases inGoal with isRule | isRule
          · rw [isRule] at reads ⊢
            have read := reads (supplementaryRow index passed (valuesTerm (boundAt c passed)))
              (List.mem_singleton_self _)
            rw [inst_supplementaryRow] at read
            obtain ⟨-, rooted, before⟩ := instance_of_tables found read
            intro q inside
            obtain rfl := List.mem_singleton.mp inside
            rw [inst_demandRow]
            exact demand_mem_tables (Called.ask found rooted goalFound before)
          · rw [isRule] at reads ⊢
            have read := reads (supplementaryRow index passed (valuesTerm (boundAt c passed))) List.mem_cons_self
            rw [inst_supplementaryRow] at read
            obtain ⟨-, rooted, before⟩ := instance_of_tables found read
            have answered := reads (answerRow relation input output)
              (List.mem_cons_of_mem _ (List.mem_singleton_self _))
            rw [inst_answerRow] at answered
            have here : goalHolds R (Derives R program) g.assignment (.ask relation input output) :=
              answer_of_tables answered
            intro q inside
            obtain rfl := List.mem_singleton.mp inside
            rw [inst_supplementaryRow]
            exact instance_mem_tables found within rooted (passed_succ goalFound before here)

theorem current_mem_closure (x : Expr) : current x ∈ closure R (composedRules program seeded top) {current x} :=
  subset_closure _ (Finset.mem_coe.mpr (Finset.mem_singleton_self _))

/-- An instance starts in a closure that holds the current atom at its input, when its clause is hosted and asks, or
the demand of its relation at its input. -/
theorem started_mem_closure {S : Finset Expr} {x : Expr}
    (present : current x ∈ closure R (composedRules program seeded top) S) {index : ℕ} {c : Clause}
    (found : program[index]? = some c) {θ : ℕ → Expr}
    (started : (index ∈ top ∧ conditionsOf c.body = none ∧ inst θ c.input = x) ∨
      demand c.relation (inst θ c.input) ∈ closure R (composedRules program seeded top) S) :
    supplementary (Nat.pair index 0) (inst θ (valuesTerm (boundAt c 0))) ∈
      closure R (composedRules program seeded top) S := by
  rcases started with ⟨inTop, asks, at_⟩ | demanded
  · have reads : ∀ a ∈ [currentRow c.input].map (inst θ), a ∈ closure R (composedRules program seeded top) S := by
      intro a inside
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at inside
      rw [inside, inst_currentRow, at_]
      exact present
    exact mem_closure_of_reads ⟨startRule index c, start_mem inTop found asks, rfl, θ,
      by simp [startRule, readRule, equationsOf], by simp [startRule, readRule]⟩ reads (by simp [startRule, readRule])
  · have reads : ∀ a ∈ [demandRow c.relation c.input].map (inst θ),
        a ∈ closure R (composedRules program seeded top) S := by
      intro a inside
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at inside
      rw [inside, inst_demandRow]
      exact demanded
    exact mem_closure_of_reads ⟨entryRule index c, run_mem (List.mem_append_right _ (entryRule_mem found)), rfl, θ,
      by simp [entryRule, readRule, equationsOf], by simp [entryRule, readRule]⟩ reads (by simp [entryRule, readRule])

/-- An instance in a closure that reaches a question demands it there. -/
theorem asked_mem_closure {S : Finset Expr} {index passed relation : ℕ} {c : Clause} {input output : Tm}
    (found : program[index]? = some c) (goalFound : c.body[passed]? = some (.ask relation input output))
    {θ : ℕ → Expr}
    (reached : supplementary (Nat.pair index passed) (inst θ (valuesTerm (boundAt c passed))) ∈
      closure R (composedRules program seeded top) S) :
    demand relation (inst θ input) ∈ closure R (composedRules program seeded top) S := by
  have reads : ∀ a ∈ [supplementaryRow index passed (valuesTerm (boundAt c passed))].map (inst θ),
      a ∈ closure R (composedRules program seeded top) S := by
    intro a inside
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at inside
    rw [inside, inst_supplementaryRow]
    exact reached
  exact mem_closure_of_reads ⟨_, run_mem (List.mem_append_right _
      (goalRules_mem found goalFound List.mem_cons_self)), rfl, θ, by simp [readRule, equationsOf],
    by simp [readRule]⟩ reads (by simp [readRule])

/-- An instance in a closure that passed every goal answers there. -/
theorem answered_mem_closure {S : Finset Expr} {index : ℕ} {c : Clause} (found : program[index]? = some c)
    {θ : ℕ → Expr}
    (finished : supplementary (Nat.pair index c.body.length) (inst θ (valuesTerm (boundAt c c.body.length))) ∈
      closure R (composedRules program seeded top) S) :
    answer c.relation (inst θ c.input) (inst θ c.output) ∈ closure R (composedRules program seeded top) S := by
  have reads : ∀ a ∈ [supplementaryRow index c.body.length (valuesTerm (boundAt c c.body.length))].map (inst θ),
      a ∈ closure R (composedRules program seeded top) S := by
    intro a inside
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at inside
    rw [inside, inst_supplementaryRow]
    exact finished
  exact mem_closure_of_reads ⟨exitRule index c, run_mem (List.mem_append_right _ (exitRule_mem found)), rfl, θ,
    by simp [exitRule, readRule, equationsOf], by simp [exitRule, readRule]⟩ reads (by simp [exitRule, readRule])

/-- **The demand of every call from a term is in the closure at its image.** -/
theorem called_mem_closure {x : Expr} {relation : ℕ} {v : Expr} (called : Called R program seeded top x relation v) :
    demand relation v ∈ closure R (composedRules program seeded top) {current x} := by
  induction called with
  | seed inSeeded =>
      have reads : ∀ a ∈ [currentRow (.var 0)].map (inst fun _ => x),
          a ∈ closure R (composedRules program seeded top) {current x} := by
        intro a inside
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at inside
        rw [inside]
        exact current_mem_closure x
      exact mem_closure_of_reads ⟨seedRule _, run_mem (List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨_, inSeeded, rfl⟩))), rfl, fun _ => x, by simp [seedRule, readRule, equationsOf],
        by simp [seedRule, readRule]⟩ reads (by simp [seedRule, readRule])
  | hosted inTop found asks at_ goalFound before =>
      exact asked_mem_closure found goalFound (passes_in_closure found
        (started_mem_closure (current_mem_closure x) found (.inl ⟨inTop, asks, at_⟩)) _
        (Nat.le_of_lt (List.getElem?_eq_some_iff.mp goalFound).1) before)
  | called found _ goalFound before demanded =>
      exact asked_mem_closure found goalFound (passes_in_closure found
        (started_mem_closure (current_mem_closure x) found (.inr demanded)) _
        (Nat.le_of_lt (List.getElem?_eq_some_iff.mp goalFound).1) before)

/-- **A rooted instance starts in the closure at the image of the term.** -/
theorem rooted_mem_closure {x : Expr} {index : ℕ} {c : Clause} (found : program[index]? = some c) {θ : ℕ → Expr}
    (rooted : Rooted R program seeded top x index c θ) :
    supplementary (Nat.pair index 0) (inst θ (valuesTerm (boundAt c 0))) ∈
      closure R (composedRules program seeded top) {current x} :=
  started_mem_closure (current_mem_closure x) found (Or.imp_right called_mem_closure rooted)

/-- **The tables of a term lie in the closure at its image.** -/
theorem tables_subset_closure (x : Expr) :
    tables R program seeded top x ⊆ closure R (composedRules program seeded top) {current x} := by
  intro a inside
  rcases inside with ((same | ⟨⟨relation, v⟩, called, rfl⟩) |
    ⟨index, c, found, passed, within, values, ⟨θ, rooted, goals, rfl⟩, rfl⟩) |
    ⟨index, c, found, pair, ⟨θ, rooted, goals, rfl⟩, rfl⟩
  · rw [Set.mem_singleton_iff.mp same]
    exact current_mem_closure x
  · exact called_mem_closure called
  · exact passes_in_closure found (rooted_mem_closure found rooted) passed within goals
  · exact answered_mem_closure found (passes_in_closure found (rooted_mem_closure found rooted) _ le_rfl
      (by rwa [List.take_length]))

/-- **The closure at the image of a term is its tables**: the current atom, the demands of its calls, the rooted
instances of the clauses after each goal, and their answers. -/
theorem closure_eq_tables (x : Expr) :
    closure R (composedRules program seeded top) {current x} = tables R program seeded top x :=
  Set.Subset.antisymm (closure_subset_tables x) (tables_subset_closure x)

end Closure

/-! ## Finite tables -/

section Finite

variable {R : Relations} {program : List Clause} {seeded top : List ℕ}

/-- **What each of finitely many clauses gives finitely many of is finitely many.** -/
theorem finite_of_clauses {β : Type} {P : ℕ → Clause → Set β}
    (finite : ∀ index c, program[index]? = some c → (P index c).Finite) :
    {b | ∃ index c, program[index]? = some c ∧ b ∈ P index c}.Finite := by
  have atMostOne : ∀ index : ℕ, {c : Clause | program[index]? = some c}.Subsingleton := by
    intro index c found c' found'
    exact Option.some.inj ((found : program[index]? = some c).symm.trans found')
  refine ((Set.finite_Iio program.length).biUnion fun index _ =>
    (atMostOne index).finite.biUnion fun c found => finite index c found).subset ?_
  rintro b ⟨index, c, found, inside⟩
  exact Set.mem_biUnion (List.getElem?_eq_some_iff.mp found).1 (Set.mem_biUnion found inside)

/-- **The tables of a term are finite exactly when there are finitely many calls, and each clause has finitely many
rooted instances after each goal and finitely many answers.** -/
theorem tables_finite_iff (x : Expr) :
    (tables R program seeded top x).Finite ↔ FiniteTables R program seeded top x := by
  constructor
  · intro finite
    refine ⟨Set.Finite.of_finite_image (f := fun call : ℕ × Expr => demand call.1 call.2) (finite.subset ?_) ?_,
      fun index c found => ⟨fun passed within => ?_, ?_⟩⟩
    · rintro a ⟨⟨relation, v⟩, called, rfl⟩
      exact demand_mem_tables called
    · rintro ⟨relation, v⟩ - ⟨relation', v'⟩ - same
      simp only [demand, Expr.app.injEq, Expr.sym.injEq, true_and] at same
      obtain ⟨rfl, rfl⟩ := same
      rfl
    · refine Set.Finite.of_finite_image (f := supplementary (Nat.pair index passed)) (finite.subset ?_) ?_
      · rintro a ⟨values, ⟨θ, rooted, goals, rfl⟩, rfl⟩
        exact instance_mem_tables found within rooted goals
      · intro v _ w _ same
        exact (supplementary_inj.mp same).2
    · refine Set.Finite.of_finite_image (f := fun pair : Expr × Expr => answer c.relation pair.1 pair.2)
        (finite.subset ?_) ?_
      · rintro a ⟨pair, ⟨θ, rooted, goals, rfl⟩, rfl⟩
        exact answer_mem_tables found rooted goals
      · rintro ⟨v, y⟩ - ⟨v', y'⟩ - same
        obtain ⟨-, rfl, rfl⟩ := answer_inj.mp same
        rfl
  · rintro ⟨calls, clauses⟩
    unfold tables
    refine (((Set.finite_singleton _).union (calls.image _)).union ?_).union ?_
    · refine (finite_of_clauses (P := fun index c => ⋃ passed ∈ Set.Iic c.body.length,
          supplementary (Nat.pair index passed) '' Instances R program seeded top x index c passed)
        fun index c found => (Set.finite_Iic _).biUnion fun passed within =>
          ((clauses index c found).1 passed within).image _).subset ?_
      rintro a ⟨index, c, found, passed, within, values, inside, rfl⟩
      exact ⟨index, c, found, Set.mem_biUnion within ⟨values, inside, rfl⟩⟩
    · refine (finite_of_clauses (P := fun index c => (fun pair : Expr × Expr => answer c.relation pair.1 pair.2) ''
          Answers R program seeded top x index c) fun index c found => (clauses index c found).2.image _).subset ?_
      rintro a ⟨index, c, found, pair, inside, rfl⟩
      exact ⟨index, c, found, pair, inside, rfl⟩

/-- **The closure at the image of a term is finite exactly when its tables are.** -/
theorem closure_finite_iff (x : Expr) :
    (closure R (composedRules program seeded top) {current x}).Finite ↔ FiniteTables R program seeded top x := by
  rw [closure_eq_tables]
  exact tables_finite_iff x

/-- **The rules saturate at the images of some terms exactly when the tables at each are finite.** -/
theorem saturates_iff {terms : Expr → Prop} :
    Saturates R terms (composedRules program seeded top) ↔ ∀ x, terms x → FiniteTables R program seeded top x :=
  ⟨fun saturates x inTerms => (closure_finite_iff x).mp (saturates x inTerms),
    fun finite x inTerms => (closure_finite_iff x).mpr (finite x inTerms)⟩

/-- The answer of an instance that passed every goal, read from the values of its unknowns. -/
noncomputable def answerOf (c : Clause) (values : Expr) : Expr × Expr :=
  open Classical in
  if found : ∃ θ : ℕ → Expr, values = inst θ (valuesTerm (boundAt c c.body.length)) then
    (inst found.choose c.input, inst found.choose c.output)
  else (values, values)

/-- When a clause binds its output, its answer is a function of the values of an instance that passed every goal. -/
theorem answerOf_values {c : Clause} (bound : ∀ y ∈ unknowns c.output, y ∈ boundAt c c.body.length)
    (θ : ℕ → Expr) :
    answerOf c (inst θ (valuesTerm (boundAt c c.body.length))) = (inst θ c.input, inst θ c.output) := by
  have found : ∃ θ' : ℕ → Expr, inst θ (valuesTerm (boundAt c c.body.length)) =
      inst θ' (valuesTerm (boundAt c c.body.length)) := ⟨θ, rfl⟩
  rw [answerOf, dite_eq_left found]
  have agree := values_agree found.choose_spec
  rw [inst_agree c.input fun y inY => (agree y (input_bound c _ y inY)).symm,
    inst_agree c.output fun y inY => (agree y (bound y inY)).symm]

/-- **When a clause binds its output, finitely many instances that passed every goal give finitely many answers.** -/
theorem answers_finite {x : Expr} {index : ℕ} {c : Clause}
    (bound : ∀ y ∈ unknowns c.output, y ∈ boundAt c c.body.length)
    (finite : (Instances R program seeded top x index c c.body.length).Finite) :
    (Answers R program seeded top x index c).Finite := by
  refine (finite.image (answerOf c)).subset ?_
  rintro pair ⟨θ, rooted, goals, rfl⟩
  exact ⟨_, ⟨θ, rooted, by rwa [List.take_length], rfl⟩, answerOf_values bound θ⟩

/-- **When every clause binds its output, finite tables are finitely many calls and instances.** -/
theorem finiteTables_iff_of_outputs
    (outputs : ∀ (index : ℕ) (c : Clause), program[index]? = some c →
      ∀ y ∈ unknowns c.output, y ∈ boundAt c c.body.length)
    {x : Expr} :
    FiniteTables R program seeded top x ↔
      {call : ℕ × Expr | Called R program seeded top x call.1 call.2}.Finite ∧
        ∀ index c, program[index]? = some c →
          ∀ passed ≤ c.body.length, (Instances R program seeded top x index c passed).Finite :=
  ⟨fun finite => ⟨finite.1, fun index c found => (finite.2 index c found).1⟩,
    fun ⟨calls, instances⟩ => ⟨calls, fun index c found => ⟨instances index c found,
      answers_finite (outputs index c found) (instances index c found _ le_rfl)⟩⟩⟩

/-- **A composed run hosts the terms with no infinite run at their images exactly when the tables at each are
finite.** -/
theorem hosted_iff_finiteTables {moves : List ℕ} (covers : Covers R program moves seeded top) {terms : Expr → Prop}
    (closedTerms : ∀ x y, terms x → Moves R program moves x y → terms y)
    (finiteRuns : ∀ x, terms x → Acc (fun after before => Moves R program moves before after) x) :
    (∃ C : WeakCorrespondence (equalityGSLT Expr (Moves R program moves))
        (setEvaluation R {ρ | ρ ∈ composedRules program seeded top}),
        ∀ x, terms x → C.related x ({current x} : Finset Expr)) ↔
      ∀ x, terms x → FiniteTables R program seeded top x :=
  (hosted_iff_saturates covers closedTerms finiteRuns).trans saturates_iff

end Finite

/-! ## Controls -/

namespace Controls

open Saturation.Controls (askA ab ca grow up tower tower_succ tower_injective)

/-- The only question of the two clauses `a ⇝ b` and `c ⇝ y if a ⇝ y` asks relation `0` at `a`. -/
theorem askA_asks {index passed relation : ℕ} {c : Clause} {input output : Tm} (found : askA[index]? = some c)
    (goalFound : c.body[passed]? = some (.ask relation input output)) : relation = 0 ∧ input = symTerm 20 := by
  have member := List.mem_of_getElem? found
  simp only [askA, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · simp [ab] at goalFound
  · rcases passed with _ | passed
    · simp only [ca, List.getElem?_cons_zero, Option.some.injEq, Goal.ask.injEq] at goalFound
      exact ⟨goalFound.1.symm, goalFound.2.1.symm⟩
    · simp [ca] at goalFound

/-- **The one call from `c`**: hosting `a ⇝ b` and `c ⇝ y if a ⇝ y`, a run at `c` calls `a`, and nothing else. -/
theorem calls_from_c (R : Relations) {relation : ℕ} {v : Expr} :
    Called R askA [] [0, 1] (.sym 23) relation v ↔ relation = 0 ∧ v = .sym 20 := by
  constructor
  · intro called
    cases called with
    | seed inSeeded => exact absurd inSeeded List.not_mem_nil
    | hosted _ found _ _ goalFound _ =>
        obtain ⟨rfl, rfl⟩ := askA_asks found goalFound
        exact ⟨rfl, rfl⟩
    | called found _ goalFound _ =>
        obtain ⟨rfl, rfl⟩ := askA_asks found goalFound
        exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact .hosted (index := 1) (c := ca) (passed := 0) (input := symTerm 20) (output := .var 0)
      (θ := fun _ => .sym 21) (by simp) rfl rfl rfl rfl (by simp)

/-- **Positive: the tables of the two clauses are finite at every term**, read from their saturation. -/
theorem askA_finiteTables (R : Relations) (x : Expr) : FiniteTables R askA [] [0, 1] x :=
  saturates_iff.mp (Saturation.Controls.saturates R) x trivial

/-- `x ⇝ y if s(x) ⇝ y` calls `sⁿ(a)` from `a`, for every `n ≥ 1`. -/
theorem grow_called (R : Relations) (n : ℕ) : Called R grow [] [0] (.sym 20) 0 (tower (n + 1)) := by
  induction n with
  | zero =>
      exact .hosted (index := 0) (c := up) (passed := 0) (input := appTerm (symTerm 5) (.var 0)) (output := .var 1)
        (θ := fun _ => .sym 20) (List.mem_singleton_self 0) rfl rfl rfl rfl (by simp)
  | succ n ih =>
      rw [tower_succ]
      exact .called (index := 0) (c := up) (passed := 0) (input := appTerm (symTerm 5) (.var 0)) (output := .var 1)
        (θ := fun _ => tower (n + 1)) rfl ih rfl (by simp)

/-- **Negative, at the source: `x ⇝ y if s(x) ⇝ y` makes infinitely many calls from `a`.** -/
theorem grow_calls_infinite (R : Relations) :
    {call : ℕ × Expr | Called R grow [] [0] (.sym 20) call.1 call.2}.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun n => (0, tower (n + 1)))
    (fun n m same => by
      have := tower_injective (congrArg Prod.snd same)
      omega)
    (grow_called R)

/-- **Negative: the tables at `a` are infinite**, so the closure at its image is, with no run. -/
theorem grow_not_finiteTables (R : Relations) : ¬ FiniteTables R grow [] [0] (.sym 20) :=
  fun finite => grow_calls_infinite R finite.1

/-- `a ⇝ b if z ⇝₁ w`: nothing binds the question's input `z`, and no clause answers relation `1`. -/
def wild : Clause :=
  { relation := 0, input := symTerm 20, output := symTerm 21, body := [.ask 1 (.var 0) (.var 1)] }

/-- The one clause, seeded. -/
def unmoded : List Clause := [wild]

theorem unmoded_derives {R : Relations} {relation : ℕ} {v y : Expr} (derived : Derives R unmoded relation v y) :
    relation = 0 := by
  obtain ⟨c, member, relationIs, -⟩ := derives_cases derived
  simp only [unmoded, List.mem_singleton] at member
  subst member
  exact relationIs.symm

theorem unmoded_found {index : ℕ} {c : Clause} (found : unmoded[index]? = some c) : c = wild :=
  List.mem_singleton.mp (List.mem_of_getElem? found)

/-- **Finitely many calls do not follow from finite instances and answers**: from `a`, the clause calls relation `1` at
every value, and has one instance before its question, none after, and no answer. -/
theorem unmoded_tables (R : Relations) :
    {call : ℕ × Expr | Called R unmoded [0] [] (.sym 20) call.1 call.2}.Infinite ∧
      (∀ index c, unmoded[index]? = some c →
        (∀ passed ≤ c.body.length, (Instances R unmoded [0] [] (.sym 20) index c passed).Finite) ∧
          (Answers R unmoded [0] [] (.sym 20) index c).Finite) ∧
      ¬ FiniteTables R unmoded [0] [] (.sym 20) := by
  have calls : {call : ℕ × Expr | Called R unmoded [0] [] (.sym 20) call.1 call.2}.Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun n => (1, Expr.sym n))
      (fun n m same => by simpa using same)
      fun n => show Called R unmoded [0] [] (.sym 20) 1 (.sym n) from
        .called (index := 0) (c := wild) (passed := 0) (input := .var 0) (output := .var 1)
          (θ := fun _ => .sym n) rfl (.seed (List.mem_singleton_self 0)) rfl (by simp)
  refine ⟨calls, fun index c found => ?_, fun finite => calls finite.1⟩
  obtain rfl := unmoded_found found
  refine ⟨fun passed within => ?_, ?_⟩
  · rcases passed with _ | passed
    · refine (Set.finite_singleton (Expr.sym 0)).subset ?_
      rintro values ⟨θ, -, -, rfl⟩
      exact Set.mem_singleton_iff.mpr rfl
    · have : passed = 0 := by simpa [wild] using within
      subst this
      refine Set.finite_empty.subset ?_
      rintro values ⟨θ, -, goals, -⟩
      have asked := goals (.ask 1 (.var 0) (.var 1)) (by simp [wild])
      exact absurd (unmoded_derives asked) (by decide)
  · refine Set.finite_empty.subset ?_
    rintro pair ⟨θ, -, goals, -⟩
    have asked := goals (.ask 1 (.var 0) (.var 1)) (by simp [wild])
    exact absurd (unmoded_derives asked) (by decide)

/-- `a ⇝ b if k(v)`: the instance passes its condition at every value `v` that `k` holds at. -/
def choose : Clause :=
  { relation := 0, input := symTerm 20, output := symTerm 21,
    body := [.query { value := .var 0, name := 5, arguments := [] }] }

/-- The one clause, seeded. -/
def choice : List Clause := [choose]

/-- Every relation holds at every value. -/
def everything : Relations := fun _ _ _ => True

theorem choice_found {index : ℕ} {c : Clause} (found : choice[index]? = some c) : c = choose :=
  List.mem_singleton.mp (List.mem_of_getElem? found)

theorem choose_asks_nothing {passed relation : ℕ} {input output : Tm} :
    choose.body[passed]? ≠ some (.ask relation input output) := by
  rcases passed with _ | passed <;> simp [choose]

/-- **Finitely many instances do not follow from finite calls and answers**: under a relation that holds at every value,
the clause has one call and one answer at `a`, and infinitely many instances after its condition. -/
theorem choice_tables :
    {call : ℕ × Expr | Called everything choice [0] [] (.sym 20) call.1 call.2}.Finite ∧
      (Answers everything choice [0] [] (.sym 20) 0 choose).Finite ∧
      (Instances everything choice [0] [] (.sym 20) 0 choose 1).Infinite ∧
      ¬ FiniteTables everything choice [0] [] (.sym 20) := by
  have instances : (Instances everything choice [0] [] (.sym 20) 0 choose 1).Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun n => Expr.app (.sym n) (.sym 0))
      (fun n m same => by simpa using same)
      fun n => ⟨fun _ => .sym n, Or.inr (Called.seed (List.mem_singleton_self 0)),
        by simp [choose, goalHolds, everything], rfl⟩
  refine ⟨(Set.finite_singleton ((0 : ℕ), Expr.sym 20)).subset ?_, (Set.finite_singleton (Expr.sym 20, Expr.sym 21)).subset ?_,
    instances, fun finite => instances ((finite.2 0 choose rfl).1 1 (by simp [choose]))⟩
  · rintro ⟨relation, v⟩ called
    simp only [Set.mem_ofPred_eq] at called
    cases called with
    | seed inSeeded =>
        rw [List.mem_singleton.mp inSeeded]
        exact Set.mem_singleton _
    | hosted inTop => exact absurd inTop List.not_mem_nil
    | called found _ goalFound =>
        obtain rfl := choice_found found
        exact absurd goalFound choose_asks_nothing
  · rintro pair ⟨θ, -, -, rfl⟩
    exact Set.mem_singleton _

/-- `a ⇝ y`: nothing binds the output `y`. -/
def anything : Clause := { relation := 0, input := symTerm 20, output := .var 0, body := [] }

/-- The one clause, seeded. -/
def free : List Clause := [anything]

theorem free_found {index : ℕ} {c : Clause} (found : free[index]? = some c) : c = anything :=
  List.mem_singleton.mp (List.mem_of_getElem? found)

/-- **Finitely many answers do not follow from finite calls and instances**: the clause has one call and one instance at
`a`, and an answer at every value. -/
theorem free_tables (R : Relations) :
    {call : ℕ × Expr | Called R free [0] [] (.sym 20) call.1 call.2}.Finite ∧
      (∀ passed ≤ anything.body.length, (Instances R free [0] [] (.sym 20) 0 anything passed).Finite) ∧
      (Answers R free [0] [] (.sym 20) 0 anything).Infinite ∧
      ¬ FiniteTables R free [0] [] (.sym 20) := by
  have answers : (Answers R free [0] [] (.sym 20) 0 anything).Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun n => (Expr.sym 20, Expr.sym n))
      (fun n m same => by simpa using same)
      fun n => ⟨fun _ => .sym n, Or.inr (Called.seed (List.mem_singleton_self 0)), by simp [anything], rfl⟩
  refine ⟨(Set.finite_singleton ((0 : ℕ), Expr.sym 20)).subset ?_, fun passed within => ?_, answers,
    fun finite => answers (finite.2 0 anything rfl).2⟩
  · rintro ⟨relation, v⟩ called
    simp only [Set.mem_ofPred_eq] at called
    cases called with
    | seed inSeeded =>
        rw [List.mem_singleton.mp inSeeded]
        exact Set.mem_singleton _
    | hosted inTop => exact absurd inTop List.not_mem_nil
    | called found _ goalFound =>
        obtain rfl := free_found found
        simp [anything] at goalFound
  · refine (Set.finite_singleton (Expr.sym 0)).subset ?_
    rintro values ⟨θ, -, -, rfl⟩
    have : passed = 0 := by simpa [anything] using within
    subst this
    exact Set.mem_singleton_iff.mpr rfl

end Controls

end Mettapedia.GSLT.Compilation.Hosting.Premises.Tabling

#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.Tabling.closure_eq_tables
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.Tabling.closure_finite_iff
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.Tabling.saturates_iff
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.Tabling.finiteTables_iff_of_outputs
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.Tabling.hosted_iff_finiteTables
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.Tabling.Controls.calls_from_c
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.Tabling.Controls.askA_finiteTables
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.Tabling.Controls.grow_not_finiteTables
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.Tabling.Controls.unmoded_tables
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.Tabling.Controls.choice_tables
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.Tabling.Controls.free_tables
