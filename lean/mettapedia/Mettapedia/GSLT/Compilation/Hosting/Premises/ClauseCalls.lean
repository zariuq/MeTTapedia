module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.LeastModel
public import Mettapedia.GSLT.Compilation.Hosting.Premises.Tabling

/-!
# Clause calls and demand answers

A ground clause instance calls its premises, in order, and checks their
returns against that instance. Completed private-frame runs have exactly
the answers of the least model. Demand saturation and the finite tables
of a seeded call recover the same answers; the run records the chosen
clause instances and each individual use of a premise.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.ClauseCalls

open Mettapedia.GSLT.Compilation.Uniform.DemandTransformation
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax
open RuleSyntax.Presentation.Schematic (Tm inst)
open RuleSyntax.ComputedConditions (Relations)
open CallReturn

abbrev Request := ℕ × Expr
abbrev Test := ℕ × List Expr × Expr
abbrev Instance := ℕ × (ℕ → Expr)

def requirement (θ : ℕ → Expr) : Goal → Premise Request Expr Test
  | .query condition =>
      .test (condition.name, condition.arguments.map (inst θ), inst θ condition.value)
  | .ask relation input output => .reply (relation, inst θ input) (inst θ output)

def body (θ : ℕ → Expr) (result : Expr) (goals : List Goal) : Body Request Expr Test :=
  require (.yield result) (goals.map (requirement θ))

def calls (R : Relations) (clauses : List Clause) : Program Request Expr Test Instance where
  entry q choice next :=
    ∃ c, clauses[choice.1]? = some c ∧ q = (c.relation, inst choice.2 c.input) ∧
      next = body choice.2 (inst choice.2 c.output) c.body
  holds t := R t.1 t.2.1 t.2.2

private theorem requirement_holds {R : Relations} {A : ℕ → Expr → Expr → Prop}
    (θ : ℕ → Expr) (g : Goal) :
    (requirement θ g).holdsIn (fun t => R t.1 t.2.1 t.2.2) (fun q => A q.1 q.2) =
      goalHolds R A θ g := by
  cases g <;> rfl

private theorem body_holds {R : Relations} {A : ℕ → Expr → Expr → Prop}
    (θ : ℕ → Expr) (result v : Expr) (goals : List Goal) :
    (body θ result goals).holdsIn (fun t => R t.1 t.2.1 t.2.2) (fun q => A q.1 q.2) v ↔
      result = v ∧ ∀ g ∈ goals, goalHolds R A θ g := by
  simp only [body, require_holds, List.forall_mem_map, requirement_holds, Body.holdsIn, and_comm]

variable {R : Relations} {clauses : List Clause}

private theorem entry_sound {q : Request} {choice : Instance} {b : Body Request Expr Test} {v : Expr}
    (found : (calls R clauses).entry q choice b)
    (holds : b.holdsIn (calls R clauses).holds (fun q => Derives R clauses q.1 q.2) v) :
    Derives R clauses q.1 q.2 v := by
  obtain ⟨c, member, rfl, rfl⟩ := found
  obtain ⟨rfl, goals⟩ := (body_holds choice.2 _ _ c.body).mp holds
  exact derives_of_clause (List.mem_of_getElem? member) choice.2 goals

private theorem evaluation_body {derived : ℕ → Expr → Expr → Prop}
    (child : ∀ r x y, derived r x y → ∃ trace, Evaluation (calls R clauses) (.call (r, x)) y trace)
    (θ : ℕ → Expr) (result : Expr) (goals : List Goal)
    (proofs : ∀ g ∈ goals, goalHolds R derived θ g) :
    ∃ trace, Evaluation (calls R clauses) (.run (body θ result goals)) result trace := by
  refine evaluation_require _ _ _ _ ?_ ⟨_, .yield _⟩ ?_
  · intro p hp
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hp
    cases g <;> exact True.intro
  · intro p hp
    obtain ⟨g, mem, rfl⟩ := List.mem_map.mp hp
    have here := proofs g mem
    cases g with
    | query condition => exact here
    | ask relation input output => exact child relation (inst θ input) (inst θ output) here

private theorem complete_at {depth relation : ℕ} {x y : Expr}
    (derived : DerivesAt R clauses depth relation x y) :
    ∃ trace, Evaluation (calls R clauses) (.call (relation, x)) y trace := by
  induction depth generalizing relation x y with
  | zero => exact derived.elim
  | succ depth ih =>
    obtain ⟨c, member, rfl, θ, rfl, rfl, proofs⟩ := derived
    obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp member
    obtain ⟨_, eval⟩ := evaluation_body (fun _ _ _ => ih) θ (inst θ c.output) c.body proofs
    have enter : (calls R clauses).entry (c.relation, inst θ c.input) (index, θ)
        (body θ (inst θ c.output) c.body) := ⟨c, found, rfl, rfl⟩
    exact ⟨_, .enter enter eval⟩

def Returns (R : Relations) (clauses : List Clause) (relation : ℕ) (x y : Expr) : Prop :=
  ∃ trace, Walk (calls R clauses) ⟨.call (relation, x), []⟩ trace ⟨.returned y, []⟩

theorem returns_iff_derives {relation : ℕ} {x y : Expr} :
    Returns R clauses relation x y ↔ Derives R clauses relation x y := by
  constructor
  · rintro ⟨trace, walk⟩
    exact ((walk_iff _).mp walk).sound _ (fun _ _ _ _ => entry_sound)
  · rintro ⟨depth, derived⟩
    obtain ⟨trace, eval⟩ := complete_at derived
    exact ⟨trace, eval.walk _ []⟩

theorem returns_iff_table_answer {seeded top : List ℕ} {root x y : Expr} {relation : ℕ}
    (called : Tabling.Called R clauses seeded top root relation x) :
    Returns R clauses relation x y ↔
      answer relation x y ∈ Tabling.tables R clauses seeded top root := by
  rw [returns_iff_derives]
  constructor
  · intro derived
    obtain ⟨c, member, rfl, θ, rfl, rfl, goals⟩ := derives_cases derived
    obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp member
    exact Tabling.answer_mem_tables found (.inr called) goals
  · exact Tabling.answer_of_tables

/-- The demand-driven closure computes the least model at any call it
reaches. Its finite-support criterion applies even with an infinite term
universe. -/
theorem table_answer_iff_leastModel {seeded top : List ℕ} {root x y : Expr} {relation : ℕ}
    (called : Tabling.Called R clauses seeded top root relation x) :
    answer relation x y ∈ Tabling.tables R clauses seeded top root ↔
      (calls R clauses).leastModel (relation, x) y := by
  rw [← returns_iff_table_answer called, (calls R clauses).leastModel_iff_derivable,
    Returns, Program.derivable]
  exact exists_congr fun _ => walk_iff _

theorem returns_iff_demand_answer {bag : Multiset Expr} {relation : ℕ} {x y : Expr}
    (sound : ∀ a ∈ bag, RowSound R clauses a)
    (demanded : demand relation x ∈ bag) :
    Returns R clauses relation x y ↔
      answer relation x y ∈ SetStoreClosure.closure
        (DemandSaturation.consequence R (demandRules clauses)) bag.toFinset :=
  returns_iff_derives.trans (DemandSaturation.answer_mem_closure_iff sound demanded).symm

#print axioms walk_iff
#print axioms returns_iff_derives
#print axioms returns_iff_table_answer
#print axioms returns_iff_demand_answer

end Mettapedia.GSLT.Compilation.Hosting.Premises.ClauseCalls
