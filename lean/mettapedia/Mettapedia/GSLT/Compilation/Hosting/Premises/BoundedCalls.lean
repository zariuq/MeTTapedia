module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.FiniteCalls

/-!
# Calls that stay in a finite set

Division by repeated subtraction asks itself again when the divisor is zero, so no order makes its calls descend
(`DescentLimits.Controls.divide_no_descent`). Its calls still stay in a finite set: no question is larger than its call, and
the questions are written with the symbols of the call and of the clauses. This is the bounded term size condition of
tabled evaluation, decided from the clauses.

* **Values over finitely many symbols, of bounded size, are finitely many** (`over_finite`). A linear measure bounds the
  size when each application counts both its parts (`Bound.check`, `Bound.nodes_le`).
* **The answers of clauses that answer once keep the symbols** of their call and of the program (`over_of_single`).
* **The check** (`finiteCallsCheck`): each question to a relation in `within` descends through the stages, or is at most
  its call at every stage and in a measure that bounds the size, and only clauses that answer once may answer it.
* **Soundness** (`finiteTables_of_finiteCallsCheck`, `perRule_saturates_of_libraryFiniteCallsCheck`): the calls reached
  from a call are finitely many, since those alike to it are, and the others are below one of these (`reached_finite`). So
  the tables are finite at every term.

Controls (`Controls`): division by repeated subtraction passes (`divide_finiteCallsCheck`), so its tables are finite at
every term, by a zero divisor too (`divide_finiteTables`), where no order makes its calls descend
(`DescentLimits.Controls.divide_stagesFails`). It needs the fact that what is left is no larger (`divide_needs_fact`).
Growing calls, calls fed by growing answers and a generator fail for every choice.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.BoundedCalls

open Mettapedia.GSLT
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RootRewritesOnTheStep (symTerm appTerm)
open RuleSyntax
open RuleSyntax.Presentation.Schematic
open RuleSyntax.Machines
open RuleSyntax.ComputedConditions (Relations)
open Mettapedia.GSLT.Compilation.Uniform
open Mettapedia.GSLT.Compilation.Uniform.DemandTransformation
open Mettapedia.GSLT.Compilation.Hosting.Premises.PerRule
open Mettapedia.GSLT.Compilation.Hosting.Premises.Tabling (Called FiniteTables saturates_iff)
open Mettapedia.GSLT.Compilation.Hosting.Premises.Descent
open Mettapedia.GSLT.Compilation.Hosting.Premises.DescentCheck
open Mettapedia.GSLT.Compilation.Hosting.Premises.ClauseLevels
open Mettapedia.GSLT.Compilation.Hosting.Premises.LinearMeasures
open Mettapedia.GSLT.Compilation.Hosting.Premises.WeightedStages
open Mettapedia.GSLT.Compilation.Hosting.Premises.FiniteCalls
open Mettapedia.GSLT.Compilation.Hosting.Premises.UnificationTables (librarySettled)

/-! ## Values over finitely many symbols -/

/-- **A value over some symbols and names**: every symbol and name in it is one of them. -/
def Over (atoms : Set Expr) : Expr → Prop
  | .app f a => Over atoms f ∧ Over atoms a
  | .code e => Over atoms e
  | e => e ∈ atoms

/-- The symbols and names in a value. -/
def leaves : Expr → Set Expr
  | .app f a => leaves f ∪ leaves a
  | .code e => leaves e
  | e => {e}

theorem leaves_finite : ∀ e : Expr, (leaves e).Finite
  | .sym _ => Set.finite_singleton _
  | .name _ => Set.finite_singleton _
  | .app f a => (leaves_finite f).union (leaves_finite a)
  | .code e => leaves_finite e

theorem Over.mono {atoms more : Set Expr} (sub : atoms ⊆ more) : ∀ {e : Expr}, Over atoms e → Over more e
  | .sym _, isOver => sub isOver
  | .name _, isOver => sub isOver
  | .app _ _, isOver => ⟨Over.mono sub isOver.1, Over.mono sub isOver.2⟩
  | .code e, isOver => Over.mono (e := e) sub isOver

theorem over_leaves : ∀ e : Expr, Over (leaves e) e
  | .sym _ => Set.mem_singleton _
  | .name _ => Set.mem_singleton _
  | .app f a => ⟨(over_leaves f).mono Set.subset_union_left, (over_leaves a).mono Set.subset_union_right⟩
  | .code e => over_leaves e

/-- **The values over finitely many symbols, of bounded size, are finitely many.** -/
theorem over_finite {atoms : Set Expr} (finite : atoms.Finite) : ∀ n : ℕ, {e | Over atoms e ∧ nodes e ≤ n}.Finite
  | 0 => Set.finite_empty.subset fun e inside => by
      have := one_le_nodes e
      have := inside.2
      omega
  | n + 1 => by
      have smaller := over_finite finite n
      refine ((finite.union (Set.Finite.image2 Expr.app smaller smaller)).union (smaller.image Expr.code)).subset ?_
      rintro e ⟨isOver, size⟩
      match e, isOver, size with
      | .sym _, isOver, _ => exact .inl (.inl isOver)
      | .name _, isOver, _ => exact .inl (.inl isOver)
      | .app f a, isOver, size =>
          have first := one_le_nodes f
          have second := one_le_nodes a
          simp only [nodes] at size
          exact .inl (.inr ⟨f, ⟨isOver.1, by omega⟩, a, ⟨isOver.2, by omega⟩, rfl⟩)
      | .code e, isOver, size =>
          simp only [nodes] at size
          exact .inr ⟨e, ⟨isOver, by omega⟩, rfl⟩

/-- The symbols and names written in a pattern. -/
def constants : Tm → List Expr
  | .var _ => []
  | .const (.sym k) => [.sym k]
  | .const (.name n) => [.name n]
  | .app .app ts => constants (ts head) ++ constants (ts tail)
  | .app .code ts => constants (ts body)

/-- An instance is over some symbols exactly when the pattern's symbols are among them and the values of its unknowns are
over them. -/
theorem over_inst {atoms : Set Expr} {θ : ℕ → Expr} : ∀ t : Tm,
    Over atoms (inst θ t) ↔ (∀ a ∈ constants t, a ∈ atoms) ∧ ∀ x ∈ unknowns t, Over atoms (θ x)
  | .var x => by simp [inst, constants, unknowns]
  | .const (.sym _) => by simp [inst, constants, unknowns, Over]
  | .const (.name _) => by simp [inst, constants, unknowns, Over]
  | .app .app ts => by
      have first := over_inst (atoms := atoms) (θ := θ) (ts head)
      have second := over_inst (atoms := atoms) (θ := θ) (ts tail)
      simp only [inst, Over, first, second, constants, unknowns, List.mem_append]
      constructor
      · rintro ⟨⟨a, b⟩, c, d⟩
        exact ⟨fun e inside => inside.elim (a e) (c e), fun x inside => inside.elim (b x) (d x)⟩
      · rintro ⟨a, b⟩
        exact ⟨⟨fun e inside => a e (.inl inside), fun x inside => b x (.inl inside)⟩,
          fun e inside => a e (.inr inside), fun x inside => b x (.inr inside)⟩
  | .app .code ts => by
      simpa only [inst, Over, constants, unknowns] using over_inst (atoms := atoms) (θ := θ) (ts body)

/-- The symbols and names written in a clause's input, output and questions. -/
def clauseConstants (c : Clause) : List Expr :=
  constants c.input ++ constants c.output ++ c.body.flatMap fun g => match g with
    | .ask _ input output => constants input ++ constants output
    | .query _ => []

/-- The symbols and names written in a program. -/
def programConstants (program : List Clause) : Set Expr := {a | a ∈ program.flatMap clauseConstants}

theorem programConstants_finite (program : List Clause) : (programConstants program).Finite := List.finite_toSet _

theorem constants_of_ask {program : List Clause} {c : Clause} (member : c ∈ program) {passed relation : ℕ}
    {input output : Tm} (goalFound : c.body[passed]? = some (.ask relation input output)) {a : Expr}
    (inside : a ∈ constants input ∨ a ∈ constants output) : a ∈ programConstants program := by
  refine List.mem_flatMap.mpr ⟨c, member, List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨_, List.mem_of_getElem? goalFound, ?_⟩)⟩
  exact List.mem_append.mpr inside

/-! ## Clauses that answer once keep the symbols -/

section Single

variable {R : Relations} {program : List Clause} {single : ℕ → Bool} {atoms : Set Expr}

/-- The values bound by a marked clause's input and first goals are over some symbols when its input is, and its questions
keep them. -/
theorem over_bound {index : ℕ} {c : Clause} {derived : ℕ → Expr → Expr → Prop}
    (checked : singleCheck single program = true) (written : programConstants program ⊆ atoms)
    (found : program[index]? = some c) (marked : single index = true) {θ : ℕ → Expr} (atInput : Over atoms (inst θ c.input))
    (keeps : ∀ (relation : ℕ) (x y : Expr), (∀ target, Answers program (relation, x) target → single target = true) →
      Over atoms x → derived relation x y → Over atoms y) :
    ∀ passed, (∀ g ∈ c.body.take passed, goalHolds R derived θ g) → ∀ z ∈ boundAt c passed, Over atoms (θ z)
  | 0, _, z, inside => by
      rw [show boundAt c 0 = unknowns c.input by simp [boundAt]] at inside
      exact ((over_inst _).mp atInput).2 z inside
  | passed + 1, goals, z, inside => by
      obtain ⟨moded, asks, -⟩ := of_singleCheck checked found marked
      cases goalFound : c.body[passed]? with
      | none =>
          have beyond : c.body.length ≤ passed := List.getElem?_eq_none_iff.mp goalFound
          have takes : c.body.take (passed + 1) = c.body.take passed := by
            rw [List.take_of_length_le (by omega), List.take_of_length_le beyond]
          rw [takes] at goals
          rw [boundAt, takes] at inside
          exact over_bound checked written found marked atInput keeps passed goals z inside
      | some g =>
          rw [take_succ_goals goalFound] at goals
          have earlier := over_bound checked written found marked atInput keeps passed
            fun g' inGoals => goals g' (List.mem_append_left _ inGoals)
          rw [boundAt_succ goalFound] at inside
          rcases List.mem_append.mp inside with inBefore | inGoal
          · exact earlier z inBefore
          obtain ⟨relation, input, output, rfl, targetsMarked⟩ := asks g (List.mem_of_getElem? goalFound)
          have inputs : ∀ u ∈ unknowns input, u ∈ boundAt c passed := moded.1 passed _ goalFound
          rcases List.mem_append.mp inGoal with inInput | inOutput
          · exact earlier z (inputs z inInput)
          · have overInput : Over atoms (inst θ input) := (over_inst _).mpr
              ⟨fun a inA => written (constants_of_ask (List.mem_of_getElem? found) goalFound (.inl inA)),
                fun u inU => earlier u (inputs u inU)⟩
            have overOutput := keeps relation _ _ (fun target answers => by
              obtain ⟨d, foundD, sameD, θ', atD⟩ := answers
              exact targetsMarked target (mem_targets foundD sameD (mayMatch_of_inst_eq input d.input atD.symm)))
              overInput (goals _ (List.mem_append_right _ (List.mem_singleton_self _)))
            exact ((over_inst _).mp overOutput).2 z inOutput

/-- **The answer to a call that only marked clauses answer is over the symbols of the call and of the program.** -/
theorem over_of_single (checked : singleCheck single program = true) (written : programConstants program ⊆ atoms)
    {relation : ℕ} {x y : Expr} (marked : ∀ index, Answers program (relation, x) index → single index = true)
    (isOver : Over atoms x) (derived : Derives R program relation x y) : Over atoms y := by
  obtain ⟨depth, derivedAt⟩ := derived
  induction depth generalizing relation x y with
  | zero => exact derivedAt.elim
  | succ depth ih =>
      obtain ⟨c, member, rfl, θ, rfl, rfl, goals⟩ := derivedAt
      obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp member
      have isMarked := marked index ⟨c, found, rfl, θ, rfl⟩
      obtain ⟨moded, -, -⟩ := of_singleCheck checked found isMarked
      have bound := over_bound (R := R) checked written found isMarked isOver (fun _ _ _ => ih) c.body.length
        (by rwa [List.take_length])
      refine (over_inst _).mpr ⟨fun a inside => written ?_, fun z inside => bound z (moded.2 z inside)⟩
      exact List.mem_flatMap.mpr ⟨c, member, List.mem_append_left _ (List.mem_append_right _ inside)⟩

end Single

/-! ## Measures that bound the size -/

/-- **A measure that bounds the size of a value**, by a factor and a number at each state: at some states closed under the
parts of a value, each application counts both its parts. The function of an application counted apart is a symbol, and
need not be counted. -/
structure Bound (σ : Type) where
  stage : Stage σ
  state : σ
  states : List σ
  factor : ℕ
  extra : σ → ℕ

namespace Bound

variable {σ : Type} [DecidableEq σ] (b : Bound σ)

/-- The conditions on one state. -/
def stateCheck (q : σ) : Bool :=
  decide (1 ≤ b.factor * b.stage.measure.leaf q + b.extra q) &&
    (decide ((b.stage.measure.code q).2.2 ∈ b.states) && decide (1 ≤ (b.stage.measure.code q).2.1) &&
      decide (b.extra (b.stage.measure.code q).2.2 + 1 ≤ b.factor * (b.stage.measure.code q).1 + b.extra q)) &&
    (decide ((b.stage.measure.app q).function.2 ∈ b.states) && decide ((b.stage.measure.app q).argument.2 ∈ b.states) &&
      decide (1 ≤ (b.stage.measure.app q).function.1) && decide (1 ≤ (b.stage.measure.app q).argument.1) &&
      decide (b.extra (b.stage.measure.app q).function.2 + b.extra (b.stage.measure.app q).argument.2 + 1 ≤
        b.factor * (b.stage.measure.app q).own + b.extra q)) &&
    (b.stage.measure.heads q).all fun h => decide (h.2.argument.2 ∈ b.states) && decide (1 ≤ h.2.argument.1) &&
      decide (b.extra h.2.argument.2 + 2 ≤ b.factor * h.2.own + b.extra q)

/-- **The check that a measure bounds the size.** -/
def check : Bool := decide (b.state ∈ b.states) && b.states.all b.stateCheck

theorem nodes_le_at {b : Bound σ} (checked : ∀ q ∈ b.states, b.stateCheck q = true) : ∀ (e : Expr) (q : σ), q ∈ b.states →
    nodes e ≤ b.factor * b.stage.measure.weigh q e + b.extra q := by
  have atState : ∀ q ∈ b.states, 1 ≤ b.factor * b.stage.measure.leaf q + b.extra q ∧
      (((b.stage.measure.code q).2.2 ∈ b.states ∧ 1 ≤ (b.stage.measure.code q).2.1) ∧
        b.extra (b.stage.measure.code q).2.2 + 1 ≤ b.factor * (b.stage.measure.code q).1 + b.extra q) ∧
      ((((b.stage.measure.app q).function.2 ∈ b.states ∧ (b.stage.measure.app q).argument.2 ∈ b.states) ∧
        1 ≤ (b.stage.measure.app q).function.1) ∧ 1 ≤ (b.stage.measure.app q).argument.1) ∧
        b.extra (b.stage.measure.app q).function.2 + b.extra (b.stage.measure.app q).argument.2 + 1 ≤
          b.factor * (b.stage.measure.app q).own + b.extra q ∧
      ∀ h ∈ b.stage.measure.heads q, (h.2.argument.2 ∈ b.states ∧ 1 ≤ h.2.argument.1) ∧
        b.extra h.2.argument.2 + 2 ≤ b.factor * h.2.own + b.extra q := by
    intro q inside
    have here := checked q inside
    simp only [stateCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at here
    exact ⟨here.1.1.1, here.1.1.2, here.1.2.1, here.1.2.2, here.2⟩
  have scaled : ∀ {own m w n extra extra' : ℕ}, 1 ≤ m → n ≤ b.factor * w + extra →
      n ≤ b.factor * (m * w) + extra := by
    intro own m w n extra extra' least bound
    have : b.factor * w ≤ b.factor * (m * w) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ least)
    omega
  intro e
  induction e with
  | sym k => exact fun q inside => (atState q inside).1
  | name n => exact fun q inside => (atState q inside).1
  | code e ih =>
      intro q inside
      obtain ⟨-, ⟨⟨next, least⟩, enough⟩, -⟩ := atState q inside
      have part := scaled (own := 0) (extra' := 0) least (ih _ next)
      simp only [nodes, Weights.weigh, Nat.mul_add]
      omega
  | app f a first second =>
      intro q inside
      obtain ⟨-, -, ⟨⟨⟨⟨atF, atA⟩, leastF⟩, leastA⟩, enough, heads⟩⟩ := atState q inside
      have plain : b.stage.measure.countAt q f = b.stage.measure.app q →
          nodes (.app f a) ≤ b.factor * b.stage.measure.weigh q (.app f a) + b.extra q := by
        intro counted
        have inF := scaled (own := 0) (extra' := 0) leastF (first _ atF)
        have inA := scaled (own := 0) (extra' := 0) leastA (second _ atA)
        simp only [nodes, Weights.weigh, counted, Nat.mul_add]
        omega
      cases f with
      | sym k =>
          cases listed : (b.stage.measure.heads q).lookup k with
          | none => exact plain (by simp [Weights.countAt, listed])
          | some c =>
              obtain ⟨⟨next, least⟩, enough'⟩ := heads (k, c) (List.lookup_eq_some_iff.mp listed |> fun ⟨l₁, l₂, same, _⟩ =>
                same ▸ List.mem_append_right _ List.mem_cons_self)
              have inA := scaled (own := 0) (extra' := 0) least (second _ next)
              have counted : b.stage.measure.countAt q (.sym k) = c := by simp [Weights.countAt, listed]
              dsimp only at inA enough'
              simp only [nodes, Weights.weigh, counted, Nat.mul_add]
              omega
      | app f g => exact plain rfl
      | name n => exact plain rfl
      | code e => exact plain rfl

/-- **A checked measure bounds the size.** -/
theorem nodes_le {b : Bound σ} (checked : b.check = true) (e : Expr) :
    nodes e ≤ b.factor * b.stage.measure.weigh b.state e + b.extra b.state := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at checked
  exact nodes_le_at checked.2 e b.state checked.1

end Bound

/-! ## Finitely many calls reached -/

section Reached

variable {R : Relations} {program : List Clause}

/-- **The calls reached are finitely many when those alike are.** Each call asks finitely many; each question is below its
call, alike to it, or reaches finitely many calls by itself; and from each call, finitely many are reached through calls
alike. -/
theorem reached_finite {reach : ℕ × Expr → Prop} {lower same : ℕ × Expr → ℕ × Expr → Prop} (wf : WellFounded lower)
    (refl : ∀ call, same call call) (trans : ∀ a b c, same a b → same b c → same a c)
    (below : ∀ z next call, same next call → lower z next → lower z call)
    (branching : ∀ call, reach call → {next | Asks R program call next}.Finite)
    (steps : ∀ call next, reach call → Asks R program call next →
      reach next ∧ (lower next call ∨ same next call) ∨ {z | Relation.ReflTransGen (Asks R program) next z}.Finite)
    (staying : ∀ call, reach call →
      {z | Relation.ReflTransGen (fun a b => Asks R program a b ∧ same b a ∧ reach b) call z}.Finite) :
    ∀ call, reach call → {z | Relation.ReflTransGen (Asks R program) call z}.Finite := by
  intro call
  refine wf.induction (C := fun call => reach call → {z | Relation.ReflTransGen (Asks R program) call z}.Finite) call ?_
  intro call ih inside
  let alike : Set (ℕ × Expr) := {z | Relation.ReflTransGen (fun a b => Asks R program a b ∧ same b a ∧ reach b) call z}
  have isAlike : ∀ z ∈ alike, reach z ∧ same z call := by
    intro z reached
    induction reached with
    | refl => exact ⟨inside, refl call⟩
    | tail _ step before => exact ⟨step.2.2, trans _ _ _ step.2.1 before.2⟩
  refine ((staying call inside).union ((staying call inside).biUnion fun z inAlike =>
    (branching z (isAlike z inAlike).1).biUnion (t := fun next =>
      {w | {z | Relation.ReflTransGen (Asks R program) next z}.Finite ∧
        Relation.ReflTransGen (Asks R program) next w}) fun next _ => ?_)).subset ?_
  · by_cases finite : {z | Relation.ReflTransGen (Asks R program) next z}.Finite
    · exact finite.subset fun w reached => reached.2
    · exact Set.finite_empty.subset fun w reached => absurd reached.1 finite
  · intro w reached
    induction reached with
    | refl => exact .inl .refl
    | @tail z next _ step before =>
        rcases before with inAlike | later
        · have atZ := isAlike z inAlike
          rcases steps z next atZ.1 step with ⟨reachNext, lowerNext | sameNext⟩ | finite
          · have finite := ih next (below next z call atZ.2 lowerNext) reachNext
            exact .inr (Set.mem_biUnion inAlike (Set.mem_biUnion step ⟨finite, .refl⟩))
          · exact .inl (Relation.ReflTransGen.tail inAlike ⟨step, sameNext, reachNext⟩)
          · exact .inr (Set.mem_biUnion inAlike (Set.mem_biUnion step ⟨finite, .refl⟩))
        · obtain ⟨z', inAlike, later⟩ := Set.mem_iUnion₂.mp later
          obtain ⟨next', asked, finite, reached⟩ := Set.mem_iUnion₂.mp later
          exact .inr (Set.mem_biUnion inAlike (Set.mem_biUnion asked ⟨finite, reached.tail step⟩))

/-- A call whose clauses are moded and have finitely many instances asks finitely many calls. -/
theorem asks_finite {call : ℕ × Expr}
    (moded : ∀ (index : ℕ) (c : Clause), program[index]? = some c → c.relation = call.1 → Moded c)
    (answered : Answered R program call) : {next | Asks R program call next}.Finite := by
  refine (Tabling.finite_of_clauses (program := program)
    (P := fun index c => {next | c.relation = call.1 ∧ next ∈ AsksAt R program c call.2}) fun index c found => ?_).subset ?_
  · by_cases same : c.relation = call.1
    · exact (asksAt_finite (moded index c found same) (answered.1 index c found same)).subset fun next inNext => inNext.2
    · exact Set.finite_empty.subset fun next inNext => absurd inNext.1 same
  · rintro next ⟨index, c, found, same, inAsks⟩
    exact ⟨index, c, found, same, inAsks⟩

end Reached

/-! ## The check -/

section Check

variable {σ : Type} [DecidableEq σ]

/-- **A question that may be alike to its call**: it comes from a clause that answers once and only such clauses may answer
it, it is at most its call at every stage, and at most its call in a measure that bounds the size. -/
def staysBounded (stages : List (Stage σ)) (b : Bound σ) (single : ℕ → Bool) (program : List Clause)
    (index passed : ℕ) : Bool :=
  match program[index]? with
  | some c => match c.body[passed]? with
      | some (.ask relation input _) =>
          single index && (targets program relation input).all single &&
            steady stages program index c passed relation input &&
            b.stage.exceeds program c passed b.state b.state input (b.stage.uses index passed index) 0
      | _ => false
  | none => false

/-- **The check of finitely many calls**: each question to a relation in `within` descends through the stages, or stays
bounded among clauses that answer once. -/
def finiteCallsCheck (stages : List (Stage σ)) (b : Bound σ) (single : ℕ → Bool) (within settled : List ℕ)
    (program : List Clause) (seeded top : List ℕ) : Bool :=
  singleCheck single program && b.check && program.zipIdx.all (fun p => b.stage.factCheck program p.2 p.1) &&
    orderedCheck stages (staysBounded stages b single program) within settled program seeded top

variable {R : Relations} {program : List Clause} {single : ℕ → Bool} {stages : List (Stage σ)} {b : Bound σ}
  {within settled seeded top : List ℕ}

/-- What a question that stays bounded says. -/
theorem of_staysBounded {index passed relation : ℕ} {c : Clause} {input output : Tm} (found : program[index]? = some c)
    (goalFound : c.body[passed]? = some (.ask relation input output))
    (stays : staysBounded stages b single program index passed = true) :
    single index = true ∧ (targets program relation input).all single = true ∧
      steady stages program index c passed relation input = true ∧
      b.stage.exceeds program c passed b.state b.state input (b.stage.uses index passed index) 0 = true := by
  simp only [staysBounded, found, goalFound, Bool.and_eq_true] at stays
  exact ⟨stays.1.1.1, stays.1.1.2, stays.1.2, stays.2⟩

/-- **A passing check gives finite tables at a term** when the settled calls from it are finite. -/
theorem finiteTables_of_finiteCallsCheck
    (valued : ∀ (name : ℕ) (arguments : List Expr), {value | R name arguments value}.Finite)
    (checked : finiteCallsCheck stages b single within settled program seeded top = true) {x : Expr}
    (settledCalls : ∀ relation ∈ settled, ∀ v : Expr, Called R program seeded top x relation v →
      CallFinite R program (relation, v)) :
    FiniteTables R program seeded top x := by
  simp only [finiteCallsCheck, Bool.and_eq_true, List.all_eq_true] at checked
  obtain ⟨⟨⟨unique, bounds⟩, factsChecked⟩, orderedChecked⟩ := checked
  have ordered := ordered_of_check (R := R) orderedChecked
  have facts : b.stage.FactsHold program (Derives R program) := Stage.factsHold_of_check fun index c found =>
    factsChecked (c, index) (List.mem_zipIdx_iff_getElem?.mpr found)
  have answered := answered_of_ordered valued ordered (fun index passed relation c input output θ found goalFound stays =>
    single_finite unique (of_staysBounded found goalFound stays).2.1 θ) fun relation inside v called =>
      ⟨(settledCalls relation inside v called).1, (settledCalls relation inside v called).2.1⟩
  have moded : ∀ (index : ℕ) (c : Clause), program[index]? = some c → c.relation ∈ within → Moded c :=
    fun index c found inside => (ordered.closed index c found inside).2
  let rankings := stages.map Stage.ranking
  let same : ℕ × Expr → ℕ × Expr → Prop := fun next call => ∀ r ∈ rankings, Alike program r next call
  have notBelow : ∀ next call, same next call → ¬ byRankings program rankings next call := by
    intro next call alike below
    have wf := byRankings_wf program rankings
    exact wf.irrefl.irrefl next (byRankings_of_alike (fun r inside => ⟨(alike r inside).1.symm, (alike r inside).2.symm⟩) below)
  have step : ∀ call next, Called R program seeded top x call.1 call.2 ∧ call.1 ∈ within → Asks R program call next →
      next.1 ∈ within → ∃ (index : ℕ) (c : Clause) (θ : ℕ → Expr) (passed : ℕ) (input output : Tm),
        program[index]? = some c ∧ c.relation = call.1 ∧ inst θ c.input = call.2 ∧ inst θ input = next.2 ∧
        c.body[passed]? = some (.ask next.1 input output) ∧
        (∀ g ∈ c.body.take passed, goalHolds R (Derives R program) θ g) ∧
        (byRankings program rankings next call ∨ staysBounded stages b single program index passed = true) := by
    intro call next here asks inNext
    obtain ⟨index, c, found, sameRelation, θ, passed, input, output, atInput, goalFound, before, atNext⟩ := asks
    refine ⟨index, c, θ, passed, input, output, found, sameRelation, atInput, atNext, goalFound, before, ?_⟩
    rcases ordered.descends index c found (sameRelation ▸ here.2) θ passed next.1 input output goalFound inNext before with
      stays | lower
    · exact .inr stays
    · rw [atNext, sameRelation, atInput] at lower
      exact .inl lower
  have reached : ∀ call : ℕ × Expr, Called R program seeded top x call.1 call.2 ∧ call.1 ∈ within →
      {z | Relation.ReflTransGen (Asks R program) call z}.Finite := by
    refine reached_finite (lower := byRankings program rankings) (same := same) (byRankings_wf program rankings)
      (fun call r _ => ⟨rfl, rfl⟩) (fun _ _ _ first second r inside =>
        ⟨(first r inside).1.trans (second r inside).1, (first r inside).2.trans (second r inside).2⟩)
      (fun _ _ _ alike lower => byRankings_of_alike alike lower)
      (fun call here => asks_finite (fun index c found isRelation => moded index c found (isRelation ▸ here.2))
        (answered call here.1)) (fun call next here asks => ?_) fun call here => ?_
    · have calledNext := called_of_asks here.1 asks
      rcases relevant_of_ordered ordered calledNext with inNext | settledNext
      · obtain ⟨index, c, θ, passed, input, output, found, sameRelation, atInput, atNext, goalFound, before, lower | stays⟩ :=
          step call next here asks inNext
        · exact .inl ⟨⟨calledNext, inNext⟩, .inl lower⟩
        · have atMost := byRankings_or_alike_of_steady (θ := θ) ordered.facts found before
            (of_staysBounded found goalFound stays).2.2.1
          rw [atNext, sameRelation, atInput] at atMost
          exact .inl ⟨⟨calledNext, inNext⟩, atMost⟩
      · exact .inr (settledCalls next.1 settledNext next.2 calledNext).2.2
    · -- The calls alike to a call are over its symbols and the program's, and no larger in the measure that bounds the size.
      let atoms : Set Expr := leaves call.2 ∪ programConstants program
      let relations : Set ℕ := {call.1} ∪ {r | r ∈ program.flatMap asked}
      let size : ℕ := b.factor * b.stage.measure.weigh b.state call.2 + b.extra b.state
      have finite : (relations ×ˢ {e | Over atoms e ∧ nodes e ≤ size}).Finite :=
        ((Set.finite_singleton _).union (List.finite_toSet _)).prod
          (over_finite ((leaves_finite _).union (programConstants_finite program)) _)
      refine finite.subset fun z reachedZ => ?_
      have invariant : z.1 ∈ relations ∧ Over atoms z.2 ∧
          b.stage.measure.weigh b.state z.2 ≤ b.stage.measure.weigh b.state call.2 ∧
          Called R program seeded top x z.1 z.2 ∧ z.1 ∈ within := by
        induction reachedZ with
        | refl => exact ⟨.inl rfl, (over_leaves _).mono Set.subset_union_left, le_rfl, here⟩
        | @tail y z _ stepped before =>
            obtain ⟨asks, alike, reachZ⟩ := stepped
            obtain ⟨-, overY, lighter, hereY⟩ := before
            obtain ⟨index, c, θ, passed, input, output, found, sameRelation, atInput, atNext, goalFound, goals, lower | stays⟩ :=
              step y z hereY asks reachZ.2
            · exact absurd lower (notBelow _ _ alike)
            obtain ⟨marked, -, -, exceeds⟩ := of_staysBounded found goalFound stays
            have bound := Stage.weigh_of_exceeds facts exceeds goals
            rw [atInput, atNext] at bound
            have isModed := (of_singleCheck unique found marked).1
            have written : programConstants program ⊆ atoms := Set.subset_union_right
            have overBound := over_bound (R := R) unique written found marked (atInput ▸ overY)
              (fun _ _ _ alone isOver derived => over_of_single unique written alone isOver derived) passed goals
            refine ⟨.inr (List.mem_flatMap.mpr ⟨c, List.mem_of_getElem? found, mem_asked goalFound⟩), ?_, by omega, reachZ⟩
            rw [← atNext]
            exact (over_inst input).mpr ⟨fun a inside => written (constants_of_ask (List.mem_of_getElem? found) goalFound
              (.inl inside)), fun u inU => overBound u (isModed.1 passed _ goalFound u inU)⟩
      refine ⟨invariant.1, invariant.2.1, (Bound.nodes_le bounds z.2).trans ?_⟩
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ invariant.2.2.1) _
  -- The calls from the term are reached from finitely many roots.
  have roots : (Roots R program seeded top x).Finite := by
    refine (((List.finite_toSet seeded).image fun relation => (relation, x)).subset ?_).union
      ((Tabling.finite_of_clauses (program := program) (P := fun index c => {call | (index ∈ top ∧ conditionsOf c.body = none) ∧
        call ∈ AsksAt R program c x}) fun index c found => ?_).subset ?_)
    · rintro ⟨relation, v⟩ ⟨inSeeds, rfl⟩
      exact ⟨relation, inSeeds, rfl⟩
    · by_cases atTop : index ∈ top ∧ conditionsOf c.body = none
      · have isModed := (ordered.hosted index atTop.1 c found).2
        exact (asksAt_finite isModed (valuesAt_finite isModed (fun θ k relation input output atInput goalFound before =>
          (answered (relation, inst θ input) (.hosted atTop.1 found atTop.2 atInput goalFound before)).2)
          fun condition _ arguments => valued condition.name arguments)).subset fun call inside => inside.2
      · exact Set.finite_empty.subset fun call inside => absurd inside.1 atTop
    · rintro call ⟨index, inTop, c, found, asks, inAsks⟩
      exact ⟨index, c, found, ⟨inTop, asks⟩, inAsks⟩
  have calls : {call : ℕ × Expr | Called R program seeded top x call.1 call.2}.Finite := by
    refine (roots.biUnion (t := fun root => {z | {w | Relation.ReflTransGen (Asks R program) root w}.Finite ∧
      Relation.ReflTransGen (Asks R program) root z}) fun root _ => ?_).subset ?_
    · by_cases finite : {w | Relation.ReflTransGen (Asks R program) root w}.Finite
      · exact finite.subset fun z inside => inside.2
      · exact Set.finite_empty.subset fun z inside => absurd inside.1 finite
    · rintro ⟨relation, v⟩ called
      obtain ⟨root, isRoot, path⟩ := called_reached called
      have calledRoot : Called R program seeded top x root.1 root.2 := by
        rcases isRoot with ⟨inSeeds, atTerm⟩ | ⟨index, inTop, c, found, asks, θ, passed, input, output, atInput, goalFound,
          before, atNext⟩
        · rw [atTerm]
          exact .seed inSeeds
        · rw [← atNext]
          exact .hosted inTop found asks atInput goalFound before
      refine Set.mem_biUnion isRoot ⟨?_, path⟩
      rcases relevant_of_ordered ordered calledRoot with inside | settledRoot
      · exact reached root ⟨calledRoot, inside⟩
      · exact (settledCalls root.1 settledRoot root.2 calledRoot).2.2
  exact finiteTables_of_calls calls answered (fun index inTop c found => (ordered.hosted index inTop c found).2) valued

/-- **The tables are finite at the terms from which some relations are never asked**, when the check passes with those
relations settled beside the others. The relations may have infinitely many answers. -/
theorem finiteTables_of_unasked {unasked : List ℕ}
    (valued : ∀ (name : ℕ) (arguments : List Expr), {value | R name arguments value}.Finite)
    (settledFinite : ∀ relation ∈ settled, ∀ v : Expr, CallFinite R program (relation, v))
    (checked : finiteCallsCheck stages b single within (settled ++ unasked) program seeded top = true) {x : Expr}
    (never : ∀ relation ∈ unasked, ∀ v : Expr, ¬ Called R program seeded top x relation v) :
    FiniteTables R program seeded top x :=
  finiteTables_of_finiteCallsCheck valued checked fun relation inside v called =>
    (List.mem_append.mp inside).elim (fun inSettled => settledFinite relation inSettled v)
      fun inUnasked => absurd called (never relation inUnasked v)

/-- The size of a value, at every state, as a bound. -/
def sizeBound (q : σ) : Bound σ :=
  { stage :=
      { measure := (⟨fun _ => 1, fun _ => (1, 1, q), fun _ => ⟨1, (1, q), (1, q)⟩, fun _ => []⟩ : Weights σ).measure
        level := fun _ => 0, start := fun _ => q, asked := fun _ => q, answered := fun _ => q, slack := fun _ => 0
        bounded := fun _ => false, uses := fun _ _ _ => [], usesAtEnd := fun _ => [] }
    state := q, states := [q], factor := 1, extra := fun _ => 0 }

/-- **The weighted check is a case**: with no clause marked, no question may stay bounded. -/
theorem finiteCallsCheck_of_weightedCheck (q : σ)
    (checked : weightedCheck stages within settled program seeded top = true) :
    finiteCallsCheck stages (sizeBound q) (fun _ => false) within settled program seeded top = true := by
  have none : staysBounded stages (sizeBound q) (fun _ => false) program = fun _ _ => false := by
    funext index passed
    unfold staysBounded
    split
    · split <;> simp
    · rfl
  simp only [finiteCallsCheck, none, Bool.and_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, checked⟩
  · simp [singleCheck]
  · simp [Bound.check, Bound.stateCheck, sizeBound, Weights.measure]
  · simp [Stage.factCheck, sizeBound]

end Check

/-! ## The run rule by rule -/

section Runs

variable {σ : Type} [DecidableEq σ] {stages : List (Stage σ)} {b : Bound σ} {single : ℕ → Bool} {within : List ℕ}

/-- **The run rule by rule saturates at the terms from which some relations are never asked**, when the check passes with
those relations settled beside the library of unification. -/
theorem perRule_saturates_of_unasked (relEnv : RelationEnv) {language : LanguageDef.Source} {supply : List String}
    {program : List Clause} (computed : EquationRules.clausesOf language supply = .ok program) {unasked : List ℕ}
    (checked : finiteCallsCheck stages b single within (librarySettled ++ unasked)
      (Compiler.perRuleProgram language program) [] (Compiler.hostedIndices language program) = true) :
    Saturation.Saturates (DemandRules.premiseRelations relEnv language)
      (fun x => ∀ relation ∈ unasked, ∀ v : Expr, ¬ Called (DemandRules.premiseRelations relEnv language)
        (Compiler.perRuleProgram language program) [] (Compiler.hostedIndices language program) x relation v)
      (Compiler.perRuleRules language program) :=
  saturates_iff.mpr fun _ never => finiteTables_of_unasked (premiseRelations_finite relEnv language)
    (librarySettled_finite relEnv computed) checked never

/-- **A check of finitely many calls that passes with the library of unification settled saturates the run rule by rule**,
at every term. -/
theorem perRule_saturates_of_libraryFiniteCallsCheck (relEnv : RelationEnv) {language : LanguageDef.Source}
    {supply : List String} {program : List Clause} (computed : EquationRules.clausesOf language supply = .ok program)
    (checked : finiteCallsCheck stages b single within librarySettled (Compiler.perRuleProgram language program) []
      (Compiler.hostedIndices language program) = true) (terms : Expr → Prop) :
    Saturation.Saturates (DemandRules.premiseRelations relEnv language) terms
      (Compiler.perRuleRules language program) :=
  saturates_iff.mpr fun _ _ => finiteTables_of_finiteCallsCheck (premiseRelations_finite relEnv language) checked
    fun relation inside v _ => librarySettled_finite relEnv computed relation inside v

end Runs

/-! ## Controls -/

namespace Controls

open Mettapedia.GSLT.Compilation.Hosting.Premises.Saturation.Controls (grow tower)
open Mettapedia.GSLT.Compilation.Hosting.Premises.Tabling.Controls (grow_not_finiteTables)
open Mettapedia.GSLT.Compilation.Hosting.Premises.DescentCheck.Controls (noConditions noConditions_finite)
open Mettapedia.GSLT.Compilation.Hosting.Premises.DescentLimits.Controls (divide feed feed_not_finiteTables count
  count_not_finiteTables)

/-- The size of a value at state `0`; at state `1`, that of the first argument of a subtraction. -/
def divideWeights : Weights ℕ where
  leaf := fun q => if q = 0 then 1 else 0
  code := fun _ => (1, 1, 0)
  app := fun q => if q = 0 then ⟨1, (1, 0), (1, 0)⟩ else if q = 1 then ⟨0, (1, 2), (0, 0)⟩ else ⟨0, (0, 0), (0, 0)⟩
  heads := fun q => if q = 2 then [(41, ⟨0, (0, 0), (1, 0)⟩)] else []

/-- A stage that counts nothing, with division above subtraction. -/
def divideStage : Stage ℕ :=
  { measure := (⟨fun _ => 0, fun _ => (0, 0, 0), fun _ => ⟨0, (0, 0), (0, 0)⟩, fun _ => []⟩ : Weights ℕ).measure
    level := fun index => if index = 0 then 1 else 0
    start := fun _ => 0, asked := fun _ => 0, answered := fun _ => 0, slack := fun _ => 0, bounded := fun _ => false
    uses := fun _ _ _ => [], usesAtEnd := fun _ => [] }

/-- **The size bounds the calls**: what is left after subtracting is no larger than what it is subtracted from. -/
def divideBound : Bound ℕ :=
  { stage :=
      { divideStage with
        measure := divideWeights.measure, asked := fun _ => 1, answered := fun _ => 0, bounded := fun index => index == 1
        uses := fun index passed _ => if index = 0 ∧ passed = 1 then [0] else [] }
    state := 0, states := [0], factor := 1, extra := fun _ => 0 }

/-- **Division by repeated subtraction passes** the check of finitely many calls, though by a zero divisor it asks itself. -/
theorem divide_finiteCallsCheck :
    finiteCallsCheck [divideStage] divideBound (fun _ => true) [0] [] divide [0] [] = true := by
  decide

/-- **Its tables are finite at every term**, by a zero divisor too. -/
theorem divide_finiteTables (x : Expr) : FiniteTables noConditions divide [0] [] x :=
  finiteTables_of_finiteCallsCheck noConditions_finite divide_finiteCallsCheck fun _ inside => absurd inside List.not_mem_nil

/-- **Without the bound on what is left it fails.** -/
theorem divide_needs_fact :
    finiteCallsCheck [divideStage] { divideBound with stage := { divideBound.stage with uses := fun _ _ _ => [] } }
      (fun _ => true) [0] [] divide [0] [] = false := by
  decide

section Fails

variable {σ : Type} [DecidableEq σ] (stages : List (Stage σ)) (b : Bound σ) (single : ℕ → Bool) (within : List ℕ)

/-- **Calls fed by growing answers fail** the check for every choice: from `hd a` they never end. -/
theorem feed_finiteCallsFails : finiteCallsCheck stages b single within [] feed [0] [] = false := by
  cases checked : finiteCallsCheck stages b single within [] feed [0] [] with
  | false => rfl
  | true => exact absurd (finiteTables_of_finiteCallsCheck noConditions_finite checked
      fun _ inside => absurd inside List.not_mem_nil) (feed_not_finiteTables noConditions)

/-- **A generator fails** the check for every choice: its one call has infinitely many answers. -/
theorem count_finiteCallsFails : finiteCallsCheck stages b single within [] count [0] [] = false := by
  cases checked : finiteCallsCheck stages b single within [] count [0] [] with
  | false => rfl
  | true => exact absurd (finiteTables_of_finiteCallsCheck noConditions_finite checked
      fun _ inside => absurd inside List.not_mem_nil) (count_not_finiteTables noConditions)

/-- **Growing calls fail** the check for every choice. -/
theorem grow_finiteCallsFails : finiteCallsCheck stages b single within [] grow [] [0] = false := by
  cases checked : finiteCallsCheck stages b single within [] grow [] [0] with
  | false => rfl
  | true => exact absurd (finiteTables_of_finiteCallsCheck noConditions_finite checked
      fun _ inside => absurd inside List.not_mem_nil) (grow_not_finiteTables noConditions)

end Fails

/-- `20 ⇝ 20` and `20 ⇝ s(x) if 20 ⇝ x` in relation `1`, which the clause `5(x) ⇝ y if x ⇝₁ y` of relation `0` asks. -/
def generator : List Clause :=
  [{ relation := 1, input := symTerm 20, output := symTerm 20, body := [] },
    { relation := 1, input := symTerm 20, output := appTerm (symTerm 5) (.var 0), body := [.ask 1 (symTerm 20) (.var 0)] },
    { relation := 0, input := appTerm (symTerm 5) (.var 0), output := .var 1, body := [.ask 1 (.var 0) (.var 1)] }]

/-- **The check passes with the generator's relation settled beside the others.** -/
theorem generator_check : finiteCallsCheck [divideStage] (sizeBound 0) (fun _ => false) [0] ([] ++ [1]) generator [0] []
    = true := by
  decide

/-- **At a symbol the generator is never asked**, so the tables are finite. -/
theorem generator_finiteTables_symbol (k : ℕ) : FiniteTables noConditions generator [0] [] (.sym k) := by
  refine finiteTables_of_unasked (settled := []) noConditions_finite (fun _ inside => absurd inside List.not_mem_nil)
    generator_check fun relation inUnasked v called => ?_
  have only : ∀ {relation : ℕ} {v : Expr}, Called noConditions generator [0] [] (.sym k) relation v →
      relation = 0 ∧ v = .sym k := by
    intro relation v called
    induction called with
    | seed inSeeds => exact ⟨List.mem_singleton.mp inSeeds, rfl⟩
    | hosted inTop => exact absurd inTop List.not_mem_nil
    | @called index c passed relation input output θ found _ goalFound _ ih =>
        match index, found with
        | 0, found =>
            obtain rfl := Option.some.inj found
            exact absurd ih.1 (by simp)
        | 1, found =>
            obtain rfl := Option.some.inj found
            exact absurd ih.1 (by simp)
        | 2, found =>
            obtain rfl := Option.some.inj found
            exact absurd ih.2 (by simp)
        | _ + 3, found => simp [generator] at found
  rw [List.mem_singleton.mp inUnasked] at called
  exact absurd (only called).1 (by simp)

end Controls

#print axioms over_finite
#print axioms over_of_single
#print axioms Bound.nodes_le
#print axioms reached_finite
#print axioms finiteTables_of_finiteCallsCheck
#print axioms perRule_saturates_of_libraryFiniteCallsCheck
#print axioms finiteTables_of_unasked
#print axioms finiteCallsCheck_of_weightedCheck
#print axioms perRule_saturates_of_unasked
#print axioms Controls.generator_finiteTables_symbol
#print axioms Controls.divide_finiteCallsCheck
#print axioms Controls.divide_finiteTables
#print axioms Controls.divide_needs_fact
#print axioms Controls.feed_finiteCallsFails
#print axioms Controls.count_finiteCallsFails
#print axioms Controls.grow_finiteCallsFails

end Mettapedia.GSLT.Compilation.Hosting.Premises.BoundedCalls
