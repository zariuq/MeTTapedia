module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.Tabling

/-!
# Calls that descend: finite tables from the clauses

The tables at a term are finite exactly when there are finitely many calls and each clause has finitely many instances
after each goal and finitely many answers (`Tabling.FiniteTables`). This module gives a condition on the clauses that
implies this at every term. It is the termination condition of tabled evaluation in its strict form: the calls descend
in a well-founded order.

* `CallsDescend lt within settled`. The relations `settled` form a module: closed under the asks of their clauses, with
  finitely many instances, answers and calls reached at each of their calls, by a proof of their own. The relations
  `within` hold, with the settled ones, the seeded relations and every relation a hosted clause asks, and the asks of
  their own clauses. Each ask of a clause of a relation in `within` to a relation in `within`, made by an instance whose
  goals before it hold, is a call smaller in the well-founded order `lt` than the call the instance answers. The clauses
  of `within` and the hosted clauses are moded, and the conditions they test have finitely many values at each argument
  list. Nothing settled is the plain descent condition.
* **Finite tables at every term** (`finiteTables_of_descent`). By well-founded induction on calls (`call_finite`), each
  call in `within` has finitely many answers, each clause of its relation finitely many instances at it after each goal,
  and finitely many calls are reached from it. The calls from a term are reached from finitely many roots: the seeded
  relations at the term and the questions of the hosted clauses (`called_reached`). Every call is in `within` or settled
  (`relevant_of_called`), and an answer of a clause that is not hosted is a derivation at a call.

Controls (`Controls`):
* `cmp (s a) (s b) ⇝ r if cmp a b ⇝ r`, a comparison recursing on both arguments, descends by size, so its tables are
  finite at every term (`compare_descent`, `compare_finiteTables`).
* **Descent is sufficient, not necessary.** A clause that asks its own call, `x ⇝ y if x ⇝ y`, has finite tables at
  every term: the one call is the call it answers. No well-founded order makes it descend (`loop_finiteTables`,
  `loop_no_descent`).
* `x ⇝ y if s(x) ⇝ y`, whose calls grow, admits no descent (`grow_no_descent`): its tables are infinite.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.Descent

open Mettapedia.GSLT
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
open Mettapedia.GSLT.Compilation.Hosting.Premises.Tabling

/-! ## The size of a value -/

/-- **The size of a value**: the number of its constructors. -/
def nodes : Expr → ℕ
  | .sym _ => 1
  | .app f a => nodes f + nodes a + 1
  | .name _ => 1
  | .code e => nodes e + 1

/-- Every value has a constructor. -/
theorem one_le_nodes : ∀ e : Expr, 1 ≤ nodes e
  | .sym _ => le_refl 1
  | .app _ _ => Nat.le_add_left 1 _
  | .name _ => le_refl 1
  | .code _ => Nat.le_add_left 1 _

/-! ## Instances at an input, and the calls they make -/

section Calls

variable (R : Relations) (program : List Clause)

/-- **The instances of a clause at an input that passed its first goals**, as the values of the unknowns bound so
far. -/
def ValuesAt (c : Clause) (v : Expr) (passed : ℕ) : Set Expr :=
  {values | ∃ θ : ℕ → Expr, inst θ c.input = v ∧ (∀ g ∈ c.body.take passed, goalHolds R (Derives R program) θ g) ∧
    values = inst θ (valuesTerm (boundAt c passed))}

/-- **The calls an instance of a clause makes at an input**: the question of each goal it reaches with the goals before
it holding. -/
def AsksAt (c : Clause) (v : Expr) : Set (ℕ × Expr) :=
  {next | ∃ (θ : ℕ → Expr) (passed : ℕ) (input output : Tm), inst θ c.input = v ∧
    c.body[passed]? = some (.ask next.1 input output) ∧
    (∀ g ∈ c.body.take passed, goalHolds R (Derives R program) θ g) ∧ inst θ input = next.2}

/-- **One call asks another**: a clause of its relation asks the other at its input. -/
def Asks (call next : ℕ × Expr) : Prop :=
  ∃ (index : ℕ) (c : Clause), program[index]? = some c ∧ c.relation = call.1 ∧ next ∈ AsksAt R program c call.2

/-- What a call has finitely many of: the instances of each clause of its relation at its input after each goal, its
answers, and the calls reached from it. -/
def CallFinite (call : ℕ × Expr) : Prop :=
  (∀ (index : ℕ) (c : Clause), program[index]? = some c → c.relation = call.1 → ∀ passed,
      (ValuesAt R program c call.2 passed).Finite) ∧
    {y | Derives R program call.1 call.2 y}.Finite ∧
    {next | Relation.ReflTransGen (Asks R program) call next}.Finite

variable (seeded top : List ℕ)

/-- **The calls descend within some relations, over a settled module.** The relations `settled` are closed under the
asks of their clauses, and each of their calls has finitely many instances, answers and calls reached, by whatever proof.
The seeded relations and those the hosted clauses ask are in `within` or settled, and so are the asks of the clauses of
`within`. Each ask of such a clause to a relation in `within`, at an instance whose goals before it hold, is a call
smaller in the well-founded order `lt` than the call the instance answers. The clauses of `within` and the hosted
clauses are moded, and the conditions they test have finitely many values at each argument list. -/
structure CallsDescend (lt : ℕ × Expr → ℕ × Expr → Prop) (within settled : ℕ → Prop) : Prop where
  wf : WellFounded lt
  seeds : ∀ relation ∈ seeded, within relation ∨ settled relation
  hosted : ∀ index ∈ top, ∀ c : Clause, program[index]? = some c → ∀ (passed relation : ℕ) (input output : Tm),
    c.body[passed]? = some (.ask relation input output) → within relation ∨ settled relation
  closed : ∀ (index : ℕ) (c : Clause), program[index]? = some c → within c.relation → ∀ (passed relation : ℕ)
    (input output : Tm), c.body[passed]? = some (.ask relation input output) → within relation ∨ settled relation
  settledClosed : ∀ (index : ℕ) (c : Clause), program[index]? = some c → settled c.relation → ∀ (passed relation : ℕ)
    (input output : Tm), c.body[passed]? = some (.ask relation input output) → settled relation
  settledFinite : ∀ (relation : ℕ) (v : Expr), settled relation → CallFinite R program (relation, v)
  descends : ∀ (index : ℕ) (c : Clause), program[index]? = some c → within c.relation → ∀ (θ : ℕ → Expr)
    (passed relation : ℕ) (input output : Tm), c.body[passed]? = some (.ask relation input output) → within relation →
    (∀ g ∈ c.body.take passed, goalHolds R (Derives R program) θ g) →
    lt (relation, inst θ input) (c.relation, inst θ c.input)
  moded : ∀ (index : ℕ) (c : Clause), program[index]? = some c → within c.relation ∨ index ∈ top → Moded c
  valued : ∀ (index : ℕ) (c : Clause), program[index]? = some c → within c.relation ∨ index ∈ top → ∀ condition,
    Goal.query condition ∈ c.body → ∀ arguments, {value | R condition.name arguments value}.Finite

/-- **The calls a run at a term starts from**: the seeded relations at the term, and the questions of the hosted clauses
that ask. -/
def Roots (x : Expr) : Set (ℕ × Expr) :=
  {call | call.1 ∈ seeded ∧ call.2 = x} ∪
    {call | ∃ index ∈ top, ∃ c, program[index]? = some c ∧ conditionsOf c.body = none ∧ call ∈ AsksAt R program c x}

end Calls

/-! ## Reading an instance from its values -/

section Reading

variable {R : Relations} {program : List Clause}

theorem values_eq {θ θ' : ℕ → Expr} {xs : List ℕ} (agree : ∀ x ∈ xs, θ x = θ' x) :
    inst θ (valuesTerm xs) = inst θ' (valuesTerm xs) :=
  inst_agree (valuesTerm xs) fun x inside => agree x (by rwa [unknowns_valuesTerm] at inside)

theorem agree_of_same {θ θ' : ℕ → Expr} {t : Tm} (same : inst θ t = inst θ' t) : ∀ x ∈ unknowns t, θ x = θ' x :=
  fun x inside => agree_of_inst_eq t same x (vars_of_mem_unknowns t inside)

/-- **Before any goal, an instance at an input is determined by the input.** -/
theorem valuesAt_zero (c : Clause) (v : Expr) : (ValuesAt R program c v 0).Subsingleton := by
  rintro _ ⟨θ, atInput, -, rfl⟩ _ ⟨θ', atInput', -, rfl⟩
  have bound : boundAt c 0 = unknowns c.input := by simp [boundAt]
  rw [bound]
  exact values_eq (agree_of_same (atInput.trans atInput'.symm))

/-- A pattern read from the values of an instance. -/
noncomputable def readAt (c : Clause) (passed : ℕ) (t : Tm) (values : Expr) : Expr :=
  open Classical in
  if found : ∃ θ : ℕ → Expr, values = inst θ (valuesTerm (boundAt c passed)) then inst found.choose t else values

/-- A pattern whose unknowns are bound is read from the values of an instance. -/
theorem readAt_values {c : Clause} {passed : ℕ} {t : Tm} (bound : ∀ x ∈ unknowns t, x ∈ boundAt c passed)
    (θ : ℕ → Expr) : readAt c passed t (inst θ (valuesTerm (boundAt c passed))) = inst θ t := by
  have found : ∃ θ' : ℕ → Expr, inst θ (valuesTerm (boundAt c passed)) = inst θ' (valuesTerm (boundAt c passed)) :=
    ⟨θ, rfl⟩
  rw [readAt, dite_eq_left found]
  exact inst_agree t fun x inside => (values_agree found.choose_spec x (bound x inside)).symm

/-- The values after one more goal, read from the values before it and the value the goal gives at a pattern. -/
noncomputable def extend (c : Clause) (passed : ℕ) (out : Tm) (before answer : Expr) : Expr :=
  open Classical in
  if found : ∃ θ : ℕ → Expr, before = inst θ (valuesTerm (boundAt c passed)) ∧ answer = inst θ out then
    inst found.choose (valuesTerm (boundAt c (passed + 1)))
  else before

/-- When a goal's unknowns are bound before it or occur in a pattern, the values after it are read from the values
before it and the value at that pattern. -/
theorem extend_values {c : Clause} {passed : ℕ} {g : Goal} (goalFound : c.body[passed]? = some g) {out : Tm}
    (covers : ∀ x ∈ goalUnknowns g, x ∈ boundAt c passed ∨ x ∈ unknowns out) (θ : ℕ → Expr) :
    extend c passed out (inst θ (valuesTerm (boundAt c passed))) (inst θ out) =
      inst θ (valuesTerm (boundAt c (passed + 1))) := by
  have found : ∃ θ' : ℕ → Expr, inst θ (valuesTerm (boundAt c passed)) = inst θ' (valuesTerm (boundAt c passed)) ∧
      inst θ out = inst θ' out := ⟨θ, rfl, rfl⟩
  rw [extend, dite_eq_left found]
  obtain ⟨before, atOut⟩ := found.choose_spec
  refine values_eq fun x inside => ?_
  rw [boundAt_succ goalFound] at inside
  rcases List.mem_append.mp inside with earlier | here
  · exact (values_agree before x earlier).symm
  · rcases covers x here with earlier | inOut
    · exact (values_agree before x earlier).symm
    · exact (agree_of_same atOut x inOut).symm

/-- The goals before the next one, and the next one, from the goals before the one after. -/
theorem goals_split {c : Clause} {passed : ℕ} {g : Goal} (goalFound : c.body[passed]? = some g) {θ : ℕ → Expr}
    (goals : ∀ g' ∈ c.body.take (passed + 1), goalHolds R (Derives R program) θ g') :
    (∀ g' ∈ c.body.take passed, goalHolds R (Derives R program) θ g') ∧ goalHolds R (Derives R program) θ g := by
  rw [take_succ_goals goalFound] at goals
  exact ⟨fun g' inside => goals g' (List.mem_append_left _ inside),
    goals g (List.mem_append_right _ (List.mem_singleton.mpr rfl))⟩

end Reading

/-! ## Finitely many instances, answers and calls at a call -/

section Finite

variable {R : Relations} {program : List Clause}

/-- **One more goal keeps the instances at an input finite**, when the question it asks has finitely many answers or
the condition it tests finitely many values. -/
theorem valuesAt_succ {c : Clause} (moded : Moded c) {v : Expr} {passed : ℕ}
    (answered : ∀ (θ : ℕ → Expr) (relation : ℕ) (input output : Tm), inst θ c.input = v →
      c.body[passed]? = some (.ask relation input output) →
      (∀ g ∈ c.body.take passed, goalHolds R (Derives R program) θ g) →
      {y | Derives R program relation (inst θ input) y}.Finite)
    (valued : ∀ condition, Goal.query condition ∈ c.body → ∀ arguments,
      {value | R condition.name arguments value}.Finite)
    (finite : (ValuesAt R program c v passed).Finite) : (ValuesAt R program c v (passed + 1)).Finite := by
  cases goalFound : c.body[passed]? with
  | none =>
      have beyond : c.body.length ≤ passed := List.getElem?_eq_none_iff.mp goalFound
      have takes : c.body.take (passed + 1) = c.body.take passed := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le beyond]
      have same : ValuesAt R program c v (passed + 1) = ValuesAt R program c v passed := by
        simp only [ValuesAt, boundAt, takes]
      rw [same]
      exact finite
  | some g =>
      cases g with
      | ask relation input output =>
          have inputs : ∀ x ∈ unknowns input, x ∈ boundAt c passed := moded.1 passed _ goalFound
          refine (finite.biUnion fun u inside =>
            (show {y | Derives R program relation (readAt c passed input u) y}.Finite from ?_).image
              (extend c passed output u)).subset ?_
          · obtain ⟨θ, atInput, before, rfl⟩ := inside
            rw [readAt_values inputs θ]
            exact answered θ relation input output atInput goalFound before
          · rintro _ ⟨θ, atInput, goals, rfl⟩
            obtain ⟨before, here⟩ := goals_split goalFound goals
            refine Set.mem_biUnion ⟨θ, atInput, before, rfl⟩ ⟨inst θ output, ?_, ?_⟩
            · show Derives R program relation (readAt c passed input (inst θ (valuesTerm (boundAt c passed))))
                (inst θ output)
              rw [readAt_values inputs θ]
              exact here
            · exact extend_values goalFound (fun x inside => by
                rcases List.mem_append.mp inside with inInput | inOutput
                · exact .inl (inputs x inInput)
                · exact .inr inOutput) θ
      | query condition =>
          have arguments : ∀ t ∈ condition.arguments, ∀ x ∈ unknowns t, x ∈ boundAt c passed :=
            fun t inT x inX => moded.1 passed _ goalFound x (List.mem_flatMap.mpr ⟨t, inT, inX⟩)
          have member : Goal.query condition ∈ c.body := List.mem_of_getElem? goalFound
          refine (finite.biUnion fun u _ =>
            (valued condition member (condition.arguments.map fun t => readAt c passed t u)).image
              (extend c passed condition.value u)).subset ?_
          rintro _ ⟨θ, atInput, goals, rfl⟩
          obtain ⟨before, here⟩ := goals_split goalFound goals
          refine Set.mem_biUnion ⟨θ, atInput, before, rfl⟩ ⟨inst θ condition.value, ?_, ?_⟩
          · have reads : (condition.arguments.map fun t => readAt c passed t (inst θ (valuesTerm (boundAt c passed)))) =
                condition.arguments.map (inst θ) :=
              List.map_congr_left fun t inT => readAt_values (arguments t inT) θ
            show R condition.name
              (condition.arguments.map fun t => readAt c passed t (inst θ (valuesTerm (boundAt c passed))))
              (inst θ condition.value)
            rw [reads]
            exact here
          · exact extend_values goalFound (fun x inside => by
              rcases List.mem_append.mp inside with inArguments | inValue
              · exact .inl (moded.1 passed _ goalFound x inArguments)
              · exact .inr inValue) θ

/-- **The instances of a moded clause at an input are finite after each goal**, when its questions there have finitely
many answers and its conditions finitely many values. -/
theorem valuesAt_finite {c : Clause} (moded : Moded c) {v : Expr}
    (answered : ∀ (θ : ℕ → Expr) (passed relation : ℕ) (input output : Tm), inst θ c.input = v →
      c.body[passed]? = some (.ask relation input output) →
      (∀ g ∈ c.body.take passed, goalHolds R (Derives R program) θ g) →
      {y | Derives R program relation (inst θ input) y}.Finite)
    (valued : ∀ condition, Goal.query condition ∈ c.body → ∀ arguments,
      {value | R condition.name arguments value}.Finite) :
    ∀ passed, (ValuesAt R program c v passed).Finite
  | 0 => (valuesAt_zero c v).finite
  | passed + 1 => valuesAt_succ moded (fun θ => answered θ passed) valued (valuesAt_finite moded answered valued passed)

/-- **A moded clause with finitely many instances at an input after each goal makes finitely many calls there.** -/
theorem asksAt_finite {c : Clause} (moded : Moded c) {v : Expr}
    (finite : ∀ passed, (ValuesAt R program c v passed).Finite) : (AsksAt R program c v).Finite := by
  have goalAt : ∀ passed : ℕ, {q : ℕ × Tm × Tm | c.body[passed]? = some (Goal.ask q.1 q.2.1 q.2.2)}.Subsingleton := by
    rintro passed ⟨relation, input, output⟩ found ⟨relation', input', output'⟩ found'
    have same := Option.some.inj ((found : c.body[passed]? = some _).symm.trans found')
    cases same
    rfl
  refine ((Set.finite_Iio c.body.length).biUnion fun passed _ => (goalAt passed).finite.biUnion fun q _ =>
    (finite passed).image fun u => (q.1, readAt c passed q.2.1 u)).subset ?_
  rintro ⟨relation, w⟩ ⟨θ, passed, input, output, atInput, goalFound, before, atNext⟩
  have inputs : ∀ x ∈ unknowns input, x ∈ boundAt c passed := moded.1 passed _ goalFound
  refine Set.mem_biUnion (show passed ∈ Set.Iio c.body.length from (List.getElem?_eq_some_iff.mp goalFound).1)
    (Set.mem_biUnion (show (relation, input, output) ∈ {q : ℕ × Tm × Tm |
      c.body[passed]? = some (Goal.ask q.1 q.2.1 q.2.2)} from goalFound) ⟨_, ⟨θ, atInput, before, rfl⟩, ?_⟩)
  show (relation, readAt c passed input (inst θ (valuesTerm (boundAt c passed)))) = (relation, w)
  rw [readAt_values inputs θ]
  exact congrArg _ atNext

/-- **A relation whose moded clauses have finitely many instances at an input after all their goals has finitely many
answers there.** -/
theorem answers_of_values {relation : ℕ} {v : Expr}
    (moded : ∀ (index : ℕ) (c : Clause), program[index]? = some c → c.relation = relation → Moded c)
    (finite : ∀ (index : ℕ) (c : Clause), program[index]? = some c → c.relation = relation →
      (ValuesAt R program c v c.body.length).Finite) :
    {y | Derives R program relation v y}.Finite := by
  refine (finite_of_clauses (program := program) (P := fun index c => {y | c.relation = relation ∧
      y ∈ (fun values => (answerOf c values).2) '' ValuesAt R program c v c.body.length})
      fun index c found => ?_).subset ?_
  · by_cases same : c.relation = relation
    · exact ((finite index c found same).image _).subset fun y inside => inside.2
    · exact Set.finite_empty.subset fun y inside => absurd inside.1 same
  · intro y derived
    obtain ⟨c, member, same, θ, atInput, atOutput, goals⟩ := derives_cases derived
    obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp member
    refine ⟨index, c, found, same, inst θ (valuesTerm (boundAt c c.body.length)),
      ⟨θ, atInput, by rwa [List.take_length], rfl⟩, ?_⟩
    exact (congrArg Prod.snd (answerOf_values (moded index c found same).2 θ)).trans atOutput

variable {seeded top : List ℕ} {lt : ℕ × Expr → ℕ × Expr → Prop} {within settled : ℕ → Prop}

/-- A call in `within` that another one in `within` asks is smaller. -/
theorem lt_of_asks (descent : CallsDescend R program seeded top lt within settled) {call next : ℕ × Expr}
    (inside : within call.1) (step : Asks R program call next) (inNext : within next.1) : lt next call := by
  obtain ⟨index, c, found, same, θ, passed, input, output, atInput, goalFound, before, atNext⟩ := step
  have lower := descent.descends index c found (same ▸ inside) θ passed next.1 input output goalFound inNext before
  rw [atNext, same, atInput] at lower
  simpa using lower

/-- A call another one in `within` asks is in `within` or settled. -/
theorem relevant_of_asks (descent : CallsDescend R program seeded top lt within settled) {call next : ℕ × Expr}
    (inside : within call.1) (step : Asks R program call next) : within next.1 ∨ settled next.1 := by
  obtain ⟨index, c, found, same, θ, passed, input, output, -, goalFound, -, -⟩ := step
  exact descent.closed index c found (same ▸ inside) passed next.1 input output goalFound

/-- **Every call in `within` has finitely many instances, answers and calls reached from it**, by well-founded
induction on calls; the settled calls it asks are finite by assumption. -/
theorem call_finite (descent : CallsDescend R program seeded top lt within settled) :
    ∀ call : ℕ × Expr, within call.1 → CallFinite R program call := by
  intro call
  refine descent.wf.induction (C := fun call => within call.1 → CallFinite R program call) call ?_
  intro call ih inside
  have finiteAt : ∀ next : ℕ × Expr, within next.1 ∨ settled next.1 → (within next.1 → lt next call) →
      CallFinite R program next := fun next relevant lower =>
    relevant.elim (fun inNext => ih next (lower inNext) inNext)
      fun settledNext => descent.settledFinite next.1 next.2 settledNext
  have values : ∀ (index : ℕ) (c : Clause), program[index]? = some c → c.relation = call.1 → ∀ passed,
      (ValuesAt R program c call.2 passed).Finite := by
    intro index c found same
    have inC : within c.relation := same ▸ inside
    refine valuesAt_finite (descent.moded index c found (.inl inC))
      (fun θ passed relation input output atInput goalFound before => ?_) (descent.valued index c found (.inl inC))
    refine (finiteAt (relation, inst θ input) (descent.closed index c found inC passed relation input output goalFound)
      fun inNext => ?_).2.1
    have lower := descent.descends index c found inC θ passed relation input output goalFound inNext before
    simpa [same, atInput] using lower
  have answers : {y | Derives R program call.1 call.2 y}.Finite :=
    answers_of_values (fun index c found same => descent.moded index c found (.inl (same ▸ inside)))
      fun index c found same => values index c found same _
  have asked : {next | Asks R program call next}.Finite := by
    refine (finite_of_clauses (program := program)
      (P := fun index c => {next | c.relation = call.1 ∧ next ∈ AsksAt R program c call.2})
      fun index c found => ?_).subset ?_
    · by_cases same : c.relation = call.1
      · exact (asksAt_finite (descent.moded index c found (.inl (same ▸ inside)))
          (values index c found same)).subset fun next inNext => inNext.2
      · exact Set.finite_empty.subset fun next inNext => absurd inNext.1 same
    · rintro next ⟨index, c, found, same, inAsks⟩
      exact ⟨index, c, found, same, inAsks⟩
  refine ⟨values, answers, ((Set.finite_singleton call).union (asked.biUnion fun next isAsked =>
    (finiteAt next (relevant_of_asks descent inside isAsked) (lt_of_asks descent inside isAsked)).2.2)).subset ?_⟩
  intro z reached
  rcases Relation.ReflTransGen.cases_head reached with same | ⟨next, step, rest⟩
  · exact .inl same.symm
  · exact .inr (Set.mem_biUnion step rest)

/-- **Every call in `within` or settled has finitely many instances, answers and calls reached from it.** -/
theorem callFinite_of_relevant (descent : CallsDescend R program seeded top lt within settled) {call : ℕ × Expr}
    (relevant : within call.1 ∨ settled call.1) : CallFinite R program call :=
  relevant.elim (call_finite descent call) fun settledCall => descent.settledFinite call.1 call.2 settledCall

/-- **A called relation is in `within` or settled.** -/
theorem relevant_of_called (descent : CallsDescend R program seeded top lt within settled) {x : Expr} {relation : ℕ}
    {v : Expr} (called : Called R program seeded top x relation v) : within relation ∨ settled relation := by
  induction called with
  | seed inSeeds => exact descent.seeds _ inSeeds
  | hosted inTop found _ _ goalFound _ => exact descent.hosted _ inTop _ found _ _ _ _ goalFound
  | called found _ goalFound _ ih =>
      exact ih.elim (fun inside => descent.closed _ _ found inside _ _ _ _ goalFound)
        fun settledCall => .inr (descent.settledClosed _ _ found settledCall _ _ _ _ goalFound)

/-- **Every call from a term is reached from one of its roots.** -/
theorem called_reached {x : Expr} {relation : ℕ} {v : Expr} (called : Called R program seeded top x relation v) :
    ∃ root ∈ Roots R program seeded top x, Relation.ReflTransGen (Asks R program) root (relation, v) := by
  induction called with
  | seed inSeeds => exact ⟨_, .inl ⟨inSeeds, rfl⟩, .refl⟩
  | hosted inTop found asks atInput goalFound before =>
      exact ⟨_, .inr ⟨_, inTop, _, found, asks, _, _, _, _, atInput, goalFound, before, rfl⟩, .refl⟩
  | called found _ goalFound before ih =>
      obtain ⟨root, isRoot, reached⟩ := ih
      exact ⟨root, isRoot, reached.tail ⟨_, _, found, rfl, _, _, _, _, rfl, goalFound, before, rfl⟩⟩

/-- A root is in `within` or settled. -/
theorem relevant_of_root (descent : CallsDescend R program seeded top lt within settled) {x : Expr}
    {root : ℕ × Expr} (isRoot : root ∈ Roots R program seeded top x) : within root.1 ∨ settled root.1 := by
  rcases isRoot with ⟨inSeeds, -⟩ | ⟨index, inTop, c, found, -, θ, passed, input, output, -, goalFound, -, -⟩
  · exact descent.seeds _ inSeeds
  · exact descent.hosted index inTop c found passed root.1 input output goalFound

/-- **A hosted clause has finitely many instances at a term after each goal.** -/
theorem hostedValues_finite (descent : CallsDescend R program seeded top lt within settled) {index : ℕ}
    (inTop : index ∈ top) {c : Clause} (found : program[index]? = some c) (x : Expr) :
    ∀ passed, (ValuesAt R program c x passed).Finite :=
  valuesAt_finite (descent.moded index c found (.inr inTop))
    (fun θ passed relation input output _ goalFound _ => (callFinite_of_relevant descent
      (call := (relation, inst θ input)) (descent.hosted index inTop c found passed relation input output goalFound)).2.1)
    (descent.valued index c found (.inr inTop))

/-- **A term has finitely many roots.** -/
theorem roots_finite (descent : CallsDescend R program seeded top lt within settled) (x : Expr) :
    (Roots R program seeded top x).Finite := by
  have atMostOne : ∀ index : ℕ, {c : Clause | program[index]? = some c}.Subsingleton :=
    fun index c found c' found' => Option.some.inj ((found : program[index]? = some c).symm.trans found')
  refine (((List.finite_toSet seeded).image fun relation => (relation, x)).subset ?_).union
    (((List.finite_toSet top).biUnion fun index inTop => (atMostOne index).finite.biUnion fun c found =>
      asksAt_finite (descent.moded index c found (.inr inTop)) (hostedValues_finite descent inTop found x)).subset ?_)
  · rintro ⟨relation, v⟩ ⟨inSeeds, rfl⟩
    exact ⟨relation, inSeeds, rfl⟩
  · rintro call ⟨index, inTop, c, found, -, inAsks⟩
    exact Set.mem_biUnion inTop (Set.mem_biUnion found inAsks)

/-- **A term has finitely many calls.** -/
theorem calls_finite (descent : CallsDescend R program seeded top lt within settled) (x : Expr) :
    {call : ℕ × Expr | Called R program seeded top x call.1 call.2}.Finite := by
  refine ((roots_finite descent x).biUnion fun root isRoot =>
    (callFinite_of_relevant descent (relevant_of_root descent isRoot)).2.2).subset ?_
  rintro ⟨relation, v⟩ called
  obtain ⟨root, isRoot, reached⟩ := called_reached called
  exact Set.mem_biUnion isRoot reached

/-- **When the calls descend, the tables are finite at every term.** -/
theorem finiteTables_of_descent (descent : CallsDescend R program seeded top lt within settled) (x : Expr) :
    FiniteTables R program seeded top x := by
  have calls := calls_finite descent x
  have instances : ∀ (index : ℕ) (c : Clause), program[index]? = some c → ∀ passed,
      (Instances R program seeded top x index c passed).Finite := by
    intro index c found passed
    have hostedPart : {values | index ∈ top ∧ values ∈ ValuesAt R program c x passed}.Finite := by
      by_cases inTop : index ∈ top
      · exact (hostedValues_finite descent inTop found x passed).subset fun values inside => inside.2
      · exact Set.finite_empty.subset fun values inside => absurd inside.1 inTop
    have calledPart : (⋃ call ∈ {call : ℕ × Expr | Called R program seeded top x call.1 call.2},
        {values | c.relation = call.1 ∧ values ∈ ValuesAt R program c call.2 passed}).Finite := by
      refine calls.biUnion fun call called => ?_
      by_cases same : c.relation = call.1
      · exact ((callFinite_of_relevant descent (relevant_of_called descent called)).1 index c found same
          passed).subset fun values inside => inside.2
      · exact Set.finite_empty.subset fun values inside => absurd inside.1 same
    refine (hostedPart.union calledPart).subset ?_
    rintro values ⟨θ, rooted, before, rfl⟩
    rcases rooted with ⟨inTop, -, atInput⟩ | called
    · exact .inl ⟨inTop, θ, atInput, before, rfl⟩
    · exact .inr (Set.mem_biUnion (x := (c.relation, inst θ c.input)) called ⟨rfl, θ, rfl, before, rfl⟩)
  refine ⟨calls, fun index c found => ⟨fun passed _ => instances index c found passed, ?_⟩⟩
  by_cases inTop : index ∈ top
  · exact answers_finite (descent.moded index c found (.inr inTop)).2 (instances index c found _)
  · -- Not hosted: each answer is a derivation at a call, which has finitely many.
    refine (calls.biUnion fun call called =>
      ((callFinite_of_relevant descent (relevant_of_called descent called)).2.1.image fun y => (call.2, y))).subset ?_
    rintro pair ⟨θ, rooted, goals, rfl⟩
    rcases rooted with ⟨inTop', -, -⟩ | called
    · exact absurd inTop' inTop
    · exact Set.mem_biUnion (x := (c.relation, inst θ c.input)) called
        ⟨inst θ c.output, derives_of_clause (List.mem_of_getElem? found) θ goals, rfl⟩

end Finite

/-! ## Controls -/

namespace Controls

open Mettapedia.GSLT.Compilation.Hosting.Premises.Saturation.Controls (grow)
open Mettapedia.GSLT.Compilation.Hosting.Premises.Tabling.Controls (grow_not_finiteTables)

/-- Calls ordered by the size of their input. -/
def bySize : ℕ × Expr → ℕ × Expr → Prop := InvImage (· < ·) fun call => nodes call.2

theorem bySize_wf : WellFounded bySize := InvImage.wf _ Nat.lt_wfRel.wf

/-- A well-founded order relates no call to itself. -/
theorem not_lt_self {lt : ℕ × Expr → ℕ × Expr → Prop} (wf : WellFounded lt) (call : ℕ × Expr) : ¬ lt call call :=
  wf.induction (C := fun call => ¬ lt call call) call fun call ih lower => ih call lower lower

/-- `cmp z z ⇝ eq`. -/
def compareZero : Clause :=
  { relation := 0, input := appTerm (symTerm 30) (symTerm 30), output := symTerm 32, body := [] }

/-- `cmp (s a) (s b) ⇝ r if cmp a b ⇝ r`. -/
def compareSucc : Clause :=
  { relation := 0, input := appTerm (appTerm (symTerm 31) (.var 0)) (appTerm (symTerm 31) (.var 1)),
    output := .var 2, body := [.ask 0 (appTerm (.var 0) (.var 1)) (.var 2)] }

/-- A comparison that recurses on both arguments. -/
def compare : List Clause := [compareZero, compareSucc]

theorem compare_found {index : ℕ} {c : Clause} (found : compare[index]? = some c) :
    c = compareZero ∨ c = compareSucc := by
  have member := List.mem_of_getElem? found
  simpa [compare] using member

/-- **The comparison descends by size**, over nothing settled. -/
theorem compare_descent (R : Relations) :
    CallsDescend R compare [0] [] bySize (fun relation => relation = 0) fun _ => False where
  wf := bySize_wf
  seeds := fun relation inside => .inl (List.mem_singleton.mp inside)
  hosted := fun index inTop => absurd inTop List.not_mem_nil
  closed := by
    intro index c found _ passed relation input output goalFound
    rcases compare_found found with rfl | rfl
    · simp [compareZero] at goalFound
    · cases passed with
      | zero =>
          simp only [compareSucc, List.getElem?_cons_zero, Option.some.injEq, Goal.ask.injEq] at goalFound
          exact .inl goalFound.1.symm
      | succ passed => simp [compareSucc] at goalFound
  settledClosed := fun _ _ _ settledCall => settledCall.elim
  settledFinite := fun _ _ settledCall => settledCall.elim
  descends := by
    intro index c found _ θ passed relation input output goalFound _ _
    rcases compare_found found with rfl | rfl
    · simp [compareZero] at goalFound
    · cases passed with
      | zero =>
          simp only [compareSucc, List.getElem?_cons_zero, Option.some.injEq, Goal.ask.injEq] at goalFound
          obtain ⟨-, rfl, rfl⟩ := goalFound
          simp only [bySize, InvImage, compareSucc, RootRewritesOnTheStep.inst_appTerm, nodes]
          omega
      | succ passed => simp [compareSucc] at goalFound
  moded := by
    intro index c found _
    rcases compare_found found with rfl | rfl
    · exact moded_of_check (by decide)
    · exact moded_of_check (by decide)
  valued := by
    intro index c found _ condition member
    rcases compare_found found with rfl | rfl
    · simp [compareZero] at member
    · simp [compareSucc] at member

/-- **The comparison has finite tables at every term.** -/
theorem compare_finiteTables (R : Relations) (x : Expr) : FiniteTables R compare [0] [] x :=
  finiteTables_of_descent (compare_descent R) x

/-- `x ⇝ y if x ⇝ y`: a clause that asks its own call. -/
def loopClause : Clause := { relation := 0, input := .var 0, output := .var 1, body := [.ask 0 (.var 0) (.var 1)] }

/-- A program of the one clause that asks its own call. -/
def loop : List Clause := [loopClause]

theorem loop_found {index : ℕ} {c : Clause} (found : loop[index]? = some c) : c = loopClause := by
  have member := List.mem_of_getElem? found
  simpa [loop] using member

/-- The clause that asks its own call derives nothing. -/
theorem loop_derivesAt {R : Relations} : ∀ (depth : ℕ) {relation : ℕ} {x y : Expr},
    ¬ DerivesAt R loop depth relation x y
  | 0, _, _, _, derived => derived
  | depth + 1, _, _, _, derived => by
      obtain ⟨c, member, -, θ, -, -, goals⟩ := derived
      have isLoop : c = loopClause := by simpa [loop] using member
      subst isLoop
      exact loop_derivesAt depth (goals _ List.mem_cons_self)

/-- The calls from a term of the clause that asks its own call: the one call at the term. -/
theorem loop_called {R : Relations} {x : Expr} {relation : ℕ} {v : Expr}
    (called : Called R loop [0] [] x relation v) : relation = 0 ∧ v = x := by
  induction called with
  | seed inSeeds => exact ⟨List.mem_singleton.mp inSeeds, rfl⟩
  | hosted inTop => exact absurd inTop List.not_mem_nil
  | @called index c passed relation input output θ found _ goalFound _ ih =>
      have isLoop := loop_found found
      subst isLoop
      cases passed with
      | zero =>
          simp only [loopClause, List.getElem?_cons_zero, Option.some.injEq, Goal.ask.injEq] at goalFound
          obtain ⟨rfl, rfl, rfl⟩ := goalFound
          exact ih
      | succ passed => simp [loopClause] at goalFound

/-- **Descent is sufficient, not necessary: the clause that asks its own call has finite tables at every term.** -/
theorem loop_finiteTables (R : Relations) (x : Expr) : FiniteTables R loop [0] [] x := by
  refine ⟨(Set.finite_singleton ((0 : ℕ), x)).subset fun call called => ?_, fun index c found => ?_⟩
  · obtain ⟨same, atTerm⟩ := loop_called called
    exact Prod.ext same atTerm
  · have isLoop := loop_found found
    subst isLoop
    have rootedAt : ∀ θ : ℕ → Expr, Rooted R loop [0] [] x index loopClause θ → θ 0 = x := by
      rintro θ (⟨inTop, -⟩ | called)
      · exact absurd inTop List.not_mem_nil
      · exact (loop_called called).2
    refine ⟨fun passed within => ?_, ?_⟩
    · cases passed with
      | zero =>
          refine (Set.finite_singleton (inst (fun _ => x) (valuesTerm (boundAt loopClause 0)))).subset ?_
          rintro _ ⟨θ, rooted, -, rfl⟩
          have atZero := rootedAt θ rooted
          show inst θ (valuesTerm (boundAt loopClause 0)) = inst (fun _ => x) (valuesTerm (boundAt loopClause 0))
          simp [boundAt, loopClause, valuesTerm, atZero]
      | succ passed =>
          refine Set.finite_empty.subset ?_
          rintro _ ⟨θ, -, goals, -⟩
          obtain ⟨depth, derived⟩ := goals (Goal.ask 0 (.var 0) (.var 1)) (by simp [loopClause])
          exact loop_derivesAt depth derived
    · refine Set.finite_empty.subset ?_
      rintro _ ⟨θ, -, goals, -⟩
      obtain ⟨depth, derived⟩ := goals (Goal.ask 0 (.var 0) (.var 1)) (by simp [loopClause])
      exact loop_derivesAt depth derived

/-- **No well-founded order makes the clause that asks its own call descend**, with nothing settled. -/
theorem loop_no_descent (R : Relations) {settled : ℕ → Prop} (nothing : ∀ relation, ¬ settled relation) :
    ¬ ∃ (lt : ℕ × Expr → ℕ × Expr → Prop) (within : ℕ → Prop), CallsDescend R loop [0] [] lt within settled := by
  rintro ⟨lt, within, descent⟩
  have inside : within 0 := (descent.seeds 0 List.mem_cons_self).resolve_right (nothing 0)
  have lower := descent.descends 0 loopClause rfl inside (fun _ => .sym 0) 0 0
    (.var 0) (.var 1) rfl inside (fun _ inLater => absurd inLater (by simp))
  exact not_lt_self descent.wf _ lower

/-- **Growing calls admit no descent**, whatever is settled: the tables of `x ⇝ y if s(x) ⇝ y` are infinite. -/
theorem grow_no_descent (R : Relations) :
    ¬ ∃ (lt : ℕ × Expr → ℕ × Expr → Prop) (within settled : ℕ → Prop), CallsDescend R grow [] [0] lt within settled := by
  rintro ⟨lt, within, settled, descent⟩
  exact grow_not_finiteTables R (finiteTables_of_descent descent _)

end Controls

#print axioms finiteTables_of_descent
#print axioms call_finite
#print axioms Controls.compare_finiteTables
#print axioms Controls.loop_finiteTables
#print axioms Controls.loop_no_descent
#print axioms Controls.grow_no_descent

end Mettapedia.GSLT.Compilation.Hosting.Premises.Descent
