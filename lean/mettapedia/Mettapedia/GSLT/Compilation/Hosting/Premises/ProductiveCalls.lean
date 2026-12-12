module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.ClauseCalls
public import Mettapedia.GSLT.Compilation.Hosting.Premises.ComputedTables

/-!
# Calls with bindings obtained from returns

A clause enters with the bindings matched against its input. A premise
computes its request from those bindings and matches each private reply
before continuing. Computed conditions use the same return convention.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.ProductiveCalls

open Mettapedia.GSLT.Compilation.Uniform.DemandTransformation
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax
open RuleSyntax.ComputedConditions (Relations)
open RuleSyntax.Machines (unknowns)
open RuleSyntax.Presentation.Schematic (Tm inst head tail)
open CallReturn ComputedTables

inductive Request where
  | judgment (relation : Nat) (input : Expr)
  | condition (relation : Nat) (inputs : List Expr)

abbrev Choice := Sum (Nat × Values) Expr
abbrev Code := Body Request Expr ClauseCalls.Test

def ready (values : Values) (needed : List Nat) : Bool :=
  needed.all fun x => (values.lookup x).isSome

def replyPattern : Goal → Tm
  | .ask _ _ output => output
  | .query condition => condition.value

def request (read : Tm → Expr) : Goal → Request
  | .ask relation input _ => .judgment relation (read input)
  | .query condition => .condition condition.name (condition.arguments.map read)

def body (output : Tm) (values : Values) : List Goal → Code
  | [] => if ready values (unknowns output) then .yield (valueOf values output) else .refuse
  | g :: rest =>
      if ready values (goalInputs g) then
        .invoke (request (valueOf values) g) fun returned =>
          match matchValue (replyPattern g) returned values with
          | none => .refuse
          | some more => body output more rest
      else .refuse

def calls (R : Relations) (clauses : List Clause) : Program Request Expr ClauseCalls.Test Choice where
  entry q choice next := match q, choice with
    | .judgment relation input, .inl (index, values) =>
        ∃ c, clauses[index]? = some c ∧ c.relation = relation ∧
          matchValue c.input input [] = some values ∧ next = body c.output values c.body
    | .condition relation inputs, .inr result =>
        next = .check (relation, inputs, result) (.yield result)
    | _, _ => False
  holds t := R t.1 t.2.1 t.2.2

private theorem match_sound : ∀ (t : Tm) (e : Expr) {values more : Values},
    matchValue t e values = some more → ∀ {θ : Nat → Expr},
      Has θ more → Has θ values ∧ inst θ t = e
  | .var x, e, values, more, matched, θ, has => by
      cases known : values.lookup x with
      | none =>
        simp only [matchValue, known, Option.some.injEq] at matched
        subst more
        refine ⟨?_, by simpa using has x e (by simp)⟩
        intro y v found
        by_cases same : y = x
        · subst y
          rw [known] at found
          contradiction
        · exact has y v (by rw [List.lookup_cons, show (y == x) = false from by simpa using same]; exact found)
      | some v =>
        by_cases same : v = e
        · subst v
          simp only [matchValue, known, ite_true, Option.some.injEq] at matched
          subst more
          exact ⟨has, by simpa using has x e known⟩
        · simp [matchValue, known, same] at matched
  | .const (.sym k), e, values, more, matched, θ, has => by
      cases e <;> simp [matchValue] at matched
      obtain ⟨rfl, rfl⟩ := matched
      exact ⟨has, rfl⟩
  | .const (.name k), e, values, more, matched, θ, has => by
      cases e <;> simp [matchValue] at matched
      obtain ⟨rfl, rfl⟩ := matched
      exact ⟨has, rfl⟩
  | .app .app ts, e, values, more, matched, θ, has => by
      cases e with
      | app f a =>
        obtain ⟨middle, first, second⟩ := Option.bind_eq_some_iff.mp matched
        obtain ⟨hasMiddle, arg⟩ := match_sound (ts tail) a second has
        obtain ⟨hasValues, fn⟩ := match_sound (ts head) f first hasMiddle
        exact ⟨hasValues, by simp [inst, fn, arg]⟩
      | _ => simp [matchValue] at matched
  | .app .code ts, e, values, more, matched, θ, has => by
      cases e <;> simp only [matchValue, reduceCtorEq] at matched
      rename_i inner
      obtain ⟨hasValues, innerEq⟩ := match_sound (ts _) inner matched has
      exact ⟨hasValues, by simp [inst, innerEq]⟩

private theorem reads_agree {values : Values} {θ : Nat → Expr} (has : Has θ values)
    {g : Goal} (covers : ∀ x ∈ goalInputs g, (values.lookup x).isSome) :
    request (valueOf values) g = request (inst θ) g := by
  cases g with
  | ask relation input output =>
      simp only [request, valueOf_eq has covers]
  | query condition =>
      simp only [request, Request.condition.injEq, true_and]
      apply List.map_congr_left
      intro t inside
      exact valueOf_eq has fun x known => covers x (List.mem_flatMap.mpr ⟨t, inside, known⟩)

private def meaning (R : Relations) (A : Nat → Expr → Expr → Prop) :
    Request → Expr → Prop
  | .judgment r input, result => A r input result
  | .condition r inputs, result => R r inputs result

private theorem goal_of_return {R : Relations} {A : Nat → Expr → Expr → Prop}
    {θ : Nat → Expr} {g : Goal} :
    meaning R A (request (inst θ) g) (inst θ (replyPattern g)) = goalHolds R A θ g := by
  cases g <;> rfl

private theorem body_sound {R : Relations} {A : Nat → Expr → Expr → Prop}
    (output : Tm) (v : Expr) (goals : List Goal) (values : Values)
    (holds : (body output values goals).holdsIn (fun t => R t.1 t.2.1 t.2.2) (meaning R A) v) :
    ∃ θ : Nat → Expr, Has θ values ∧ inst θ output = v ∧ ∀ g ∈ goals, goalHolds R A θ g := by
  induction goals generalizing values with
  | nil =>
      by_cases good : ready values (unknowns output)
      · exact ⟨fun x => (values.lookup x).getD (.sym 0), fun x e found => by simp [found],
          by simpa [body, good, Body.holdsIn, valueOf] using holds, by simp⟩
      · simp [body, good, Body.holdsIn] at holds
  | cons g rest ih =>
      by_cases good : ready values (goalInputs g)
      · simp only [body, good, ite_true, Body.holdsIn] at holds
        obtain ⟨returned, answer, resumed⟩ := holds
        cases matched : matchValue (replyPattern g) returned values with
        | none => simp [matched, Body.holdsIn] at resumed
        | some more =>
          rw [matched] at resumed
          obtain ⟨θ, hasMore, result, goals⟩ := ih more resumed
          obtain ⟨has, value⟩ := match_sound (replyPattern g) returned matched hasMore
          have covers := List.all_eq_true.mp good
          rw [reads_agree has covers, ← value, goal_of_return] at answer
          exact ⟨θ, has, result, by simpa only [List.forall_mem_cons] using And.intro answer goals⟩
      · simp [body, good, Body.holdsIn] at holds

variable {R : Relations} {clauses : List Clause}

private theorem entered_sound {q : Request} {choice : Choice} {next : Code} {v : Expr}
    (entry : (calls R clauses).entry q choice next)
    (valid : next.holdsIn (calls R clauses).holds (meaning R (Derives R clauses)) v) :
    meaning R (Derives R clauses) q v := by
  cases q with
  | judgment relation input =>
      cases choice with
      | inr _ => exact entry.elim
      | inl pair =>
        obtain ⟨index, values⟩ := pair
        obtain ⟨c, found, rfl, matched, rfl⟩ := entry
        obtain ⟨θ, has, result, goals⟩ := body_sound c.output v c.body values valid
        obtain ⟨_, inputEq⟩ := match_sound c.input input matched has
        cases inputEq
        cases result
        exact derives_of_clause (List.mem_of_getElem? found) θ goals
  | condition relation inputs =>
      cases choice with
      | inl _ => exact entry.elim
      | inr returned =>
        change next = .check (relation, inputs, returned) (.yield returned) at entry
        subst next
        obtain ⟨proved, rfl⟩ := valid
        exact proved

private theorem goal_uses_reply (g : Goal) :
    goalUnknowns g = goalInputs g ++ unknowns (replyPattern g) := by
  cases g <;> rfl

private theorem eval_body {A : Nat → Expr → Expr → Prop}
    (receive : ∀ q w, meaning R A q w → ∃ trace, Evaluation (calls R clauses) (.call q) w trace)
    (output : Tm) {θ : Nat → Expr} :
    ∀ (goals : List Goal) (values : Values) {bound : List Nat},
      InputsBound bound goals → Has θ values → (∀ x ∈ bound, (values.lookup x).isSome) →
      (∀ x ∈ unknowns output, x ∈ bound ++ goals.flatMap goalUnknowns) →
      (∀ g ∈ goals, goalHolds R A θ g) →
      ∃ trace, Evaluation (calls R clauses) (.run (body output values goals)) (inst θ output) trace := by
  intro goals
  induction goals with
  | nil =>
      intro values bound _ has covers outputBound _
      have known : ∀ x ∈ unknowns output, (values.lookup x).isSome :=
        fun x inside => covers x (by simpa using outputBound x inside)
      simp only [body, show ready values (unknowns output) = true from List.all_eq_true.mpr known,
        ite_true, valueOf_eq has known]
      exact ⟨_, .yield _⟩
  | cons g rest ih =>
      intro values bound inputs has covers outputBound premises
      cases inputs with
      | cons first later =>
        have known : ∀ x ∈ goalInputs g, (values.lookup x).isSome :=
          fun x inside => covers x (first x inside)
        have atGoal := premises g List.mem_cons_self
        rw [← goal_of_return] at atGoal
        obtain ⟨_, eval⟩ := receive _ _ atGoal
        obtain ⟨more, matched, hasMore, replies, keeps⟩ := matchValue_inst (replyPattern g) has
        have nextCovers : ∀ x ∈ bound ++ goalUnknowns g, (more.lookup x).isSome := by
          intro x inside
          rcases List.mem_append.mp inside with before | here
          · exact keeps x (covers x before)
          · rw [goal_uses_reply] at here
            exact (List.mem_append.mp here).elim (fun h => keeps x (known x h)) (replies x)
        obtain ⟨_, remaining⟩ := ih more later hasMore nextCovers
          (fun x inside => by simpa [List.flatMap_cons, List.append_assoc] using outputBound x inside)
          (fun q here => premises q (List.mem_cons_of_mem _ here))
        simp only [body, show ready values (goalInputs g) = true from List.all_eq_true.mpr known,
          ite_true, reads_agree has known]
        exact ⟨_, .invoke eval (by simpa only [matched] using remaining)⟩

private theorem complete_at {depth relation : Nat} {input output : Expr}
    (moded : ∀ c ∈ clauses, Moded c)
    (derived : DerivesAt R clauses depth relation input output) :
    ∃ trace, Evaluation (calls R clauses) (.call (.judgment relation input)) output trace := by
  induction depth generalizing relation input output with
  | zero => exact derived.elim
  | succ depth ih =>
      obtain ⟨c, member, rfl, θ, rfl, rfl, premises⟩ := derived
      obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp member
      have enterWith : Has θ [] := fun _ _ absent => by simp at absent
      obtain ⟨values, matched, has, covers, _⟩ := matchValue_inst c.input enterWith
      have mode := moded c member
      have inputs : InputsBound (unknowns c.input) c.body :=
        inputsBound_iff.mpr fun passed g here x needed => by
          simpa [boundAt] using mode.1 passed g here x needed
      have receive : ∀ q v, meaning R (DerivesAt R clauses depth) q v →
          ∃ trace, Evaluation (calls R clauses) (.call q) v trace := by
        intro q v holds
        cases q with
        | judgment relation input => exact ih holds
        | condition relation args =>
            have entry : (calls R clauses).entry (.condition relation args) (.inr v)
                (.check (relation, args, v) (.yield v)) := rfl
            exact ⟨_, .enter entry (.check holds (.yield v))⟩
      obtain ⟨_, run⟩ := eval_body receive c.output c.body values inputs has covers
        (fun x inside => by simpa [boundAt] using mode.2 x inside) premises
      have entry : (calls R clauses).entry (.judgment c.relation (inst θ c.input))
          (.inl (index, values)) (body c.output values c.body) :=
        ⟨c, found, rfl, matched, rfl⟩
      exact ⟨_, .enter entry run⟩

/-- Every reply in a completed run has a matching push and pop in premise order. -/
def Returns (R : Relations) (clauses : List Clause) (relation : Nat) (input output : Expr) : Prop :=
  ∃ trace, Walk (calls R clauses) ⟨.call (.judgment relation input), []⟩ trace ⟨.returned output, []⟩

theorem returns_iff_derives (moded : ∀ c ∈ clauses, Moded c) {r : Nat} {x y : Expr} :
    Returns R clauses r x y ↔ Derives R clauses r x y := by
  constructor
  · rintro ⟨_, walk⟩
    exact ((walk_iff _).mp walk).sound _ (fun _ _ _ _ => entered_sound)
  · rintro ⟨_, derivation⟩
    obtain ⟨trace, eval⟩ := complete_at moded derivation
    exact ⟨trace, eval.walk _ []⟩

theorem returns_iff_grounded_calls (moded : ∀ c ∈ clauses, Moded c) {r : Nat} {x y : Expr} :
    Returns R clauses r x y ↔ ClauseCalls.Returns R clauses r x y :=
  (returns_iff_derives moded).trans ClauseCalls.returns_iff_derives.symm

theorem returns_iff_table_answer (moded : ∀ c ∈ clauses, Moded c)
    {seeded top : List Nat} {root x y : Expr} {r : Nat}
    (called : Tabling.Called R clauses seeded top root r x) :
    Returns R clauses r x y ↔ answer r x y ∈ Tabling.tables R clauses seeded top root :=
  (returns_iff_grounded_calls moded).trans (ClauseCalls.returns_iff_table_answer called)

theorem returns_iff_demand_answer (moded : ∀ c ∈ clauses, Moded c) {bag : Multiset Expr}
    {r : Nat} {x y : Expr} (sound : ∀ a ∈ bag, RowSound R clauses a)
    (demanded : demand r x ∈ bag) :
    Returns R clauses r x y ↔
      answer r x y ∈ SetStoreClosure.closure
        (DemandSaturation.consequence R (demandRules clauses)) bag.toFinset :=
  (returns_iff_grounded_calls moded).trans (ClauseCalls.returns_iff_demand_answer sound demanded)

example : body (.var 0) [] [] = .refuse := rfl

example : body (.var 0) [(0, .sym 5)] [] = .yield (.sym 5) := rfl

example :
    body (.var 1) [(0, .sym 5)] [.ask 1 (.var 0) (.var 1), .ask 2 (.var 1) (.var 1)] =
      .invoke (.judgment 1 (.sym 5)) (fun returned =>
        .invoke (.judgment 2 returned) (fun compared =>
          match matchValue (.var 1) compared [(1, returned), (0, .sym 5)] with
          | none => .refuse
          | some values => body (.var 1) values [])) := rfl

example : body (.var 1) [] [.ask 1 (.var 0) (.var 1)] = .refuse := rfl

#print axioms returns_iff_grounded_calls
#print axioms returns_iff_table_answer
#print axioms returns_iff_demand_answer

end Mettapedia.GSLT.Compilation.Hosting.Premises.ProductiveCalls
