module

public import Mettapedia.GSLT.Compilation.Uniform.DemandTransformation
public import Mettapedia.GSLT.Compilation.Hosting.Measures

/-!
# Rewrites with premises: each clause of a move by its own route

The demand route (`DemandTransformation.runRules`) asks every move of a run as a question. A seed makes the demand of
a move relation at the current term, the clause rules answer it, and a commit replaces the current term by an answer.
So even a clause that asks no question costs a demand, an entry, an exit, an answer and a commit, and the seed fires at
every term, a normal form included.

A run can instead host each clause of a move relation at the current term itself (`hostedRules`):

* **a clause that asks no question** (`conditionsOf`) fires once (`directRule`): it takes the current term at the
  clause's input and makes the current term at its output, under the clause's conditions;
* **a clause that asks questions** starts an instance at the current term (`startRule`: it reads the current term and
  makes the instance that has passed no goal), the clause rules pass its goals and ask its questions by demand, and
  the instance finishes at the current term (`finishRule`: it takes the current term, reads the instance that has
  passed every goal and makes the current term at the clause's output). The demand transformation is used for the
  questions only.

`composedRules program seeded top` seeds the relations `seeded` as the demand route does and hosts the clauses at the
indices `top` at the current term. The demand route is the case with no hosted clause (`composedRules_nil`). When the
hosted clauses cover the derivations of every move relation that is not seeded (`Covers`), every firing keeps the run at
its term or makes one move (`readStep`), and every move is a run of firings (`forward`), on bags
(`bagCorrespondence`) and on the step of the program at one frame (`stepCorrespondence`). Sharper: a firing that keeps
the current atom keeps the run at its term (`readStep_keeps`), a firing that takes it moves the run
(`readStep_takes`), and every move is firings that take nothing followed by one firing that takes the current term
(`forward_takes_last`).

**Measures.**
* A move by a clause that asks nothing is one firing, from the image of a term to the image of its successor
  (`direct_moves`).
* Without seeds, only a hosted clause whose input matches the term fires at its image (`image_fired`), so the run stops
  at a term that no hosted clause matches (`image_quiet`). The seed of the demand route fires at every image.
* When every hosted clause asks nothing and nothing is seeded, the run is a strict weak correspondence at images
  (`directWeak`, `directWeak_strict`). So the two ends of the composition are structural hosting, where no move asks a
  question, and the demand route, where every move is asked.

Controls (`Controls`), on the program `a ⇝ b`, `f(x) ⇝ f(y) if x ⇝ y`:
* the first rule is one firing (`ab_one_firing`);
* the second is reached by a start, the questions and a finish (`under_reached`), and is not one firing
  (`under_not_one_firing`);
* the image of the normal form `b` is quiet, while the seed of the demand route fires there (`normal_form`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.PerRule

open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting
  (WeakCorrespondence)
open NamesOnTheStep (Expr)
open RuleSyntax
open RuleSyntax.Presentation.Schematic
open RuleSyntax.Machines
open RuleSyntax.ComputedConditions (RuleWithCondition Condition Relations RelationStep relationEvaluation relationGraph
  programSystem specialized rows relationCorrespondence)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open Mettapedia.GSLT.Compilation.Uniform
open RootRewritesOnTheStep (symTerm appTerm unknowns_appTerm unknowns_symTerm)
open Mettapedia.GSLT.Compilation.Uniform.DemandTransformation

variable {R : Relations} {program : List Clause}

/-! ## Clauses that ask nothing -/

/-- **The conditions of goals that ask no question**, in order; none when some goal asks one. -/
def conditionsOf : List Goal → Option (List (Condition ℕ Tm))
  | [] => some []
  | .query condition :: goals => (conditionsOf goals).map (condition :: ·)
  | .ask _ _ _ :: _ => none

theorem conditionsOf_eq_some : ∀ {goals : List Goal} {conditions : List (Condition ℕ Tm)},
    conditionsOf goals = some conditions → goals = conditions.map .query
  | [], conditions, found => by
      simp only [conditionsOf, Option.some.injEq] at found
      subst found
      rfl
  | .query condition :: goals, conditions, found => by
      simp only [conditionsOf, Option.map_eq_some_iff] at found
      obtain ⟨rest, restFound, rfl⟩ := found
      rw [conditionsOf_eq_some restFound, List.map_cons]
  | .ask _ _ _ :: _, _, found => by simp [conditionsOf] at found

theorem conditionsOf_map : ∀ conditions : List (Condition ℕ Tm), conditionsOf (conditions.map .query) = some conditions
  | [] => rfl
  | condition :: conditions => by simp [conditionsOf, conditionsOf_map conditions]

/-- **Goals that are conditions hold where the conditions hold.** -/
theorem goals_iff_conditions {derived : ℕ → Expr → Expr → Prop} {θ : ℕ → Expr}
    {conditions : List (Condition ℕ Tm)} :
    (∀ g ∈ conditions.map Goal.query, goalHolds R derived θ g) ↔
      ∀ k ∈ conditions, R k.name (k.arguments.map (inst θ)) (inst θ k.value) := by
  simp [goalHolds]

theorem conditions_hold {c : Clause} {conditions : List (Condition ℕ Tm)} (asks : conditionsOf c.body = some conditions)
    {derived : ℕ → Expr → Expr → Prop} {θ : ℕ → Expr} (goals : ∀ g ∈ c.body, goalHolds R derived θ g) :
    ∀ k ∈ conditions, R k.name (k.arguments.map (inst θ)) (inst θ k.value) := by
  rw [conditionsOf_eq_some asks] at goals
  exact goals_iff_conditions.mp goals

theorem goals_hold {c : Clause} {conditions : List (Condition ℕ Tm)} (asks : conditionsOf c.body = some conditions)
    {derived : ℕ → Expr → Expr → Prop} {θ : ℕ → Expr}
    (holds : ∀ k ∈ conditions, R k.name (k.arguments.map (inst θ)) (inst θ k.value)) :
    ∀ g ∈ c.body, goalHolds R derived θ g := by
  rw [conditionsOf_eq_some asks]
  exact goals_iff_conditions.mpr holds

/-- **What a moded clause that asks nothing binds**: every unknown bound after its goals is an unknown of its input or of
the value of one of its conditions. -/
theorem bound_of_conditions {c : Clause} {conditions : List (Condition ℕ Tm)} (moded : Moded c)
    (asks : conditionsOf c.body = some conditions) :
    ∀ passed, ∀ x ∈ boundAt c passed, x ∈ unknowns c.input ∨ ∃ k ∈ conditions, x ∈ unknowns k.value := by
  have bodyIs := conditionsOf_eq_some asks
  intro passed
  induction passed with
  | zero =>
      intro x inside
      simp only [boundAt, List.take_zero, List.flatMap_nil, List.append_nil] at inside
      exact .inl inside
  | succ passed ih =>
      intro x inside
      cases goalFound : c.body[passed]? with
      | none =>
          have long : c.body.length ≤ passed := List.getElem?_eq_none_iff.mp goalFound
          have same : boundAt c (passed + 1) = boundAt c passed := by
            simp only [boundAt, List.take_of_length_le long, List.take_of_length_le (Nat.le_succ_of_le long)]
          rw [same] at inside
          exact ih x inside
      | some g =>
          rw [boundAt_succ goalFound] at inside
          rcases List.mem_append.mp inside with before | inGoal
          · exact ih x before
          · have gIn : g ∈ c.body := List.mem_of_getElem? goalFound
            rw [bodyIs] at gIn
            obtain ⟨k, inConditions, rfl⟩ := List.mem_map.mp gIn
            simp only [goalUnknowns, List.mem_append] at inGoal
            rcases inGoal with inArguments | inValue
            · exact ih x (moded.1 passed _ goalFound x (by simpa [goalInputs] using inArguments))
            · exact .inr ⟨k, inConditions, inValue⟩

/-! ## The rules of a clause hosted at the current term -/

/-- **The firing of a clause that asks nothing**: take the current term at the clause's input and make the current
term at its output, under the clause's conditions. -/
def directRule (c : Clause) (conditions : List (Condition ℕ Tm)) : RuleWithCondition ℕ Tm :=
  { rule := ⟨PUnit.unit, ⟨[currentRow c.input], [], [], [], [currentRow c.output]⟩, []⟩, conditions }

/-- **Start an instance of a clause at the current term**: read the current term at the clause's input and make the
instance of the clause that has passed no goal. -/
def startRule (index : ℕ) (c : Clause) : RuleWithCondition ℕ Tm :=
  readRule [currentRow c.input] [supplementaryRow index 0 (valuesTerm (boundAt c 0))] []

/-- **Finish an instance of a clause at the current term**: take the current term at the clause's input, read the
instance that has passed every goal, and make the current term at the clause's output. -/
def finishRule (index : ℕ) (c : Clause) : RuleWithCondition ℕ Tm :=
  { rule := ⟨PUnit.unit, ⟨[currentRow c.input],
      [supplementaryRow index c.body.length (valuesTerm (boundAt c c.body.length))], [], [],
      [currentRow c.output]⟩, []⟩,
    conditions := [] }

/-- **The rules of a clause hosted at the current term**: one firing if it asks no question; otherwise a start and a
finish, its goals passed by the clause rules. -/
def topRules (index : ℕ) (c : Clause) : List (RuleWithCondition ℕ Tm) :=
  match conditionsOf c.body with
  | some conditions => [directRule c conditions]
  | none => [startRule index c, finishRule index c]

/-- The rules of the clauses at the indices `top`, hosted at the current term. -/
def hostedRules (program : List Clause) (top : List ℕ) : List (RuleWithCondition ℕ Tm) :=
  top.flatMap fun index => (program[index]?.map (topRules index)).getD []

variable (program) in
/-- **The rules of a composed run**: the clauses at the indices `top` hosted at the current term, and the run of the
demand transformation that seeds the relations `seeded`. -/
def composedRules (seeded top : List ℕ) : List (RuleWithCondition ℕ Tm) :=
  hostedRules program top ++ runRules program seeded

/-- **The demand route is the case with no hosted clause.** -/
theorem composedRules_nil (seeded : List ℕ) : composedRules program seeded [] = runRules program seeded := by
  simp [composedRules, hostedRules]

theorem mem_hostedRules {top : List ℕ} {ρ : RuleWithCondition ℕ Tm} (inside : ρ ∈ hostedRules program top) :
    ∃ index ∈ top, ∃ c, program[index]? = some c ∧ ρ ∈ topRules index c := by
  simp only [hostedRules, List.mem_flatMap] at inside
  obtain ⟨index, inTop, inRules⟩ := inside
  cases found : program[index]? with
  | none =>
      rw [found] at inRules
      exact absurd inRules List.not_mem_nil
  | some c =>
      rw [found, Option.map_some, Option.getD_some] at inRules
      exact ⟨index, inTop, c, found, inRules⟩

theorem hosted_mem {seeded top : List ℕ} {index : ℕ} (inTop : index ∈ top) {c : Clause}
    (found : program[index]? = some c) {ρ : RuleWithCondition ℕ Tm} (inside : ρ ∈ topRules index c) :
    ρ ∈ composedRules program seeded top := by
  refine List.mem_append_left _ ?_
  simp only [hostedRules, List.mem_flatMap]
  exact ⟨index, inTop, by rw [found, Option.map_some, Option.getD_some]; exact inside⟩

theorem run_mem {seeded top : List ℕ} {ρ : RuleWithCondition ℕ Tm} (inside : ρ ∈ runRules program seeded) :
    ρ ∈ composedRules program seeded top :=
  List.mem_append_right _ inside

theorem direct_mem {seeded top : List ℕ} {index : ℕ} (inTop : index ∈ top) {c : Clause}
    (found : program[index]? = some c) {conditions : List (Condition ℕ Tm)}
    (asks : conditionsOf c.body = some conditions) : directRule c conditions ∈ composedRules program seeded top :=
  hosted_mem inTop found (by simp [topRules, asks])

theorem start_mem {seeded top : List ℕ} {index : ℕ} (inTop : index ∈ top) {c : Clause}
    (found : program[index]? = some c) (asks : conditionsOf c.body = none) :
    startRule index c ∈ composedRules program seeded top :=
  hosted_mem inTop found (by simp [topRules, asks])

theorem finish_mem {seeded top : List ℕ} {index : ℕ} (inTop : index ∈ top) {c : Clause}
    (found : program[index]? = some c) (asks : conditionsOf c.body = none) :
    finishRule index c ∈ composedRules program seeded top :=
  hosted_mem inTop found (by simp [topRules, asks])

/-! ## Firings of the hosted rules -/

theorem directRule_fired {c : Clause} {conditions : List (Condition ℕ Tm)} {bag after : Multiset Expr}
    (fired : RelationStep R (directRule c conditions) bag after) :
    ∃ (θ : ℕ → Expr) (rest : Multiset Expr), bag = current (inst θ c.input) ::ₘ rest ∧
      (∀ k ∈ conditions, R k.name (k.arguments.map (inst θ)) (inst θ k.value)) ∧
      after = current (inst θ c.output) ::ₘ rest := by
  obtain ⟨θ, rest, split, -, -, holds, rfl⟩ := fired
  exact ⟨θ, rest, by simpa [directRule] using split.symm, holds, by simp [directRule]⟩

theorem directRule_fires {c : Clause} {conditions : List (Condition ℕ Tm)} {θ : ℕ → Expr} {rest : Multiset Expr}
    (holds : ∀ k ∈ conditions, R k.name (k.arguments.map (inst θ)) (inst θ k.value)) :
    RelationStep R (directRule c conditions) (current (inst θ c.input) ::ₘ rest)
      (current (inst θ c.output) ::ₘ rest) :=
  ⟨θ, rest, by simp [directRule], by simp [directRule], by simp [directRule, equationsOf], holds,
    by simp [directRule]⟩

theorem finishRule_fired {index : ℕ} {c : Clause} {bag after : Multiset Expr}
    (fired : RelationStep R (finishRule index c) bag after) :
    ∃ (θ : ℕ → Expr) (rest : Multiset Expr), bag = current (inst θ c.input) ::ₘ rest ∧
      supplementary (Nat.pair index c.body.length) (inst θ (valuesTerm (boundAt c c.body.length))) ∈ rest ∧
      after = current (inst θ c.output) ::ₘ rest := by
  obtain ⟨θ, rest, split, reads, -, -, rfl⟩ := fired
  exact ⟨θ, rest, by simpa [finishRule] using split.symm, by simpa [finishRule] using reads,
    by simp [finishRule]⟩

theorem finishRule_fires {index : ℕ} {c : Clause} {θ : ℕ → Expr} {rest : Multiset Expr}
    (finished : supplementary (Nat.pair index c.body.length) (inst θ (valuesTerm (boundAt c c.body.length))) ∈
      rest) :
    RelationStep R (finishRule index c) (current (inst θ c.input) ::ₘ rest) (current (inst θ c.output) ::ₘ rest) :=
  ⟨θ, rest, by simp [finishRule], by simpa [finishRule] using finished, by simp [finishRule, equationsOf],
    by simp [finishRule], by simp [finishRule]⟩

/-! ## Runs at a row -/

/-- The image of a term is at its row. -/
theorem atRow_single (x : Expr) : AtRow R program x ({current x} : Multiset Expr) :=
  ⟨0, rfl, fun _ inside => absurd inside (Multiset.notMem_zero _), fun row inside => by
    rw [Multiset.mem_singleton.mp inside]
    exact rowSound_current _⟩

/-- At a row, the current term a firing takes is the row's term, and the rest of the store is quiet and sound. -/
theorem atRow_taken {x z : Expr} {bag rest : Multiset Expr} (at_ : AtRow R program x bag)
    (split : bag = current z ::ₘ rest) :
    z = x ∧ (∀ row ∈ rest, ∀ y, row ≠ current y) ∧ ∀ row ∈ rest, RowSound R program row := by
  obtain ⟨rest₀, bagIs, restQuiet, sound⟩ := at_
  have zIn : current z ∈ bag := by
    rw [split]
    exact Multiset.mem_cons_self _ _
  rw [bagIs] at zIn
  rcases Multiset.mem_cons.mp zIn with same | inRest
  · have zx : z = x := current_inj.mp same
    subst zx
    have restIs : rest = rest₀ := (Multiset.cons_inj_right _).mp (split.symm.trans bagIs)
    subst restIs
    exact ⟨rfl, restQuiet, fun row inside => sound row (by rw [bagIs]; exact Multiset.mem_cons_of_mem inside)⟩
  · exact absurd rfl (restQuiet _ inRest z)

theorem atRow_cons {y : Expr} {rest : Multiset Expr} (quiet : ∀ row ∈ rest, ∀ z, row ≠ current z)
    (sound : ∀ row ∈ rest, RowSound R program row) : AtRow R program y (current y ::ₘ rest) :=
  ⟨rest, rfl, quiet, fun row inside => by
    rcases Multiset.mem_cons.mp inside with rfl | inRest
    · exact rowSound_current _
    · exact sound row inRest⟩

theorem atRow_add {x : Expr} {bag added : Multiset Expr} (at_ : AtRow R program x bag)
    (addedSound : ∀ row ∈ added, RowSound R program row ∧ ∀ y, row ≠ current y) :
    AtRow R program x (added + bag) := by
  obtain ⟨rest, rfl, restQuiet, sound⟩ := at_
  refine ⟨added + rest, by rw [Multiset.add_cons], fun row inside y => ?_, fun row inside => ?_⟩
  · rcases Multiset.mem_add.mp inside with inAdded | inRest
    · exact (addedSound row inAdded).2 y
    · exact restQuiet row inRest y
  · rcases Multiset.mem_add.mp inside with inAdded | inBag
    · exact (addedSound row inAdded).1
    · exact sound row inBag

theorem moves_mono {moves moves' : List ℕ} (sub : ∀ relation ∈ moves, relation ∈ moves') {x y : Expr}
    (moved : Moves R program moves x y) : Moves R program moves' x y := by
  obtain ⟨relation, inMoves, derived⟩ := moved
  exact ⟨relation, sub relation inMoves, derived⟩

/-- The instance a start makes has passed no goal: it states what it says, and it is no current row. -/
theorem started_sound {index : ℕ} {c : Clause} (found : program[index]? = some c) (θ : ℕ → Expr) :
    RowSound R program (supplementary (Nat.pair index 0) (inst θ (valuesTerm (boundAt c 0)))) ∧
      ∀ y, supplementary (Nat.pair index 0) (inst θ (valuesTerm (boundAt c 0))) ≠ current y :=
  ⟨rowSound_supplementary ⟨index, 0, c, rfl, found, Nat.zero_le _, θ, rfl, by simp⟩,
    fun _ => supplementary_ne_current _ _ _⟩

/-! ## Covering the moves -/

variable (R program) in
/-- **The hosted clauses cover the moves**: each seeded relation is a move relation, each hosted clause is a clause of a
move relation, and every derivation along a move relation that is not seeded is an instance of a hosted clause whose
goals hold. -/
structure Covers (moves seeded top : List ℕ) : Prop where
  seededMoves : ∀ relation ∈ seeded, relation ∈ moves
  topMoves : ∀ index ∈ top, ∀ c, program[index]? = some c → c.relation ∈ moves
  complete : ∀ relation ∈ moves, relation ∈ seeded ∨ ∀ x y, Derives R program relation x y →
    ∃ index ∈ top, ∃ c, program[index]? = some c ∧ ∃ θ : ℕ → Expr, inst θ c.input = x ∧ inst θ c.output = y ∧
      ∀ g ∈ c.body, goalHolds R (Derives R program) θ g

/-- **Seeding every move relation covers the moves**, with no hosted clause: the demand route. -/
theorem covers_seeded (moves : List ℕ) : Covers R program moves moves [] :=
  ⟨fun _ inside => inside, fun _ inside => absurd inside List.not_mem_nil, fun _ inside => .inl inside⟩

/-- **Hosting every clause of the move relations covers the moves**, with no seed. -/
theorem covers_every {moves top : List ℕ}
    (every : ∀ index c, program[index]? = some c → c.relation ∈ moves → index ∈ top)
    (only : ∀ index ∈ top, ∀ c, program[index]? = some c → c.relation ∈ moves) : Covers R program moves [] top := by
  refine ⟨fun _ inside => absurd inside List.not_mem_nil, only, fun relation inMoves => .inr fun x y derived => ?_⟩
  obtain ⟨c, member, relationIs, θ, inputIs, outputIs, goals⟩ := derives_cases derived
  obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp member
  exact ⟨index, every index c found (relationIs ▸ inMoves), c, found, θ, inputIs, outputIs, goals⟩

/-! ## Every firing keeps the row or makes one move -/

/-- **Every firing from a run at a row keeps the run at the row, or moves it along one of the move relations.** -/
theorem readStep {moves seeded top : List ℕ} (covers : Covers R program moves seeded top) {x : Expr}
    {bag next : Multiset Expr} (at_ : AtRow R program x bag)
    (fired : ∃ ρ ∈ composedRules program seeded top, RelationStep R ρ bag next) :
    AtRow R program x next ∨ ∃ y, Moves R program moves x y ∧ AtRow R program y next := by
  obtain ⟨ρ, inRules, fired⟩ := fired
  rcases List.mem_append.mp inRules with hosted | inRun
  · obtain ⟨index, inTop, c, found, inTopRules⟩ := mem_hostedRules hosted
    have member : c ∈ program := List.mem_of_getElem? found
    have isMove : c.relation ∈ moves := covers.topMoves index inTop c found
    cases asks : conditionsOf c.body with
    | some conditions =>
        simp only [topRules, asks, List.mem_singleton] at inTopRules
        subst inTopRules
        obtain ⟨θ, rest, bagIs, holds, rfl⟩ := directRule_fired fired
        obtain ⟨rfl, quiet, sound⟩ := atRow_taken at_ bagIs
        exact .inr ⟨_, ⟨c.relation, isMove, derives_of_clause member θ (goals_hold asks holds)⟩,
          atRow_cons quiet sound⟩
    | none =>
        simp only [topRules, asks, List.mem_cons, List.not_mem_nil, or_false] at inTopRules
        rcases inTopRules with rfl | rfl
        · obtain ⟨θ, -, -, rfl⟩ := readRule_fired fired
          refine .inl (atRow_add at_ fun row inside => ?_)
          rw [added_single inside, inst_supplementaryRow]
          exact started_sound found θ
        · obtain ⟨θ, rest, bagIs, finished, rfl⟩ := finishRule_fired fired
          obtain ⟨rfl, quiet, sound⟩ := atRow_taken at_ bagIs
          obtain ⟨-, goals⟩ := supplementary_read sound found finished
          rw [List.take_length] at goals
          exact .inr ⟨_, ⟨c.relation, isMove, derives_of_clause member θ goals⟩, atRow_cons quiet sound⟩
  · rcases DemandTransformation.readStep at_ ⟨ρ, inRun, fired⟩ with same | ⟨y, moved, atNext⟩
    · exact .inl same
    · exact .inr ⟨y, moves_mono covers.seededMoves moved, atNext⟩

/-- **The term of a run is its one current atom.** -/
theorem eq_of_current_mem {y z : Expr} {bag : Multiset Expr} (at_ : AtRow R program y bag)
    (present : current z ∈ bag) : z = y := by
  obtain ⟨rest, rfl, quiet, -⟩ := at_
  rcases Multiset.mem_cons.mp present with same | inRest
  · exact current_inj.mp same
  · exact absurd rfl (quiet _ inRest z)

/-- **A firing that keeps the current atom keeps the run at its term.** -/
theorem readStep_keeps {moves seeded top : List ℕ} (covers : Covers R program moves seeded top) {x : Expr}
    {bag next : Multiset Expr} (at_ : AtRow R program x bag)
    (fired : ∃ ρ ∈ composedRules program seeded top, RelationStep R ρ bag next) (kept : current x ∈ next) :
    AtRow R program x next := by
  rcases readStep covers at_ fired with same | ⟨y, -, atNext⟩
  · exact same
  · obtain rfl := eq_of_current_mem atNext kept
    exact atNext

/-- **A firing that takes the current term moves the run** along one of the move relations: it is the one firing of a
clause that asks nothing, the finish of an instance, or the commit of an answer. -/
theorem readStep_takes {moves seeded top : List ℕ} (covers : Covers R program moves seeded top) {x : Expr}
    {bag next : Multiset Expr} (at_ : AtRow R program x bag) {ρ : RuleWithCondition ℕ Tm}
    (inRules : ρ ∈ composedRules program seeded top) (takes : ρ.rule.body.take ≠ [])
    (fired : RelationStep R ρ bag next) : ∃ y, Moves R program moves x y ∧ AtRow R program y next := by
  rcases List.mem_append.mp inRules with hosted | inRun
  · obtain ⟨index, inTop, c, found, inTopRules⟩ := mem_hostedRules hosted
    have member : c ∈ program := List.mem_of_getElem? found
    have isMove : c.relation ∈ moves := covers.topMoves index inTop c found
    cases asks : conditionsOf c.body with
    | some conditions =>
        simp only [topRules, asks, List.mem_singleton] at inTopRules
        subst inTopRules
        obtain ⟨θ, rest, bagIs, holds, rfl⟩ := directRule_fired fired
        obtain ⟨rfl, quiet, sound⟩ := atRow_taken at_ bagIs
        exact ⟨_, ⟨c.relation, isMove, derives_of_clause member θ (goals_hold asks holds)⟩, atRow_cons quiet sound⟩
    | none =>
        simp only [topRules, asks, List.mem_cons, List.not_mem_nil, or_false] at inTopRules
        rcases inTopRules with rfl | rfl
        · exact (takes rfl).elim
        · obtain ⟨θ, rest, bagIs, finished, rfl⟩ := finishRule_fired fired
          obtain ⟨rfl, quiet, sound⟩ := atRow_taken at_ bagIs
          obtain ⟨-, goals⟩ := supplementary_read sound found finished
          rw [List.take_length] at goals
          exact ⟨_, ⟨c.relation, isMove, derives_of_clause member θ goals⟩, atRow_cons quiet sound⟩
  · simp only [runRules, List.mem_append, List.mem_map] at inRun
    rcases inRun with (⟨relation, -, rfl⟩ | ⟨relation, isSeeded, rfl⟩) | inDemand
    · exact (takes rfl).elim
    · obtain ⟨θ, rest, bagIs, answered, rfl⟩ := commitRule_fired fired
      obtain ⟨rfl, quiet, sound⟩ := atRow_taken at_ bagIs
      exact ⟨θ 1, ⟨relation, covers.seededMoves relation isSeeded, (sound _ answered).1 relation (θ 0) (θ 1) rfl⟩,
        atRow_cons quiet sound⟩
    · obtain ⟨read, produce, conditions, rfl⟩ := demandRules_read inDemand
      exact (takes rfl).elim

/-! ## Every move is a run of firings -/

/-- **From an instance that passed no goal, the clause rules pass every goal that holds.** -/
theorem passes_reachable {index : ℕ} {c : Clause} (found : program[index]? = some c) {θ : ℕ → Expr}
    (goals : ∀ g ∈ c.body, goalHolds R (Derives R program) θ g) {bag : Multiset Expr}
    (started : supplementary (Nat.pair index 0) (inst θ (valuesTerm (boundAt c 0))) ∈ bag) :
    ∀ passed ≤ c.body.length, ∃ later : Multiset Expr, (bagSystem R (demandRules program)).MultiStep bag later ∧
      supplementary (Nat.pair index passed) (inst θ (valuesTerm (boundAt c passed))) ∈ later := by
  intro passed
  induction passed with
  | zero => exact fun _ => ⟨bag, .refl _, started⟩
  | succ passed inner =>
    intro within
    obtain ⟨later, steps, present⟩ := inner (by omega)
    obtain ⟨g, goalFound⟩ : ∃ g, c.body[passed]? = some g :=
      ⟨c.body[passed], List.getElem?_eq_getElem (by omega)⟩
    have held := goals g (List.mem_of_getElem? goalFound)
    cases g with
    | query condition =>
        have checked := fire (goalRules_mem found goalFound List.mem_cons_self) (readRule_fires (R := R)
          (θ := θ) (bag := later) (produce := [supplementaryRow index (passed + 1)
            (valuesTerm (boundAt c (passed + 1)))])
          (fun q inside => by rw [List.mem_singleton.mp inside, inst_supplementaryRow]; exact present)
          (fun c' inside => by rw [List.mem_singleton.mp inside]; exact held))
        exact ⟨_, multiStep_trans steps checked, by simp⟩
    | ask relation input output =>
        have held' : Derives R program relation (inst θ input) (inst θ output) := held
        obtain ⟨depth, heldAt⟩ := held'
        have asked := fire (goalRules_mem found goalFound List.mem_cons_self) (readRule_fires (R := R)
          (θ := θ) (bag := later) (produce := [demandRow relation input])
          (fun q inside => by rw [List.mem_singleton.mp inside, inst_supplementaryRow]; exact present)
          (fun _ inside => absurd inside List.not_mem_nil))
        have demanded : demand relation (inst θ input) ∈
            (([demandRow relation input].map (inst θ) : List Expr) : Multiset Expr) + later :=
          Multiset.mem_add.mpr (.inl (by simp))
        obtain ⟨answered, answering, answerIn⟩ := answers_reachable depth heldAt demanded
        have read := fire (goalRules_mem found goalFound (List.mem_cons_of_mem _ List.mem_cons_self))
          (readRule_fires (R := R) (θ := θ) (bag := answered) (produce := [supplementaryRow index (passed + 1)
            (valuesTerm (boundAt c (passed + 1)))]) (conditions := [])
          (fun q inside => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
            rcases inside with rfl | rfl
            · rw [inst_supplementaryRow]
              exact multiStep_keeps answering (Multiset.mem_add.mpr (.inr present))
            · rw [inst_answerRow]
              exact answerIn)
          (fun _ inside => absurd inside List.not_mem_nil))
        exact ⟨_, multiStep_trans steps (multiStep_trans asked (multiStep_trans answering read)), by simp⟩

/-- **A hosted clause's instance whose goals hold is a run of firings**: one firing if the clause asks nothing; a
start, the clause rules, and a finish otherwise. -/
theorem hosted_forward {seeded top : List ℕ} {index : ℕ} (inTop : index ∈ top) {c : Clause}
    (found : program[index]? = some c) {θ : ℕ → Expr} (goals : ∀ g ∈ c.body, goalHolds R (Derives R program) θ g)
    {bag : Multiset Expr} (at_ : AtRow R program (inst θ c.input) bag) :
    ∃ next : Multiset Expr, (bagSystem R (composedRules program seeded top)).MultiStep bag next ∧
      AtRow R program (inst θ c.output) next := by
  obtain ⟨rest, bagIs, quiet, sound⟩ := at_
  have soundRest : ∀ row ∈ rest, RowSound R program row :=
    fun row inside => sound row (by rw [bagIs]; exact Multiset.mem_cons_of_mem inside)
  cases asks : conditionsOf c.body with
  | some conditions =>
      exact ⟨_, fire (direct_mem inTop found asks) (by rw [bagIs]; exact directRule_fires (conditions_hold asks goals)),
        atRow_cons quiet soundRest⟩
  | none =>
      have inDemand : ∀ ρ ∈ demandRules program, ρ ∈ composedRules program seeded top :=
        fun ρ inside => run_mem (List.mem_append_right _ inside)
      have started := readRule_fires (R := R) (θ := θ) (bag := bag) (read := [currentRow c.input])
        (produce := [supplementaryRow index 0 (valuesTerm (boundAt c 0))]) (conditions := [])
        (fun q inside => by
          rw [List.mem_singleton.mp inside, inst_currentRow, bagIs]
          exact Multiset.mem_cons_self _ _)
        (fun _ inside => absurd inside List.not_mem_nil)
      have startSound : ∀ row ∈ (([supplementaryRow index 0 (valuesTerm (boundAt c 0))].map (inst θ) :
          List Expr) : Multiset Expr) + bag, RowSound R program row := fun row inside =>
        (Multiset.mem_add.mp inside).elim
          (fun inAdded => by
            rw [added_single inAdded, inst_supplementaryRow]
            exact (started_sound found θ).1)
          (sound row)
      have present : supplementary (Nat.pair index 0) (inst θ (valuesTerm (boundAt c 0))) ∈
          (([supplementaryRow index 0 (valuesTerm (boundAt c 0))].map (inst θ) : List Expr) : Multiset Expr) +
            bag :=
        Multiset.mem_add.mpr (.inl (by simp))
      obtain ⟨later, passing, finished⟩ := passes_reachable found goals present c.body.length le_rfl
      obtain ⟨added, laterIs, addedSound⟩ := multiStep_adds passing startSound
      have reshaped : later = current (inst θ c.input) ::ₘ
          (added + (supplementary (Nat.pair index 0) (inst θ (valuesTerm (boundAt c 0))) ::ₘ rest)) := by
        rw [laterIs, bagIs]
        simp [Multiset.add_cons]
      have finishedIn : supplementary (Nat.pair index c.body.length)
          (inst θ (valuesTerm (boundAt c c.body.length))) ∈
          added + (supplementary (Nat.pair index 0) (inst θ (valuesTerm (boundAt c 0))) ::ₘ rest) := by
        rw [reshaped] at finished
        rcases Multiset.mem_cons.mp finished with same | inside
        · exact absurd same (supplementary_ne_current _ _ _)
        · exact inside
      refine ⟨_, multiStep_trans (fire (start_mem inTop found asks) started)
        (multiStep_trans (multiStep_mono inDemand passing)
          (fire (finish_mem inTop found asks) (by rw [reshaped]; exact finishRule_fires finishedIn))),
        atRow_cons (fun row inside z => ?_) (fun row inside => ?_)⟩
      · rcases Multiset.mem_add.mp inside with inAdded | inRest
        · exact (addedSound row inAdded).2 z
        · rcases Multiset.mem_cons.mp inRest with rfl | inRest'
          · exact supplementary_ne_current _ _ _
          · exact quiet row inRest' z
      · rcases Multiset.mem_add.mp inside with inAdded | inRest
        · exact (addedSound row inAdded).1
        · rcases Multiset.mem_cons.mp inRest with rfl | inRest'
          · exact (started_sound found θ).1
          · exact soundRest row inRest'

/-- **Every move along one of the move relations is a run of firings.** -/
theorem forward {moves seeded top : List ℕ} (covers : Covers R program moves seeded top) {x y : Expr}
    {bag : Multiset Expr} (at_ : AtRow R program x bag) (moved : Moves R program moves x y) :
    ∃ next : Multiset Expr, (bagSystem R (composedRules program seeded top)).MultiStep bag next ∧
      AtRow R program y next := by
  obtain ⟨relation, inMoves, derived⟩ := moved
  rcases covers.complete relation inMoves with isSeeded | hosted
  · obtain ⟨next, steps, atNext⟩ := DemandTransformation.forward at_ ⟨relation, isSeeded, derived⟩
    exact ⟨next, multiStep_mono (fun ρ inside => run_mem inside) steps, atNext⟩
  · obtain ⟨index, inTop, c, found, θ, rfl, rfl, goals⟩ := hosted x y derived
    exact hosted_forward inTop found goals at_

/-- **A hosted clause's instance whose goals hold is firings that take nothing, then one firing that takes the current
term.** If the clause asks nothing, that firing is its one firing; otherwise the start and the clause rules take
nothing, and the finish takes the current term. -/
theorem hosted_forward_takes_last {seeded top : List ℕ} {index : ℕ} (inTop : index ∈ top) {c : Clause}
    (found : program[index]? = some c) {θ : ℕ → Expr} (goals : ∀ g ∈ c.body, goalHolds R (Derives R program) θ g)
    {bag : Multiset Expr} (at_ : AtRow R program (inst θ c.input) bag) :
    ∃ (reading : List (RuleWithCondition ℕ Tm)) (before next : Multiset Expr),
      (∀ ρ ∈ reading, ρ ∈ composedRules program seeded top ∧ ρ.rule.body.take = []) ∧
      (bagSystem R reading).MultiStep bag before ∧
      (∃ ρ ∈ composedRules program seeded top, ρ.rule.body.take ≠ [] ∧ RelationStep R ρ before next) ∧
      AtRow R program (inst θ c.output) next := by
  obtain ⟨rest, bagIs, quiet, sound⟩ := at_
  have soundRest : ∀ atom ∈ rest, RowSound R program atom :=
    fun atom inside => sound atom (by rw [bagIs]; exact Multiset.mem_cons_of_mem inside)
  cases asks : conditionsOf c.body with
  | some conditions =>
      exact ⟨[], bag, current (inst θ c.output) ::ₘ rest, fun _ inside => absurd inside List.not_mem_nil, .refl _,
        ⟨directRule c conditions, direct_mem inTop found asks, List.cons_ne_nil _ _,
          by rw [bagIs]; exact directRule_fires (conditions_hold asks goals)⟩, atRow_cons quiet soundRest⟩
  | none =>
      have reading : ∀ ρ ∈ startRule index c :: demandRules program,
          ρ ∈ composedRules program seeded top ∧ ρ.rule.body.take = [] := by
        intro ρ inside
        rcases List.mem_cons.mp inside with rfl | inDemand
        · exact ⟨start_mem inTop found asks, rfl⟩
        · refine ⟨run_mem (List.mem_append_right _ inDemand), ?_⟩
          obtain ⟨read, produce, conditions, rfl⟩ := demandRules_read inDemand
          rfl
      have started := readRule_fires (R := R) (θ := θ) (bag := bag) (read := [currentRow c.input])
        (produce := [supplementaryRow index 0 (valuesTerm (boundAt c 0))]) (conditions := [])
        (fun q inside => by
          rw [List.mem_singleton.mp inside, inst_currentRow, bagIs]
          exact Multiset.mem_cons_self _ _)
        (fun _ inside => absurd inside List.not_mem_nil)
      have startSound : ∀ atom ∈ (([supplementaryRow index 0 (valuesTerm (boundAt c 0))].map (inst θ) :
          List Expr) : Multiset Expr) + bag, RowSound R program atom := fun atom inside =>
        (Multiset.mem_add.mp inside).elim
          (fun inAdded => by
            rw [added_single inAdded, inst_supplementaryRow]
            exact (started_sound found θ).1)
          (sound atom)
      have present : supplementary (Nat.pair index 0) (inst θ (valuesTerm (boundAt c 0))) ∈
          (([supplementaryRow index 0 (valuesTerm (boundAt c 0))].map (inst θ) : List Expr) : Multiset Expr) +
            bag :=
        Multiset.mem_add.mpr (.inl (by simp))
      obtain ⟨later, passing, finished⟩ := passes_reachable found goals present c.body.length le_rfl
      obtain ⟨added, laterIs, addedSound⟩ := multiStep_adds passing startSound
      have reshaped : later = current (inst θ c.input) ::ₘ
          (added + (supplementary (Nat.pair index 0) (inst θ (valuesTerm (boundAt c 0))) ::ₘ rest)) := by
        rw [laterIs, bagIs]
        simp [Multiset.add_cons]
      have finishedIn : supplementary (Nat.pair index c.body.length)
          (inst θ (valuesTerm (boundAt c c.body.length))) ∈
          added + (supplementary (Nat.pair index 0) (inst θ (valuesTerm (boundAt c 0))) ::ₘ rest) := by
        rw [reshaped] at finished
        rcases Multiset.mem_cons.mp finished with same | inside
        · exact absurd same (supplementary_ne_current _ _ _)
        · exact inside
      refine ⟨startRule index c :: demandRules program, later, current (inst θ c.output) ::ₘ
          (added + (supplementary (Nat.pair index 0) (inst θ (valuesTerm (boundAt c 0))) ::ₘ rest)), reading,
        multiStep_trans (fire List.mem_cons_self started)
          (multiStep_mono (fun ρ inside => List.mem_cons_of_mem _ inside) passing),
        ⟨finishRule index c, finish_mem inTop found asks, List.cons_ne_nil _ _,
          by rw [reshaped]; exact finishRule_fires finishedIn⟩,
        atRow_cons (fun atom inside z => ?_) (fun atom inside => ?_)⟩
      · rcases Multiset.mem_add.mp inside with inAdded | inRest
        · exact (addedSound atom inAdded).2 z
        · rcases Multiset.mem_cons.mp inRest with rfl | inRest'
          · exact supplementary_ne_current _ _ _
          · exact quiet atom inRest' z
      · rcases Multiset.mem_add.mp inside with inAdded | inRest
        · exact (addedSound atom inAdded).1
        · rcases Multiset.mem_cons.mp inRest with rfl | inRest'
          · exact (started_sound found θ).1
          · exact soundRest atom inRest'

/-- **A move along a seeded relation is firings that take nothing, then one firing that takes the current term**: the
seed and the clause rules take nothing, and the commit takes the current term. -/
theorem seeded_forward_takes_last {seeded top : List ℕ} {relation : ℕ} (isSeeded : relation ∈ seeded) {x y : Expr}
    {bag : Multiset Expr} (at_ : AtRow R program x bag) (derived : Derives R program relation x y) :
    ∃ (reading : List (RuleWithCondition ℕ Tm)) (before next : Multiset Expr),
      (∀ ρ ∈ reading, ρ ∈ composedRules program seeded top ∧ ρ.rule.body.take = []) ∧
      (bagSystem R reading).MultiStep bag before ∧
      (∃ ρ ∈ composedRules program seeded top, ρ.rule.body.take ≠ [] ∧ RelationStep R ρ before next) ∧
      AtRow R program y next := by
  obtain ⟨rest, bagIs, restQuiet, sound⟩ := at_
  obtain ⟨depth, derivedAt⟩ := derived
  have reading : ∀ ρ ∈ seedRule relation :: demandRules program,
      ρ ∈ composedRules program seeded top ∧ ρ.rule.body.take = [] := by
    intro ρ inside
    rcases List.mem_cons.mp inside with rfl | inDemand
    · exact ⟨run_mem (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨relation, isSeeded, rfl⟩))),
        rfl⟩
    · refine ⟨run_mem (List.mem_append_right _ inDemand), ?_⟩
      obtain ⟨read, produce, conditions, rfl⟩ := demandRules_read inDemand
      rfl
  have seeds := readRule_fires (R := R) (θ := fun _ => x) (bag := bag) (read := [currentRow (.var 0)])
    (produce := [demandRow relation (.var 0)]) (conditions := [])
    (fun q inside => by rw [List.mem_singleton.mp inside, bagIs]; simp)
    (fun _ inside => absurd inside List.not_mem_nil)
  have seedSound : ∀ atom ∈ (([demandRow relation (.var 0)].map (inst fun _ => x) : List Expr) : Multiset Expr) + bag,
      RowSound R program atom := fun atom inside => (Multiset.mem_add.mp inside).elim
    (fun inAdded => by rw [added_single inAdded, inst_demandRow]; exact rowSound_demand _ _)
    (sound atom)
  have demanded : demand relation x ∈
      (([demandRow relation (.var 0)].map (inst fun _ => x) : List Expr) : Multiset Expr) + bag :=
    Multiset.mem_add.mpr (.inl (by simp))
  obtain ⟨answered, answering, answerIn⟩ := answers_reachable depth derivedAt demanded
  obtain ⟨added, answeredIs, addedSound⟩ := multiStep_adds answering seedSound
  have reshaped : answered = current x ::ₘ (added + (demand relation x ::ₘ rest)) := by
    rw [answeredIs, bagIs]
    simp [Multiset.add_cons]
  have answerInRest : answer relation x y ∈ added + (demand relation x ::ₘ rest) := by
    rw [reshaped] at answerIn
    rcases Multiset.mem_cons.mp answerIn with same | inside
    · simp [answer, current] at same
    · exact inside
  have committed := commitRule_fires (R := R) (relation := relation)
    (θ := fun n => if n = 0 then x else y) (rest := added + (demand relation x ::ₘ rest)) (by simpa using answerInRest)
  simp only [one_ne_zero, ite_false, ite_true] at committed
  refine ⟨seedRule relation :: demandRules program, answered, current y ::ₘ (added + (demand relation x ::ₘ rest)),
    reading, multiStep_trans (fire List.mem_cons_self seeds)
      (multiStep_mono (fun ρ inside => List.mem_cons_of_mem _ inside) answering),
    ⟨commitRule relation,
      run_mem (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨relation, isSeeded, rfl⟩))),
      List.cons_ne_nil _ _, by rw [reshaped]; exact committed⟩,
    added + (demand relation x ::ₘ rest), rfl, fun atom inside z => ?_, fun atom inside => ?_⟩
  · rcases Multiset.mem_add.mp inside with inAdded | inRest
    · exact (addedSound atom inAdded).2 z
    · rcases Multiset.mem_cons.mp inRest with rfl | inRest'
      · exact demand_ne_current _ _ _
      · exact restQuiet atom inRest' z
  · rcases Multiset.mem_cons.mp inside with rfl | inRest
    · exact rowSound_current _
    · rcases Multiset.mem_add.mp inRest with inAdded | inRest'
      · exact (addedSound atom inAdded).1
      · rcases Multiset.mem_cons.mp inRest' with rfl | inRest''
        · exact rowSound_demand _ _
        · exact sound atom (by rw [bagIs]; exact Multiset.mem_cons_of_mem inRest'')

/-- **Every move is firings that take nothing, then one firing that takes the current term**, which ends at the new
term: `forward` with its run split before its last firing. -/
theorem forward_takes_last {moves seeded top : List ℕ} (covers : Covers R program moves seeded top) {x y : Expr}
    {bag : Multiset Expr} (at_ : AtRow R program x bag) (moved : Moves R program moves x y) :
    ∃ (reading : List (RuleWithCondition ℕ Tm)) (before next : Multiset Expr),
      (∀ ρ ∈ reading, ρ ∈ composedRules program seeded top ∧ ρ.rule.body.take = []) ∧
      (bagSystem R reading).MultiStep bag before ∧
      (∃ ρ ∈ composedRules program seeded top, ρ.rule.body.take ≠ [] ∧ RelationStep R ρ before next) ∧
      AtRow R program y next := by
  obtain ⟨relation, inMoves, derived⟩ := moved
  rcases covers.complete relation inMoves with isSeeded | hosted
  · exact seeded_forward_takes_last isSeeded at_ derived
  · obtain ⟨index, inTop, c, found, θ, rfl, rfl, goals⟩ := hosted x y derived
    exact hosted_forward_takes_last inTop found goals at_

variable (R program) in
/-- **The move relations and the runs of a composed run, on bags.** -/
def bagCorrespondence {moves seeded top : List ℕ} (covers : Covers R program moves seeded top) :
    OperationalCorrespondence (equalityGSLT Expr (Moves R program moves))
      (bagSystem R (composedRules program seeded top)) where
  related := AtRow R program
  readStep := fun at_ fired => PerRule.readStep covers at_ fired
  forward := fun at_ moved => by
    obtain ⟨next, steps, atNext⟩ := PerRule.forward covers at_ moved
    exact ⟨next, (executionPath_nonempty_iff_multiStep _ _ _).mpr steps, atNext⟩

/-! ## On the transform step -/

theorem directRule_restricted {c : Clause} {conditions : List (Condition ℕ Tm)} (moded : Moded c)
    (asks : conditionsOf c.body = some conditions) : (directRule c conditions).RangeRestrictedWith := by
  intro t inWritten x inVars
  have made : t = currentRow c.output := by simpa [written, directRule] using inWritten
  subst made
  have inOutput : x ∈ unknowns c.output := by simpa [currentRow] using mem_unknowns _ inVars
  rcases bound_of_conditions moded asks c.body.length x (moded.2 x inOutput) with
    inInput | ⟨k, inConditions, inValue⟩
  · exact .inl ⟨currentRow c.input, by simp [directRule],
      vars_of_mem_unknowns _ (by simpa [currentRow] using inInput)⟩
  · exact .inr ⟨k, inConditions, vars_of_mem_unknowns _ inValue⟩

theorem finishRule_restricted {index : ℕ} {c : Clause} (moded : Moded c) :
    (finishRule index c).RangeRestrictedWith := by
  intro t inWritten x inVars
  have made : t = currentRow c.output := by simpa [written, finishRule] using inWritten
  subst made
  have inOutput : x ∈ unknowns c.output := by simpa [currentRow] using mem_unknowns _ inVars
  exact .inl ⟨supplementaryRow index c.body.length (valuesTerm (boundAt c c.body.length)), by simp [finishRule],
    vars_of_mem_unknowns _ (by rw [unknowns_supplementaryRow]; exact moded.2 x inOutput)⟩

/-- **Every rule of a composed run of moded clauses is range-restricted.** -/
theorem composedRules_restricted (moded : ∀ c ∈ program, Moded c) (seeded top : List ℕ) :
    ∀ ρ ∈ composedRules program seeded top, ρ.RangeRestrictedWith := by
  intro ρ inside
  rcases List.mem_append.mp inside with hosted | inRun
  · obtain ⟨index, -, c, found, inTopRules⟩ := mem_hostedRules hosted
    have shape := moded c (List.mem_of_getElem? found)
    cases asks : conditionsOf c.body with
    | some conditions =>
        simp only [topRules, asks, List.mem_singleton] at inTopRules
        subst inTopRules
        exact directRule_restricted shape asks
    | none =>
        simp only [topRules, asks, List.mem_cons, List.not_mem_nil, or_false] at inTopRules
        rcases inTopRules with rfl | rfl
        · exact readRule_restricted_one fun x inX => by
            simpa [unknowns_supplementaryRow, boundAt, currentRow] using inX
        · exact finishRule_restricted shape
  · exact runRules_restricted moded seeded ρ inRun

theorem composedRules_plain (seeded top : List ℕ) :
    ∀ ρ ∈ composedRules program seeded top, ρ.rule.collect = [] ∧ ρ.rule.body.checks = [] := by
  intro ρ inside
  rcases List.mem_append.mp inside with hosted | inRun
  · obtain ⟨index, -, c, -, inTopRules⟩ := mem_hostedRules hosted
    cases asks : conditionsOf c.body with
    | some conditions =>
        simp only [topRules, asks, List.mem_singleton] at inTopRules
        subst inTopRules
        exact ⟨rfl, rfl⟩
    | none =>
        simp only [topRules, asks, List.mem_cons, List.not_mem_nil, or_false] at inTopRules
        rcases inTopRules with rfl | rfl
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
  · exact runRules_plain seeded ρ inRun

variable (R program) in
/-- **The move relations and the runs of a composed run, on the transform step.** -/
def stepCorrespondence {O : Type} [DecidableEq O] [Infinite O] (moded : ∀ c ∈ program, Moded c)
    {moves seeded top : List ℕ} (covers : Covers R program moves seeded top) :
    OperationalCorrespondence (equalityGSLT Expr (Moves R program moves))
      (programSystem O (specialized rows (relationGraph R) {ρ | ρ ∈ composedRules program seeded top})) :=
  (PerRule.bagCorrespondence R program covers).comp (relationCorrespondence
    (fun ρ inside => (composedRules_plain seeded top ρ inside).1)
    (fun ρ inside => by rw [(composedRules_plain seeded top ρ inside).2]; rfl)
    (composedRules_restricted moded seeded top))

/-! ## Measures -/

/-- **A move by a clause that asks nothing is one firing**, from the image of a term to the image of its successor:
the run leaves nothing behind. -/
theorem direct_moves {seeded top : List ℕ} {index : ℕ} (inTop : index ∈ top) {c : Clause}
    (found : program[index]? = some c) {conditions : List (Condition ℕ Tm)}
    (asks : conditionsOf c.body = some conditions) {θ : ℕ → Expr}
    (holds : ∀ k ∈ conditions, R k.name (k.arguments.map (inst θ)) (inst θ k.value)) :
    (bagSystem R (composedRules program seeded top)).Step ({current (inst θ c.input)} : Multiset Expr)
      ({current (inst θ c.output)} : Multiset Expr) :=
  ⟨directRule c conditions, direct_mem inTop found asks, directRule_fires (rest := 0) holds⟩

/-- Every clause rule reads a row that is no current row. -/
theorem demandRules_reads {ρ : RuleWithCondition ℕ Tm} (inside : ρ ∈ demandRules program) :
    ∃ q ∈ ρ.rule.body.read, ∀ (θ : ℕ → Expr) (y : Expr), inst θ q ≠ current y := by
  obtain ⟨index, c, -, rfl | rfl | ⟨passed, g, -, inGoal⟩⟩ := mem_demandRules inside
  · exact ⟨_, List.mem_singleton_self _, fun θ y => by rw [inst_demandRow]; exact demand_ne_current _ _ _⟩
  · exact ⟨_, List.mem_singleton_self _, fun θ y => by
      rw [inst_supplementaryRow]; exact supplementary_ne_current _ _ _⟩
  · cases g with
    | query condition =>
        rw [goalRules, List.mem_singleton] at inGoal
        subst inGoal
        exact ⟨_, List.mem_singleton_self _, fun θ y => by
          rw [inst_supplementaryRow]; exact supplementary_ne_current _ _ _⟩
    | ask relation input output =>
        simp only [goalRules, List.mem_cons, List.not_mem_nil, or_false] at inGoal
        rcases inGoal with rfl | rfl
        · exact ⟨_, List.mem_singleton_self _, fun θ y => by
            rw [inst_supplementaryRow]; exact supplementary_ne_current _ _ _⟩
        · exact ⟨_, List.mem_cons_self, fun θ y => by
            rw [inst_supplementaryRow]; exact supplementary_ne_current _ _ _⟩

/-- **Without seeds, only a hosted clause whose input matches the term fires at its image**: directly, under its
conditions, to the image of the clause's output; or by starting an instance of it. -/
theorem image_fired {top : List ℕ} {x : Expr} {next : Multiset Expr}
    (fired : (bagSystem R (composedRules program [] top)).Step ({current x} : Multiset Expr) next) :
    ∃ index ∈ top, ∃ c, program[index]? = some c ∧ ∃ θ : ℕ → Expr, inst θ c.input = x ∧
      ((∃ conditions, conditionsOf c.body = some conditions ∧
          (∀ k ∈ conditions, R k.name (k.arguments.map (inst θ)) (inst θ k.value)) ∧
          next = {current (inst θ c.output)}) ∨
        (conditionsOf c.body = none ∧
          next = supplementary (Nat.pair index 0) (inst θ (valuesTerm (boundAt c 0))) ::ₘ {current x})) := by
  obtain ⟨ρ, inRules, fired⟩ := fired
  rcases List.mem_append.mp inRules with hosted | inRun
  · obtain ⟨index, inTop, c, found, inTopRules⟩ := mem_hostedRules hosted
    refine ⟨index, inTop, c, found, ?_⟩
    cases asks : conditionsOf c.body with
    | some conditions =>
        simp only [topRules, asks, List.mem_singleton] at inTopRules
        subst inTopRules
        obtain ⟨θ, rest, bagIs, holds, rfl⟩ := directRule_fired fired
        have both : current x ::ₘ 0 = current (inst θ c.input) ::ₘ rest := bagIs
        have taken : current (inst θ c.input) ∈ current x ::ₘ (0 : Multiset Expr) := by
          rw [both]
          exact Multiset.mem_cons_self _ _
        have inputIs : inst θ c.input = x := by simpa using taken
        rw [inputIs] at both
        have restIs : rest = 0 := ((Multiset.cons_inj_right _).mp both).symm
        subst restIs
        exact ⟨θ, inputIs, .inl ⟨conditions, rfl, holds, rfl⟩⟩
    | none =>
        simp only [topRules, asks, List.mem_cons, List.not_mem_nil, or_false] at inTopRules
        rcases inTopRules with rfl | rfl
        · obtain ⟨θ, reads, -, rfl⟩ := readRule_fired fired
          have read := reads _ List.mem_cons_self
          rw [inst_currentRow] at read
          have inputIs : inst θ c.input = x := by simpa using read
          exact ⟨θ, inputIs, .inr ⟨rfl, by simp⟩⟩
        · obtain ⟨θ, rest, bagIs, finished, -⟩ := finishRule_fired fired
          have both : current x ::ₘ 0 = current (inst θ c.input) ::ₘ rest := bagIs
          have taken : current (inst θ c.input) ∈ current x ::ₘ (0 : Multiset Expr) := by
            rw [both]
            exact Multiset.mem_cons_self _ _
          have inputIs : inst θ c.input = x := by simpa using taken
          rw [inputIs] at both
          have restIs : rest = 0 := ((Multiset.cons_inj_right _).mp both).symm
          subst restIs
          exact absurd finished (Multiset.notMem_zero _)
  · simp only [runRules, List.map_nil, List.nil_append] at inRun
    obtain ⟨q, inRead, notCurrent⟩ := demandRules_reads inRun
    obtain ⟨read, produce, conditions, rfl⟩ := demandRules_read inRun
    obtain ⟨θ, reads, -, -⟩ := readRule_fired fired
    have present := reads q inRead
    rw [Multiset.mem_singleton] at present
    exact absurd present (notCurrent θ x)

/-- **Without seeds, the run stops at a term that no hosted clause matches.** -/
theorem image_quiet {top : List ℕ} {x : Expr}
    (unmatched : ∀ index ∈ top, ∀ c, program[index]? = some c → ∀ θ : ℕ → Expr, inst θ c.input ≠ x)
    (next : Multiset Expr) :
    ¬ (bagSystem R (composedRules program [] top)).Step ({current x} : Multiset Expr) next :=
  fun fired => by
    obtain ⟨index, inTop, c, found, θ, inputIs, -⟩ := image_fired fired
    exact unmatched index inTop c found θ inputIs

/-! ## The flat end: every hosted clause asks nothing -/

section Direct

variable {moves top : List ℕ}

/-- **When every hosted clause asks nothing and nothing is seeded, a firing at the image of a term is one move to the
image of its successor.** -/
theorem image_direct (direct : ∀ index ∈ top, ∀ c, program[index]? = some c → conditionsOf c.body ≠ none)
    (only : ∀ index ∈ top, ∀ c, program[index]? = some c → c.relation ∈ moves) {x : Expr} {next : Multiset Expr}
    (fired : (bagSystem R (composedRules program [] top)).Step ({current x} : Multiset Expr) next) :
    ∃ y, Moves R program moves x y ∧ next = {current y} := by
  obtain ⟨index, inTop, c, found, θ, rfl, firing⟩ := image_fired fired
  rcases firing with ⟨conditions, asks, holds, rfl⟩ | ⟨asks, -⟩
  · exact ⟨_, ⟨c.relation, only index inTop c found,
      derives_of_clause (List.mem_of_getElem? found) θ (goals_hold asks holds)⟩, rfl⟩
  · exact absurd asks (direct index inTop c found)

variable (R program) in
/-- **The flat end is a weak correspondence at images**: when every hosted clause asks nothing and nothing is seeded, a
term is related to the image of its row, every firing there is one move to the image of its successor, and every move
is one firing. -/
def directWeak (direct : ∀ index ∈ top, ∀ c, program[index]? = some c → conditionsOf c.body ≠ none)
    (covers : Covers R program moves [] top) :
    WeakCorrespondence (equalityGSLT Expr (Moves R program moves)) (bagSystem R (composedRules program [] top)) :=
  strictOfEmbedding (fun x => ({current x} : Multiset Expr))
    (fun {_ _} same => current_inj.mp (Multiset.singleton_inj.mp same))
    (fun {_ _} fired => image_direct direct covers.topMoves fired)
    (by
      intro x y moved
      obtain ⟨relation, inMoves, derived⟩ := moved
      rcases covers.complete relation inMoves with isSeeded | hosted
      · exact absurd isSeeded List.not_mem_nil
      · obtain ⟨index, inTop, c, found, θ, rfl, rfl, goals⟩ := hosted x y derived
        cases asks : conditionsOf c.body with
        | none => exact absurd asks (direct index inTop c found)
        | some conditions => exact direct_moves inTop found asks (conditions_hold asks goals))

/-- **The flat end is strict**: no firing at an image is silent. -/
theorem directWeak_strict (direct : ∀ index ∈ top, ∀ c, program[index]? = some c → conditionsOf c.body ≠ none)
    (covers : Covers R program moves [] top) : Strict (directWeak R program direct covers) :=
  fun _ _ _ => rfl

end Direct

/-! ## Controls -/

namespace Controls

/-- The rule `a ⇝ b`, which asks nothing. -/
def ab : Clause := { relation := 0, input := symTerm 20, output := symTerm 21, body := [] }

/-- The congruence `f(x) ⇝ f(y) if x ⇝ y`, which asks a question. -/
def under : Clause :=
  { relation := 0, input := appTerm (symTerm 22) (.var 0), output := appTerm (symTerm 22) (.var 1),
    body := [.ask 0 (.var 0) (.var 1)] }

/-- The two rules, moving along relation `0`. -/
def twoRules : List Clause := [ab, under]

/-- The values of `under`'s unknowns at `f(a) ⇝ f(b)`. -/
def atAB : ℕ → Expr
  | 0 => .sym 20
  | _ => .sym 21

/-- Hosting both clauses, with no seed, covers the moves along relation `0`. -/
theorem covers (R : Relations) : Covers R twoRules [0] [] [0, 1] := by
  refine covers_every (fun index c found _ => ?_) (fun index _ c found => ?_)
  · rcases index with _ | _ | index
    · simp
    · simp
    · simp [twoRules] at found
  · have member := List.mem_of_getElem? found
    simp only [twoRules, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> simp [ab, under]

theorem ab_derives (R : Relations) : Derives R twoRules 0 (.sym 20) (.sym 21) :=
  derives_of_clause (c := ab) List.mem_cons_self (fun _ => .sym 0) fun _ inside => absurd inside List.not_mem_nil

theorem under_derives (R : Relations) : Derives R twoRules 0 (.app (.sym 22) (.sym 20)) (.app (.sym 22) (.sym 21)) :=
  derives_of_clause (c := under) (List.mem_cons_of_mem _ List.mem_cons_self) atAB fun g inside => by
    simp only [under, List.mem_singleton] at inside
    subst inside
    exact ab_derives R

/-- **Positive: the rule that asks nothing is one firing**, from the image of `a` to the image of `b`. -/
theorem ab_one_firing (R : Relations) :
    (bagSystem R (composedRules twoRules [] [0, 1])).Step ({current (.sym 20)} : Multiset Expr)
      ({current (.sym 21)} : Multiset Expr) :=
  direct_moves (c := ab) (θ := fun _ => .sym 0) List.mem_cons_self rfl (conditions := []) rfl
    fun _ inside => absurd inside List.not_mem_nil

/-- **Positive: the congruence is reached** from the image of `f(a)`, at the row of `f(b)`. -/
theorem under_reached (R : Relations) :
    ∃ next, (bagSystem R (composedRules twoRules [] [0, 1])).MultiStep
      ({current (.app (.sym 22) (.sym 20))} : Multiset Expr) next ∧ AtRow R twoRules (.app (.sym 22) (.sym 21)) next :=
  PerRule.forward (covers R) (atRow_single _) ⟨0, List.mem_singleton_self _, under_derives R⟩

/-- **Negative: the congruence is not one firing**: it asks a question, so its first firing starts an instance. -/
theorem under_not_one_firing (R : Relations) :
    ¬ (bagSystem R (composedRules twoRules [] [0, 1])).Step ({current (.app (.sym 22) (.sym 20))} : Multiset Expr)
      ({current (.app (.sym 22) (.sym 21))} : Multiset Expr) := by
  intro fired
  obtain ⟨index, inTop, c, found, θ, inputIs, firing⟩ := image_fired fired
  simp only [List.mem_cons, List.not_mem_nil, or_false] at inTop
  rcases inTop with rfl | rfl
  · have cIs : ab = c := by simpa [twoRules] using found
    subst cIs
    exact Expr.noConfusion inputIs
  · have cIs : under = c := by simpa [twoRules] using found
    subst cIs
    rcases firing with ⟨conditions, asks, -, -⟩ | ⟨-, nextIs⟩
    · simp [under, conditionsOf] at asks
    · have sizes := congrArg Multiset.card nextIs
      simp at sizes

/-- **The normal form `b`**: no firing of the composed run at its image, while the seed of the demand route fires
there. -/
theorem normal_form (R : Relations) :
    (∀ next, ¬ (bagSystem R (composedRules twoRules [] [0, 1])).Step ({current (.sym 21)} : Multiset Expr) next) ∧
      (bagSystem R (runRules twoRules [0])).Step ({current (.sym 21)} : Multiset Expr)
        (demand 0 (.sym 21) ::ₘ {current (.sym 21)}) := by
  refine ⟨fun next => image_quiet (fun index inTop c found θ inputIs => ?_) next, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at inTop
    rcases inTop with rfl | rfl
    · have cIs : ab = c := by simpa [twoRules] using found
      subst cIs
      exact Expr.noConfusion inputIs fun same => absurd same (by decide)
    · have cIs : under = c := by simpa [twoRules] using found
      subst cIs
      exact Expr.noConfusion inputIs
  · refine ⟨seedRule 0, List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨0, List.mem_singleton_self _, rfl⟩)), ?_⟩
    have seeded := readRule_fires (R := R) (θ := fun _ => .sym 21) (bag := ({current (.sym 21)} : Multiset Expr))
      (read := [currentRow (.var 0)]) (produce := [demandRow 0 (.var 0)]) (conditions := [])
      (fun q inside => by rw [List.mem_singleton.mp inside]; simp)
      (fun _ inside => absurd inside List.not_mem_nil)
    simpa [seedRule] using seeded

end Controls

end Mettapedia.GSLT.Compilation.Hosting.Premises.PerRule

#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.PerRule.readStep
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.PerRule.forward
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.PerRule.readStep_keeps
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.PerRule.readStep_takes
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.PerRule.forward_takes_last
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.PerRule.stepCorrespondence
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.PerRule.directWeak_strict
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.PerRule.Controls.under_reached
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.PerRule.Controls.under_not_one_firing
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.PerRule.Controls.normal_form
