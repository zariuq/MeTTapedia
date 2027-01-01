module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.DescentLimits
public import Mettapedia.GSLT.Compilation.Hosting.Premises.WeightedStages

/-!
# Finitely many calls, and finitely many answers to each

Descent gives finite tables at every term (`Descent.finiteTables_of_descent`). Where calls do not descend, the tables at a
term are still finite when finitely many calls are made from it and each has finitely many answers
(`finiteTables_of_calls`). This module separates the two conditions.

* **Finite answers without descent** (`answers_finite`): every call has finitely many answers when each question descends,
  or has finitely many answers by itself. A question has finitely many answers by itself when the clauses that may answer
  it answer a call at most once (`unique_of_check`), or answer with one of finitely many values (`ranged_finite`). Both are
  decided from the clauses (`singleCheck`, `rangedCheck`).
* **Saturation exactly where the calls are finite** (`answersCheck`, `finiteTables_iff_calls`,
  `perRule_saturates_iff_of_libraryAnswersCheck`): when the check passes, the run saturates at the terms from which
  finitely many calls are made, and at no others. This is the statement for an evaluator whose steps can run for ever.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.FiniteCalls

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
open Mettapedia.GSLT.Compilation.Hosting.Premises.Tabling (Called Instances FiniteTables saturates_iff)
open Mettapedia.GSLT.Compilation.Hosting.Premises.Descent
open Mettapedia.GSLT.Compilation.Hosting.Premises.DescentCheck
open Mettapedia.GSLT.Compilation.Hosting.Premises.ClauseLevels
open Mettapedia.GSLT.Compilation.Hosting.Premises.WeightedStages
open Mettapedia.GSLT.Compilation.Hosting.Premises.UnificationTables (librarySettled)

/-! ## Finitely many calls with finitely many answers -/

section Tables

variable {R : Relations} {program : List Clause} {seeded top : List ℕ}

/-- **What a call has finitely many of, apart from the calls it reaches**: the instances of each clause of its relation at
its input after each goal, and its answers. -/
def Answered (R : Relations) (program : List Clause) (call : ℕ × Expr) : Prop :=
  (∀ (index : ℕ) (c : Clause), program[index]? = some c → c.relation = call.1 → ∀ passed,
      (ValuesAt R program c call.2 passed).Finite) ∧
    {y | Derives R program call.1 call.2 y}.Finite

/-- A moded clause whose questions at an input have finitely many answers has finitely many instances there after each
goal. -/
theorem values_finite_of_asks {c : Clause} (moded : Moded c) {v : Expr} {relation : ℕ} {index : ℕ}
    (found : program[index]? = some c) (same : c.relation = relation)
    (valued : ∀ (name : ℕ) (arguments : List Expr), {value | R name arguments value}.Finite)
    (answered : ∀ next, Asks R program (relation, v) next → {y | Derives R program next.1 next.2 y}.Finite) :
    ∀ passed, (ValuesAt R program c v passed).Finite :=
  valuesAt_finite moded (fun θ passed _ input output atInput goalFound before =>
    answered (_, inst θ input) ⟨index, c, found, same, θ, passed, input, output, atInput, goalFound, before, rfl⟩)
    fun condition _ arguments => valued condition.name arguments

/-- **Finitely many calls, each with finitely many instances and answers, give finite tables.** -/
theorem finiteTables_of_calls {x : Expr}
    (calls : {call : ℕ × Expr | Called R program seeded top x call.1 call.2}.Finite)
    (answered : ∀ call : ℕ × Expr, Called R program seeded top x call.1 call.2 → Answered R program call)
    (hosted : ∀ index ∈ top, ∀ c : Clause, program[index]? = some c → Moded c)
    (valued : ∀ (name : ℕ) (arguments : List Expr), {value | R name arguments value}.Finite) :
    FiniteTables R program seeded top x := by
  have instances : ∀ (index : ℕ) (c : Clause), program[index]? = some c → ∀ passed,
      (Instances R program seeded top x index c passed).Finite := by
    intro index c found passed
    have hostedPart : {values | (index ∈ top ∧ conditionsOf c.body = none) ∧
        values ∈ ValuesAt R program c x passed}.Finite := by
      by_cases atTop : index ∈ top ∧ conditionsOf c.body = none
      · exact (valuesAt_finite (hosted index atTop.1 c found) (fun θ k relation input output atInput goalFound before =>
          (answered (relation, inst θ input) (.hosted atTop.1 found atTop.2 atInput goalFound before)).2)
          (fun condition _ arguments => valued condition.name arguments) passed).subset fun values inside => inside.2
      · exact Set.finite_empty.subset fun values inside => absurd inside.1 atTop
    have calledPart : (⋃ call ∈ {call : ℕ × Expr | Called R program seeded top x call.1 call.2},
        {values | c.relation = call.1 ∧ values ∈ ValuesAt R program c call.2 passed}).Finite := by
      refine calls.biUnion fun call called => ?_
      by_cases same : c.relation = call.1
      · exact ((answered call called).1 index c found same passed).subset fun values inside => inside.2
      · exact Set.finite_empty.subset fun values inside => absurd inside.1 same
    refine (hostedPart.union calledPart).subset ?_
    rintro values ⟨θ, rooted, before, rfl⟩
    rcases rooted with ⟨inTop, asks, atInput⟩ | called
    · exact .inl ⟨⟨inTop, asks⟩, θ, atInput, before, rfl⟩
    · exact .inr (Set.mem_biUnion (x := (c.relation, inst θ c.input)) called ⟨rfl, θ, rfl, before, rfl⟩)
  refine ⟨calls, fun index c found => ⟨fun passed _ => instances index c found passed, ?_⟩⟩
  by_cases inTop : index ∈ top
  · exact Tabling.answers_finite (hosted index inTop c found).2 (instances index c found _)
  · refine (calls.biUnion fun call called => ((answered call called).2.image fun y => (call.2, y))).subset ?_
    rintro pair ⟨θ, rooted, goals, rfl⟩
    rcases rooted with ⟨inTop', -, -⟩ | called
    · exact absurd inTop' inTop
    · exact Set.mem_biUnion (x := (c.relation, inst θ c.input)) called
        ⟨inst θ c.output, derives_of_clause (List.mem_of_getElem? found) θ goals, rfl⟩

/-- The calls from a term are closed under the questions they ask. -/
theorem called_of_asks {x : Expr} {call next : ℕ × Expr} (called : Called R program seeded top x call.1 call.2)
    (asks : Asks R program call next) : Called R program seeded top x next.1 next.2 := by
  obtain ⟨index, c, found, same, θ, passed, input, output, atInput, goalFound, before, atNext⟩ := asks
  rw [← atNext]
  exact .called found (by rw [same, atInput]; exact called) goalFound before

/-- **Finite answers without descent.** A call has finitely many instances and answers when each question of a call reached
is either lower in a well-founded order and again such a call, or has finitely many answers by itself. -/
theorem answered_of_steps {reach : ℕ × Expr → Prop} {lower : ℕ × Expr → ℕ × Expr → Prop} (wf : WellFounded lower)
    (steps : ∀ call next, reach call → Asks R program call next →
      lower next call ∧ reach next ∨ {y | Derives R program next.1 next.2 y}.Finite)
    (moded : ∀ call, reach call → ∀ (index : ℕ) (c : Clause), program[index]? = some c → c.relation = call.1 → Moded c)
    (valued : ∀ (name : ℕ) (arguments : List Expr), {value | R name arguments value}.Finite) :
    ∀ call, reach call → Answered R program call := by
  intro call
  refine wf.induction (C := fun call => reach call → Answered R program call) call ?_
  intro call ih inside
  have values : ∀ (index : ℕ) (c : Clause), program[index]? = some c → c.relation = call.1 → ∀ passed,
      (ValuesAt R program c call.2 passed).Finite := fun index c found same =>
    values_finite_of_asks (moded call inside index c found same) found same valued fun next asks =>
      (steps call next inside asks).elim (fun below => (ih next below.1 below.2).2) id
  exact ⟨values, answers_of_values (moded call inside) fun index c found same => values index c found same _⟩

end Tables

/-! ## Clauses that answer a call at most once -/

/-- **The marked clauses answer a call at most once**: they test no conditions, their questions may be answered by marked
clauses only, and the inputs of two of them of one relation clash. -/
def singleCheck (single : ℕ → Bool) (program : List Clause) : Bool :=
  program.zipIdx.all fun p => !single p.2 ||
    (modedCheck p.1 &&
      p.1.body.all (fun g => match g with
        | .ask relation input _ => (targets program relation input).all single
        | .query _ => false) &&
      (targets program p.1.relation p.1.input).all fun other => !single other || other == p.2)

section Single

variable {R : Relations} {program : List Clause} {single : ℕ → Bool}

/-- What `singleCheck` says of a marked clause. -/
theorem of_singleCheck (checked : singleCheck single program = true) {index : ℕ} {c : Clause}
    (found : program[index]? = some c) (marked : single index = true) :
    Moded c ∧ (∀ g ∈ c.body, ∃ relation input output, g = .ask relation input output ∧
      ∀ target ∈ targets program relation input, single target = true) ∧
      ∀ other ∈ targets program c.relation c.input, single other = true → other = index := by
  have clause := List.all_eq_true.mp checked (c, index) (List.mem_zipIdx_iff_getElem?.mpr found)
  simp only [marked, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq] at clause
  obtain ⟨⟨moded, asks⟩, apart⟩ := clause
  refine ⟨moded_of_check moded, fun g inside => ?_, fun other inTargets markedOther => ?_⟩
  · have here := asks g inside
    cases g with
    | query condition => simp at here
    | ask relation input output => exact ⟨relation, input, output, rfl, by simpa using here⟩
  · rcases apart other inTargets with notMarked | same
    · rw [markedOther] at notMarked
      cases notMarked
    · exact same

/-- **A call that only marked clauses answer has at most one answer.** -/
theorem unique_of_check (checked : singleCheck single program = true) {relation : ℕ} {x y y' : Expr}
    (marked : ∀ index, Answers program (relation, x) index → single index = true)
    (derived : Derives R program relation x y) (derived' : Derives R program relation x y') : y = y' := by
  obtain ⟨depth, derivedAt⟩ := derived
  induction depth generalizing relation x y y' with
  | zero => exact derivedAt.elim
  | succ depth ih =>
      obtain ⟨c, member, rfl, θ, rfl, rfl, goals⟩ := derivedAt
      obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp member
      obtain ⟨c', member', same, θ', atInput, rfl, goals'⟩ := derives_cases derived'
      obtain ⟨index', found'⟩ := List.mem_iff_getElem?.mp member'
      have isMarked := marked index ⟨c, found, rfl, θ, rfl⟩
      have isMarked' := marked index' ⟨c', found', same, θ', atInput⟩
      obtain ⟨moded, asks, apart⟩ := of_singleCheck checked found isMarked
      obtain rfl := apart index' (mem_targets found' same (mayMatch_of_inst_eq c.input c'.input atInput.symm)) isMarked'
      obtain rfl : c = c' := Option.some.inj (found.symm.trans found')
      have agree : ∀ passed ≤ c.body.length, ∀ z ∈ boundAt c passed, θ z = θ' z := by
        intro passed
        induction passed with
        | zero =>
            intro _ z inside
            rw [show boundAt c 0 = unknowns c.input by simp [boundAt]] at inside
            exact agree_of_same atInput.symm z inside
        | succ passed before =>
            intro inBody z inside
            have goalFound : c.body[passed]? = some c.body[passed] := List.getElem?_eq_getElem inBody
            have inGoals : c.body[passed] ∈ c.body := List.getElem_mem inBody
            obtain ⟨relation, input, output, isAsk, targetsMarked⟩ := asks _ inGoals
            rw [isAsk] at goalFound
            have earlier := before (Nat.le_of_lt inBody)
            rw [boundAt_succ goalFound] at inside
            rcases List.mem_append.mp inside with inBefore | inGoal
            · exact earlier z inBefore
            · have inputs : ∀ u ∈ unknowns input, u ∈ boundAt c passed := moded.1 passed _ goalFound
              rcases List.mem_append.mp inGoal with inInput | inOutput
              · exact earlier z (inputs z inInput)
              · have sameInput : inst θ input = inst θ' input := inst_agree input fun u inU => earlier u (inputs u inU)
                have holds : DerivesAt R program depth relation (inst θ input) (inst θ output) := by
                  simpa only [isAsk, goalHolds] using goals _ inGoals
                have holds' : Derives R program relation (inst θ input) (inst θ' output) := by
                  rw [sameInput]
                  simpa only [isAsk, goalHolds] using goals' _ inGoals
                have sameOutput := ih (fun target answers => by
                  obtain ⟨d, foundD, sameD, θ'', atD⟩ := answers
                  exact targetsMarked target (mem_targets foundD sameD (mayMatch_of_inst_eq input d.input atD.symm)))
                  holds' holds
                exact agree_of_same sameOutput z inOutput
      exact inst_agree c.output fun z inside => agree _ le_rfl z (moded.2 z inside)

/-- **The answers of a question that only marked clauses may answer are at most one.** -/
theorem single_finite (checked : singleCheck single program = true) {relation : ℕ} {input : Tm}
    (marked : (targets program relation input).all single = true) (θ : ℕ → Expr) :
    {y | Derives R program relation (inst θ input) y}.Finite :=
  Set.Subsingleton.finite fun _ derived _ derived' => unique_of_check checked (fun index answers => by
    obtain ⟨d, found, same, θ', atInput⟩ := answers
    exact List.all_eq_true.mp marked index (mem_targets found same (mayMatch_of_inst_eq input d.input atInput.symm)))
    derived derived'

end Single

/-! ## Clauses that answer with one of finitely many values -/

/-- **The marked clauses answer with one of finitely many values**: their output has no unknowns, or is an answer of a
question that marked clauses alone may answer. -/
def rangedCheck (ranged : ℕ → Bool) (program : List Clause) : Bool :=
  program.zipIdx.all fun p => !ranged p.2 || (unknowns p.1.output).isEmpty ||
    p.1.body.any fun g => match g, p.1.output with
      | .ask relation input (.var z), .var y => z == y && (targets program relation input).all ranged
      | _, _ => false

section Ranged

variable {R : Relations} {program : List Clause} {ranged : ℕ → Bool}

/-- **The outputs without unknowns**, as values. -/
def values (program : List Clause) : Set Expr := {y | ∃ c ∈ program, inst (fun _ => .sym 0) c.output = y}

theorem values_finite (program : List Clause) : (values program).Finite :=
  (program.finite_toSet.image fun c => inst (fun _ => .sym 0) c.output).subset fun _ ⟨c, member, same⟩ => ⟨c, member, same⟩

/-- **A call that only marked clauses answer is answered by one of finitely many values.** -/
theorem answer_mem_values (checked : rangedCheck ranged program = true) {relation : ℕ} {x y : Expr}
    (marked : ∀ index, Answers program (relation, x) index → ranged index = true)
    (derived : Derives R program relation x y) : y ∈ values program := by
  obtain ⟨depth, derivedAt⟩ := derived
  induction depth generalizing relation x y with
  | zero => exact derivedAt.elim
  | succ depth ih =>
      obtain ⟨c, member, rfl, θ, rfl, rfl, goals⟩ := derivedAt
      obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp member
      have isMarked := marked index ⟨c, found, rfl, θ, rfl⟩
      have clause := List.all_eq_true.mp checked (c, index) (List.mem_zipIdx_iff_getElem?.mpr found)
      simp only [isMarked, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.isEmpty_iff, List.any_eq_true] at clause
      rcases clause with none | ⟨g, inBody, answered⟩
      · exact ⟨c, member, inst_agree c.output fun z inside => by rw [none] at inside; exact absurd inside List.not_mem_nil⟩
      · split at answered
        · rename_i relation input z _ isOutput
          simp only [Bool.and_eq_true, beq_iff_eq] at answered
          obtain ⟨rfl, targetsMarked⟩ := answered
          rw [isOutput]
          refine ih (fun target answers => ?_) (goals _ inBody)
          obtain ⟨d, foundD, sameD, θ', atD⟩ := answers
          exact List.all_eq_true.mp targetsMarked target
            (mem_targets foundD sameD (mayMatch_of_inst_eq input d.input atD.symm))
        · cases answered

/-- **The answers of a question that only marked clauses may answer are finitely many.** -/
theorem ranged_finite (checked : rangedCheck ranged program = true) {relation : ℕ} {input : Tm}
    (marked : (targets program relation input).all ranged = true) (θ : ℕ → Expr) :
    {y | Derives R program relation (inst θ input) y}.Finite :=
  (values_finite program).subset fun _ derived => answer_mem_values checked (fun index answers => by
    obtain ⟨d, found, same, θ', atInput⟩ := answers
    exact List.all_eq_true.mp marked index (mem_targets found same (mayMatch_of_inst_eq input d.input atInput.symm)))
    derived

end Ranged

/-! ## Saturation exactly where the calls are finite -/

section Check

variable {σ : Type} [DecidableEq σ]

/-- **A question with finitely many answers by itself**: only clauses that answer once may answer it, or only clauses that
answer with one of finitely many values. -/
def answeredAlone (program : List Clause) (single ranged : ℕ → Bool) (index passed : ℕ) : Bool :=
  match program[index]?.bind fun c => c.body[passed]? with
  | some (.ask relation input _) =>
      (targets program relation input).all single || (targets program relation input).all ranged
  | _ => false

/-- **The check of finite answers**: each question to a relation in `within` descends through the stages, or has finitely
many answers by itself. -/
def answersCheck (stages : List (Stage σ)) (single ranged : ℕ → Bool) (within settled : List ℕ) (program : List Clause)
    (seeded top : List ℕ) : Bool :=
  singleCheck single program && rangedCheck ranged program &&
    orderedCheck stages (answeredAlone program single ranged) within settled program seeded top

variable {R : Relations} {program : List Clause} {single ranged : ℕ → Bool} {stages : List (Stage σ)}
  {within settled seeded top : List ℕ}

/-- The answers of a question with finitely many answers by itself are finitely many. -/
theorem answeredAlone_finite (unique : singleCheck single program = true) (bounded : rangedCheck ranged program = true)
    {index passed relation : ℕ} {c : Clause} {input output : Tm} (found : program[index]? = some c)
    (goalFound : c.body[passed]? = some (.ask relation input output))
    (alone : answeredAlone program single ranged index passed = true) (θ : ℕ → Expr) :
    {y | Derives R program relation (inst θ input) y}.Finite := by
  simp only [answeredAlone, found, Option.bind_some, goalFound, Bool.or_eq_true] at alone
  exact alone.elim (fun marked => single_finite unique marked θ) fun marked => ranged_finite bounded marked θ

omit [DecidableEq σ] in
/-- A call from a term is of a relation in `within` or settled. -/
theorem relevant_of_ordered {exempt : ℕ → ℕ → Bool} (ordered : Ordered R stages exempt within settled program seeded top)
    {x : Expr} {relation : ℕ} {v : Expr} (called : Called R program seeded top x relation v) :
    relation ∈ within ∨ relation ∈ settled := by
  induction called with
  | seed inSeeds => exact ordered.seeds _ inSeeds
  | hosted inTop found _ _ goalFound _ => exact (ordered.hosted _ inTop _ found).1 _ (mem_asked goalFound)
  | called found _ goalFound _ ih =>
      exact ih.elim (fun inside => (ordered.closed _ _ found inside).1 _ (mem_asked goalFound)) fun settledCall =>
        .inr (ordered.settledClosed _ _ found settledCall _ (mem_asked goalFound))

omit [DecidableEq σ] in
/-- **Every call from a term has finitely many instances and answers** when the calls are ordered but for questions with
finitely many answers by themselves, and the settled calls from the term have them. -/
theorem answered_of_ordered {exempt : ℕ → ℕ → Bool}
    (valued : ∀ (name : ℕ) (arguments : List Expr), {value | R name arguments value}.Finite)
    (ordered : Ordered R stages exempt within settled program seeded top)
    (alone : ∀ (index passed relation : ℕ) (c : Clause) (input output : Tm) (θ : ℕ → Expr), program[index]? = some c →
      c.body[passed]? = some (.ask relation input output) → exempt index passed = true →
        {y | Derives R program relation (inst θ input) y}.Finite) {x : Expr}
    (settledAnswered : ∀ relation ∈ settled, ∀ v : Expr, Called R program seeded top x relation v →
      Answered R program (relation, v)) :
    ∀ call : ℕ × Expr, Called R program seeded top x call.1 call.2 → Answered R program call := by
  intro call called
  rcases relevant_of_ordered ordered called with inside | settledCall
  · refine answered_of_steps (reach := fun call => Called R program seeded top x call.1 call.2 ∧ call.1 ∈ within)
      (byRankings_wf program (stages.map Stage.ranking)) (fun call next here asks => ?_)
      (fun call here index c found same => (ordered.closed index c found (same ▸ here.2)).2) valued call ⟨called, inside⟩
    have calledNext := called_of_asks here.1 asks
    rcases relevant_of_ordered ordered calledNext with inNext | settledNext
    · obtain ⟨index, c, found, same, θ, passed, input, output, atInput, goalFound, before, atNext⟩ := asks
      rcases ordered.descends index c found (same ▸ here.2) θ passed next.1 input output goalFound inNext before with
        isExempt | lower
      · exact .inr (atNext ▸ alone index passed next.1 c input output θ found goalFound isExempt)
      · rw [atNext, same, atInput] at lower
        exact .inl ⟨lower, calledNext, inNext⟩
    · exact .inr (settledAnswered next.1 settledNext next.2 calledNext).2
  · exact settledAnswered call.1 settledCall call.2 called

/-- **A passing check gives every call from a term finitely many instances and answers**, when the settled calls from the
term have them. -/
theorem answered_of_check (valued : ∀ (name : ℕ) (arguments : List Expr), {value | R name arguments value}.Finite)
    (checked : answersCheck stages single ranged within settled program seeded top = true) {x : Expr}
    (settledAnswered : ∀ relation ∈ settled, ∀ v : Expr, Called R program seeded top x relation v →
      Answered R program (relation, v)) :
    ∀ call : ℕ × Expr, Called R program seeded top x call.1 call.2 → Answered R program call := by
  simp only [answersCheck, Bool.and_eq_true] at checked
  obtain ⟨⟨unique, bounded⟩, orderedChecked⟩ := checked
  exact answered_of_ordered valued (ordered_of_check orderedChecked) (fun _ _ _ _ _ _ θ found goalFound isExempt =>
    answeredAlone_finite unique bounded found goalFound isExempt θ) settledAnswered

/-- **The tables at a term are finite exactly when finitely many calls are made from it**, when the check of finite answers
passes. -/
theorem finiteTables_iff_calls (valued : ∀ (name : ℕ) (arguments : List Expr), {value | R name arguments value}.Finite)
    (checked : answersCheck stages single ranged within settled program seeded top = true) {x : Expr}
    (settledAnswered : ∀ relation ∈ settled, ∀ v : Expr, Called R program seeded top x relation v →
      Answered R program (relation, v)) :
    FiniteTables R program seeded top x ↔
      {call : ℕ × Expr | Called R program seeded top x call.1 call.2}.Finite := by
  refine ⟨fun finite => finite.1, fun calls => finiteTables_of_calls calls
    (answered_of_check valued checked settledAnswered) (fun index inTop c found => ?_) valued⟩
  simp only [answersCheck, Bool.and_eq_true] at checked
  exact ((ordered_of_check (R := R) checked.2).hosted index inTop c found).2

end Check

/-! ## The run rule by rule -/

section Runs

variable {σ : Type} [DecidableEq σ] {stages : List (Stage σ)} {single ranged : ℕ → Bool} {within : List ℕ}

/-- **The run rule by rule saturates exactly at the terms from which finitely many calls are made**, when the check of
finite answers passes with the library of unification settled. -/
theorem perRule_saturates_iff_of_libraryAnswersCheck (relEnv : RelationEnv) {language : LanguageDef.Source}
    {supply : List String} {program : List Clause} (computed : EquationRules.clausesOf language supply = .ok program)
    (checked : answersCheck stages single ranged within librarySettled (Compiler.perRuleProgram language program) []
      (Compiler.hostedIndices language program) = true) (terms : Expr → Prop) :
    Saturation.Saturates (DemandRules.premiseRelations relEnv language) terms
        (Compiler.perRuleRules language program) ↔
      ∀ x, terms x → {call : ℕ × Expr | Called (DemandRules.premiseRelations relEnv language)
        (Compiler.perRuleProgram language program) [] (Compiler.hostedIndices language program) x call.1 call.2}.Finite := by
  refine saturates_iff.trans (forall_congr' fun x => imp_congr_right fun _ => ?_)
  exact finiteTables_iff_calls (premiseRelations_finite relEnv language) checked fun relation inside v _ =>
    ⟨(librarySettled_finite relEnv computed relation inside v).1, (librarySettled_finite relEnv computed relation inside v).2.1⟩

end Runs

/-! ## Controls -/

namespace Controls

open Mettapedia.GSLT.Compilation.Hosting.Premises.Saturation.Controls (tower tower_injective)
open Mettapedia.GSLT.Compilation.Hosting.Premises.DescentCheck.Controls (noConditions noConditions_finite)
open Mettapedia.GSLT.Compilation.Hosting.Premises.DescentLimits.Controls (feed feed_not_finiteTables count count_derives)
open Mettapedia.GSLT.Compilation.Hosting.Premises.WeightedStages.Controls (measured)

/-- No value has finitely many calls settled for it. -/
theorem nothingAnswered {program : List Clause} {x : Expr} : ∀ relation ∈ ([] : List ℕ), ∀ v : Expr,
    Called noConditions program [0] [] x relation v → Answered noConditions program (relation, v) :=
  fun _ inside => absurd inside List.not_mem_nil

/-- A stage that counts nothing, with the first clause above the second. -/
def feedStage : Stage Unit :=
  { measured ⟨fun _ => 0, fun _ => (0, 0, ()), fun _ => ⟨0, (0, ()), (0, ())⟩, fun _ => []⟩ with
    level := fun index => if index = 0 then 1 else 0 }

/-- **The check of finite answers passes** for `hd x ⇝ t if wr x ⇝ y, hd y ⇝ t` with `wr x ⇝ s(x)`: each of its clauses
answers once, though its calls grow. -/
theorem feed_answersCheck :
    answersCheck [feedStage] (fun _ => true) (fun _ => false) [0] [] feed [0] [] = true := by
  decide

/-- **Its tables are finite exactly at the terms from which finitely many calls are made.** -/
theorem feed_finiteTables_iff (x : Expr) : FiniteTables noConditions feed [0] [] x ↔
    {call : ℕ × Expr | Called noConditions feed [0] [] x call.1 call.2}.Finite :=
  finiteTables_iff_calls noConditions_finite feed_answersCheck nothingAnswered

/-- **Positive: at a symbol the one call is the term itself**, so the tables are finite. -/
theorem feed_finiteTables_symbol (k : ℕ) : FiniteTables noConditions feed [0] [] (.sym k) := by
  refine (feed_finiteTables_iff _).mpr ((Set.finite_singleton ((0 : ℕ), Expr.sym k)).subset ?_)
  rintro ⟨relation, v⟩ called
  have only : relation = 0 ∧ v = .sym k := by
    simp only [Set.mem_ofPred_eq] at called
    induction called with
    | seed inSeeds => exact ⟨List.mem_singleton.mp inSeeds, rfl⟩
    | hosted inTop => exact absurd inTop List.not_mem_nil
    | @called index c passed relation input output θ found _ goalFound _ ih =>
        match index, found with
        | 0, found =>
            obtain rfl := Option.some.inj found
            exact absurd ih.2 (by simp [DescentLimits.Controls.feedClause])
        | 1, found =>
            obtain rfl := Option.some.inj found
            exact absurd ih.2 (by simp [DescentLimits.Controls.wrapClause])
        | _ + 2, found => simp [feed] at found
  exact Set.mem_singleton_iff.mpr (Prod.ext only.1 only.2)

/-- **Negative: from `hd a` the calls never end**, and the tables are infinite. -/
theorem feed_calls_infinite : ¬ {call : ℕ × Expr |
    Called noConditions feed [0] [] (.app (.sym 40) (tower 0)) call.1 call.2}.Finite :=
  fun calls => feed_not_finiteTables noConditions ((feed_finiteTables_iff _).mpr calls)

/-- **A generator fails the check of finite answers** for every list of stages, every marks and every set of relations: its
one call has infinitely many answers. -/
theorem count_answersFails {σ : Type} [DecidableEq σ] (stages : List (Stage σ)) (single ranged : ℕ → Bool)
    (within : List ℕ) : answersCheck stages single ranged within [] count [0] [] = false := by
  cases checked : answersCheck stages single ranged within [] count [0] [] with
  | false => rfl
  | true =>
      have answered := answered_of_check noConditions_finite checked nothingAnswered (0, .sym 20)
        (.seed List.mem_cons_self)
      exact absurd answered.2 (Set.infinite_of_injective_forall_mem (f := tower) tower_injective
        fun n => count_derives noConditions n)

end Controls

#print axioms finiteTables_of_calls
#print axioms unique_of_check
#print axioms answer_mem_values
#print axioms finiteTables_iff_calls
#print axioms perRule_saturates_iff_of_libraryAnswersCheck
#print axioms Controls.feed_answersCheck
#print axioms Controls.feed_finiteTables_symbol
#print axioms Controls.feed_calls_infinite
#print axioms Controls.count_answersFails

end Mettapedia.GSLT.Compilation.Hosting.Premises.FiniteCalls
