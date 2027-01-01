module

public import Mettapedia.GSLT.Compilation.Uniform.EquationRules
public import Mettapedia.GSLT.Compilation.Hosting.Measures

/-!
# The demand run, measured: what holding the whole term in one row costs

The uniform compiler hosts a presentation as the run of its clauses (`DemandTransformation.runRules`,
`EquationRules.compile`): one `current` row holds the whole object term, the rules of the demand transformation read
rows and make rows, and a commit, the one rule that takes, replaces the current row by an answer. The hosting is
correct (`CompiledGSLT.compile_correct`). This module measures it by `Hosting.Measures`. Every statement is about
`runRules program moves` for every program and every list of move relations, so about the compiler's output for
every language (`compile_runRules`).

**What a firing does** (`fired_cases`). It adds one row, which is no current row and at most one stage above a row
of the store, or it replaces a current row by an answer the store holds at it.

**Rows are never removed** (`fired_residue`, `reached_keeps`). No firing removes a row that is no current row or
changes the number of current rows. Such rows carry nothing of the hosted term: a store at a row is at any other
row once its current row is exchanged (`atRow_exchange`), and the image of the row, a proper part of the store, is
at the row, so they are residue (`HoldsResidue`: `atRow_holdsResidue`; the image itself holds none,
`image_holds_no_residue`). Control: a commit alone leaves the size of the store (`commit_keeps_card`), so the store
does not grow at every move; it grows at every firing that is no commit, and a move from the image of a row leaves
residue (`moved_holdsResidue`). From the image of a row every run that fires leaves the store larger
(`image_run_grows`), and every row the run has been at leaves an answer for good (`visited_leaves_answer`): a run
that has been at `n` other rows ends at a store of more than `n` rows (`visited_rows_remain`,
`Controls.visited_remains`).

**A move costs four firings and leaves three rows** (`four_firings`, `move_costs_four`): from the image of a row, a
store that holds another current row is reached by at least four firings and holds at least four rows. Four is
reached by a clause without goals, by its seed, entry, exit and commit (`premiseFree_four`,
`Controls.four_exactly`). **The compiler's moves cost eight.** Its two move clauses each begin by asking a relation,
the step relation or the equation relation (`compile_asksFirst`), and where every move clause does, a move costs at
least eight firings and leaves at least seven rows beside the current one (`eight_firings`, `move_costs_eight`): the
seed, the entry of the move clause, the demand of the asked relation, the entry and the exit of a clause of it, the
answer read, the exit of the move clause, and the commit. Eight is reached where the asked relation has a clause
without goals (`Controls.eight_exactly`), and the hypothesis is needed (`Controls.twoFacts_not_asksFirst`). Both
bounds are instances of one statement about a grading of the rows (`Grading`, `graded_firings`); the clauses
without goals have no grading of height four (`Controls.twoFacts_no_grading_four`).

**The hosting is not uniform.** The number of current rows is kept by every firing (`reached_keeps`), a store at a
row has one (`atRow_currentCount`), so the union of two stores at rows is at no row (`union_at_no_row`,
`demandRun_not_parallelIsUnion`), and no relation that keeps the count relates the image of a row to the union of
two images (`image_not_union`); equality and convertibility by the run keep it (`currentCount_convertible`). So no
`UniformTranslation` into the run sends each term to the image of a row (`no_uniformTranslation_oneCurrent`).
Behaviourally the union of two images is their sum without interaction: it reaches a current row exactly when one
of the two rows reaches it by moves (`union_succeeds_iff`), while the image of a row reaches what the row reaches
(`image_succeeds_iff`). So no relation that respects reachable success relates the image of a composition to the
union of the images of its parts, wherever the parts interact (`image_not_union_of_interaction`,
`no_uniformTranslation_of_interaction`). The target itself is closed beside: a firing is a firing beside any rows
(`fires_closedBeside`).

**On the step the run targets** (`RuleSyntax.step` of the program of the run at one frame, `runProgram`). An admitted
firing that takes, takes one occurrence, whose row is a current row, and reads one, an answer at that row
(`taking_firing`): its footprint holds the whole hosted term twice. At a state that reads as a store at a row, one
occurrence is current (`oneCurrent_of_atRow`), so any two admitted firings that take, take the same occurrence
(`taking_firings_take_one`); neither is admitted after the other (`taking_firings_conflict`, which asks for no
transport), and they are independent in no transport (`taking_firings_not_independent`). A firing whose result is at
another row takes (`completes_takes`), so the hosting completes no two moves in either order
(`demandRun_completes_no_two_moves`) and preserves the interchange of no two moves in any transport
(`demandRun_preserves_no_interchange`). The hypotheses are inhabited: at a state that holds two answers at its row,
two commits are admitted (`commit_admitted`, `Controls.two_commits_clash`), and the step has a transport
(`identityTransport`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.DemandRun

open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface (Transport)
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits (Enabled disjoint_taken_fire)
open NamesOnTheStep (Expr)
open RuleSyntax
open RuleSyntax.Presentation.Schematic
open RuleSyntax.Machines
open RuleSyntax.ComputedConditions (RuleWithCondition Condition Relations RelationStep relationEvaluation relationGraph
  programSystem specialized rows relationCorrespondence matches_of_admitted readsBag_backward_determined
  readsBag_forward_determined relations_fragment makesDetermined_of_writes relationStep_iff at_mem_specialized)
open NullsOnTheStep.ParallelClosed (ParallelCalculus UniformTranslation ClosedBeside)
open Mettapedia.GSLT.Coordination.ConsensusNumbers (WeakBarb reflTransGen_par)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open Mettapedia.GSLT.Compilation.Uniform
open Mettapedia.GSLT.Compilation.Uniform.DemandTransformation
open RootRewritesOnTheStep (symTerm)

variable {R : Relations} {program : List Clause} {moves : List ℕ}

/-! ## Rows by kind -/

/-- Whether a row is a current row. -/
def isCurrent : Expr → Bool
  | .app (.sym k) _ => k == 7
  | _ => false

@[simp] theorem isCurrent_current (x : Expr) : isCurrent (current x) = true := rfl

@[simp] theorem isCurrent_demand (relation : ℕ) (x : Expr) : isCurrent (demand relation x) = false := rfl

@[simp] theorem isCurrent_answer (relation : ℕ) (x y : Expr) : isCurrent (answer relation x y) = false := rfl

@[simp] theorem isCurrent_supplementary (key : ℕ) (values : Expr) :
    isCurrent (supplementary key values) = false := rfl

theorem isCurrent_iff {row : Expr} : isCurrent row = true ↔ ∃ x, row = current x := by
  constructor
  · intro holds
    cases row with
    | app f a =>
        cases f with
        | sym k =>
            have seven : k = 7 := by simpa [isCurrent] using holds
            exact ⟨a, by rw [seven]; rfl⟩
        | _ => simp [isCurrent] at holds
    | _ => simp [isCurrent] at holds
  · rintro ⟨x, rfl⟩
    rfl

/-- **The stage of a row** in a run from the row of a term: a demand is asked first, a supplementary row follows a
demand, and an answer follows a supplementary row. -/
def stage : Expr → ℕ
  | .app (.sym k) _ => if k = 8 then 1 else if k = 10 then 2 else if k = 9 then 3 else 0
  | _ => 0

@[simp] theorem stage_current (x : Expr) : stage (current x) = 0 := rfl

@[simp] theorem stage_demand (relation : ℕ) (x : Expr) : stage (demand relation x) = 1 := rfl

@[simp] theorem stage_supplementary (key : ℕ) (values : Expr) : stage (supplementary key values) = 2 := rfl

@[simp] theorem stage_answer (relation : ℕ) (x y : Expr) : stage (answer relation x y) = 3 := rfl

/-! ## The rules of a run, by shape -/

/-- **A grading of the rows of a run**, of height `k`: a current row has rank zero, an answer of a relation the run
moves along has rank at least `k`, and every rule but a commit takes nothing, reads rows and makes one row, which is
no current row and at most one rank above a row it reads. -/
structure Grading (program : List Clause) (moves : List ℕ) (rank : Expr → ℕ) (k : ℕ) : Prop where
  current : ∀ x : Expr, rank (current x) = 0
  answer : ∀ relation ∈ moves, ∀ x y : Expr, k ≤ rank (answer relation x y)
  rules : ∀ ρ ∈ runRules program moves,
    (∃ (read : List Tm) (made : Tm) (conditions : List (Condition ℕ Tm)), ρ = readRule read [made] conditions ∧
      ∀ θ : ℕ → Expr, isCurrent (inst θ made) = false ∧
        ∃ q ∈ read, rank (inst θ made) ≤ rank (inst θ q) + 1) ∨
      ∃ relation ∈ moves, ρ = commitRule relation

/-- **The rules of a run by shape.** A rule takes nothing, reads rows and makes one row, which is no current row and
at most one stage above a row it reads; or it is a commit. -/
theorem runRules_shape {ρ : RuleWithCondition ℕ Tm} (inside : ρ ∈ runRules program moves) :
    (∃ (read : List Tm) (made : Tm) (conditions : List (Condition ℕ Tm)), ρ = readRule read [made] conditions ∧
      ∀ θ : ℕ → Expr, isCurrent (inst θ made) = false ∧
        ∃ q ∈ read, stage (inst θ made) ≤ stage (inst θ q) + 1) ∨
      ∃ relation ∈ moves, ρ = commitRule relation := by
  simp only [runRules, List.mem_append, List.mem_map] at inside
  rcases inside with (⟨relation, -, rfl⟩ | ⟨relation, member, rfl⟩) | inDemand
  · exact .inl ⟨_, _, _, rfl, fun θ => ⟨by simp, _, List.mem_singleton_self _, by simp⟩⟩
  · exact .inr ⟨relation, member, rfl⟩
  · obtain ⟨index, c, -, rfl | rfl | ⟨passed, g, -, inGoal⟩⟩ := mem_demandRules inDemand
    · exact .inl ⟨_, _, _, rfl, fun θ => ⟨by simp, _, List.mem_singleton_self _, by simp⟩⟩
    · exact .inl ⟨_, _, _, rfl, fun θ => ⟨by simp, _, List.mem_singleton_self _, by simp⟩⟩
    · cases g with
      | query condition =>
          rw [goalRules, List.mem_singleton] at inGoal
          subst inGoal
          exact .inl ⟨_, _, _, rfl, fun θ => ⟨by simp, _, List.mem_singleton_self _, by simp⟩⟩
      | ask relation input output =>
          simp only [goalRules, List.mem_cons, List.not_mem_nil, or_false] at inGoal
          rcases inGoal with rfl | rfl
          · exact .inl ⟨_, _, _, rfl, fun θ => ⟨by simp, _, List.mem_singleton_self _, by simp⟩⟩
          · exact .inl ⟨_, _, _, rfl, fun θ => ⟨by simp, _, List.mem_cons_self, by simp⟩⟩

/-- A rule that reads rows and makes one row fires by adding the row. -/
theorem readRule_fires_one {read : List Tm} {made : Tm} {conditions : List (Condition ℕ Tm)} {θ : ℕ → Expr}
    {bag : Multiset Expr} (reads : ∀ q ∈ read, inst θ q ∈ bag)
    (holds : ∀ c ∈ conditions, R c.name (c.arguments.map (inst θ)) (inst θ c.value)) :
    RelationStep R (readRule read [made] conditions) bag (inst θ made ::ₘ bag) := by
  have fired := readRule_fires (R := R) (produce := [made]) reads holds
  simpa using fired

/-- A rule that reads rows and makes one row fires beside a current row. -/
theorem readRule_fires_beside {read : List Tm} {made : Tm} {conditions : List (Condition ℕ Tm)} {θ : ℕ → Expr}
    {x : Expr} {rest : Multiset Expr} (reads : ∀ q ∈ read, inst θ q ∈ current x ::ₘ rest)
    (holds : ∀ c ∈ conditions, R c.name (c.arguments.map (inst θ)) (inst θ c.value)) :
    RelationStep R (readRule read [made] conditions) (current x ::ₘ rest) (current x ::ₘ inst θ made ::ₘ rest) := by
  have fired := readRule_fires_one (R := R) (made := made) reads holds
  rwa [Multiset.cons_swap] at fired

/-- **The stages grade every run**, at height three. -/
theorem stage_grading : Grading program moves stage 3 :=
  ⟨stage_current, fun _ _ x y => by rw [stage_answer], fun _ inside => runRules_shape inside⟩

/-- **What a firing of a graded run does.** It adds one row, which is no current row and at most one rank above a
row of the store; or it replaces a current row by an answer that the store holds at it. -/
theorem fired_graded {rank : Expr → ℕ} {k : ℕ} (grading : Grading program moves rank k)
    {ρ : RuleWithCondition ℕ Tm} (inside : ρ ∈ runRules program moves) {bag next : Multiset Expr}
    (fired : RelationStep R ρ bag next) :
    (∃ made : Expr, next = made ::ₘ bag ∧ isCurrent made = false ∧ ∃ q ∈ bag, rank made ≤ rank q + 1) ∨
      ∃ relation ∈ moves, ∃ (x y : Expr) (rest : Multiset Expr), bag = current x ::ₘ rest ∧
        answer relation x y ∈ rest ∧ next = current y ::ₘ rest := by
  rcases grading.rules ρ inside with ⟨read, made, conditions, rfl, shape⟩ | ⟨relation, member, rfl⟩
  · obtain ⟨θ, reads, -, rfl⟩ := readRule_fired fired
    obtain ⟨notCurrent, q, inRead, ranked⟩ := shape θ
    exact .inl ⟨inst θ made, by simp, notCurrent, inst θ q, reads q inRead, ranked⟩
  · obtain ⟨θ, rest, bagIs, answered, rfl⟩ := commitRule_fired fired
    exact .inr ⟨relation, member, θ 0, θ 1, rest, bagIs, answered, rfl⟩

/-- **What a firing of a run does.** It adds one row, which is no current row and at most one stage above a row of
the store; or it replaces a current row by an answer that the store holds at it. -/
theorem fired_cases {ρ : RuleWithCondition ℕ Tm} (inside : ρ ∈ runRules program moves) {bag next : Multiset Expr}
    (fired : RelationStep R ρ bag next) :
    (∃ made : Expr, next = made ::ₘ bag ∧ isCurrent made = false ∧ ∃ q ∈ bag, stage made ≤ stage q + 1) ∨
      ∃ relation ∈ moves, ∃ (x y : Expr) (rest : Multiset Expr), bag = current x ::ₘ rest ∧
        answer relation x y ∈ rest ∧ next = current y ::ₘ rest :=
  fired_graded stage_grading inside fired

/-! ## A finer grading, where every move clause begins by asking -/

/-- **Every move clause begins by asking**: the first goal of every clause of a relation the run moves along is a
question to a relation. -/
def AsksFirst (program : List Clause) (moves : List ℕ) : Prop :=
  ∀ c ∈ program, c.relation ∈ moves →
    ∃ (relation : ℕ) (input output : Tm) (rest : List Goal), c.body = .ask relation input output :: rest

/-- The rank of a supplementary row of the clause `index` that passed `passed` goals: two at the entry of a move
clause, six later in a move clause, four in another clause. -/
def supplementaryRank (program : List Clause) (moves : List ℕ) (index passed : ℕ) : ℕ :=
  match program[index]? with
  | some c => if c.relation ∈ moves then (if passed = 0 then 2 else 6) else 4
  | none => 4

/-- **The rank of a row** in a run whose move clauses begin by asking: a current row; the demand of a move relation;
the entry of a move clause; the demand of another relation; a supplementary row of another clause; an answer of
another relation; a later supplementary row of a move clause; an answer of a move relation. -/
def rank (program : List Clause) (moves : List ℕ) : Expr → ℕ
  | .app (.sym k) (.app (.sym n) _) =>
      if k = 8 then (if n ∈ moves then 1 else 3)
      else if k = 9 then (if n ∈ moves then 7 else 5)
      else if k = 10 then supplementaryRank program moves (Nat.unpair n).1 (Nat.unpair n).2
      else 0
  | _ => 0

theorem rank_current (x : Expr) : rank program moves (current x) = 0 := by
  cases x with
  | app f a => cases f <;> rfl
  | _ => rfl

theorem rank_demand (relation : ℕ) (x : Expr) :
    rank program moves (demand relation x) = if relation ∈ moves then 1 else 3 := rfl

theorem rank_answer (relation : ℕ) (x y : Expr) :
    rank program moves (answer relation x y) = if relation ∈ moves then 7 else 5 := rfl

theorem rank_supplementary (index passed : ℕ) (values : Expr) :
    rank program moves (supplementary (Nat.pair index passed) values) =
      supplementaryRank program moves index passed := by
  show supplementaryRank program moves (Nat.unpair (Nat.pair index passed)).1
    (Nat.unpair (Nat.pair index passed)).2 = _
  rw [Nat.unpair_pair]

theorem supplementaryRank_found {index : ℕ} {c : Clause} (found : program[index]? = some c) (passed : ℕ) :
    supplementaryRank program moves index passed =
      if c.relation ∈ moves then (if passed = 0 then 2 else 6) else 4 := by
  simp [supplementaryRank, found]

theorem two_le_supplementaryRank (index passed : ℕ) : 2 ≤ supplementaryRank program moves index passed := by
  unfold supplementaryRank
  split
  · split_ifs <;> omega
  · omega

/-- **The ranks grade a run whose move clauses begin by asking**, at height seven. -/
theorem rank_grading (asks : AsksFirst program moves) : Grading program moves (rank program moves) 7 where
  current := rank_current
  answer := fun relation member x y => by rw [rank_answer, ite_eq_left member]
  rules := by
    intro ρ inside
    simp only [runRules, List.mem_append, List.mem_map] at inside
    rcases inside with (⟨relation, member, rfl⟩ | ⟨relation, member, rfl⟩) | inDemand
    · refine .inl ⟨_, _, _, rfl, fun θ => ⟨by simp, _, List.mem_singleton_self _, ?_⟩⟩
      simp only [inst_demandRow, inst_currentRow, rank_demand, rank_current, ite_eq_left member]
      omega
    · exact .inr ⟨relation, member, rfl⟩
    · obtain ⟨index, c, found, rfl | rfl | ⟨passed, g, goalFound, inGoal⟩⟩ := mem_demandRules inDemand
      · refine .inl ⟨_, _, _, rfl, fun θ => ⟨by simp, _, List.mem_singleton_self _, ?_⟩⟩
        simp only [inst_supplementaryRow, inst_demandRow, rank_supplementary, supplementaryRank_found found,
          rank_demand]
        split_ifs <;> omega
      · refine .inl ⟨_, _, _, rfl, fun θ => ⟨by simp, _, List.mem_singleton_self _, ?_⟩⟩
        simp only [inst_supplementaryRow, inst_answerRow, rank_supplementary, supplementaryRank_found found,
          rank_answer]
        by_cases move : c.relation ∈ moves
        · obtain ⟨relation, input, output, rest, bodyIs⟩ := asks c (List.mem_of_getElem? found) move
          have long : c.body.length ≠ 0 := by
            rw [bodyIs]
            simp
          simp only [ite_eq_left move, ite_eq_right long]
          omega
        · simp only [ite_eq_right move]
          omega
      · cases g with
        | query condition =>
            rw [goalRules, List.mem_singleton] at inGoal
            subst inGoal
            refine .inl ⟨_, _, _, rfl, fun θ => ⟨by simp, _, List.mem_singleton_self _, ?_⟩⟩
            simp only [inst_supplementaryRow, rank_supplementary, supplementaryRank_found found]
            by_cases move : c.relation ∈ moves
            · obtain ⟨relation, input, output, rest, bodyIs⟩ := asks c (List.mem_of_getElem? found) move
              have later : passed ≠ 0 := by
                rintro rfl
                rw [bodyIs] at goalFound
                simp at goalFound
              simp only [ite_eq_left move, ite_eq_right later, ite_eq_right (Nat.succ_ne_zero passed)]
              omega
            · simp only [ite_eq_right move]
              omega
        | ask relation input output =>
            simp only [goalRules, List.mem_cons, List.not_mem_nil, or_false] at inGoal
            rcases inGoal with rfl | rfl
            · refine .inl ⟨_, _, _, rfl, fun θ => ⟨by simp, _, List.mem_singleton_self _, ?_⟩⟩
              simp only [inst_supplementaryRow, inst_demandRow, rank_supplementary, rank_demand]
              have two := two_le_supplementaryRank (program := program) (moves := moves) index passed
              split_ifs <;> omega
            · refine .inl ⟨_, _, _, rfl, fun θ =>
                ⟨by simp, _, List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩⟩
              simp only [inst_supplementaryRow, inst_answerRow, rank_supplementary, supplementaryRank_found found,
                rank_answer]
              split_ifs <;> omega

/-- One firing of a run on a store. -/
def Fires (R : Relations) (program : List Clause) (moves : List ℕ) (bag next : Multiset Expr) : Prop :=
  ∃ ρ ∈ runRules program moves, RelationStep R ρ bag next

theorem fires_iff_step {bag next : Multiset Expr} :
    Fires R program moves bag next ↔ (bagSystem R (runRules program moves)).Step bag next := Iff.rfl

theorem reflTransGen_of_multiStep {bag final : Multiset Expr}
    (steps : (bagSystem R (runRules program moves)).MultiStep bag final) :
    Relation.ReflTransGen (Fires R program moves) bag final :=
  multiStep_rec (S := bagSystem R (runRules program moves))
    (fun (bag final : Multiset Expr) => Relation.ReflTransGen (Fires R program moves) bag final)
    (fun _ => .refl) (fun head _ later => .head head later) steps

/-! ## Rows are never removed, and the current rows are counted -/

/-- The number of current rows of a store. -/
def currentCount (bag : Multiset Expr) : ℕ := bag.countP fun row => isCurrent row = true

/-- **The rows of a store that are no current row.** -/
def residue (bag : Multiset Expr) : Multiset Expr := bag.filter fun row => isCurrent row = false

theorem currentCount_cons_current (x : Expr) (bag : Multiset Expr) :
    currentCount (current x ::ₘ bag) = currentCount bag + 1 :=
  Multiset.countP_cons_of_pos _ (isCurrent_current x)

theorem currentCount_cons_of_not {row : Expr} (notCurrent : isCurrent row = false) (bag : Multiset Expr) :
    currentCount (row ::ₘ bag) = currentCount bag :=
  Multiset.countP_cons_of_neg _ (by simp [notCurrent])

theorem residue_cons_current (x : Expr) (bag : Multiset Expr) : residue (current x ::ₘ bag) = residue bag :=
  Multiset.filter_cons_of_neg _ (by simp)

theorem residue_cons_of_not {row : Expr} (notCurrent : isCurrent row = false) (bag : Multiset Expr) :
    residue (row ::ₘ bag) = row ::ₘ residue bag :=
  Multiset.filter_cons_of_pos _ notCurrent

theorem currentCount_add (first second : Multiset Expr) :
    currentCount (first + second) = currentCount first + currentCount second :=
  Multiset.countP_add _ _ _

/-- The image of a row has one current row. -/
theorem currentCount_image (x : Expr) : currentCount ({current x} : Multiset Expr) = 1 := by
  show currentCount (current x ::ₘ 0) = 1
  rw [currentCount_cons_current]
  rfl

/-- A path of the run is a run of its firings. -/
theorem reflTransGen_of_path {bag final : Multiset Expr}
    (path : ExecutionPath (bagSystem R (runRules program moves)) bag final) :
    Relation.ReflTransGen (Fires R program moves) bag final := by
  induction path with
  | refl _ => exact .refl
  | cons first _ ih => exact .head first.down ih

/-- **No firing of a run removes a row that is no current row, or changes the number of current rows.** It adds
one such row, or it adds none and keeps the size of the store. -/
theorem fired_residue {bag next : Multiset Expr} (fired : Fires R program moves bag next) :
    currentCount next = currentCount bag ∧
      ((∃ made, residue next = made ::ₘ residue bag ∧ next.card = bag.card + 1) ∨
        (residue next = residue bag ∧ next.card = bag.card)) := by
  obtain ⟨ρ, inside, fired⟩ := fired
  rcases fired_cases inside fired with ⟨made, rfl, notCurrent, -⟩ | ⟨relation, -, x, y, rest, rfl, -, rfl⟩
  · exact ⟨currentCount_cons_of_not notCurrent bag,
      .inl ⟨made, residue_cons_of_not notCurrent bag, Multiset.card_cons _ _⟩⟩
  · exact ⟨by rw [currentCount_cons_current, currentCount_cons_current],
      .inr ⟨by rw [residue_cons_current, residue_cons_current], by rw [Multiset.card_cons, Multiset.card_cons]⟩⟩

/-- **Along a run, the current rows keep their number, no other row is removed, and the store does not shrink.** -/
theorem reached_keeps {bag final : Multiset Expr} (run : Relation.ReflTransGen (Fires R program moves) bag final) :
    currentCount final = currentCount bag ∧ residue bag ≤ residue final ∧ bag.card ≤ final.card := by
  induction run with
  | refl => exact ⟨rfl, le_rfl, le_rfl⟩
  | tail _ last ih =>
      obtain ⟨count, residueLe, cardLe⟩ := ih
      obtain ⟨countLast, ⟨made, residueIs, cardIs⟩ | ⟨residueIs, cardIs⟩⟩ := fired_residue last
      · exact ⟨countLast.trans count, residueLe.trans (by rw [residueIs]; exact Multiset.le_cons_self _ _),
          cardLe.trans (by omega)⟩
      · exact ⟨countLast.trans count, residueLe.trans residueIs.ge, cardLe.trans cardIs.ge⟩

/-- **Stores convertible by the run have the same number of current rows.** -/
theorem currentCount_convertible {first second : Multiset Expr}
    (convertible : Relation.EqvGen (Fires R program moves) first second) :
    currentCount first = currentCount second := by
  induction convertible with
  | rel _ _ fired => exact (fired_residue fired).1.symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ one two => exact one.trans two

/-- **Control: a commit alone keeps the size of the store**, so a move from a store that holds its answer leaves no
new row. -/
theorem commit_keeps_card {relation : ℕ} (member : relation ∈ moves) (x y : Expr) (rest : Multiset Expr)
    (answered : answer relation x y ∈ rest) :
    Fires R program moves (current x ::ₘ rest) (current y ::ₘ rest) ∧
      (current y ::ₘ rest).card = (current x ::ₘ rest).card := by
  have fired := commitRule_fires (R := R) (relation := relation) (θ := fun n => if n = 0 then x else y)
    (rest := rest) (by simpa using answered)
  simp only [one_ne_zero, ite_false, ite_true] at fired
  exact ⟨⟨commitRule relation,
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨relation, member, rfl⟩)), fired⟩,
    by rw [Multiset.card_cons, Multiset.card_cons]⟩

/-! ## Stores at rows -/

/-- The image of a row: the store that holds it as its one current row. -/
theorem atRow_image (x : Expr) : AtRow R program x ({current x} : Multiset Expr) :=
  ⟨0, rfl, fun _ inside => absurd inside (Multiset.notMem_zero _), fun row inside => by
    rw [Multiset.mem_singleton.mp inside]
    exact rowSound_current x⟩

theorem atRow_currentCount {x : Expr} {bag : Multiset Expr} (at_ : AtRow R program x bag) : currentCount bag = 1 := by
  obtain ⟨rest, rfl, quiet, -⟩ := at_
  have none : currentCount rest = 0 := Multiset.countP_eq_zero.mpr fun row inside holds => by
    obtain ⟨y, rfl⟩ := isCurrent_iff.mp holds
    exact quiet _ inside y rfl
  rw [currentCount_cons_current, none]

theorem atRow_current_mem {x : Expr} {bag : Multiset Expr} (at_ : AtRow R program x bag) : current x ∈ bag := by
  obtain ⟨rest, rfl, -, -⟩ := at_
  exact Multiset.mem_cons_self _ _

/-- A store at a row holds no other current row. -/
theorem atRow_current_unique {x y : Expr} {bag : Multiset Expr} (at_ : AtRow R program x bag)
    (inside : current y ∈ bag) : y = x := by
  obtain ⟨rest, rfl, quiet, -⟩ := at_
  rcases Multiset.mem_cons.mp inside with same | inRest
  · exact current_inj.mp same
  · exact absurd rfl (quiet _ inRest y)

/-- **The rows that are no current row carry nothing of the hosted term**: a store at a row is at any other row
once its current row is exchanged. -/
theorem atRow_exchange {x : Expr} {rest : Multiset Expr} (at_ : AtRow R program x (current x ::ₘ rest)) (y : Expr) :
    AtRow R program y (current y ::ₘ rest) := by
  obtain ⟨rest', bagIs, quiet, sound⟩ := at_
  obtain rfl : rest = rest' := (Multiset.cons_inj_right _).mp bagIs
  exact ⟨rest, rfl, quiet, fun row inside => by
    rcases Multiset.mem_cons.mp inside with rfl | inRest
    · exact rowSound_current y
    · exact sound row (Multiset.mem_cons_of_mem inRest)⟩

/-- **Every row of a store at a row but its current row is residue**: the image of the row is a proper part of the
store, and it is at the row. -/
theorem atRow_holdsResidue {x : Expr} {bag : Multiset Expr} (at_ : AtRow R program x bag)
    (more : bag ≠ {current x}) : HoldsResidue (AtRow R program) (· < ·) x bag :=
  ⟨{current x}, lt_of_le_of_ne (Multiset.singleton_le.mpr (atRow_current_mem at_)) (Ne.symm more), atRow_image x⟩

/-- **Control: the image of a row holds no residue.** -/
theorem image_holds_no_residue (x : Expr) :
    ¬ HoldsResidue (AtRow R program) (· < ·) x ({current x} : Multiset Expr) := by
  rintro ⟨part, smaller, at_⟩
  exact smaller.ne (le_antisymm smaller.le (Multiset.singleton_le.mpr (atRow_current_mem at_)))

/-- **The union of two stores at rows is at no row.** -/
theorem union_at_no_row {x y : Expr} {first second : Multiset Expr} (atFirst : AtRow R program x first)
    (atSecond : AtRow R program y second) (z : Expr) : ¬ AtRow R program z (first + second) := by
  intro atUnion
  have count := atRow_currentCount atUnion
  rw [currentCount_add, atRow_currentCount atFirst, atRow_currentCount atSecond] at count
  exact absurd count (by decide)

/-- **The demand run absorbs no equation between different terms**, whatever the injective map of terms to rows:
the image of the row of one term is not at the row of the other. -/
theorem demandRun_absorbs_no_equation {S : Type*} (row : S → Expr) (injective : Function.Injective row)
    (equal : S → S → Prop) {s t : S} (equation : equal s t) (different : s ≠ t) :
    ¬ AbsorbsEquations (fun (term : S) (bag : Multiset Expr) => AtRow R program (row term) bag) equal := fun absorbs =>
  different (injective (current_inj.mp (Multiset.mem_singleton.mp
    (atRow_current_mem (absorbs equation (atRow_image (row s)))))).symm)

/-- **For the demand run, parallel composition is not store union**, whatever composes the rows. -/
theorem demandRun_not_parallelIsUnion (par : Expr → Expr → Expr) :
    ¬ ParallelIsUnion (AtRow R program) par (· + ·) (fun _ _ => True) := fun union =>
  union_at_no_row (atRow_image (.sym 0)) (atRow_image (.sym 0)) _
    (union (atRow_image (R := R) (program := program) (.sym 0)) (atRow_image (.sym 0)) trivial)

/-- **No relation that keeps the number of current rows relates the image of a row to the union of two images.** -/
theorem image_not_union (same : Multiset Expr → Multiset Expr → Prop)
    (counts : ∀ first second, same first second → currentCount first = currentCount second) (x y z : Expr) :
    ¬ same ({current z} : Multiset Expr) ({current x} + {current y}) := by
  intro related
  have count := counts _ _ related
  rw [currentCount_add, currentCount_image, currentCount_image, currentCount_image] at count
  exact absurd count (by decide)

/-! ## The run as a calculus with a parallel composition -/

/-- A firing of a rule on a store is a firing beside any rows. -/
theorem relationStep_beside {ρ : RuleWithCondition ℕ Tm} {bag next : Multiset Expr}
    (fired : RelationStep R ρ bag next) (beside : Multiset Expr) :
    RelationStep R ρ (bag + beside) (next + beside) := by
  obtain ⟨θ, rest, split, reads, equations, conditions, rfl⟩ := fired
  exact ⟨θ, rest + beside, by rw [← add_assoc, split],
    fun q inside => Multiset.mem_add.mpr (.inl (reads q inside)), equations, conditions, add_assoc _ _ _⟩

/-- **The run is closed beside**: a firing of a store is a firing of the store beside any rows. -/
theorem fires_closedBeside : ClosedBeside (Fires R program moves) (· + ·) :=
  fun _ _ beside ⟨ρ, inside, fired⟩ => ⟨ρ, inside, relationStep_beside fired beside⟩

/-- **The run as a calculus with a parallel composition**: stores under the firings of the run, composed by union,
with a success observation and a static equivalence. -/
def runCalculus (R : Relations) (program : List Clause) (moves : List ℕ) (success : Multiset Expr → Prop)
    (same : Multiset Expr → Multiset Expr → Prop) : ParallelCalculus.{0} where
  Term := Multiset Expr
  step := Fires R program moves
  par := (· + ·)
  composable := fun _ _ => True
  success := success
  same := same

/-- **No uniform translation into the run sends each term to a store with one current row**, when the static
equivalence keeps the number of current rows. -/
theorem no_uniformTranslation_oneCurrent {L : ParallelCalculus.{0}} {success : Multiset Expr → Prop}
    {same : Multiset Expr → Multiset Expr → Prop}
    (counts : ∀ first second, same first second → currentCount first = currentCount second)
    (τ : UniformTranslation L (runCalculus R program moves success same))
    (oneCurrent : ∀ s, currentCount (τ.map s) = 1) {s s' : L.Term} (composable : L.composable s s') : False := by
  have count := counts _ _ (τ.homomorphic s s' composable)
  have union : currentCount ((runCalculus R program moves success same).par (τ.map s) (τ.map s')) = 2 :=
    (currentCount_add (τ.map s) (τ.map s')).trans (by rw [oneCurrent, oneCurrent])
  rw [oneCurrent, union] at count
  exact absurd count (by decide)

/-! ## The union of two images never interacts -/

/-- Every firing of a run from a store whose rows state what they say leaves such a store, each of whose current
rows is a current row of the store or one move from one. -/
theorem fired_current {bag next : Multiset Expr} (sound : ∀ row ∈ bag, RowSound R program row)
    (fired : Fires R program moves bag next) :
    (∀ row ∈ next, RowSound R program row) ∧
      ∀ y, current y ∈ next → current y ∈ bag ∨ ∃ x, current x ∈ bag ∧ Moves R program moves x y := by
  obtain ⟨ρ, inRules, fired⟩ := fired
  simp only [runRules, List.mem_append, List.mem_map] at inRules
  rcases inRules with (⟨relation, -, rfl⟩ | ⟨relation, member, rfl⟩) | inDemand
  · obtain ⟨θ, -, -, rfl⟩ := readRule_fired fired
    refine ⟨fun row inside => ?_, fun y inside => .inl ?_⟩
    · rcases Multiset.mem_add.mp inside with inAdded | inBag
      · rw [added_single inAdded, inst_demandRow]
        exact rowSound_demand _ _
      · exact sound row inBag
    · rcases Multiset.mem_add.mp inside with inAdded | inBag
      · have same := added_single inAdded
        rw [inst_demandRow] at same
        exact absurd same.symm (demand_ne_current _ _ _)
      · exact inBag
  · obtain ⟨θ, rest, rfl, answered, rfl⟩ := commitRule_fired fired
    refine ⟨fun row inside => ?_, fun y inside => ?_⟩
    · rcases Multiset.mem_cons.mp inside with rfl | inRest
      · exact rowSound_current _
      · exact sound row (Multiset.mem_cons_of_mem inRest)
    · rcases Multiset.mem_cons.mp inside with same | inRest
      · obtain rfl := current_inj.mp same
        exact .inr ⟨θ 0, Multiset.mem_cons_self _ _, relation, member,
          (sound _ (Multiset.mem_cons_of_mem answered)).1 relation (θ 0) (θ 1) rfl⟩
      · exact .inl (Multiset.mem_cons_of_mem inRest)
  · obtain ⟨added, rfl, addedSound⟩ := fired_sound inDemand sound fired
    refine ⟨fun row inside => ?_, fun y inside => .inl ?_⟩
    · rcases Multiset.mem_add.mp inside with inAdded | inBag
      · exact (addedSound row inAdded).1
      · exact sound row inBag
    · rcases Multiset.mem_add.mp inside with inAdded | inBag
      · exact absurd rfl ((addedSound _ inAdded).2 y)
      · exact inBag

/-- **Every current row a run reaches is reached by moves from a current row of its start.** -/
theorem current_reached {bag final : Multiset Expr} (sound : ∀ row ∈ bag, RowSound R program row)
    (run : Relation.ReflTransGen (Fires R program moves) bag final) :
    (∀ row ∈ final, RowSound R program row) ∧
      ∀ y, current y ∈ final → ∃ x, current x ∈ bag ∧ Relation.ReflTransGen (Moves R program moves) x y := by
  induction run with
  | refl => exact ⟨sound, fun y inside => ⟨y, inside, .refl⟩⟩
  | tail _ last ih =>
      obtain ⟨soundMiddle, reached⟩ := ih
      obtain ⟨soundLast, currents⟩ := fired_current soundMiddle last
      refine ⟨soundLast, fun y inside => ?_⟩
      rcases currents y inside with inMiddle | ⟨x', inMiddle, moved⟩
      · exact reached y inMiddle
      · obtain ⟨x, inBag, path⟩ := reached x' inMiddle
        exact ⟨x, inBag, path.tail moved⟩

/-- **Every path of moves is a run**, from any store at its first row to a store at its last. -/
theorem reaches_of_moves {x y : Expr} (path : Relation.ReflTransGen (Moves R program moves) x y) :
    ∀ {bag : Multiset Expr}, AtRow R program x bag →
      ∃ final, Relation.ReflTransGen (Fires R program moves) bag final ∧ AtRow R program y final := by
  induction path with
  | refl => exact fun at_ => ⟨_, .refl, at_⟩
  | tail _ moved ih =>
      intro bag at_
      obtain ⟨middle, run, atMiddle⟩ := ih at_
      obtain ⟨final, steps, atFinal⟩ := forward atMiddle moved
      exact ⟨final, run.trans (reflTransGen_of_multiStep steps), atFinal⟩

/-- **The image of a row reaches a current row exactly when the row reaches it by moves.** -/
theorem image_succeeds_iff {same : Multiset Expr → Multiset Expr → Prop} {z w : Expr} :
    (runCalculus R program moves (fun bag => current w ∈ bag) same).Succeeds ({current z} : Multiset Expr) ↔
      Relation.ReflTransGen (Moves R program moves) z w := by
  constructor
  · rintro ⟨final, run, inside⟩
    obtain ⟨x, inImage, path⟩ := (current_reached (fun row member => by
      rw [Multiset.mem_singleton.mp member]
      exact rowSound_current z) run).2 w inside
    obtain rfl := current_inj.mp (Multiset.mem_singleton.mp inImage)
    exact path
  · intro path
    obtain ⟨final, run, atFinal⟩ := reaches_of_moves path (atRow_image z)
    exact ⟨final, run, atRow_current_mem atFinal⟩

/-- **The union of two images is their sum without interaction**: it reaches a current row exactly when one of the
two rows reaches it by moves. -/
theorem union_succeeds_iff {same : Multiset Expr → Multiset Expr → Prop} {x y w : Expr} :
    (runCalculus R program moves (fun bag => current w ∈ bag) same).Succeeds
        (({current x} : Multiset Expr) + {current y}) ↔
      Relation.ReflTransGen (Moves R program moves) x w ∨ Relation.ReflTransGen (Moves R program moves) y w := by
  constructor
  · rintro ⟨final, run, inside⟩
    obtain ⟨v, inUnion, path⟩ := (current_reached (fun row member => by
      rcases Multiset.mem_add.mp member with inFirst | inSecond
      · rw [Multiset.mem_singleton.mp inFirst]
        exact rowSound_current x
      · rw [Multiset.mem_singleton.mp inSecond]
        exact rowSound_current y) run).2 w inside
    rcases Multiset.mem_add.mp inUnion with inFirst | inSecond
    · obtain rfl := current_inj.mp (Multiset.mem_singleton.mp inFirst)
      exact .inl path
    · obtain rfl := current_inj.mp (Multiset.mem_singleton.mp inSecond)
      exact .inr path
  · rintro (path | path)
    · obtain ⟨final, run, atFinal⟩ := reaches_of_moves path (atRow_image (R := R) (program := program) x)
      exact ⟨final + {current y}, reflTransGen_par fires_closedBeside {current y} run,
        Multiset.mem_add.mpr (.inl (atRow_current_mem atFinal))⟩
    · obtain ⟨final, run, atFinal⟩ := reaches_of_moves path (atRow_image (R := R) (program := program) y)
      have beside : Relation.ReflTransGen (Fires R program moves) (({current y} : Multiset Expr) + {current x})
          (final + {current x}) := reflTransGen_par fires_closedBeside {current x} run
      rw [add_comm ({current y} : Multiset Expr) {current x}] at beside
      exact ⟨final + {current x}, beside, Multiset.mem_add.mpr (.inl (atRow_current_mem atFinal))⟩

/-- **Where two rows interact, no relation that respects reachable success relates the image of their composition
to the union of their images.** The row `z` of the composition reaches `w` by moves, and neither part does. -/
theorem image_not_union_of_interaction {same : Multiset Expr → Multiset Expr → Prop} {x y z w : Expr}
    (respects : ∀ first second, same first second →
      ((runCalculus R program moves (fun bag => current w ∈ bag) same).Succeeds first ↔
        (runCalculus R program moves (fun bag => current w ∈ bag) same).Succeeds second))
    (together : Relation.ReflTransGen (Moves R program moves) z w)
    (first : ¬ Relation.ReflTransGen (Moves R program moves) x w)
    (second : ¬ Relation.ReflTransGen (Moves R program moves) y w) :
    ¬ same ({current z} : Multiset Expr) ({current x} + {current y}) := fun related =>
  ((union_succeeds_iff.mp ((respects _ _ related).mp (image_succeeds_iff.mpr together))).elim first second)

/-- **No uniform translation into the run sends terms to the images of their rows, where two composed terms
interact**: the row of their composition reaches a row that neither of their rows reaches. -/
theorem no_uniformTranslation_of_interaction {L : ParallelCalculus.{0}}
    {same : Multiset Expr → Multiset Expr → Prop} {w : Expr}
    (respects : ∀ first second, same first second →
      ((runCalculus R program moves (fun bag => current w ∈ bag) same).Succeeds first ↔
        (runCalculus R program moves (fun bag => current w ∈ bag) same).Succeeds second))
    (τ : UniformTranslation L (runCalculus R program moves (fun bag => current w ∈ bag) same))
    (row : L.Term → Expr) (image : ∀ s, τ.map s = ({current (row s)} : Multiset Expr)) {s s' : L.Term}
    (composable : L.composable s s')
    (together : Relation.ReflTransGen (Moves R program moves) (row (L.par s s')) w)
    (first : ¬ Relation.ReflTransGen (Moves R program moves) (row s) w)
    (second : ¬ Relation.ReflTransGen (Moves R program moves) (row s') w) : False := by
  have related := τ.homomorphic s s' composable
  rw [image, image s, image s'] at related
  exact image_not_union_of_interaction respects together first second related

/-! ## A move costs four firings and leaves three rows -/

/-- What `n` firings from the image of a row leave, under a grading of height `k`: rows of rank at most `n`; for
`n ≤ k` no other current row; and at least `min n k + 1` rows. -/
def Early (rank : Expr → ℕ) (k : ℕ) (x : Expr) (n : ℕ) (bag : Multiset Expr) : Prop :=
  (∀ row ∈ bag, rank row ≤ n) ∧ (n ≤ k → ∀ y, current y ∈ bag → y = x) ∧ min n k + 1 ≤ bag.card

theorem early_image {rank : Expr → ℕ} {k : ℕ} (grading : Grading program moves rank k) (x : Expr) :
    Early rank k x 0 ({current x} : Multiset Expr) :=
  ⟨fun row inside => by rw [Multiset.mem_singleton.mp inside, grading.current],
    fun _ y inside => current_inj.mp (Multiset.mem_singleton.mp inside), by simp⟩

theorem early_fired {rank : Expr → ℕ} {k : ℕ} (grading : Grading program moves rank k) {x : Expr} {n : ℕ}
    {bag next : Multiset Expr} (early : Early rank k x n bag) (fired : Fires R program moves bag next) :
    Early rank k x (n + 1) next := by
  obtain ⟨ranked, currents, size⟩ := early
  obtain ⟨ρ, inside, fired⟩ := fired
  rcases fired_graded grading inside fired with ⟨made, rfl, notCurrent, q, inBag, step⟩ |
    ⟨relation, member, x', y, rest, rfl, answered, rfl⟩
  · refine ⟨fun row member => ?_, fun small y member => ?_, ?_⟩
    · rcases Multiset.mem_cons.mp member with rfl | inBag'
      · exact step.trans (Nat.succ_le_succ (ranked q inBag))
      · exact (ranked row inBag').trans (Nat.le_succ n)
    · rcases Multiset.mem_cons.mp member with same | inBag'
      · rw [← same, isCurrent_current] at notCurrent
        cases notCurrent
      · exact currents (by omega) y inBag'
    · rw [Multiset.card_cons]
      omega
  · have late : k ≤ n :=
      (grading.answer relation member x' y).trans (ranked _ (Multiset.mem_cons_of_mem answered))
    refine ⟨fun row member => ?_, fun small => absurd small (by omega), ?_⟩
    · rcases Multiset.mem_cons.mp member with rfl | inRest
      · rw [grading.current]
        exact Nat.zero_le _
      · exact (ranked row (Multiset.mem_cons_of_mem inRest)).trans (Nat.le_succ n)
    · rw [Multiset.card_cons] at size ⊢
      omega

theorem early_path {rank : Expr → ℕ} {k : ℕ} (grading : Grading program moves rank k) {x : Expr} :
    ∀ {bag final : Multiset Expr} (path : ExecutionPath (bagSystem R (runRules program moves)) bag final) (n : ℕ),
      Early rank k x n bag → Early rank k x (n + path.length) final := by
  intro bag final path
  induction path with
  | refl _ => exact fun n early => early
  | cons first rest ih =>
      intro n early
      have later := ih (n + 1) (early_fired grading early first.down)
      show Early rank k x (n + (rest.length + 1)) _
      rw [show n + (rest.length + 1) = n + 1 + rest.length by omega]
      exact later

/-- **A move costs one firing more than the height of a grading, and leaves as many rows.** From the image of a
row, a store that holds another current row is reached by at least `k + 1` firings, and holds at least `k + 1`
rows. -/
theorem graded_firings {rank : Expr → ℕ} {k : ℕ} (grading : Grading program moves rank k) {x y : Expr}
    {final : Multiset Expr}
    (path : ExecutionPath (bagSystem R (runRules program moves)) ({current x} : Multiset Expr) final)
    (moved : current y ∈ final) (other : y ≠ x) : k + 1 ≤ path.length ∧ k + 1 ≤ final.card := by
  have early := early_path grading path 0 (early_image grading x)
  rw [Nat.zero_add] at early
  obtain ⟨-, currents, size⟩ := early
  have late : k + 1 ≤ path.length := by
    by_contra short
    exact other (currents (by omega) y moved)
  exact ⟨late, by omega⟩

/-- **A move costs four firings and leaves three rows.** From the image of a row, a store that holds another
current row is reached by at least four firings, and holds at least four rows. -/
theorem four_firings {x y : Expr} {final : Multiset Expr}
    (path : ExecutionPath (bagSystem R (runRules program moves)) ({current x} : Multiset Expr) final)
    (moved : current y ∈ final) (other : y ≠ x) : 4 ≤ path.length ∧ 4 ≤ final.card :=
  graded_firings stage_grading path moved other

/-- **Where every move clause begins by asking, a move costs eight firings and leaves seven rows**: the seed, the
entry of the move clause, the demand of the relation it asks, the entry and the exit of a clause of that relation,
the answer read, the exit of the move clause, and the commit. -/
theorem eight_firings (asks : AsksFirst program moves) {x y : Expr} {final : Multiset Expr}
    (path : ExecutionPath (bagSystem R (runRules program moves)) ({current x} : Multiset Expr) final)
    (moved : current y ∈ final) (other : y ≠ x) : 8 ≤ path.length ∧ 8 ≤ final.card :=
  graded_firings (rank_grading asks) path moved other

/-- **A move leaves residue**: from the image of a row, every store at another row holds residue. -/
theorem moved_holdsResidue {x y : Expr} {final : Multiset Expr}
    (path : ExecutionPath (bagSystem R (runRules program moves)) ({current x} : Multiset Expr) final)
    (at_ : AtRow R program y final) (other : y ≠ x) : HoldsResidue (AtRow R program) (· < ·) y final :=
  atRow_holdsResidue at_ fun single => by
    have size := (four_firings path (atRow_current_mem at_) other).2
    rw [single, Multiset.card_singleton] at size
    omega

/-- **Every row but the row itself costs at least four firings from the image of a row**, for the relation of
the hosting. -/
theorem move_costs_four {x y : Expr} (other : y ≠ x) :
    CostsAtLeast (source := equalityGSLT Expr (Moves R program moves))
      (target := bagSystem R (runRules program moves)) (AtRow R program) y ({current x} : Multiset Expr) 4 :=
  fun _ path atFinal => (four_firings path (atRow_current_mem atFinal) other).1

/-- **Where every move clause begins by asking, every row but the row itself costs at least eight firings from the
image of a row.** -/
theorem move_costs_eight (asks : AsksFirst program moves) {x y : Expr} (other : y ≠ x) :
    CostsAtLeast (source := equalityGSLT Expr (Moves R program moves))
      (target := bagSystem R (runRules program moves)) (AtRow R program) y ({current x} : Multiset Expr) 8 :=
  fun _ path atFinal => (eight_firings asks path (atRow_current_mem atFinal) other).1

/-! ## Every row a run has been at leaves an answer -/

/-- **From the image of a row, every run that fires leaves the store larger.** -/
theorem image_run_grows {x : Expr} {final : Multiset Expr}
    (path : ExecutionPath (bagSystem R (runRules program moves)) ({current x} : Multiset Expr) final)
    (fires : 0 < path.length) : 1 < final.card := by
  have grading : Grading program moves stage 3 := stage_grading
  have early := early_path grading path 0 (early_image grading x)
  rw [Nat.zero_add] at early
  have size := early.2.2
  omega

/-- Every current row of a run from the image of a row is the row itself, or the store holds an answer of a move
relation at it. -/
theorem current_answered {x : Expr} {bag : Multiset Expr}
    (run : Relation.ReflTransGen (Fires R program moves) ({current x} : Multiset Expr) bag) :
    ∀ y, current y ∈ bag → y = x ∨ ∃ relation ∈ moves, ∃ z, answer relation z y ∈ bag := by
  induction run with
  | refl => exact fun y inside => .inl (current_inj.mp (Multiset.mem_singleton.mp inside))
  | tail _ fired ih =>
      obtain ⟨ρ, inside, fired⟩ := fired
      intro y member
      rcases fired_cases inside fired with ⟨made, rfl, notCurrent, -⟩ |
        ⟨relation, inMoves, x', y', rest, rfl, answered, rfl⟩
      · rcases Multiset.mem_cons.mp member with same | inBag
        · rw [← same, isCurrent_current] at notCurrent
          cases notCurrent
        · rcases ih y inBag with same | ⟨relation, inMoves, z, answered⟩
          · exact .inl same
          · exact .inr ⟨relation, inMoves, z, Multiset.mem_cons_of_mem answered⟩
      · rcases Multiset.mem_cons.mp member with same | inRest
        · obtain rfl := current_inj.mp same
          exact .inr ⟨relation, inMoves, x', Multiset.mem_cons_of_mem answered⟩
        · rcases ih y (Multiset.mem_cons_of_mem inRest) with same | ⟨relation', inMoves', z, answered'⟩
          · exact .inl same
          · refine .inr ⟨relation', inMoves', z, ?_⟩
            rcases Multiset.mem_cons.mp answered' with same | inRest'
            · exact absurd same (answer_ne_current _ _ _ _)
            · exact Multiset.mem_cons_of_mem inRest'

/-- **A row the run has been at leaves an answer for good**: a run from the image of a row that was at another row
holds, at every later store, an answer of a move relation at it. -/
theorem visited_leaves_answer {x y : Expr} {mid final : Multiset Expr}
    (before : Relation.ReflTransGen (Fires R program moves) ({current x} : Multiset Expr) mid)
    (at_ : current y ∈ mid) (other : y ≠ x)
    (after : Relation.ReflTransGen (Fires R program moves) mid final) :
    ∃ relation ∈ moves, ∃ z, answer relation z y ∈ residue final := by
  rcases current_answered before y at_ with same | ⟨relation, inMoves, z, answered⟩
  · exact absurd same other
  · exact ⟨relation, inMoves, z, Multiset.mem_of_le (reached_keeps after).2.1
      (Multiset.mem_filter.mpr ⟨answered, isCurrent_answer _ _ _⟩)⟩

/-- The output of an answer row. -/
def answerOutput : Expr → Expr
  | .app (.sym k) (.app (.sym _) (.app _ y)) => if k = 9 then y else .sym 0
  | _ => .sym 0

@[simp] theorem answerOutput_answer (relation : ℕ) (x y : Expr) : answerOutput (answer relation x y) = y := rfl

/-- **The store holds a row for every row the run has been at**: a run from the image of a row that has been at
`n` other rows ends at a store of more than `n` rows. Control: a row visited again adds nothing
(`commit_keeps_card`). -/
theorem visited_rows_remain {x : Expr} {final : Multiset Expr}
    (run : Relation.ReflTransGen (Fires R program moves) ({current x} : Multiset Expr) final)
    {visited : List Expr} (distinct : visited.Nodup)
    (each : ∀ y ∈ visited, y ≠ x ∧ ∃ mid,
      Relation.ReflTransGen (Fires R program moves) ({current x} : Multiset Expr) mid ∧ current y ∈ mid ∧
        Relation.ReflTransGen (Fires R program moves) mid final) :
    visited.length + 1 ≤ final.card := by
  have below : (visited : Multiset Expr) ≤ (residue final).map answerOutput :=
    (Multiset.le_iff_subset (Multiset.coe_nodup.mpr distinct)).mpr fun y inside => by
      obtain ⟨other, mid, before, at_, after⟩ := each y (Multiset.mem_coe.mp inside)
      obtain ⟨relation, -, z, answered⟩ := visited_leaves_answer before at_ other after
      exact Multiset.mem_map.mpr ⟨_, answered, answerOutput_answer relation z y⟩
  have size := Multiset.card_le_card below
  rw [Multiset.coe_card, Multiset.card_map] at size
  have count := (reached_keeps run).1
  rw [currentCount_image] at count
  have split : final.card = currentCount final + (residue final).card := by
    rw [currentCount, residue, ← Multiset.countP_eq_card_filter]
    simpa using Multiset.card_eq_countP_add_countP (fun row => isCurrent row = true) final
  omega

/-- **A clause without goals moves in exactly four firings**: its seed, its entry, its exit and the commit. -/
theorem premiseFree_four {index : ℕ} {c : Clause} (found : program[index]? = some c) (premiseFree : c.body = [])
    (member : c.relation ∈ moves) (θ : ℕ → Expr) :
    ∃ (final : Multiset Expr)
      (path : ExecutionPath (bagSystem R (runRules program moves))
        ({current (inst θ c.input)} : Multiset Expr) final),
      path.length = 4 ∧ AtRow R program (inst θ c.output) final := by
  have noGoals : c.body.length = 0 := by rw [premiseFree]; rfl
  have inDemand : ∀ ρ ∈ demandRules program, ρ ∈ runRules program moves :=
    fun ρ inside => List.mem_append_right _ inside
  have seedIn : seedRule c.relation ∈ runRules program moves :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨c.relation, member, rfl⟩))
  have commitIn : commitRule c.relation ∈ runRules program moves :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨c.relation, member, rfl⟩))
  have seeded : RelationStep R (seedRule c.relation) ({current (inst θ c.input)} : Multiset Expr)
      (demand c.relation (inst θ c.input) ::ₘ {current (inst θ c.input)}) :=
    readRule_fires_one (R := R) (θ := fun _ => inst θ c.input) (read := [currentRow (.var 0)])
      (made := demandRow c.relation (.var 0)) (conditions := [])
      (fun q inside => by rw [List.mem_singleton.mp inside]; simp)
      (fun _ inside => absurd inside List.not_mem_nil)
  have entered : RelationStep R (entryRule index c)
      (demand c.relation (inst θ c.input) ::ₘ {current (inst θ c.input)})
      (supplementary (Nat.pair index 0) (inst θ (valuesTerm (boundAt c 0))) ::ₘ
        demand c.relation (inst θ c.input) ::ₘ {current (inst θ c.input)}) :=
    readRule_fires_one (R := R) (θ := θ) (read := [demandRow c.relation c.input])
      (made := supplementaryRow index 0 (valuesTerm (boundAt c 0))) (conditions := [])
      (fun q inside => by rw [List.mem_singleton.mp inside]; simp)
      (fun _ inside => absurd inside List.not_mem_nil)
  have exited : RelationStep R (exitRule index c)
      (supplementary (Nat.pair index 0) (inst θ (valuesTerm (boundAt c 0))) ::ₘ
        demand c.relation (inst θ c.input) ::ₘ {current (inst θ c.input)})
      (answer c.relation (inst θ c.input) (inst θ c.output) ::ₘ
        supplementary (Nat.pair index 0) (inst θ (valuesTerm (boundAt c 0))) ::ₘ
        demand c.relation (inst θ c.input) ::ₘ {current (inst θ c.input)}) := by
    have fired := readRule_fires_one (R := R) (θ := θ)
      (read := [supplementaryRow index c.body.length (valuesTerm (boundAt c c.body.length))])
      (made := answerRow c.relation c.input c.output) (conditions := [])
      (bag := supplementary (Nat.pair index 0) (inst θ (valuesTerm (boundAt c 0))) ::ₘ
        demand c.relation (inst θ c.input) ::ₘ {current (inst θ c.input)})
      (fun q inside => by rw [List.mem_singleton.mp inside, noGoals]; simp)
      (fun _ inside => absurd inside List.not_mem_nil)
    exact fired
  have reshaped : (answer c.relation (inst θ c.input) (inst θ c.output) ::ₘ
        supplementary (Nat.pair index 0) (inst θ (valuesTerm (boundAt c 0))) ::ₘ
        demand c.relation (inst θ c.input) ::ₘ ({current (inst θ c.input)} : Multiset Expr)) =
      current (inst θ c.input) ::ₘ (answer c.relation (inst θ c.input) (inst θ c.output) ::ₘ
        supplementary (Nat.pair index 0) (inst θ (valuesTerm (boundAt c 0))) ::ₘ
        demand c.relation (inst θ c.input) ::ₘ 0) := by
    rw [← Multiset.cons_zero (current (inst θ c.input)), Multiset.cons_swap (demand _ _),
      Multiset.cons_swap (supplementary _ _), Multiset.cons_swap (answer _ _ _)]
  have committed := commitRule_fires (R := R) (relation := c.relation)
    (θ := fun n => if n = 0 then inst θ c.input else inst θ c.output)
    (rest := answer c.relation (inst θ c.input) (inst θ c.output) ::ₘ
        supplementary (Nat.pair index 0) (inst θ (valuesTerm (boundAt c 0))) ::ₘ
        demand c.relation (inst θ c.input) ::ₘ 0) (by simp)
  simp only [one_ne_zero, ite_false, ite_true] at committed
  rw [← reshaped] at committed
  refine ⟨_, .cons ⟨⟨_, seedIn, seeded⟩⟩ (.cons ⟨⟨_, inDemand _ (entryRule_mem found), entered⟩⟩
    (.cons ⟨⟨_, inDemand _ (exitRule_mem found), exited⟩⟩ (.cons ⟨⟨_, commitIn, committed⟩⟩ (.refl _)))), rfl,
    _, rfl, fun row inside y => ?_, fun row inside => ?_⟩
  · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at inside
    rcases inside with rfl | rfl | rfl
    · exact answer_ne_current _ _ _ _
    · exact supplementary_ne_current _ _ _
    · exact demand_ne_current _ _ _
  · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at inside
    rcases inside with rfl | rfl | rfl | rfl
    · exact rowSound_current _
    · exact rowSound_answer (derives_of_clause (List.mem_of_getElem? found) θ (by rw [premiseFree]; simp))
    · exact rowSound_supplementary ⟨index, 0, c, rfl, found, Nat.zero_le _, θ, rfl, by simp⟩
    · exact rowSound_demand _ _

/-! ## The compiler's output -/

/-- **The compiler's output is the run of the clauses of the canonical presentation**, along the one relation of
moves: every statement here about `runRules` is a statement about it. -/
theorem compile_runRules {language : Mettapedia.OSLF.MeTTaIL.Syntax.LanguageDef.Source} {supply : List String}
    {rules : List (RuleWithCondition ℕ Tm)} (compiled : EquationRules.compile language supply = .ok rules) :
    ∃ program, EquationRules.clausesOf language.eraseBinderMetadata supply = .ok program ∧
      rules = runRules program EquationRules.moves := by
  unfold EquationRules.compile at compiled
  cases computed : EquationRules.clausesOf language.eraseBinderMetadata supply with
  | error reason => rw [computed] at compiled; cases compiled
  | ok program =>
      rw [computed] at compiled
      exact ⟨program, rfl, by cases compiled; rfl⟩

/-- **The compiler's move clauses begin by asking**: the step relation, or the equation relation. -/
theorem compile_asksFirst {language : Mettapedia.OSLF.MeTTaIL.Syntax.LanguageDef.Source} {supply : List String}
    {program : List Clause} (computed : EquationRules.clausesOf language supply = .ok program) :
    AsksFirst program EquationRules.moves := by
  intro c member isMove
  have inMoves := (EquationRules.clausesOf_spec computed).2.1.onlyMoves c member (List.mem_singleton.mp isMove)
  simp only [EquationRules.moveClauses, List.mem_cons, List.not_mem_nil, or_false] at inMoves
  rcases inMoves with rfl | rfl
  · exact ⟨_, _, _, _, rfl⟩
  · exact ⟨_, _, _, _, rfl⟩

/-- **The collapse, of the compiler's output.** For every language the compiler accepts: each firing of its output
adds one row that is no current row, or replaces a current row by an answer of the relation of moves; along its
runs the current rows keep their number and no other row is removed; the union of two images is at no row; and from
the image of a row, another current row costs at least eight firings and leaves at least eight rows. -/
theorem compile_collapse {language : Mettapedia.OSLF.MeTTaIL.Syntax.LanguageDef.Source} {supply : List String}
    {rules : List (RuleWithCondition ℕ Tm)} (compiled : EquationRules.compile language supply = .ok rules) :
    ∃ program, EquationRules.clausesOf language.eraseBinderMetadata supply = .ok program ∧
      (∀ {ρ : RuleWithCondition ℕ Tm}, ρ ∈ rules → ∀ {bag next : Multiset Expr}, RelationStep R ρ bag next →
        (∃ made : Expr, next = made ::ₘ bag ∧ isCurrent made = false) ∨
          ∃ (x y : Expr) (rest : Multiset Expr), bag = current x ::ₘ rest ∧
            answer EquationRules.moveRelation x y ∈ rest ∧ next = current y ::ₘ rest) ∧
      (∀ {bag final : Multiset Expr}, (bagSystem R rules).MultiStep bag final →
        currentCount final = currentCount bag ∧ residue bag ≤ residue final ∧ bag.card ≤ final.card) ∧
      (∀ {x y : Expr} {first second : Multiset Expr}, AtRow R program x first → AtRow R program y second →
        ∀ z, ¬ AtRow R program z (first + second)) ∧
      ∀ {x y : Expr} {final : Multiset Expr}
        (path : ExecutionPath (bagSystem R rules) ({current x} : Multiset Expr) final),
        current y ∈ final → y ≠ x → 8 ≤ path.length ∧ 8 ≤ final.card := by
  obtain ⟨program, computed, rfl⟩ := compile_runRules compiled
  refine ⟨program, computed, fun inside _ _ fired => ?_, fun steps => reached_keeps (reflTransGen_of_multiStep steps),
    fun atFirst atSecond z => union_at_no_row atFirst atSecond z, fun path moved other =>
      eight_firings (compile_asksFirst computed) path moved other⟩
  rcases fired_cases inside fired with ⟨made, nextIs, notCurrent, -⟩ | ⟨relation, member, x, y, rest, bagIs, answered, nextIs⟩
  · exact .inl ⟨made, nextIs, notCurrent⟩
  · obtain rfl : relation = EquationRules.moveRelation := List.mem_singleton.mp member
    exact .inr ⟨x, y, rest, bagIs, answered, nextIs⟩

/-! ## On the step -/

section OnTheStep

variable {O : Type} [DecidableEq O]

/-- **The program of a run on the step**: its rules at the points of the relations. -/
abbrev runProgram (R : Relations) (program : List Clause) (moves : List ℕ) : Program (OneFrame.Terms Tm) :=
  specialized rows (relationGraph R) {ρ | ρ ∈ runRules program moves}

/-- **The hosting relation on the step**: the state reads as a store at the row. -/
def AtRowState (R : Relations) (program : List Clause) (x : Expr) (s : SState O) : Prop :=
  ∃ bag, AtRow R program x bag ∧ ReadsBag s bag

/-- A rule of the program takes nothing and makes one row, no current row; or it takes the current row and reads
an answer at it. -/
theorem runProgram_shape {r : SRule} (member : r ∈ runProgram R program moves) :
    (r.body.take = [] ∧ ∃ made : Tm, r.body.produce = [made] ∧ ∀ θ : ℕ → Expr, isCurrent (inst θ made) = false) ∨
      (r.body.take = [currentRow (.var 0)] ∧
        ∃ relation ∈ moves, r.body.read = [answerRow relation (.var 0) (.var 1)]) := by
  obtain ⟨ρ, inRules, points, -, -, rfl⟩ := RuleSyntax.ComputedConditions.mem_specialized.mp member
  rcases runRules_shape inRules with ⟨read, made, conditions, rfl, shape⟩ | ⟨relation, inMoves, rfl⟩
  · exact .inl ⟨rfl, made, rfl, fun θ => (shape θ).1⟩
  · exact .inr ⟨rfl, relation, inMoves, rfl⟩

/-- **The footprint of a firing that takes is the whole hosted term, twice.** At a state that reads as rows, an
admitted firing of the program that takes, takes one occurrence, whose row is a current row, and reads one, whose
row is an answer at that row. -/
theorem taking_firing {s : SState O} {rowsOf : O → Expr} (reads : Reads s rowsOf)
    (g : Firing O E (runProgram R program moves) s.frame)
    (admitted : (step X O E (runProgram R program moves)).Admits (s := s) g) (takes : g.selection.taken ≠ []) :
    ∃ (o a : O) (relation : ℕ) (x y : Expr), relation ∈ moves ∧ g.selection.taken = [o] ∧
      g.selection.read = [a] ∧ o ∈ s.present ∧ a ∈ s.present ∧ rowsOf o = current x ∧
      rowsOf a = answer relation x y := by
  obtain ⟨θ, takenRows, readRows, -, -⟩ := matches_of_admitted reads g admitted
  obtain ⟨-, -, enabled, -⟩ := (admits_iff g).mp admitted
  rcases runProgram_shape g.member with ⟨none, -⟩ | ⟨takeIs, relation, inMoves, readIs⟩
  · rw [none] at takenRows
    exact absurd (List.map_eq_nil_iff.mp takenRows.symm) takes
  · rw [takeIs] at takenRows
    rw [readIs] at readRows
    simp only [List.map_cons, List.map_nil] at takenRows readRows
    obtain ⟨o, takenIs, rowO⟩ := List.map_eq_singleton_iff.mp takenRows.symm
    obtain ⟨a, readIs', rowA⟩ := List.map_eq_singleton_iff.mp readRows.symm
    exact ⟨o, a, relation, θ 0, θ 1, inMoves, takenIs, readIs',
      enabled.taken_subset (List.mem_toFinset.mpr (by rw [takenIs]; exact List.mem_singleton_self o)),
      enabled.kept_subset (List.mem_toFinset.mpr (by rw [readIs']; exact List.mem_singleton_self a)),
      rowO, rowA⟩

/-- **One current occurrence**: at most one present occurrence of the state has a current row. -/
def OneCurrent (s : SState O) (rowsOf : O → Expr) : Prop :=
  ∀ o ∈ s.present, ∀ o' ∈ s.present, isCurrent (rowsOf o) = true → isCurrent (rowsOf o') = true → o = o'

omit [DecidableEq O] in
/-- **A state that reads as a store at a row has one current occurrence.** -/
theorem oneCurrent_of_atRow {s : SState O} {rowsOf : O → Expr} {bag : Multiset Expr}
    (bagIs : s.present.val.map rowsOf = bag) {x : Expr} (at_ : AtRow R program x bag) : OneCurrent s rowsOf := by
  have count := atRow_currentCount at_
  rw [← bagIs, currentCount, Multiset.countP_map] at count
  have card : (s.present.filter fun o => isCurrent (rowsOf o) = true).card = 1 := count
  obtain ⟨only, filterIs⟩ := Finset.card_eq_one.mp card
  intro o present o' present' holds holds'
  have inO : o ∈ s.present.filter fun o => isCurrent (rowsOf o) = true := Finset.mem_filter.mpr ⟨present, holds⟩
  have inO' : o' ∈ s.present.filter fun o => isCurrent (rowsOf o) = true :=
    Finset.mem_filter.mpr ⟨present', holds'⟩
  rw [filterIs, Finset.mem_singleton] at inO inO'
  exact inO.trans inO'.symm

/-- **Any two firings that take, take the same occurrence**, at a state with one current occurrence. -/
theorem taking_firings_take_one {s : SState O} {rowsOf : O → Expr} (reads : Reads s rowsOf)
    (one : OneCurrent s rowsOf) (f g : Firing O E (runProgram R program moves) s.frame)
    (admittedF : (step X O E (runProgram R program moves)).Admits (s := s) f)
    (admittedG : (step X O E (runProgram R program moves)).Admits (s := s) g)
    (takesF : f.selection.taken ≠ []) (takesG : g.selection.taken ≠ []) :
    ∃ o, f.selection.taken = [o] ∧ g.selection.taken = [o] := by
  obtain ⟨o, -, -, x, -, -, takenF, -, presentF, -, rowF, -⟩ := taking_firing reads f admittedF takesF
  obtain ⟨o', -, -, x', -, -, takenG, -, presentG, -, rowG, -⟩ := taking_firing reads g admittedG takesG
  obtain rfl := one o presentF o' presentG (by rw [rowF]; rfl) (by rw [rowG]; rfl)
  exact ⟨o, takenF, takenG⟩

/-- **Neither of two firings that take is admitted after the other**: at the result of the first, no admitted firing
has the selection of the second. No transport is asked. -/
theorem taking_firings_conflict {s : SState O} {rowsOf : O → Expr} (reads : Reads s rowsOf)
    (one : OneCurrent s rowsOf) (f g : Firing O E (runProgram R program moves) s.frame)
    (admittedF : (step X O E (runProgram R program moves)).Admits (s := s) f)
    (admittedG : (step X O E (runProgram R program moves)).Admits (s := s) g)
    (takesF : f.selection.taken ≠ []) (takesG : g.selection.taken ≠ []) :
    ¬ AdmittedAfter (s := s) (step X O E (runProgram R program moves)).toStep f g := by
  obtain ⟨o, takenF, takenG⟩ := taking_firings_take_one reads one f g admittedF admittedG takesF takesG
  refine not_admittedAfter_of_taken _ (o := o) ?_ ((mem_footprint _).mpr (.inl ?_))
  · show o ∈ f.selection.taken
    rw [takenF]
    exact List.mem_singleton_self o
  · show o ∈ g.selection.taken
    rw [takenG]
    exact List.mem_singleton_self o

/-- **Two firings that take are independent in no transport.** -/
theorem taking_firings_not_independent (T : Transport (step X O E (runProgram R program moves)).toStep)
    {s : SState O} {rowsOf : O → Expr} (reads : Reads s rowsOf) (one : OneCurrent s rowsOf)
    (f g : Firing O E (runProgram R program moves) s.frame)
    (admittedF : (step X O E (runProgram R program moves)).Admits (s := s) f)
    (admittedG : (step X O E (runProgram R program moves)).Admits (s := s) g)
    (takesF : f.selection.taken ≠ []) (takesG : g.selection.taken ≠ []) : ¬ T.Independent s f g := by
  obtain ⟨o, takenF, takenG⟩ := taking_firings_take_one reads one f g admittedF admittedG takesF takesG
  refine not_independent_of_common_take _ T (o := o) ?_ ?_
  · show o ∈ f.selection.taken
    rw [takenF]
    exact List.mem_singleton_self o
  · show o ∈ g.selection.taken
    rw [takenG]
    exact List.mem_singleton_self o

omit [DecidableEq O] in
/-- A state reads as at most one store. -/
theorem readsBag_unique {s : SState O} {first second : Multiset Expr} (readsFirst : ReadsBag s first)
    (readsSecond : ReadsBag s second) : first = second :=
  readsAs_unique readsFirst.readsAs.1 readsFirst.readsAs.2 readsSecond.readsAs.2

/-- The rules of a run of moded clauses are in the fragment the step reads as rewriting. -/
theorem runProgram_fragment (moded : ∀ c ∈ program, Moded c) :
    ∀ r ∈ runProgram R program moves, ComputedConditions.DeterminedPositive r :=
  relations_fragment (fun ρ inside => (runRules_plain moves ρ inside).1)
    (fun ρ inside => by rw [(runRules_plain moves ρ inside).2]; rfl) (runRules_restricted moded moves)

/-- **A firing whose result is at another row takes.** -/
theorem completes_takes (moded : ∀ c ∈ program, Moded c) {s : SState O} {bag : Multiset Expr}
    (reads : ReadsBag s bag) {x : Expr} (at_ : AtRow R program x bag)
    (g : Firing O E (runProgram R program moves) s.frame)
    (admitted : (step X O E (runProgram R program moves)).Admits (s := s) g) {y : Expr}
    (ends : AtRowState R program y (g.result X s)) (other : y ≠ x) : g.selection.taken ≠ [] := by
  intro none
  obtain ⟨-, ⟨-, -, takeLength, -, -, -⟩, -⟩ := (admits_iff g).mp admitted
  have takeNone : g.rule.body.take = [] := by
    rw [none] at takeLength
    exact List.length_eq_zero_iff.mp takeLength
  rcases runProgram_shape g.member with ⟨-, made, produceIs, notCurrent⟩ | ⟨takeIs, -⟩
  · obtain ⟨bag', ⟨r, inSingle, θ, rest, split, -, -, bagIs'⟩, reads'⟩ :=
      readsBag_backward_determined reads g admitted
        (makesDetermined_of_writes (runProgram_fragment moded g.rule g.member).2.2)
    obtain rfl := List.mem_singleton.mp inSingle
    rw [takeNone] at split
    have restIs : rest = bag := by simpa using split
    rw [produceIs, restIs] at bagIs'
    obtain ⟨bag'', atY, reads''⟩ := ends
    obtain rfl := readsBag_unique reads'' reads'
    have inside := atRow_current_mem atY
    rw [bagIs'] at inside
    rcases Multiset.mem_add.mp inside with inMade | inBag
    · have same : current y = inst θ made := by simpa using inMade
      have holds := notCurrent θ
      rw [← same, isCurrent_current] at holds
      cases holds
    · exact other (atRow_current_unique at_ inBag)
  · rw [takeIs] at takeNone
    cases takeNone

/-- **The hosting completes no two moves in either order**: at a state at a row, of two firings whose results are
at other rows, the second is not admitted after the first. No transport is asked. -/
theorem demandRun_completes_no_two_moves (moded : ∀ c ∈ program, Moded c) {s : SState O} {x : Expr}
    (at_ : AtRowState R program x s) {y₁ y₂ : Expr} (other₁ : y₁ ≠ x) (other₂ : y₂ ≠ x) :
    ¬ CompletesInEitherOrder (step X O E (runProgram R program moves)).toStep (AtRowState R program) y₁ y₂ s := by
  obtain ⟨bag, atBag, rowsOf, reads, bagIs⟩ := at_
  have one := oneCurrent_of_atRow bagIs atBag
  have inBag : current x ∈ s.present.val.map rowsOf := by
    rw [bagIs]
    exact atRow_current_mem atBag
  obtain ⟨o₀, present₀, row₀⟩ := Multiset.mem_map.mp inBag
  have takes : ∀ y, y ≠ x → ∀ (f : Firing O E (runProgram R program moves) s.frame)
      (admitted : (step X O E (runProgram R program moves)).Admits (s := s) f),
      AtRowState R program y (f.result X s) → o₀ ∈ f.selection.taken := by
    intro y other f admitted ends
    have taking := completes_takes moded ⟨rowsOf, reads, bagIs⟩ atBag f admitted ends other
    obtain ⟨o, -, -, x', -, -, takenIs, -, present, -, row, -⟩ := taking_firing reads f admitted taking
    obtain rfl := one o present o₀ (Finset.mem_val.mp present₀) (by rw [row]; rfl) (by rw [row₀]; rfl)
    rw [takenIs]
    exact List.mem_singleton_self o
  exact not_completesInEitherOrder_of_common_take _ (AtRowState R program) (o := o₀) (takes y₁ other₁)
    (takes y₂ other₂)

/-- **The hosting preserves the interchange of no two moves**, in any transport: at a state at a row, no two
independent firings complete two moves to other rows. -/
theorem demandRun_preserves_no_interchange (moded : ∀ c ∈ program, Moded c)
    (T : Transport (step X O E (runProgram R program moves)).toStep) {s : SState O} {x : Expr}
    (at_ : AtRowState R program x s) {y₁ y₂ : Expr} (other₁ : y₁ ≠ x) (other₂ : y₂ ≠ x) :
    ¬ PreservesInterchange (step X O E (runProgram R program moves)).toStep (AtRowState R program) T y₁ y₂ s :=
  fun preserves => demandRun_completes_no_two_moves moded at_ other₁ other₂
    (completesInEitherOrder_of_preservesInterchange _ _ T preserves)

/-- **A transport of the step of a program at one frame**, whose only isomorphisms are identities: a firing is read
at every result as itself. So the transports quantified over here exist. -/
def identityTransport (rules : Program (OneFrame.Terms Tm)) : Transport (step X O E rules).toStep where
  Iso s t := PLift (s = t)
  toStateIso i := i.down ▸ Interface.Step.StateIso.refl _
  refl _ := ⟨rfl⟩
  symm i := ⟨i.down.symm⟩
  trans i j := ⟨i.down.trans j.down⟩
  Alike f f' := f = f'
  alike_equivalence _ := ⟨Eq.refl, Eq.symm, Eq.trans⟩
  selection_alike same := congrArg _ same
  admits_alike same := same ▸ Iff.rfl
  result_alike := by
    intro s f f' same admitted admitted'
    subst same
    exact ⟨rfl⟩
  move i f := i.down ▸ f
  move_alike := by
    intro s t i f f' same
    subst same
    rfl
  move_refl _ := rfl
  move_trans := by
    rintro s t u ⟨rfl⟩ ⟨rfl⟩ f
    rfl
  move_symm := by
    rintro s t ⟨rfl⟩ f
    rfl
  selection_move := by
    rintro s t ⟨rfl⟩ f
    exact (Interface.renameSelection_refl _).symm
  admits_move := by
    rintro s t ⟨rfl⟩ f
    exact Iff.rfl
  result_move := by
    rintro s t ⟨rfl⟩ f admitted
    exact ⟨rfl⟩
  residual _ _ f := f
  selection_residual _ _ _ := rfl
  move_residual := by
    rintro s t ⟨rfl⟩ g admitted f
    rfl

/-- **A commit is admitted wherever the store holds its answer**: at a state that reads as a store at a row and
holds an answer of a move relation at it, a firing that takes is admitted, to a state at the answer. -/
theorem commit_admitted [Infinite O] (moded : ∀ c ∈ program, Moded c) {s : SState O} {x : Expr}
    {rest : Multiset Expr} (reads : ReadsBag s (current x ::ₘ rest))
    (at_ : AtRow R program x (current x ::ₘ rest)) {relation : ℕ} (member : relation ∈ moves) {y : Expr}
    (answered : answer relation x y ∈ rest) :
    ∃ g : Firing O E (runProgram R program moves) s.frame,
      (step X O E (runProgram R program moves)).Admits (s := s) g ∧ g.selection.taken ≠ [] ∧
        AtRowState R program y (g.result X s) := by
  have fired := commitRule_fires (R := R) (relation := relation) (θ := fun n => if n = 0 then x else y)
    (rest := rest) (by simpa using answered)
  simp only [one_ne_zero, ite_false, ite_true] at fired
  obtain ⟨points, lengths, onGraph, single⟩ := (relationStep_iff R _ _ _).mp fired
  have inRules : commitRule relation ∈ runRules program moves :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨relation, member, rfl⟩))
  have inProgram : (commitRule relation).at rows points ∈ runProgram R program moves :=
    at_mem_specialized inRules lengths onGraph
  obtain ⟨g, admitted, ruleIs, reads'⟩ :=
    readsBag_forward_determined inProgram (runProgram_fragment moded _ inProgram) reads single
  obtain ⟨-, ⟨-, -, takeLength, -, -, -⟩, -⟩ := (admits_iff g).mp admitted
  refine ⟨g, admitted, fun none => ?_, current y ::ₘ rest, atRow_exchange at_ y, reads'⟩
  rw [none, ruleIs] at takeLength
  cases takeLength

end OnTheStep

/-! ## Controls -/

namespace Controls

/-- A clause without goals: relation `0` holds at the rows `1` and `target`. -/
def fact (target : ℕ) : Clause := ⟨0, symTerm 1, symTerm target, []⟩

/-- Two clauses without goals at one input. -/
def twoFacts : List Clause := [fact 2, fact 3]

theorem twoFacts_moded : ∀ c ∈ twoFacts, Moded c := by
  intro c inside
  simp only [twoFacts, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl <;> exact moded_of_check (by decide)

theorem fact_derives (R : Relations) {target : ℕ} (member : fact target ∈ twoFacts) :
    Derives R twoFacts 0 (.sym 1) (.sym target) :=
  derives_of_clause (c := fact target) member (fun _ => .sym 0) (fun _ inside => absurd inside List.not_mem_nil)

/-- **Four exactly.** The first clause moves the row `1` to the row `2` in four firings, and no run from the image
of the row `1` reaches a store at the row `2` in fewer. -/
theorem four_exactly (R : Relations) :
    (∃ (final : Multiset Expr)
        (path : ExecutionPath (bagSystem R (runRules twoFacts [0])) ({current (.sym 1)} : Multiset Expr) final),
        path.length = 4 ∧ AtRow R twoFacts (.sym 2) final) ∧
      CostsAtLeast (source := equalityGSLT Expr (Moves R twoFacts [0]))
        (target := bagSystem R (runRules twoFacts [0])) (AtRow R twoFacts) (.sym 2)
        ({current (.sym 1)} : Multiset Expr) 4 :=
  ⟨premiseFree_four (program := twoFacts) (index := 0) (c := fact 2) rfl rfl (List.mem_singleton_self _)
    (fun _ => .sym 0), move_costs_four (by decide)⟩

/-- **The clauses without goals do not begin by asking**, and they move in four (`four_exactly`): the eight needs
its hypothesis. -/
theorem twoFacts_not_asksFirst : ¬ AsksFirst twoFacts [0] := by
  intro asks
  obtain ⟨relation, input, output, rest, bodyIs⟩ := asks (fact 2) List.mem_cons_self (List.mem_singleton_self _)
  simp [fact] at bodyIs

/-- A move clause with one goal: relation `0` holds where relation `1` does. -/
def asking : Clause := ⟨0, .var 0, .var 1, [.ask 1 (.var 0) (.var 1)]⟩

/-- A clause without goals of the asked relation: relation `1` holds at the rows `1` and `2`. -/
def asked : Clause := ⟨1, symTerm 1, symTerm 2, []⟩

/-- A move clause that asks, and a clause that answers it. -/
def askProgram : List Clause := [asking, asked]

theorem askProgram_asksFirst : AsksFirst askProgram [0] := by
  intro c member isMove
  simp only [askProgram, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact ⟨_, _, _, _, rfl⟩
  · simp [asked] at isMove

/-- The instance at the rows `1` and `2`. -/
def theta : ℕ → Expr
  | 0 => .sym 1
  | _ => .sym 2

@[simp] theorem theta_zero : theta 0 = .sym 1 := rfl

@[simp] theorem theta_one : theta 1 = .sym 2 := rfl

theorem asked_derives (R : Relations) : Derives R askProgram 1 (.sym 1) (.sym 2) :=
  derives_of_clause (c := asked) (List.mem_cons_of_mem _ (List.mem_singleton_self _)) theta
    (fun _ inside => absurd inside List.not_mem_nil)

theorem asking_derives (R : Relations) : Derives R askProgram 0 (.sym 1) (.sym 2) :=
  derives_of_clause (c := asking) List.mem_cons_self theta fun g inside => by
    rw [List.mem_singleton.mp inside]
    exact asked_derives R

/-- The seven rows that the move of the asking clause leaves, the last made first. -/
def askResidue : Multiset Expr :=
  answer 0 (.sym 1) (.sym 2) ::ₘ
    supplementary (Nat.pair 0 1) (.app (.sym 1) (.app (.sym 1) (.app (.sym 2) (.sym 0)))) ::ₘ
    answer 1 (.sym 1) (.sym 2) ::ₘ supplementary (Nat.pair 1 0) (.sym 0) ::ₘ demand 1 (.sym 1) ::ₘ
    supplementary (Nat.pair 0 0) (.app (.sym 1) (.sym 0)) ::ₘ demand 0 (.sym 1) ::ₘ 0

theorem askResidue_atRow (R : Relations) : AtRow R askProgram (.sym 2) (current (.sym 2) ::ₘ askResidue) := by
  refine ⟨askResidue, rfl, fun row inside y => ?_, fun row inside => ?_⟩
  · simp only [askResidue, Multiset.mem_cons, Multiset.notMem_zero, or_false] at inside
    rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · simp only [askResidue, Multiset.mem_cons, Multiset.notMem_zero, or_false] at inside
    rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rowSound_current _
    · exact rowSound_answer (asking_derives R)
    · exact rowSound_supplementary ⟨0, 1, asking, rfl, rfl, Nat.le_refl _, theta, rfl, fun g inside => by
        rw [List.mem_singleton.mp inside]
        exact asked_derives R⟩
    · exact rowSound_answer (asked_derives R)
    · exact rowSound_supplementary ⟨1, 0, asked, rfl, rfl, Nat.zero_le _, theta, rfl, by simp⟩
    · exact rowSound_demand _ _
    · exact rowSound_supplementary ⟨0, 0, asking, rfl, rfl, Nat.zero_le _, theta, rfl, by simp⟩
    · exact rowSound_demand _ _

/-- **Eight exactly.** The asking clause moves the row `1` to the row `2` in eight firings: the seed, its entry, the
demand of the asked relation, the entry and the exit of the clause that answers, the answer read, its exit, and the
commit. They leave seven rows beside the current one, and no run from the image of the row `1` reaches a store at
the row `2` in fewer. -/
theorem eight_exactly (R : Relations) :
    (∃ path : ExecutionPath (bagSystem R (runRules askProgram [0])) ({current (.sym 1)} : Multiset Expr)
        (current (.sym 2) ::ₘ askResidue), path.length = 8) ∧
      AtRow R askProgram (.sym 2) (current (.sym 2) ::ₘ askResidue) ∧
      (current (.sym 2) ::ₘ askResidue).card = 8 ∧
      CostsAtLeast (source := equalityGSLT Expr (Moves R askProgram [0]))
        (target := bagSystem R (runRules askProgram [0])) (AtRow R askProgram) (.sym 2)
        ({current (.sym 1)} : Multiset Expr) 8 := by
  have inDemand : ∀ ρ ∈ demandRules askProgram, ρ ∈ runRules askProgram [0] :=
    fun ρ inside => List.mem_append_right _ inside
  have seedIn : seedRule 0 ∈ runRules askProgram [0] :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨0, List.mem_singleton_self _, rfl⟩))
  have commitIn : commitRule 0 ∈ runRules askProgram [0] :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨0, List.mem_singleton_self _, rfl⟩))
  have foundAsking : askProgram[0]? = some asking := rfl
  have foundAsked : askProgram[1]? = some asked := rfl
  have goalFound : asking.body[0]? = some (.ask 1 (.var 0) (.var 1)) := rfl
  have noConditions : ∀ c ∈ ([] : List (Condition ℕ Tm)),
      R c.name (c.arguments.map (inst theta)) (inst theta c.value) :=
    fun _ inside => absurd inside List.not_mem_nil
  refine ⟨⟨.cons ⟨⟨_, seedIn, readRule_fires_beside (θ := theta) (x := .sym 1) (rest := 0)
      (fun q inside => by rw [List.mem_singleton.mp inside]; simp) noConditions⟩⟩
    (.cons ⟨⟨_, inDemand _ (entryRule_mem foundAsking), readRule_fires_beside (θ := theta)
      (fun q inside => by rw [List.mem_singleton.mp inside]; simp [asking]) noConditions⟩⟩
    (.cons ⟨⟨_, inDemand _ (goalRules_mem foundAsking goalFound List.mem_cons_self),
      readRule_fires_beside (θ := theta)
      (fun q inside => by rw [List.mem_singleton.mp inside]; simp [asking]) noConditions⟩⟩
    (.cons ⟨⟨_, inDemand _ (entryRule_mem foundAsked), readRule_fires_beside (θ := theta)
      (fun q inside => by rw [List.mem_singleton.mp inside]; simp [asked]) noConditions⟩⟩
    (.cons ⟨⟨_, inDemand _ (exitRule_mem foundAsked), readRule_fires_beside (θ := theta)
      (fun q inside => by rw [List.mem_singleton.mp inside]; simp [asked]) noConditions⟩⟩
    (.cons ⟨⟨_, inDemand _ (goalRules_mem foundAsking goalFound
        (List.mem_cons_of_mem _ (List.mem_singleton_self _))), readRule_fires_beside (θ := theta)
      (fun q inside => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
        rcases inside with rfl | rfl <;> simp [asking, asked]) noConditions⟩⟩
    (.cons ⟨⟨_, inDemand _ (exitRule_mem foundAsking), readRule_fires_beside (θ := theta)
      (fun q inside => by rw [List.mem_singleton.mp inside]; simp [asking]) noConditions⟩⟩
    (.cons ⟨⟨_, commitIn, commitRule_fires (θ := theta) (by simp [asking])⟩⟩ (.refl _)))))))), rfl⟩,
    askResidue_atRow R, by simp [askResidue], move_costs_eight askProgram_asksFirst (by decide)⟩

/-- **Control: the clauses without goals have no grading of height four**: they move in four firings, and a grading
of height four asks for five. -/
theorem twoFacts_no_grading_four (rank : Expr → ℕ) : ¬ Grading twoFacts [0] rank 4 := by
  intro grading
  obtain ⟨final, path, length, at_⟩ := (four_exactly fun _ _ _ => False).1
  have bound := (graded_firings grading path (atRow_current_mem at_) (by decide)).1
  omega

/-- **Control: the row a run has been at remains.** The eight firings of `eight_exactly` end at the row `2`: their
store holds an answer at it among the rows that are no current row, and more rows than the one row visited. -/
theorem visited_remains :
    (∃ relation ∈ ([0] : List ℕ), ∃ z, answer relation z (.sym 2) ∈ residue (current (.sym 2) ::ₘ askResidue)) ∧
      [Expr.sym 2].length + 1 ≤ (current (.sym 2) ::ₘ askResidue).card := by
  obtain ⟨path, -⟩ := (eight_exactly fun _ _ _ => False).1
  have run := reflTransGen_of_path path
  exact ⟨visited_leaves_answer run (Multiset.mem_cons_self _ _) (by decide) .refl,
    visited_rows_remain run (List.nodup_singleton _) fun y inside => by
      rw [List.mem_singleton.mp inside]
      exact ⟨by decide, _, run, Multiset.mem_cons_self _ _, .refl⟩⟩

/-- The store at the row `1` that holds both answers. -/
def answered : Multiset Expr := answer 0 (.sym 1) (.sym 2) ::ₘ answer 0 (.sym 1) (.sym 3) ::ₘ 0

theorem answered_atRow (R : Relations) : AtRow R twoFacts (.sym 1) (current (.sym 1) ::ₘ answered) := by
  refine ⟨answered, rfl, fun row inside y => ?_, fun row inside => ?_⟩
  · simp only [answered, Multiset.mem_cons, Multiset.notMem_zero, or_false] at inside
    rcases inside with rfl | rfl <;> exact answer_ne_current _ _ _ _
  · simp only [answered, Multiset.mem_cons, Multiset.notMem_zero, or_false] at inside
    rcases inside with rfl | rfl | rfl
    · exact rowSound_current _
    · exact rowSound_answer (fact_derives R (by simp [twoFacts]))
    · exact rowSound_answer (fact_derives R (by simp [twoFacts]))

/-- **Two commits at one state clash.** A state at the row `1` holds the two answers; a commit to the row `2` and
a commit to the row `3` are admitted; they take the same occurrence, neither is admitted after the other, and they
are independent in no transport. -/
theorem two_commits_clash (R : Relations) :
    ∃ (s : SState ℕ) (f g : Firing ℕ E (runProgram R twoFacts [0]) s.frame),
      (step X ℕ E (runProgram R twoFacts [0])).Admits (s := s) f ∧
      (step X ℕ E (runProgram R twoFacts [0])).Admits (s := s) g ∧
      AtRowState R twoFacts (.sym 2) (f.result X s) ∧ AtRowState R twoFacts (.sym 3) (g.result X s) ∧
      (∃ o, f.selection.taken = [o] ∧ g.selection.taken = [o]) ∧
      ¬ AdmittedAfter (s := s) (step X ℕ E (runProgram R twoFacts [0])).toStep f g ∧
      ¬ AdmittedAfter (s := s) (step X ℕ E (runProgram R twoFacts [0])).toStep g f ∧
      ∀ T : Transport (step X ℕ E (runProgram R twoFacts [0])).toStep, ¬ T.Independent s f g := by
  obtain ⟨s, reads⟩ := exists_reads (current (.sym 1) ::ₘ answered)
  have at_ := answered_atRow R
  obtain ⟨f, admittedF, takesF, endsF⟩ := commit_admitted twoFacts_moded reads at_
    (relation := 0) (List.mem_singleton_self _) (y := .sym 2) (by simp [answered])
  obtain ⟨g, admittedG, takesG, endsG⟩ := commit_admitted twoFacts_moded reads at_
    (relation := 0) (List.mem_singleton_self _) (y := .sym 3) (by simp [answered])
  obtain ⟨rowsOf, readsRows, bagIs⟩ := reads
  have one := oneCurrent_of_atRow bagIs at_
  exact ⟨s, f, g, admittedF, admittedG, endsF, endsG,
    taking_firings_take_one readsRows one f g admittedF admittedG takesF takesG,
    taking_firings_conflict readsRows one f g admittedF admittedG takesF takesG,
    taking_firings_conflict readsRows one g f admittedG admittedF takesG takesF,
    fun T => taking_firings_not_independent T readsRows one f g admittedF admittedG takesF takesG⟩

end Controls

#print axioms fired_cases
#print axioms reached_keeps
#print axioms currentCount_convertible
#print axioms commit_keeps_card
#print axioms atRow_exchange
#print axioms atRow_holdsResidue
#print axioms image_holds_no_residue
#print axioms union_at_no_row
#print axioms demandRun_absorbs_no_equation
#print axioms demandRun_not_parallelIsUnion
#print axioms image_not_union
#print axioms fires_closedBeside
#print axioms no_uniformTranslation_oneCurrent
#print axioms image_succeeds_iff
#print axioms union_succeeds_iff
#print axioms image_not_union_of_interaction
#print axioms no_uniformTranslation_of_interaction
#print axioms rank_grading
#print axioms graded_firings
#print axioms four_firings
#print axioms eight_firings
#print axioms move_costs_eight
#print axioms compile_asksFirst
#print axioms moved_holdsResidue
#print axioms image_run_grows
#print axioms visited_leaves_answer
#print axioms visited_rows_remain
#print axioms move_costs_four
#print axioms premiseFree_four
#print axioms compile_runRules
#print axioms compile_collapse
#print axioms taking_firing
#print axioms oneCurrent_of_atRow
#print axioms taking_firings_take_one
#print axioms taking_firings_conflict
#print axioms taking_firings_not_independent
#print axioms completes_takes
#print axioms demandRun_completes_no_two_moves
#print axioms demandRun_preserves_no_interchange
#print axioms identityTransport
#print axioms commit_admitted
#print axioms Controls.four_exactly
#print axioms Controls.eight_exactly
#print axioms Controls.twoFacts_no_grading_four
#print axioms Controls.visited_remains
#print axioms Controls.two_commits_clash

end Mettapedia.GSLT.Compilation.Hosting.DemandRun
