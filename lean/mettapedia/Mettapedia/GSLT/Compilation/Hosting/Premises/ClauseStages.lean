module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.ClauseLevels

/-!
# Stages of clause levels: calls compared lexicographically

`ClauseLevels.levelCheck` orders calls by one level of the clauses that answer them, then by one part of their input.
A question must descend at once. Some do not: a question passed on to a continuation clause with the same argument, or a
step that keeps a counter while the counter falls elsewhere in the cycle. This module compares calls through a list of
stages, lexicographically. A stage gives each clause a level and a path into its input. At a stage, a call is ranked by
its level (`ClauseLevels.callLevel`), then by the largest part of its input at the paths of the clauses that answer it
at that level (`topPart`). Calls compare by the first stage, then by the next, and so on (`byStages`). A question
descends when it is below its call at some stage and at most its call at every stage before (`orient`). This is the
dependency graph and the subterm criterion of dependency pairs (Hirokawa and Middeldorp 2004), on the clauses of a
program and with a path for each clause: the questions that a stage leaves at most their calls are ordered by the
stages after it.

* **At most and below** (`notLargerCheck`, `strictAt`, `weakAt`): sizes are compared as in `DescentCheck`, with the same
  size facts and budgets, by a strict or a weak comparison. Every clause a question may be answered by is at a lower
  level of the stage, or at the clause's level with a part of the question at its path smaller than, or at most, the
  part of the clause's input at the clause's path.
* **Soundness** (`callsDescend_of_stagesCheck`): a passing check gives descent in `byStages`, hence finite tables at
  every term (`finiteTables_of_stagesCheck`), saturation of the run rule by rule (`perRule_saturates_of_stagesCheck`),
  and with the library of unification settled, saturation from the check alone
  (`perRule_saturates_of_libraryStagesCheck`).
* **The level check is the case of one stage** (`stagesCheck_of_levelCheck`), each clause at the path of its relation
  and level.

Controls (`Controls`):
* `ev (s f) x ⇝ r if go f x ⇝ r` and `go f x ⇝ r if ev f x ⇝ r`: the counter falls on the way to `go` and stays on the
  way back. The level check fails for every choice (`fuel_levelFails`); two stages pass, the first measuring the counter
  (`fuel_stagesCheck`), so the tables are finite at every term (`fuel_finiteTables`).
* With nothing settled, `x ⇝ y if x ⇝ y` and `x ⇝ y if s(x) ⇝ y` fail for every list of stages (`loop_stagesFails`,
  `grow_stagesFails`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.ClauseStages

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
open Mettapedia.GSLT.Compilation.Hosting.Premises.Tabling
open Mettapedia.GSLT.Compilation.Hosting.Premises.Descent
open Mettapedia.GSLT.Compilation.Hosting.Premises.DescentCheck
open Mettapedia.GSLT.Compilation.Hosting.Premises.ClauseLevels
open Mettapedia.GSLT.Compilation.Hosting.Premises.UnificationTables (librarySettled library_callFinite
  compiled_libraryOnly premiseRelations_apart)

/-! ## At most a part -/

/-- **A pattern is at most the part of the clause's input** at a position: the path is exact in the input, the
pattern's unknowns are held there, and its constructors are at most the budget's number plus the unknowns it leaves
held. -/
def notLargerCheck (fact : ℕ → Option ℤ) (path : List Bool) (c : Clause) (passed : ℕ) (target : Tm) : Bool :=
  exactPart path c.input &&
    decide ((unknowns target : Multiset ℕ) ≤ (budgetAt fact path c passed target).held) &&
    decide ((shape target : ℤ) ≤ (budgetAt fact path c passed target).number +
      Multiset.card ((budgetAt fact path c passed target).held - (unknowns target : Multiset ℕ)))

theorem notLarger_of_check {R : Relations} {fact : ℕ → Option ℤ} {derived : ℕ → Expr → Expr → Prop}
    (facts : SizeFacts fact derived) {θ : ℕ → Expr} {path : List Bool} {c : Clause} {passed : ℕ} {target : Tm}
    (checked : notLargerCheck fact path c passed target = true)
    (goals : ∀ g ∈ c.body.take passed, goalHolds R derived θ g) :
    nodes (inst θ target) ≤ nodes (part path (inst θ c.input)) := by
  simp only [notLargerCheck, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨exact, held⟩, fewer⟩ := checked
  have bound := nodes_le_of_held (θ := θ) held
  have within := budgetAt_size facts exact target goals
  have atMost : (nodes (inst θ target) : ℤ) ≤ nodes (part path (inst θ c.input)) := by linarith
  exact_mod_cast atMost

/-! ## Stages -/

/-- **A stage**: a level and a path for each clause, by index. -/
structure Stage where
  level : ℕ → ℕ
  path : ℕ → List Bool

open Classical in
/-- **The part of a call at a stage**: the largest part of its input at the paths of the clauses that answer it at its
level. -/
noncomputable def topPart (program : List Clause) (s : Stage) (call : ℕ × Expr) : ℕ :=
  ((Finset.range program.length).filter fun index =>
      Answers program call index ∧ s.level index + 1 = callLevel program s.level call).sup
    fun index => nodes (part (s.path index) call.2)

/-- **Calls ordered stage by stage**: by the level and the part at the first stage, then by the stages after it. -/
noncomputable def byStages (program : List Clause) : List Stage → ℕ × Expr → ℕ × Expr → Prop
  | [] => fun _ _ => False
  | s :: rest => InvImage (Prod.Lex (· < ·) (Prod.Lex (· < ·) (byStages program rest)))
      fun call => (callLevel program s.level call, topPart program s call, call)

theorem byStages_wf (program : List Clause) : ∀ stages : List Stage, WellFounded (byStages program stages)
  | [] => ⟨fun call => ⟨call, fun _ below => below.elim⟩⟩
  | _ :: rest => InvImage.wf _ (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel ⟨_, byStages_wf program rest⟩)).wf

/-- A call's part at a stage is at least the part at the path of a clause that answers it at its level. -/
theorem le_topPart {program : List Clause} {s : Stage} {call : ℕ × Expr} {index : ℕ} {d : Clause}
    (found : program[index]? = some d) (same : d.relation = call.1) (θ : ℕ → Expr) (atInput : inst θ d.input = call.2)
    (top : s.level index + 1 = callLevel program s.level call) :
    nodes (part (s.path index) call.2) ≤ topPart program s call := by
  classical
  exact Finset.le_sup (f := fun index => nodes (part (s.path index) call.2))
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (List.getElem?_eq_some_iff.mp found).1, ⟨d, found, same, θ, atInput⟩,
      top⟩)

/-- **A question's part at a stage is at most a bound** when the part at the path of every clause it may be answered
by, at the question's level, is. -/
theorem topPart_le {program : List Clause} {s : Stage} {relation : ℕ} {input : Tm} {θ : ℕ → Expr} {bound : ℕ}
    (below : ∀ index ∈ targets program relation input,
      s.level index + 1 = callLevel program s.level (relation, inst θ input) →
        nodes (part (s.path index) (inst θ input)) ≤ bound) :
    topPart program s (relation, inst θ input) ≤ bound := by
  classical
  refine Finset.sup_le_iff.mpr fun index inside => ?_
  obtain ⟨-, ⟨d, found, same, θ', atInput⟩, top⟩ := Finset.mem_filter.mp inside
  exact below index (mem_targets found same (mayMatch_of_inst_eq input d.input atInput.symm)) top

/-- **A question's part at a stage is below a positive bound** when the part at the path of every clause it may be
answered by, at the question's level, is. -/
theorem topPart_lt {program : List Clause} {s : Stage} {relation : ℕ} {input : Tm} {θ : ℕ → Expr} {bound : ℕ}
    (positive : 0 < bound)
    (below : ∀ index ∈ targets program relation input,
      s.level index + 1 = callLevel program s.level (relation, inst θ input) →
        nodes (part (s.path index) (inst θ input)) < bound) :
    topPart program s (relation, inst θ input) < bound := by
  classical
  refine (Finset.sup_lt_iff positive).mpr fun index inside => ?_
  obtain ⟨-, ⟨d, found, same, θ', atInput⟩, top⟩ := Finset.mem_filter.mp inside
  exact below index (mem_targets found same (mayMatch_of_inst_eq input d.input atInput.symm)) top

/-! ## The check -/

section Checks

variable (fact : ℕ → Option ℤ) (program : List Clause) (index : ℕ) (c : Clause) (passed relation : ℕ) (input : Tm)

/-- **A question is below its call at a stage**: every clause it may be answered by is at a lower level, or at the
clause's level with a smaller part of the question at its path than the part of the clause's input at the clause's
path. -/
def strictAt (s : Stage) : Bool :=
  (targets program relation input).all fun target =>
    decide (s.level target < s.level index) ||
      (decide (s.level target = s.level index) &&
        smallerCheck fact (s.path index) c passed (partTm (s.path target) input))

/-- **A question is at most its call at a stage**: as `strictAt`, with parts at most the part of the clause's input. -/
def weakAt (s : Stage) : Bool :=
  (targets program relation input).all fun target =>
    decide (s.level target < s.level index) ||
      (decide (s.level target = s.level index) &&
        notLargerCheck fact (s.path index) c passed (partTm (s.path target) input))

/-- **A question descends through the stages**: below its call at a stage, and at most its call at every stage
before. -/
def orient : List Stage → Bool
  | [] => false
  | s :: rest => strictAt fact program index c passed relation input s ||
      (weakAt fact program index c passed relation input s && orient rest)

end Checks

/-- **Each question of a clause to a relation in `within` descends through the stages.** -/
def asksDescendStaged (fact : ℕ → Option ℤ) (stages : List Stage) (within : List ℕ) (program : List Clause)
    (index : ℕ) (c : Clause) : Bool :=
  (List.range c.body.length).all fun passed => match c.body[passed]? with
    | some (.ask relation input _) =>
        !decide (relation ∈ within) || orient fact program index c passed relation input stages
    | _ => true

/-- **What the staged check asks of one clause**: as `ClauseLevels.levelClauseCheck`, with the questions descending
through the stages. -/
def stagesClauseCheck (fact : ℕ → Option ℤ) (stages : List Stage) (within settled : List ℕ) (program : List Clause)
    (index : ℕ) (c : Clause) : Bool :=
  (match fact c.relation with
    | some k => boundedCheck fact c k
    | none => true) &&
    (!decide (c.relation ∈ within) ||
      ((asked c).all (fun relation => decide (relation ∈ within ∨ relation ∈ settled)) &&
        asksDescendStaged fact stages within program index c && modedCheck c)) &&
    (!decide (c.relation ∈ settled) || (asked c).all (· ∈ settled))

/-- **The staged check**: every clause passes `stagesClauseCheck` at its index, the seeded relations are in `within`
or settled, and every hosted clause passes `hostedCheck`. -/
def stagesCheck (fact : ℕ → Option ℤ) (stages : List Stage) (within settled : List ℕ) (program : List Clause)
    (seeded top : List ℕ) : Bool :=
  program.zipIdx.all (fun p => stagesClauseCheck fact stages within settled program p.2 p.1) &&
    seeded.all (fun relation => decide (relation ∈ within ∨ relation ∈ settled)) &&
    top.all fun index => match program[index]? with
      | some c => hostedCheck within settled c
      | none => true

/-! ## Soundness -/

section Sound

variable {R : Relations} {fact : ℕ → Option ℤ} {derived : ℕ → Expr → Expr → Prop} {program : List Clause}
  {index : ℕ} {c : Clause} {passed relation : ℕ} {input : Tm} {θ : ℕ → Expr}

/-- **Below at a stage**: a question that passes `strictAt` is at a lower level than its call, or at the same level with
a smaller part. -/
theorem lex_of_strictAt (facts : SizeFacts fact derived) (found : program[index]? = some c)
    (goals : ∀ g ∈ c.body.take passed, goalHolds R derived θ g) {s : Stage}
    (checked : strictAt fact program index c passed relation input s = true) :
    callLevel program s.level (relation, inst θ input) < callLevel program s.level (c.relation, inst θ c.input) ∨
      callLevel program s.level (relation, inst θ input) = callLevel program s.level (c.relation, inst θ c.input) ∧
        topPart program s (relation, inst θ input) < topPart program s (c.relation, inst θ c.input) := by
  simp only [strictAt, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at checked
  have above : s.level index + 1 ≤ callLevel program s.level (c.relation, inst θ c.input) :=
    le_callLevel found rfl θ rfl
  have below : callLevel program s.level (relation, inst θ input) ≤ s.level index + 1 :=
    callLevel_le_of_targets fun target inside => by
      rcases checked target inside with lower | ⟨same, -⟩ <;> omega
  rcases (below.trans above).lt_or_eq with less | same
  · exact .inl less
  · refine .inr ⟨same, ?_⟩
    have callerTop : s.level index + 1 = callLevel program s.level (c.relation, inst θ c.input) := by omega
    refine lt_of_lt_of_le (topPart_lt (one_le_nodes _) fun target inside top => ?_)
      (le_topPart found rfl θ rfl callerTop)
    rcases checked target inside with lower | ⟨-, smaller⟩
    · omega
    · exact (part_inst_le θ _ input).trans_lt (smaller_of_check facts smaller goals)

/-- **At most at a stage**: a question that passes `weakAt` is at most at its call's level, and at the same level its
part is at most its call's. -/
theorem le_of_weakAt (facts : SizeFacts fact derived) (found : program[index]? = some c)
    (goals : ∀ g ∈ c.body.take passed, goalHolds R derived θ g) {s : Stage}
    (checked : weakAt fact program index c passed relation input s = true) :
    callLevel program s.level (relation, inst θ input) ≤ callLevel program s.level (c.relation, inst θ c.input) ∧
      (callLevel program s.level (relation, inst θ input) = callLevel program s.level (c.relation, inst θ c.input) →
        topPart program s (relation, inst θ input) ≤ topPart program s (c.relation, inst θ c.input)) := by
  simp only [weakAt, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at checked
  have above : s.level index + 1 ≤ callLevel program s.level (c.relation, inst θ c.input) :=
    le_callLevel found rfl θ rfl
  have below : callLevel program s.level (relation, inst θ input) ≤ s.level index + 1 :=
    callLevel_le_of_targets fun target inside => by
      rcases checked target inside with lower | ⟨same, -⟩ <;> omega
  refine ⟨below.trans above, fun same => ?_⟩
  have callerTop : s.level index + 1 = callLevel program s.level (c.relation, inst θ c.input) := by omega
  refine le_trans (topPart_le fun target inside top => ?_) (le_topPart found rfl θ rfl callerTop)
  rcases checked target inside with lower | ⟨-, atMost⟩
  · omega
  · exact (part_inst_le θ _ input).trans (notLarger_of_check facts atMost goals)

/-- **A question that descends through the stages is below its call in `byStages`.** -/
theorem byStages_of_orient (facts : SizeFacts fact derived) (found : program[index]? = some c)
    (goals : ∀ g ∈ c.body.take passed, goalHolds R derived θ g) :
    ∀ stages : List Stage, orient fact program index c passed relation input stages = true →
      byStages program stages (relation, inst θ input) (c.relation, inst θ c.input)
  | [], checked => by simp [orient] at checked
  | s :: rest, checked => by
      show Prod.Lex (· < ·) (Prod.Lex (· < ·) (byStages program rest))
        (callLevel program s.level (relation, inst θ input), topPart program s (relation, inst θ input),
          (relation, inst θ input))
        (callLevel program s.level (c.relation, inst θ c.input), topPart program s (c.relation, inst θ c.input),
          (c.relation, inst θ c.input))
      simp only [orient, Bool.or_eq_true, Bool.and_eq_true] at checked
      rcases checked with strict | ⟨weak, next⟩
      · rcases lex_of_strictAt facts found goals strict with less | ⟨same, less⟩
        · exact Prod.Lex.left _ _ less
        · rw [same]
          exact Prod.Lex.right _ (Prod.Lex.left _ _ less)
      · obtain ⟨levelLe, partLe⟩ := le_of_weakAt facts found goals weak
        rcases levelLe.lt_or_eq with less | same
        · exact Prod.Lex.left _ _ less
        · rcases (partLe same).lt_or_eq with less | samePart
          · rw [same]
            exact Prod.Lex.right _ (Prod.Lex.left _ _ less)
          · rw [same, samePart]
            exact Prod.Lex.right _ (Prod.Lex.right _ (byStages_of_orient facts found goals rest next))

theorem descends_of_stagesCheck (facts : SizeFacts fact derived) {stages : List Stage} {within : List ℕ}
    (found : program[index]? = some c) (checked : asksDescendStaged fact stages within program index c = true)
    {output : Tm} (goalFound : c.body[passed]? = some (.ask relation input output)) (inNext : relation ∈ within)
    (goals : ∀ g ∈ c.body.take passed, goalHolds R derived θ g) :
    byStages program stages (relation, inst θ input) (c.relation, inst θ c.input) := by
  have bound : passed < c.body.length := (List.getElem?_eq_some_iff.mp goalFound).1
  have atPassed := List.all_eq_true.mp checked passed (List.mem_range.mpr bound)
  rw [goalFound] at atPassed
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at atPassed
  rcases atPassed with outside | oriented
  · exact absurd inNext outside
  · exact byStages_of_orient facts found goals stages oriented

end Sound

section Check

variable {fact : ℕ → Option ℤ} {stages : List Stage} {within settled : List ℕ} {program : List Clause}
  {seeded top : List ℕ}

/-- What `stagesClauseCheck` says of a clause. -/
theorem of_stagesClauseCheck {index : ℕ} {c : Clause}
    (checked : stagesClauseCheck fact stages within settled program index c = true) :
    (∀ k, fact c.relation = some k → boundedCheck fact c k = true) ∧
      (c.relation ∈ within → (∀ r ∈ asked c, r ∈ within ∨ r ∈ settled) ∧
        asksDescendStaged fact stages within program index c = true ∧ Moded c) ∧
      (c.relation ∈ settled → ∀ r ∈ asked c, r ∈ settled) := by
  simp only [stagesClauseCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.all_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨bounded, inWithin⟩, inSettled⟩ := checked
  refine ⟨fun k known => ?_, fun inside => ?_, fun settledHere => ?_⟩
  · rw [known] at bounded
    exact bounded
  · rcases inWithin with outside | ⟨⟨asks, descends⟩, moded⟩
    · exact absurd inside outside
    · exact ⟨asks, descends, moded_of_check moded⟩
  · rcases inSettled with outside | asks
    · exact absurd settledHere outside
    · exact asks

variable {R : Relations}

/-- **Soundness of the staged check**: when the conditions are finitely valued and the settled calls finite, a passing
check gives descent through the stages. -/
theorem callsDescend_of_stagesCheck
    (valued : ∀ (name : ℕ) (arguments : List Expr), {value | R name arguments value}.Finite)
    (settledFinite : ∀ relation ∈ settled, ∀ v : Expr, CallFinite R program (relation, v))
    (checked : stagesCheck fact stages within settled program seeded top = true) :
    CallsDescend R program seeded top (byStages program stages) (· ∈ within) (· ∈ settled) := by
  simp only [stagesCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨clauses, seeds⟩, hosted⟩ := checked
  have clauseAt : ∀ (index : ℕ) (c : Clause), program[index]? = some c →
      stagesClauseCheck fact stages within settled program index c = true :=
    fun index c found => clauses (c, index) (List.mem_zipIdx_iff_getElem?.mpr found)
  have hostedAt : ∀ index ∈ top, ∀ c : Clause, program[index]? = some c → hostedCheck within settled c = true := by
    intro index inTop c found
    have atIndex := hosted index inTop
    rw [found] at atIndex
    exact atIndex
  have facts : SizeFacts fact (Derives R program) := by
    refine sizeFacts_of_check (List.all_eq_true.mpr fun c member => ?_)
    obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp member
    cases known : fact c.relation with
    | none => rfl
    | some k => exact (of_stagesClauseCheck (clauseAt index c found)).1 k known
  exact {
    wf := byStages_wf program stages
    seeds := seeds
    hosted := fun index inTop c found _ relation _ _ goalFound =>
      (of_hostedCheck (hostedAt index inTop c found)).1 relation (mem_asked goalFound)
    closed := fun index c found inside _ relation _ _ goalFound =>
      ((of_stagesClauseCheck (clauseAt index c found)).2.1 inside).1 relation (mem_asked goalFound)
    settledClosed := fun index c found settledHere _ relation _ _ goalFound =>
      (of_stagesClauseCheck (clauseAt index c found)).2.2 settledHere relation (mem_asked goalFound)
    settledFinite := fun relation v settledHere => settledFinite relation settledHere v
    descends := fun index c found inside _ _ _ _ _ goalFound inNext goals =>
      descends_of_stagesCheck facts found ((of_stagesClauseCheck (clauseAt index c found)).2.1 inside).2.1 goalFound
        inNext goals
    moded := fun index c found relevant => relevant.elim
      (fun inside => ((of_stagesClauseCheck (clauseAt index c found)).2.1 inside).2.2)
      fun inTop => (of_hostedCheck (hostedAt index inTop c found)).2
    valued := fun _ _ _ _ condition _ arguments => valued condition.name arguments }

/-- **A passing staged check gives finite tables at every term.** -/
theorem finiteTables_of_stagesCheck
    (valued : ∀ (name : ℕ) (arguments : List Expr), {value | R name arguments value}.Finite)
    (settledFinite : ∀ relation ∈ settled, ∀ v : Expr, CallFinite R program (relation, v))
    (checked : stagesCheck fact stages within settled program seeded top = true) (x : Expr) :
    FiniteTables R program seeded top x :=
  finiteTables_of_descent (callsDescend_of_stagesCheck valued settledFinite checked) x

end Check

/-! ## The run rule by rule -/

/-- **A passing staged check saturates the run rule by rule**, at every term, when the settled calls are finite. -/
theorem perRule_saturates_of_stagesCheck (relEnv : RelationEnv) (language : LanguageDef.Source) (clauses : List Clause)
    {fact : ℕ → Option ℤ} {stages : List Stage} {within settled : List ℕ}
    (settledFinite : ∀ relation ∈ settled, ∀ v : Expr, CallFinite (DemandRules.premiseRelations relEnv language)
      (Compiler.perRuleProgram language clauses) (relation, v))
    (checked : stagesCheck fact stages within settled (Compiler.perRuleProgram language clauses) []
      (Compiler.hostedIndices language clauses) = true) (terms : Expr → Prop) :
    Saturation.Saturates (DemandRules.premiseRelations relEnv language) terms
      (Compiler.perRuleRules language clauses) :=
  saturates_iff.mpr fun x _ =>
    finiteTables_of_stagesCheck (premiseRelations_finite relEnv language) settledFinite checked x

/-- **A staged check that passes with the library of unification settled saturates the run rule by rule**, at every
term. -/
theorem perRule_saturates_of_libraryStagesCheck (relEnv : RelationEnv) {language : LanguageDef.Source}
    {supply : List String} {program : List Clause} (computed : EquationRules.clausesOf language supply = .ok program)
    {fact : ℕ → Option ℤ} {stages : List Stage} {within : List ℕ}
    (checked : stagesCheck fact stages within librarySettled (Compiler.perRuleProgram language program) []
      (Compiler.hostedIndices language program) = true) (terms : Expr → Prop) :
    Saturation.Saturates (DemandRules.premiseRelations relEnv language) terms
      (Compiler.perRuleRules language program) := by
  refine perRule_saturates_of_stagesCheck relEnv language program (fun relation inside v => ?_) checked terms
  have bounds : 7 ≤ relation ∧ relation ≤ 16 := by
    simp only [librarySettled, List.mem_cons, List.not_mem_nil, or_false] at inside
    omega
  exact library_callFinite (compiled_libraryOnly computed) (premiseRelations_apart relEnv language)
    (premiseRelations_finite relEnv language 0) bounds.1 bounds.2 v

/-! ## The level check is the case of one stage -/

/-- **The stage of a level check**: each clause at its level, with the path of its relation at its level one up. -/
def levelStage (program : List Clause) (level : ℕ → ℕ) (path : ℕ → ℕ → List Bool) : Stage :=
  ⟨level, fun index => path ((program[index]?.map (·.relation)).getD 0) (level index + 1)⟩

/-- **Where the level check passes, the staged check passes with its one stage.** -/
theorem stagesCheck_of_levelCheck {fact : ℕ → Option ℤ} {level : ℕ → ℕ} {path : ℕ → ℕ → List Bool}
    {within settled : List ℕ} {program : List Clause} {seeded top : List ℕ}
    (checked : levelCheck fact level path within settled program seeded top = true) :
    stagesCheck fact [levelStage program level path] within settled program seeded top = true := by
  simp only [levelCheck, Bool.and_eq_true, List.all_eq_true] at checked
  obtain ⟨⟨clauses, seeds⟩, hosted⟩ := checked
  simp only [stagesCheck, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨fun p member => ?_, seeds⟩, hosted⟩
  obtain ⟨c, index⟩ := p
  have found : program[index]? = some c := List.mem_zipIdx_iff_getElem?.mp member
  have byLevel := clauses (c, index) member
  simp only [levelClauseCheck, Bool.and_eq_true] at byLevel
  obtain ⟨⟨bounded, inWithin⟩, inSettled⟩ := byLevel
  simp only [stagesClauseCheck, Bool.and_eq_true]
  refine ⟨⟨bounded, ?_⟩, inSettled⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true] at inWithin ⊢
  rcases inWithin with outside | ⟨⟨asks, descends⟩, moded⟩
  · exact .inl outside
  refine .inr ⟨⟨asks, ?_⟩, moded⟩
  simp only [asksDescendAt, List.all_eq_true] at descends
  simp only [asksDescendStaged, List.all_eq_true]
  intro passed inRange
  have atPassed := descends passed inRange
  cases goalFound : c.body[passed]? with
  | none => rfl
  | some g =>
      cases g with
      | query condition => rfl
      | ask relation input output =>
          rw [goalFound] at atPassed
          simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at atPassed
          simp only [orient, strictAt, weakAt, Bool.and_false, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true,
            List.all_eq_true, decide_eq_true_eq]
          have pathAt : ∀ target ∈ targets program relation input,
              (levelStage program level path).path target = path relation (level target + 1) := by
            intro target inside
            obtain ⟨d, foundTarget, same⟩ := of_mem_targets inside
            simp [levelStage, foundTarget, same]
          have pathHere : (levelStage program level path).path index = path c.relation (level index + 1) := by
            simp [levelStage, found]
          rcases atPassed with (outside | lower) | ⟨atMost, smaller⟩
          · exact .inl outside
          · exact .inr fun target inside => .inl (lower target inside)
          · refine .inr fun target inside => ?_
            rcases (atMost target inside).lt_or_eq with lower | same
            · exact .inl lower
            · refine .inr ⟨same, ?_⟩
              rw [pathHere, pathAt target inside, same]
              exact smaller

/-! ## Controls -/

namespace Controls

open Mettapedia.GSLT.Compilation.Hosting.Premises.Descent.Controls (loop loop_no_descent grow_no_descent)
open Mettapedia.GSLT.Compilation.Hosting.Premises.Saturation.Controls (grow)
open Mettapedia.GSLT.Compilation.Hosting.Premises.DescentCheck.Controls (noConditions noConditions_finite
  nothingSettled)
open Mettapedia.GSLT.Compilation.Hosting.Premises.ClauseLevels.Controls (nodes_part_relabel)

/-- `ev (s f) x ⇝ r if go f x ⇝ r`: `ev` keyed by the symbol 40, the counter's successor by 31. -/
def evClause : Clause :=
  { relation := 0, input := appTerm (appTerm (symTerm 40) (appTerm (symTerm 31) (.var 0))) (.var 1), output := .var 2,
    body := [.ask 0 (appTerm (appTerm (symTerm 41) (.var 0)) (.var 1)) (.var 2)] }

/-- `go f x ⇝ r if ev f x ⇝ r`: `go` keyed by the symbol 41. -/
def goClause : Clause :=
  { relation := 0, input := appTerm (appTerm (symTerm 41) (.var 0)) (.var 1), output := .var 2,
    body := [.ask 0 (appTerm (appTerm (symTerm 40) (.var 0)) (.var 1)) (.var 2)] }

/-- A counter that falls on the way to `go` and stays on the way back. -/
def fuel : List Clause := [evClause, goClause]

/-- The two stages: first both clauses together, measured by the counter; then `go` above `ev`. -/
def fuelStages : List Stage :=
  [⟨fun _ => 0, fun _ => [false, true]⟩, ⟨fun index => if index = 1 then 1 else 0, fun _ => []⟩]

/-- **The staged check passes for the counter**, with two stages. -/
theorem fuel_stagesCheck : stagesCheck (fun _ => none) fuelStages [0] [] fuel [0] [] = true := by
  decide

/-- **The counter has finite tables at every term**, by the staged check. -/
theorem fuel_finiteTables (x : Expr) : FiniteTables noConditions fuel [0] [] x :=
  finiteTables_of_stagesCheck noConditions_finite nothingSettled fuel_stagesCheck x

theorem fuel_found {index : ℕ} {c : Clause} (found : fuel[index]? = some c) :
    (index = 0 ∧ c = evClause) ∨ (index = 1 ∧ c = goClause) := by
  match index, found with
  | 0, found => exact .inl ⟨rfl, by simpa [fuel] using found.symm⟩
  | 1, found => exact .inr ⟨rfl, by simpa [fuel] using found.symm⟩
  | _ + 2, found => simp [fuel] at found

/-- The value `ev a b`. -/
def evAt (a b : Expr) : Expr := .app (.app (.sym 40) a) b

/-- The value `go a b`. -/
def goAt (a b : Expr) : Expr := .app (.app (.sym 41) a) b

/-- `ev (s a) b` is answered by `ev`'s clause alone. -/
theorem callLevel_evAt (level : ℕ → ℕ) (a b : Expr) :
    callLevel fuel level (0, evAt (.app (.sym 31) a) b) = level 0 + 1 := by
  refine le_antisymm (callLevel_le fun index d found _ answered => ?_)
    (le_callLevel (d := evClause) rfl rfl (fun x => if x = 0 then a else b) (by simp [evClause, evAt]))
  rcases fuel_found found with ⟨rfl, -⟩ | ⟨rfl, rfl⟩
  · exact le_refl _
  · obtain ⟨θ, same⟩ := answered
    simp [goClause, evAt] at same

/-- `go a b` is answered by `go`'s clause alone. -/
theorem callLevel_goAt (level : ℕ → ℕ) (a b : Expr) : callLevel fuel level (0, goAt a b) = level 1 + 1 := by
  refine le_antisymm (callLevel_le fun index d found _ answered => ?_)
    (le_callLevel (d := goClause) rfl rfl (fun x => if x = 0 then a else b) (by simp [goClause, goAt]))
  rcases fuel_found found with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
  · obtain ⟨θ, same⟩ := answered
    simp [evClause, goAt] at same
  · exact le_refl _

/-- **The level check fails for the counter**, for every fact, level, path and set of relations: `ev` and `go` at the
same arguments have parts of the same size at every path, so neither can be below the other at one level, and the two
questions need each to be below the other's level. -/
theorem fuel_levelFails (fact : ℕ → Option ℤ) (level : ℕ → ℕ) (path : ℕ → ℕ → List Bool) (within : List ℕ) :
    levelCheck fact level path within [] fuel [0] [] = false := by
  cases checked : levelCheck fact level path within [] fuel [0] [] with
  | false => rfl
  | true =>
      have descent := callsDescend_of_levelCheck noConditions_finite nothingSettled checked
      have inside : (0 : ℕ) ∈ within := (descent.seeds 0 List.mem_cons_self).resolve_right List.not_mem_nil
      let one : Expr := .app (.sym 31) (.sym 0)
      have back := descent.descends 1 goClause rfl inside (fun _ => one) 0 0
        (appTerm (appTerm (symTerm 40) (.var 0)) (.var 1)) (.var 2) rfl inside
        (fun _ inLater => absurd inLater (by simp))
      have forth := descent.descends 0 evClause rfl inside (fun _ => one) 0 0
        (appTerm (appTerm (symTerm 41) (.var 0)) (.var 1)) (.var 2) rfl inside
        (fun _ inLater => absurd inLater (by simp))
      have backAt : byLevel fuel level path (0, evAt one one) (0, goAt one one) := by
        simpa [goClause, evAt, goAt] using back
      have forthAt : byLevel fuel level path (0, goAt one one) (0, evAt (.app (.sym 31) one) one) := by
        simpa [evClause, evAt, goAt] using forth
      have backLex : Prod.Lex (· < ·) (· < ·)
          (level 0 + 1, nodes (part (path 0 (level 0 + 1)) (evAt one one)))
          (level 1 + 1, nodes (part (path 0 (level 1 + 1)) (goAt one one))) := by
        have := backAt
        simp only [byLevel, InvImage] at this
        rwa [callLevel_evAt, callLevel_goAt] at this
      have forthLex : Prod.Lex (· < ·) (· < ·)
          (level 1 + 1, nodes (part (path 0 (level 1 + 1)) (goAt one one)))
          (level 0 + 1, nodes (part (path 0 (level 0 + 1)) (evAt (.app (.sym 31) one) one))) := by
        have := forthAt
        simp only [byLevel, InvImage] at this
        rwa [callLevel_evAt, callLevel_goAt] at this
      rcases (Prod.lex_def).mp backLex with lower | ⟨same, smaller⟩
      · rcases (Prod.lex_def).mp forthLex with lower' | ⟨same', -⟩
        · simp only at lower lower'
          omega
        · simp only at lower same'
          omega
      · simp only at same smaller
        have levels : level 0 = level 1 := by omega
        rw [levels] at smaller
        exact absurd smaller (by rw [evAt, goAt, nodes_part_relabel 40 41]; exact lt_irrefl _)

/-- **With nothing settled, the clause that asks its own call fails the staged check** for every fact, list of stages
and set of relations. -/
theorem loop_stagesFails (fact : ℕ → Option ℤ) (stages : List Stage) (within : List ℕ) :
    stagesCheck fact stages within [] loop [0] [] = false := by
  cases checked : stagesCheck fact stages within [] loop [0] [] with
  | false => rfl
  | true =>
      exact absurd ⟨_, _, callsDescend_of_stagesCheck noConditions_finite nothingSettled checked⟩
        (loop_no_descent noConditions fun _ inside => List.not_mem_nil inside)

/-- **With nothing settled, growing calls fail the staged check** for every fact, list of stages and set of
relations. -/
theorem grow_stagesFails (fact : ℕ → Option ℤ) (stages : List Stage) (within : List ℕ) :
    stagesCheck fact stages within [] grow [] [0] = false := by
  cases checked : stagesCheck fact stages within [] grow [] [0] with
  | false => rfl
  | true =>
      exact absurd ⟨_, _, _, callsDescend_of_stagesCheck noConditions_finite nothingSettled checked⟩
        (grow_no_descent noConditions)

end Controls

#print axioms notLarger_of_check
#print axioms byStages_of_orient
#print axioms callsDescend_of_stagesCheck
#print axioms finiteTables_of_stagesCheck
#print axioms perRule_saturates_of_stagesCheck
#print axioms perRule_saturates_of_libraryStagesCheck
#print axioms stagesCheck_of_levelCheck
#print axioms Controls.fuel_stagesCheck
#print axioms Controls.fuel_finiteTables
#print axioms Controls.fuel_levelFails
#print axioms Controls.loop_stagesFails
#print axioms Controls.grow_stagesFails

end Mettapedia.GSLT.Compilation.Hosting.Premises.ClauseStages
