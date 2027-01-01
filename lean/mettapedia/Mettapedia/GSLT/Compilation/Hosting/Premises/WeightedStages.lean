module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.ClauseStages
public import Mettapedia.GSLT.Compilation.Hosting.Premises.LinearMeasures

/-!
# Weighted stages: calls compared by linear measures

`ClauseStages.stagesCheck` compares the parts of two calls by their number of constructors. This module compares calls by
linear measures (`LinearMeasures.Measure`), in which a label has a weight and a coefficient for each of its arguments, so
a question may have more constructors than its call and still be smaller. This is the dependency pair method with linear
interpretations (Arts and Giesl 2000) on the clauses of a program: the answers a question is built from are bounded by
size facts in the same weights, which hold of the clauses that may answer, as usable rules.

* **Rankings** (`Ranking`, `byRankings`): calls are compared by the level of the clauses that answer them, then by a size
  of their input, then by the next ranking. A stage is a ranking by a linear measure (`Stage.ranking`).
* **Size facts of clauses** (`Stage.FactsHold`): a stage marks some clauses as bounding their answer by their call, up to a
  number for the relation. A question has the fact when every clause it may be answered by is marked. The marks are
  checked clause by clause (`factsHold_of_check`).
* **Comparisons** (`Stage.exceeds`): the measure of a clause's input exceeds that of a pattern by a number when the
  difference of their forms, less the facts of some earlier answers, is at least the number. The certificate names the
  answers (`Stage.uses`).
* **The check** (`weightedCheck`) and its soundness (`callsDescend_of_weightedCheck`, `finiteTables_of_weightedCheck`,
  `perRule_saturates_of_weightedCheck`, `perRule_saturates_of_libraryWeightedCheck`).
* **The staged check is a case** (`weightedCheck_of_stagesCheck`): where `stagesCheck` passes, the weighted check passes
  with the sizes of parts as its measures.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.WeightedStages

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
open Mettapedia.GSLT.Compilation.Hosting.Premises.Tabling (FiniteTables saturates_iff)
open Mettapedia.GSLT.Compilation.Hosting.Premises.Descent
open Mettapedia.GSLT.Compilation.Hosting.Premises.DescentCheck
open Mettapedia.GSLT.Compilation.Hosting.Premises.ClauseLevels
open Mettapedia.GSLT.Compilation.Hosting.Premises.LinearMeasures
open Mettapedia.GSLT.Compilation.Hosting.Premises.UnificationTables (librarySettled library_callFinite
  compiled_libraryOnly premiseRelations_apart)

/-! ## Rankings -/

/-- **A ranking of calls by the clauses that answer them**: a level for each clause, and the size of an input for each
clause. -/
structure Ranking where
  level : ℕ → ℕ
  size : ℕ → Expr → ℕ

section Rankings

variable (program : List Clause)

open Classical in
/-- **The size of a call at a ranking**: the largest size of its input for the clauses that answer it at its level. -/
noncomputable def topSize (r : Ranking) (call : ℕ × Expr) : ℕ :=
  ((Finset.range program.length).filter fun index =>
      Answers program call index ∧ r.level index + 1 = callLevel program r.level call).sup
    fun index => r.size index call.2

/-- A call is below another at a ranking: at a lower level, or at the same level and smaller. -/
def Below (r : Ranking) (next call : ℕ × Expr) : Prop :=
  callLevel program r.level next < callLevel program r.level call ∨
    callLevel program r.level next = callLevel program r.level call ∧ topSize program r next < topSize program r call

/-- A call is at most another at a ranking. -/
def AtMost (r : Ranking) (next call : ℕ × Expr) : Prop :=
  callLevel program r.level next ≤ callLevel program r.level call ∧
    (callLevel program r.level next = callLevel program r.level call → topSize program r next ≤ topSize program r call)

/-- Two calls are alike at a ranking: at the same level, and of the same size. -/
def Alike (r : Ranking) (next call : ℕ × Expr) : Prop :=
  callLevel program r.level next = callLevel program r.level call ∧ topSize program r next = topSize program r call

/-- **Calls ordered by the first ranking, then by the next.** -/
def byRankings : List Ranking → ℕ × Expr → ℕ × Expr → Prop
  | [], _, _ => False
  | r :: rest, next, call => Below program r next call ∨ Alike program r next call ∧ byRankings rest next call

theorem byRankings_wf : ∀ rankings : List Ranking, WellFounded (byRankings program rankings)
  | [] => ⟨fun call => ⟨call, fun _ below => below.elim⟩⟩
  | r :: rest => by
      refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (Prod.Lex (· < ·) (byRankings program rest)))
        fun call => (callLevel program r.level call, topSize program r call, call)) ?_
        (InvImage.wf _ (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel ⟨_, byRankings_wf rest⟩)).wf)
      intro next call below
      show Prod.Lex _ _ (callLevel program r.level next, topSize program r next, next)
        (callLevel program r.level call, topSize program r call, call)
      rcases below with (lower | ⟨same, smaller⟩) | ⟨⟨same, sameSize⟩, later⟩
      · exact Prod.Lex.left _ _ lower
      · rw [same]
        exact Prod.Lex.right _ (Prod.Lex.left _ _ smaller)
      · rw [same, sameSize]
        exact Prod.Lex.right _ (Prod.Lex.right _ later)

variable {program}

/-- What is below a call is below every call alike to it. -/
theorem byRankings_of_alike {z next call : ℕ × Expr} : ∀ {rankings : List Ranking},
    (∀ r ∈ rankings, Alike program r next call) → byRankings program rankings z next → byRankings program rankings z call
  | [], _, below => below
  | r :: rest, alike, below => by
      obtain ⟨sameLevel, sameSize⟩ := alike r List.mem_cons_self
      rcases below with lower | ⟨⟨zLevel, zSize⟩, later⟩
      · refine .inl ?_
        unfold Below at lower ⊢
        rwa [sameLevel, sameSize] at lower
      · exact .inr ⟨⟨zLevel.trans sameLevel, zSize.trans sameSize⟩,
          byRankings_of_alike (fun r' inRest => alike r' (List.mem_cons_of_mem _ inRest)) later⟩

/-- **A call that is at most another at every ranking is below it or alike to it.** -/
theorem byRankings_or_alike {next call : ℕ × Expr} : ∀ {rankings : List Ranking},
    (∀ r ∈ rankings, AtMost program r next call) →
      byRankings program rankings next call ∨ ∀ r ∈ rankings, Alike program r next call
  | [], _ => .inr fun _ inside => absurd inside List.not_mem_nil
  | r :: rest, atMost => by
      obtain ⟨level, size⟩ := atMost r List.mem_cons_self
      rcases level.lt_or_eq with lower | same
      · exact .inl (.inl (.inl lower))
      rcases (size same).lt_or_eq with smaller | sameSize
      · exact .inl (.inl (.inr ⟨same, smaller⟩))
      rcases byRankings_or_alike (rankings := rest) fun r' inRest => atMost r' (List.mem_cons_of_mem _ inRest) with
        below | alike
      · exact .inl (.inr ⟨⟨same, sameSize⟩, below⟩)
      · refine .inr fun r' inside => ?_
        rcases List.mem_cons.mp inside with rfl | inRest
        · exact ⟨same, sameSize⟩
        · exact alike r' inRest

/-- A call's size is at least that for a clause that answers it at its level. -/
theorem le_topSize {r : Ranking} {call : ℕ × Expr} {index : ℕ} {d : Clause} (found : program[index]? = some d)
    (same : d.relation = call.1) (θ : ℕ → Expr) (atInput : inst θ d.input = call.2)
    (top : r.level index + 1 = callLevel program r.level call) : r.size index call.2 ≤ topSize program r call := by
  classical
  exact Finset.le_sup (f := fun index => r.size index call.2)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (List.getElem?_eq_some_iff.mp found).1, ⟨d, found, same, θ, atInput⟩,
      top⟩)

/-- A call at a level above zero is answered by a clause at that level. -/
theorem exists_top {level : ℕ → ℕ} {call : ℕ × Expr} (positive : 0 < callLevel program level call) :
    ∃ index, Answers program call index ∧ level index + 1 = callLevel program level call := by
  classical
  have nonempty : ((Finset.range program.length).filter (Answers program call)).Nonempty := by
    by_contra none
    rw [Finset.not_nonempty_iff_eq_empty] at none
    have zero : callLevel program level call = 0 := by
      unfold callLevel
      rw [show ((Finset.range program.length).filter (Answers program call)) = ∅ from by convert none]
      rfl
    omega
  obtain ⟨index, inside, attained⟩ := Finset.exists_mem_eq_sup _ nonempty fun index => level index + 1
  refine ⟨index, (Finset.mem_filter.mp inside).2, ?_⟩
  unfold callLevel
  convert attained.symm

variable {r : Ranking} {index : ℕ} {c : Clause} {relation : ℕ} {input : Tm} {θ : ℕ → Expr}

theorem callLevel_le_of_atMost (atMost : ∀ target ∈ targets program relation input, r.level target ≤ r.level index) :
    callLevel program r.level (relation, inst θ input) ≤ r.level index + 1 :=
  callLevel_le_of_targets fun target inside => Nat.succ_le_succ (atMost target inside)

/-- **A question is at most its call at a ranking** when every clause it may be answered by is at a lower level than the
call's clause, or at the same level with the question no larger for it than the call for its clause. -/
theorem atMost_of_targets (found : program[index]? = some c)
    (each : ∀ target ∈ targets program relation input, r.level target < r.level index ∨
      r.level target = r.level index ∧ r.size target (inst θ input) ≤ r.size index (inst θ c.input)) :
    AtMost program r (relation, inst θ input) (c.relation, inst θ c.input) := by
  classical
  have above : r.level index + 1 ≤ callLevel program r.level (c.relation, inst θ c.input) := le_callLevel found rfl θ rfl
  have below : callLevel program r.level (relation, inst θ input) ≤ r.level index + 1 :=
    callLevel_le_of_atMost fun target inside => (each target inside).elim Nat.le_of_lt fun same => same.1.le
  refine ⟨below.trans above, fun same => Finset.sup_le_iff.mpr fun target inside => ?_⟩
  have top : r.level index + 1 = callLevel program r.level (c.relation, inst θ c.input) := by omega
  obtain ⟨-, ⟨d, foundD, sameD, θ', atInput⟩, atTop⟩ := Finset.mem_filter.mp inside
  rcases each target (mem_targets foundD sameD (mayMatch_of_inst_eq input d.input atInput.symm)) with lower | ⟨-, size⟩
  · omega
  · exact size.trans (le_topSize found rfl θ rfl top)

/-- **A question is below its call at a ranking** when every clause it may be answered by is at a lower level than the
call's clause, or at the same level with the question smaller for it than the call for its clause. -/
theorem below_of_targets (found : program[index]? = some c)
    (each : ∀ target ∈ targets program relation input, r.level target < r.level index ∨
      r.level target = r.level index ∧ r.size target (inst θ input) < r.size index (inst θ c.input)) :
    Below program r (relation, inst θ input) (c.relation, inst θ c.input) := by
  classical
  have above : r.level index + 1 ≤ callLevel program r.level (c.relation, inst θ c.input) := le_callLevel found rfl θ rfl
  have below : callLevel program r.level (relation, inst θ input) ≤ r.level index + 1 :=
    callLevel_le_of_atMost fun target inside => (each target inside).elim Nat.le_of_lt fun same => same.1.le
  rcases (below.trans above).lt_or_eq with lower | same
  · exact .inl lower
  have top : r.level index + 1 = callLevel program r.level (c.relation, inst θ c.input) := by omega
  have smaller : ∀ target, Answers program (relation, inst θ input) target →
      r.level target + 1 = callLevel program r.level (relation, inst θ input) →
        r.size target (inst θ input) < r.size index (inst θ c.input) := by
    rintro target ⟨d, foundD, sameD, θ', atInput⟩ atTop
    rcases each target (mem_targets foundD sameD (mayMatch_of_inst_eq input d.input atInput.symm)) with lower | ⟨-, size⟩
    · omega
    · exact size
  refine .inr ⟨same, lt_of_lt_of_le ?_ (le_topSize found rfl θ rfl top)⟩
  obtain ⟨target, answers, atTop⟩ := exists_top (program := program) (level := r.level)
    (call := (relation, inst θ input)) (by omega)
  refine (Finset.sup_lt_iff (Nat.zero_lt_of_lt (smaller target answers atTop))).mpr fun other inside => ?_
  obtain ⟨-, answersOther, atTopOther⟩ := Finset.mem_filter.mp inside
  exact smaller other answersOther atTopOther

end Rankings

/-! ## Stages -/

/-- **A weighted stage**: a linear measure, with a level and a state for each clause, and size facts in the measure.

The clauses marked `bounded` answer with a value whose measure, at the state `answered` of their relation, is at most the
measure of their input at the state `asked`, plus the relation's `slack`. To compare a question with its call, the facts
of the earlier goals at `uses` are used, as many times as they are listed; for a clause's own fact, those at
`usesAtEnd`. -/
structure Stage (σ : Type) where
  measure : Measure σ
  level : ℕ → ℕ
  start : ℕ → σ
  asked : ℕ → σ
  answered : ℕ → σ
  slack : ℕ → ℤ
  bounded : ℕ → Bool
  uses : ℕ → ℕ → ℕ → List ℕ
  usesAtEnd : ℕ → List ℕ

namespace Stage

variable {σ : Type} (s : Stage σ) (program : List Clause)

/-- The ranking of a stage: each clause measures an input at its state. -/
def ranking : Ranking := ⟨s.level, fun index e => s.measure.weigh (s.start index) e⟩

/-- **The size fact of a question**, as a form that is not negative where the question holds: the measure of its input and
the slack, less the measure of its answer. -/
def gap : Goal → Option (Form σ)
  | .ask relation input output =>
      if (targets program relation input).all s.bounded then
        (s.measure.formAt (s.asked relation) input).bind fun i =>
          (s.measure.formAt (s.answered relation) output).map fun o =>
            (Form.addTimes ⟨s.slack relation, []⟩ 1 (i.atStates s.measure.above)).addTimes (-1) o
      else none
  | .query _ => none

/-- A form less the size facts of some goals. -/
def spend (goals : List Goal) : List ℕ → Form σ → Option (Form σ)
  | [], f => some f
  | j :: rest, f => (goals[j]?.bind (s.gap program)).bind fun g => spend goals rest (f.addTimes (-1) g)

/-- **The measure of a clause's input exceeds that of a pattern by a number**, given the size facts of some earlier
answers. -/
def exceeds [DecidableEq σ] (c : Clause) (passed : ℕ) (q q' : σ) (pattern : Tm) (uses : List ℕ) (least : ℤ) : Bool :=
  match s.measure.formAt q c.input, s.measure.formAt q' pattern with
  | some whole, some part =>
      (s.spend program (c.body.take passed) uses (whole.addTimes (-1) (part.atStates s.measure.above))).any
        (Form.atLeast s.measure least)
  | _, _ => false

/-- **The size facts of a stage hold** of what is derived: an answer to a call that only marked clauses answer is at most
the call and the relation's slack. -/
def FactsHold (derived : ℕ → Expr → Expr → Prop) : Prop :=
  ∀ (relation : ℕ) (x y : Expr), (∀ index, Answers program (relation, x) index → s.bounded index = true) →
    derived relation x y →
      (s.measure.weigh (s.answered relation) y : ℤ) ≤ s.measure.weigh (s.asked relation) x + s.slack relation

/-- The fact of a marked clause, checked. -/
def factCheck [DecidableEq σ] (index : ℕ) (c : Clause) : Bool :=
  !s.bounded index || s.exceeds program c c.body.length (s.asked c.relation) (s.answered c.relation) c.output
    (s.usesAtEnd index) (-s.slack c.relation)

section Sound

variable {s : Stage σ} {program : List Clause} {R : Relations} {derived : ℕ → Expr → Expr → Prop} {θ : ℕ → Expr}

theorem gap_nonneg (facts : s.FactsHold program derived) {g : Goal} {f : Form σ} (found : s.gap program g = some f)
    (holds : goalHolds R derived θ g) : 0 ≤ f.value fun q x => (s.measure.weigh q (θ x) : ℤ) := by
  cases g with
  | query condition => cases found
  | ask relation input output =>
      simp only [gap] at found
      split at found
      · rename_i marked
        obtain ⟨i, isInput, found⟩ := Option.bind_eq_some_iff.mp found
        obtain ⟨o, isOutput, rfl⟩ := Option.map_eq_some_iff.mp found
        have fact := facts relation _ _ (fun index answers => by
          obtain ⟨d, foundD, sameD, θ', atInput⟩ := answers
          exact List.all_eq_true.mp marked index
            (mem_targets foundD sameD (mayMatch_of_inst_eq input d.input atInput.symm))) holds
        have atInput := s.measure.formAt_value θ input _ isInput
        have atOutput := s.measure.formAt_value θ output _ isOutput
        have above := Form.value_le_above s.measure (s.measure.formAt_nonneg input _ isInput) θ
        rw [Form.value_addTimes, Form.value_addTimes, atOutput]
        rw [atInput] at above
        simp only [Form.value, List.map_nil, List.sum_nil, add_zero] at above ⊢
        linarith
      · cases found

theorem spend_value (facts : s.FactsHold program derived) {goals : List Goal}
    (holds : ∀ g ∈ goals, goalHolds R derived θ g) : ∀ {uses : List ℕ} {f rest : Form σ},
      s.spend program goals uses f = some rest →
        (rest.value fun q x => (s.measure.weigh q (θ x) : ℤ)) ≤ f.value fun q x => (s.measure.weigh q (θ x) : ℤ)
  | [], f, rest, found => by
      obtain rfl := Option.some.inj found
      exact le_rfl
  | j :: uses, f, rest, found => by
      obtain ⟨g, isGap, found⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨goal, goalFound, isGap⟩ := Option.bind_eq_some_iff.mp isGap
      have least := gap_nonneg facts isGap (holds goal (List.mem_of_getElem? goalFound))
      have later := spend_value facts holds found
      rw [Form.value_addTimes] at later
      linarith

/-- **A passing comparison holds of every instance whose earlier goals hold.** -/
theorem weigh_of_exceeds [DecidableEq σ] (facts : s.FactsHold program derived) {c : Clause} {passed : ℕ} {q q' : σ}
    {pattern : Tm} {uses : List ℕ} {least : ℤ}
    (checked : s.exceeds program c passed q q' pattern uses least = true)
    (goals : ∀ g ∈ c.body.take passed, goalHolds R derived θ g) :
    (s.measure.weigh q' (inst θ pattern) : ℤ) + least ≤ s.measure.weigh q (inst θ c.input) := by
  unfold exceeds at checked
  split at checked
  · rename_i whole part isWhole isPart
    obtain ⟨rest, isRest, enough⟩ : ∃ rest, s.spend program (c.body.take passed) uses
        (whole.addTimes (-1) (part.atStates s.measure.above)) = some rest ∧ rest.atLeast s.measure least = true := by
      cases isRest : s.spend program (c.body.take passed) uses (whole.addTimes (-1) (part.atStates s.measure.above)) with
      | none => simp [isRest] at checked
      | some rest => exact ⟨rest, rfl, by simpa [isRest] using checked⟩
    have bound := Form.atLeast_sound s.measure enough θ
    have spent := spend_value facts goals isRest
    rw [Form.value_addTimes, s.measure.formAt_value θ c.input _ isWhole] at spent
    have above := Form.value_le_above s.measure (s.measure.formAt_nonneg pattern _ isPart) θ
    rw [s.measure.formAt_value θ pattern _ isPart] at above
    linarith
  · cases checked

/-- **Checked size facts hold** of every derivation, by induction on its depth. -/
theorem factsHold_of_check [DecidableEq σ]
    (checked : ∀ (index : ℕ) (c : Clause), program[index]? = some c → s.factCheck program index c = true) :
    s.FactsHold program (Derives R program) := by
  have atDepth : ∀ depth, s.FactsHold program (DerivesAt R program depth) := by
    intro depth
    induction depth with
    | zero => intro _ _ _ _ derived; exact derived.elim
    | succ depth ih =>
        intro relation x y marked derived
        obtain ⟨c, member, rfl, θ, rfl, rfl, goals⟩ := derived
        obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp member
        have isMarked := marked index ⟨c, found, rfl, θ, rfl⟩
        have clause := checked index c found
        rw [factCheck, isMarked, Bool.not_true, Bool.false_or] at clause
        have bound := weigh_of_exceeds (R := R) (θ := θ) ih clause (by rwa [List.take_length])
        linarith
  intro relation x y marked derived
  obtain ⟨depth, derivedAt⟩ := derived
  exact atDepth depth relation x y marked derivedAt

end Sound

/-! ### Questions below their calls -/

section Orient

variable [DecidableEq σ] (index : ℕ) (c : Clause) (passed relation : ℕ) (input : Tm)

/-- **A question is below its call, or at most it, at a stage**: every clause it may be answered by is at a lower level, or
at the clause's level with the measure of the clause's input at least `least` more than the question's. -/
def orderedBy (least : ℤ) : Bool :=
  (targets program relation input).all fun target =>
    decide (s.level target < s.level index) ||
      (decide (s.level target = s.level index) &&
        s.exceeds program c passed (s.start index) (s.start target) input (s.uses index passed target) least)

end Orient

end Stage

section Check

variable {σ : Type} [DecidableEq σ]

/-- **A question is at most its call at every stage.** -/
def steady (stages : List (Stage σ)) (program : List Clause) (index : ℕ) (c : Clause) (passed relation : ℕ)
    (input : Tm) : Bool :=
  stages.all fun s => s.orderedBy program index c passed relation input 0

/-- **A question descends through the stages**: below its call at a stage, and at most its call at every stage before. -/
def orient (program : List Clause) (index : ℕ) (c : Clause) (passed relation : ℕ) (input : Tm) :
    List (Stage σ) → Bool
  | [] => false
  | s :: rest => s.orderedBy program index c passed relation input 1 ||
      (s.orderedBy program index c passed relation input 0 && orient program index c passed relation input rest)

/-- **Each question of a clause to a relation in `within` descends through the stages**, but the exempt ones. -/
def asksOrdered (stages : List (Stage σ)) (exempt : ℕ → ℕ → Bool) (within : List ℕ) (program : List Clause)
    (index : ℕ) (c : Clause) : Bool :=
  (List.range c.body.length).all fun passed => match c.body[passed]? with
    | some (.ask relation input _) =>
        !decide (relation ∈ within) || exempt index passed || orient program index c passed relation input stages
    | _ => true

/-- **What the check asks of one clause**: the size facts of the stages hold of it; the clause of a relation in `within`
asks only relations in `within` or settled, its questions descend and it is moded; the clause of a settled relation asks
only settled relations. -/
def orderedClauseCheck (stages : List (Stage σ)) (exempt : ℕ → ℕ → Bool) (within settled : List ℕ)
    (program : List Clause) (index : ℕ) (c : Clause) : Bool :=
  stages.all (fun s => s.factCheck program index c) &&
    (!decide (c.relation ∈ within) ||
      ((asked c).all (fun relation => decide (relation ∈ within ∨ relation ∈ settled)) &&
        asksOrdered stages exempt within program index c && modedCheck c)) &&
    (!decide (c.relation ∈ settled) || (asked c).all (· ∈ settled))

/-- **The check of calls ordered by weighted stages**, with some questions exempt: every clause passes
`orderedClauseCheck` at its index, the seeded relations are in `within` or settled, and every hosted clause passes
`hostedCheck`. -/
def orderedCheck (stages : List (Stage σ)) (exempt : ℕ → ℕ → Bool) (within settled : List ℕ) (program : List Clause)
    (seeded top : List ℕ) : Bool :=
  program.zipIdx.all (fun p => orderedClauseCheck stages exempt within settled program p.2 p.1) &&
    seeded.all (fun relation => decide (relation ∈ within ∨ relation ∈ settled)) &&
    top.all fun index => match program[index]? with
      | some c => hostedCheck within settled c
      | none => true

/-- **The weighted check**: every question to a relation in `within` descends through the stages. -/
def weightedCheck (stages : List (Stage σ)) (within settled : List ℕ) (program : List Clause) (seeded top : List ℕ) :
    Bool :=
  orderedCheck stages (fun _ _ => false) within settled program seeded top

/-! ## Soundness -/

section Sound

variable {R : Relations} {program : List Clause} {index : ℕ} {c : Clause} {passed relation : ℕ} {input : Tm}
  {θ : ℕ → Expr}

theorem below_of_ordered {s : Stage σ} {derived : ℕ → Expr → Expr → Prop} (facts : s.FactsHold program derived)
    (found : program[index]? = some c) (goals : ∀ g ∈ c.body.take passed, goalHolds R derived θ g)
    (checked : s.orderedBy program index c passed relation input 1 = true) :
    Below program s.ranking (relation, inst θ input) (c.relation, inst θ c.input) := by
  simp only [Stage.orderedBy, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at checked
  refine below_of_targets found fun target inside => (checked target inside).imp_right fun ⟨same, less⟩ => ⟨same, ?_⟩
  have bound := Stage.weigh_of_exceeds facts less goals
  show s.measure.weigh (s.start target) (inst θ input) < s.measure.weigh (s.start index) (inst θ c.input)
  omega

theorem atMost_of_ordered {s : Stage σ} {derived : ℕ → Expr → Expr → Prop} (facts : s.FactsHold program derived)
    (found : program[index]? = some c) (goals : ∀ g ∈ c.body.take passed, goalHolds R derived θ g)
    (checked : s.orderedBy program index c passed relation input 0 = true) :
    AtMost program s.ranking (relation, inst θ input) (c.relation, inst θ c.input) := by
  simp only [Stage.orderedBy, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at checked
  refine atMost_of_targets found fun target inside => (checked target inside).imp_right fun ⟨same, atMost⟩ => ⟨same, ?_⟩
  have bound := Stage.weigh_of_exceeds facts atMost goals
  show s.measure.weigh (s.start target) (inst θ input) ≤ s.measure.weigh (s.start index) (inst θ c.input)
  omega

/-- **A question that descends through the stages is below its call.** -/
theorem byRankings_of_orient {derived : ℕ → Expr → Expr → Prop} (found : program[index]? = some c)
    (goals : ∀ g ∈ c.body.take passed, goalHolds R derived θ g) : ∀ {stages : List (Stage σ)},
      (∀ s ∈ stages, s.FactsHold program derived) → orient program index c passed relation input stages = true →
        byRankings program (stages.map Stage.ranking) (relation, inst θ input) (c.relation, inst θ c.input)
  | [], _, checked => by simp [orient] at checked
  | s :: rest, facts, checked => by
      simp only [orient, Bool.or_eq_true, Bool.and_eq_true] at checked
      have here := facts s List.mem_cons_self
      rcases checked with strict | ⟨weak, later⟩
      · exact .inl (below_of_ordered here found goals strict)
      · obtain ⟨level, size⟩ := atMost_of_ordered here found goals weak
        rcases level.lt_or_eq with lower | same
        · exact .inl (.inl lower)
        rcases (size same).lt_or_eq with smaller | sameSize
        · exact .inl (.inr ⟨same, smaller⟩)
        · exact .inr ⟨⟨same, sameSize⟩,
            byRankings_of_orient found goals (fun t inRest => facts t (List.mem_cons_of_mem _ inRest)) later⟩

/-- A question that is at most its call at every stage is below it or alike to it. -/
theorem byRankings_or_alike_of_steady {derived : ℕ → Expr → Expr → Prop} {stages : List (Stage σ)}
    (facts : ∀ s ∈ stages, s.FactsHold program derived) (found : program[index]? = some c)
    (goals : ∀ g ∈ c.body.take passed, goalHolds R derived θ g)
    (checked : steady stages program index c passed relation input = true) :
    byRankings program (stages.map Stage.ranking) (relation, inst θ input) (c.relation, inst θ c.input) ∨
      ∀ r ∈ stages.map Stage.ranking, Alike program r (relation, inst θ input) (c.relation, inst θ c.input) := by
  refine byRankings_or_alike fun r inside => ?_
  obtain ⟨s, inStages, rfl⟩ := List.mem_map.mp inside
  exact atMost_of_ordered (facts s inStages) found goals (List.all_eq_true.mp checked s inStages)

end Sound

/-- **What a passing check says**, with some questions exempt. -/
structure Ordered (R : Relations) (stages : List (Stage σ)) (exempt : ℕ → ℕ → Bool) (within settled : List ℕ)
    (program : List Clause) (seeded top : List ℕ) : Prop where
  facts : ∀ s ∈ stages, s.FactsHold program (Derives R program)
  seeds : ∀ relation ∈ seeded, relation ∈ within ∨ relation ∈ settled
  hosted : ∀ index ∈ top, ∀ c : Clause, program[index]? = some c → (∀ r ∈ asked c, r ∈ within ∨ r ∈ settled) ∧ Moded c
  closed : ∀ (index : ℕ) (c : Clause), program[index]? = some c → c.relation ∈ within →
    (∀ r ∈ asked c, r ∈ within ∨ r ∈ settled) ∧ Moded c
  settledClosed : ∀ (index : ℕ) (c : Clause), program[index]? = some c → c.relation ∈ settled → ∀ r ∈ asked c, r ∈ settled
  descends : ∀ (index : ℕ) (c : Clause), program[index]? = some c → c.relation ∈ within → ∀ (θ : ℕ → Expr)
    (passed relation : ℕ) (input output : Tm), c.body[passed]? = some (.ask relation input output) → relation ∈ within →
    (∀ g ∈ c.body.take passed, goalHolds R (Derives R program) θ g) → exempt index passed = true ∨
      byRankings program (stages.map Stage.ranking) (relation, inst θ input) (c.relation, inst θ c.input)

variable {stages : List (Stage σ)} {exempt : ℕ → ℕ → Bool} {within settled : List ℕ} {program : List Clause}
  {seeded top : List ℕ} {R : Relations}

theorem ordered_of_check (checked : orderedCheck stages exempt within settled program seeded top = true) :
    Ordered R stages exempt within settled program seeded top := by
  simp only [orderedCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨clauses, seeds⟩, hosted⟩ := checked
  have clauseAt : ∀ (index : ℕ) (c : Clause), program[index]? = some c →
      (∀ s ∈ stages, s.factCheck program index c = true) ∧
        (c.relation ∈ within → (∀ r ∈ asked c, r ∈ within ∨ r ∈ settled) ∧
          asksOrdered stages exempt within program index c = true ∧ Moded c) ∧
        (c.relation ∈ settled → ∀ r ∈ asked c, r ∈ settled) := by
    intro index c found
    have clause := clauses (c, index) (List.mem_zipIdx_iff_getElem?.mpr found)
    simp only [orderedClauseCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      List.all_eq_true, decide_eq_true_eq] at clause
    obtain ⟨⟨facts, inWithin⟩, inSettled⟩ := clause
    refine ⟨facts, fun inside => ?_, fun settledHere => ?_⟩
    · rcases inWithin with outside | ⟨⟨asks, descends⟩, moded⟩
      · exact absurd inside outside
      · exact ⟨asks, descends, moded_of_check moded⟩
    · rcases inSettled with outside | asks
      · exact absurd settledHere outside
      · exact asks
  have facts : ∀ s ∈ stages, s.FactsHold program (Derives R program) := fun s inside =>
    Stage.factsHold_of_check fun index c found => (clauseAt index c found).1 s inside
  refine ⟨facts, seeds, fun index inTop c found => ?_, fun index c found inside =>
    ⟨((clauseAt index c found).2.1 inside).1, ((clauseAt index c found).2.1 inside).2.2⟩,
    fun index c found => (clauseAt index c found).2.2, ?_⟩
  · have atIndex := hosted index inTop
    rw [found] at atIndex
    exact of_hostedCheck atIndex
  · intro index c found inside θ passed relation input output goalFound inNext goals
    have ordered := ((clauseAt index c found).2.1 inside).2.1
    have atPassed := List.all_eq_true.mp ordered passed
      (List.mem_range.mpr (List.getElem?_eq_some_iff.mp goalFound).1)
    rw [goalFound] at atPassed
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at atPassed
    rcases atPassed with (outside | isExempt) | descends
    · exact absurd inNext outside
    · exact .inl isExempt
    · exact .inr (byRankings_of_orient found goals facts descends)

/-- **Soundness of the weighted check**: when the conditions are finitely valued and the settled calls finite, a passing
check gives descent through the stages. -/
theorem callsDescend_of_weightedCheck
    (valued : ∀ (name : ℕ) (arguments : List Expr), {value | R name arguments value}.Finite)
    (settledFinite : ∀ relation ∈ settled, ∀ v : Expr, CallFinite R program (relation, v))
    (checked : weightedCheck stages within settled program seeded top = true) :
    CallsDescend R program seeded top (byRankings program (stages.map Stage.ranking)) (· ∈ within) (· ∈ settled) := by
  have ordered := ordered_of_check (R := R) checked
  exact {
    wf := byRankings_wf program _
    seeds := ordered.seeds
    hosted := fun index inTop c found _ relation _ _ goalFound =>
      (ordered.hosted index inTop c found).1 relation (mem_asked goalFound)
    closed := fun index c found inside _ relation _ _ goalFound =>
      (ordered.closed index c found inside).1 relation (mem_asked goalFound)
    settledClosed := fun index c found settledHere _ relation _ _ goalFound =>
      ordered.settledClosed index c found settledHere relation (mem_asked goalFound)
    settledFinite := fun relation v settledHere => settledFinite relation settledHere v
    descends := fun index c found inside θ passed relation input output goalFound inNext goals =>
      (ordered.descends index c found inside θ passed relation input output goalFound inNext goals).resolve_left (by simp)
    moded := fun index c found relevant => relevant.elim (fun inside => (ordered.closed index c found inside).2)
      fun inTop => (ordered.hosted index inTop c found).2
    valued := fun _ _ _ _ condition _ arguments => valued condition.name arguments }

/-- **A passing weighted check gives finite tables at every term.** -/
theorem finiteTables_of_weightedCheck
    (valued : ∀ (name : ℕ) (arguments : List Expr), {value | R name arguments value}.Finite)
    (settledFinite : ∀ relation ∈ settled, ∀ v : Expr, CallFinite R program (relation, v))
    (checked : weightedCheck stages within settled program seeded top = true) (x : Expr) :
    FiniteTables R program seeded top x :=
  finiteTables_of_descent (callsDescend_of_weightedCheck valued settledFinite checked) x

end Check

/-! ## The run rule by rule -/

section Runs

variable {σ : Type} [DecidableEq σ] {stages : List (Stage σ)} {within settled : List ℕ}

/-- **A passing weighted check saturates the run rule by rule**, at every term, when the settled calls are finite. -/
theorem perRule_saturates_of_weightedCheck (relEnv : RelationEnv) (language : LanguageDef.Source) (clauses : List Clause)
    (settledFinite : ∀ relation ∈ settled, ∀ v : Expr, CallFinite (DemandRules.premiseRelations relEnv language)
      (Compiler.perRuleProgram language clauses) (relation, v))
    (checked : weightedCheck stages within settled (Compiler.perRuleProgram language clauses) []
      (Compiler.hostedIndices language clauses) = true) (terms : Expr → Prop) :
    Saturation.Saturates (DemandRules.premiseRelations relEnv language) terms
      (Compiler.perRuleRules language clauses) :=
  saturates_iff.mpr fun x _ =>
    finiteTables_of_weightedCheck (premiseRelations_finite relEnv language) settledFinite checked x

/-- The calls of the library of unification are finite in every compiled program. -/
theorem librarySettled_finite (relEnv : RelationEnv) {language : LanguageDef.Source} {supply : List String}
    {program : List Clause} (computed : EquationRules.clausesOf language supply = .ok program) :
    ∀ relation ∈ librarySettled, ∀ v : Expr, CallFinite (DemandRules.premiseRelations relEnv language)
      (Compiler.perRuleProgram language program) (relation, v) := by
  intro relation inside v
  have bounds : 7 ≤ relation ∧ relation ≤ 16 := by
    simp only [librarySettled, List.mem_cons, List.not_mem_nil, or_false] at inside
    omega
  exact library_callFinite (compiled_libraryOnly computed) (premiseRelations_apart relEnv language)
    (premiseRelations_finite relEnv language 0) bounds.1 bounds.2 v

/-- **A weighted check that passes with the library of unification settled saturates the run rule by rule**, at every
term. -/
theorem perRule_saturates_of_libraryWeightedCheck (relEnv : RelationEnv) {language : LanguageDef.Source} {supply : List String}
    {program : List Clause} (computed : EquationRules.clausesOf language supply = .ok program)
    (checked : weightedCheck stages within librarySettled (Compiler.perRuleProgram language program) []
      (Compiler.hostedIndices language program) = true) (terms : Expr → Prop) :
    Saturation.Saturates (DemandRules.premiseRelations relEnv language) terms
      (Compiler.perRuleRules language program) :=
  perRule_saturates_of_weightedCheck relEnv language program (librarySettled_finite relEnv computed) checked terms

end Runs

/-! ## The staged check is a case -/

section Parts

/-- The coefficient of an unknown in a form, whatever its state. -/
def load (f : Form (List Bool)) (x : ℕ) : ℤ := (f.addends.map fun t => if t.2.2 = x then t.1 else 0).sum

/-- The sum of the coefficients of a form. -/
def coefficients (f : Form (List Bool)) : ℤ := (f.addends.map fun t => t.1).sum

theorem load_addTimes (f g : Form (List Bool)) (k : ℤ) (x : ℕ) : load (f.addTimes k g) x = load f x + k * load g x := by
  have scaled : ∀ l : List (ℤ × List Bool × ℕ),
      ((l.map fun t => (k * t.1, t.2)).map fun t => if t.2.2 = x then t.1 else 0).sum =
        k * (l.map fun t => if t.2.2 = x then t.1 else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons t l ih =>
        simp only [List.map_cons, List.sum_cons, ih, mul_add]
        split <;> ring
  simp only [load, Form.addTimes, List.map_append, List.sum_append, scaled]

theorem coefficients_addTimes (f g : Form (List Bool)) (k : ℤ) :
    coefficients (f.addTimes k g) = coefficients f + k * coefficients g := by
  have scaled : ∀ l : List (ℤ × List Bool × ℕ),
      ((l.map fun t => (k * t.1, t.2)).map fun t => t.1).sum = k * (l.map fun t => t.1).sum := by
    intro l
    induction l with
    | nil => simp
    | cons t l ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        ring
  simp only [coefficients, Form.addTimes, List.map_append, List.sum_append, scaled]

/-- **What a form at the end of every path says**: a number, and some unknowns held, less some others. -/
structure Reads (f : Form (List Bool)) (held lent : Multiset ℕ) (number : ℤ) : Prop where
  number : f.number = number
  load : ∀ x, load f x = held.count x - lent.count x
  coefficients : coefficients f = Multiset.card held - Multiset.card lent
  atEnd : ∀ t ∈ f.addends, t.2.1 = []

/-- A form less what another says. -/
theorem Reads.less {f g : Form (List Bool)} {held lent held' lent' : Multiset ℕ} {n n' : ℤ} (reads : Reads f held lent n)
    (less : Reads g held' lent' n') : Reads (f.addTimes (-1) g) (held + lent') (lent + held') (n - n') where
  number := by simp [Form.addTimes, reads.number, less.number, sub_eq_add_neg]
  load := fun x => by
    rw [load_addTimes, reads.load, less.load, Multiset.count_add, Multiset.count_add]
    push_cast
    ring
  coefficients := by
    rw [coefficients_addTimes, reads.coefficients, less.coefficients, Multiset.card_add, Multiset.card_add]
    push_cast
    ring
  atEnd := by
    intro t inside
    simp only [Form.addTimes, List.mem_append, List.mem_map] at inside
    rcases inside with inF | ⟨u, inG, rfl⟩
    · exact reads.atEnd t inF
    · exact less.atEnd u inG

theorem Reads.congr {f : Form (List Bool)} {held lent held' lent' : Multiset ℕ} {n n' : ℤ} (reads : Reads f held lent n)
    (same : held + lent' = held' + lent) (number : n = n') : Reads f held' lent' n' where
  number := reads.number.trans number
  load := fun x => by
    have counts := congrArg (Multiset.count x) same
    rw [Multiset.count_add, Multiset.count_add] at counts
    rw [reads.load]
    omega
  coefficients := by
    have cards := congrArg Multiset.card same
    rw [Multiset.card_add, Multiset.card_add] at cards
    rw [reads.coefficients]
    omega
  atEnd := reads.atEnd

theorem countTm_partWeights (path : List Bool) (t : Tm) : partWeights.countTm path t = some (partCount path) := by
  match t with
  | .var _ => rfl
  | .const (.sym _) => rfl
  | .const (.name _) => rfl
  | .app .app _ => rfl
  | .app .code _ => rfl

/-- The form of a pattern in the size of a part: the constructors and the unknowns of the pattern's part. -/
theorem reads_formAt : ∀ (t : Tm) (path : List Bool), ∃ f, partWeights.formAt path t = some f ∧
    f.number = shape (partTm path t) ∧ (∀ x, load f x = (unknowns (partTm path t)).count x) ∧
      coefficients f = (unknowns (partTm path t)).length ∧ (exactPart path t = true → ∀ u ∈ f.addends, u.2.1 = [])
  | .var x, path => by
      have whole : partTm path (.var x : Tm) = .var x := by cases path <;> rfl
      refine ⟨_, rfl, by rw [whole]; rfl, fun y => ?_, by rw [whole]; rfl, fun exact u inside => ?_⟩
      · rw [whole]
        by_cases same : x = y <;> simp [load, unknowns, same]
      · cases path with
        | nil =>
            rw [List.mem_singleton.mp inside]
        | cons b path => simp [exactPart] at exact
  | .const c, path => by
      refine ⟨_, rfl, ?_⟩
      cases path <;> simp [partTm, shape, load, coefficients, unknowns, partWeights]
  | .app .code ts, path => by
      obtain ⟨f, isF, number, loads, sum, ends⟩ := reads_formAt (ts body) []
      have whole : partTm path (.app .code ts : Tm) = .app .code ts := by cases path <;> rfl
      refine ⟨(Form.addTimes ⟨1, []⟩ 1 (Form.addTimes ⟨0, []⟩ 1 f)), ?_, ?_, ?_, ?_, ?_⟩
      · simp [Weights.formAt, partWeights, Weights.times] at isF ⊢
        simp [isF]
      · rw [whole]
        simp [Form.addTimes, number, shape, partTm, add_comm]
      · intro x
        rw [whole, load_addTimes, load_addTimes, loads]
        simp [load, unknowns, partTm]
      · rw [whole, coefficients_addTimes, coefficients_addTimes, sum]
        simp [coefficients, unknowns, partTm]
      · intro _ u inside
        simp only [Form.addTimes, List.nil_append, List.mem_map] at inside
        obtain ⟨t, ⟨t', inF, rfl⟩, rfl⟩ := inside
        exact ends (by cases ts body <;> rfl) t' inF
  | .app .app ts, [] => by
      obtain ⟨f, isF, number, loads, sum, ends⟩ := reads_formAt (ts head) []
      obtain ⟨g, isG, number', loads', sum', ends'⟩ := reads_formAt (ts tail) []
      refine ⟨Form.addTimes (Form.addTimes ⟨1, []⟩ 1 (Form.addTimes ⟨0, []⟩ 1 f)) 1 (Form.addTimes ⟨0, []⟩ 1 g),
        ?_, ?_, ?_, ?_, ?_⟩
      · simp [Weights.formAt, countTm_partWeights, partCount, Weights.times, isF, isG]
      · simp [Form.addTimes, number, number', shape, partTm]
        ring
      · intro x
        simp only [load_addTimes, loads, loads']
        simp [load, unknowns, partTm]
      · simp only [coefficients_addTimes, sum, sum']
        simp [coefficients, unknowns, partTm]
      · intro _ u inside
        simp only [Form.addTimes, List.nil_append, List.mem_append, List.mem_map] at inside
        rcases inside with ⟨t, ⟨t', inF, rfl⟩, rfl⟩ | ⟨t, ⟨t', inG, rfl⟩, rfl⟩
        · exact ends (by cases ts head <;> rfl) t' inF
        · exact ends' (by cases ts tail <;> rfl) t' inG
  | .app .app ts, false :: path => by
      obtain ⟨f, isF, number, loads, sum, ends⟩ := reads_formAt (ts head) path
      refine ⟨Form.addTimes (Form.addTimes ⟨0, []⟩ 1 (Form.addTimes ⟨0, []⟩ 1 f)) 1 ⟨0, []⟩, ?_, ?_, ?_, ?_, ?_⟩
      · simp [Weights.formAt, countTm_partWeights, partCount, Weights.times, isF]
      · simp [Form.addTimes, number, partTm]
      · intro x
        simp only [load_addTimes, loads]
        simp [load, partTm]
      · simp only [coefficients_addTimes, sum]
        simp [coefficients, partTm]
      · intro exact u inside
        simp only [Form.addTimes, List.nil_append, List.map_nil, List.append_nil, List.mem_map] at inside
        obtain ⟨t, ⟨t', inF, rfl⟩, rfl⟩ := inside
        exact ends exact t' inF
  | .app .app ts, true :: path => by
      obtain ⟨f, isF, number, loads, sum, ends⟩ := reads_formAt (ts tail) path
      refine ⟨Form.addTimes (Form.addTimes ⟨0, []⟩ 1 ⟨0, []⟩) 1 (Form.addTimes ⟨0, []⟩ 1 f), ?_, ?_, ?_, ?_, ?_⟩
      · simp [Weights.formAt, countTm_partWeights, partCount, Weights.times, isF]
      · simp [Form.addTimes, number, partTm]
      · intro x
        simp only [load_addTimes, loads]
        simp [load, partTm]
      · simp only [coefficients_addTimes, sum]
        simp [coefficients, partTm]
      · intro exact u inside
        simp only [Form.addTimes, List.nil_append, List.map_nil, List.mem_map] at inside
        obtain ⟨t, ⟨t', inF, rfl⟩, rfl⟩ := inside
        exact ends exact t' inF

theorem load_atStates (change : List Bool → List Bool) (f : Form (List Bool)) (x : ℕ) :
    load (f.atStates change) x = load f x := by
  simp [load, Form.atStates, Function.comp_def]

theorem coefficients_atStates (change : List Bool → List Bool) (f : Form (List Bool)) :
    coefficients (f.atStates change) = coefficients f := by
  simp [coefficients, Form.atStates, Function.comp_def]

/-- Measured whole, a pattern's part is its constructors and its unknowns. -/
theorem reads_above {t : Tm} {path : List Bool} {f : Form (List Bool)} (found : partWeights.formAt path t = some f) :
    Reads (f.atStates partMeasure.above) (unknowns (partTm path t) : Multiset ℕ) 0 (shape (partTm path t)) := by
  obtain ⟨g, isG, number, loads, sum, -⟩ := reads_formAt t path
  obtain rfl := Option.some.inj (found.symm.trans isG)
  refine ⟨number, fun x => ?_, ?_, fun u inside => ?_⟩
  · rw [load_atStates, loads]
    simp
  · rw [coefficients_atStates, sum]
    simp
  · obtain ⟨t, -, rfl⟩ := List.mem_map.mp inside
    rfl

/-- At an exact path, the same holds of the pattern's form. -/
theorem reads_exact {t : Tm} {path : List Bool} {f : Form (List Bool)} (found : partWeights.formAt path t = some f)
    (exact : exactPart path t = true) : Reads f (unknowns (partTm path t) : Multiset ℕ) 0 (shape (partTm path t)) := by
  obtain ⟨g, isG, number, loads, sum, ends⟩ := reads_formAt t path
  obtain rfl := Option.some.inj (found.symm.trans isG)
  exact ⟨number, fun x => by rw [loads]; simp, by rw [sum]; simp, ends exact⟩

/-- The positions of the answers that `DescentCheck.spend` exchanges, from a position on. -/
def usedBy (fact : ℕ → Option ℤ) : Budget → ℕ → List (Goal × Bool) → List ℕ
  | _, _, [] => []
  | b, j, (.ask relation input output, true) :: rest =>
      if (fact relation).isSome ∧ (unknowns input : Multiset ℕ) ≤ b.held then
        j :: usedBy fact (exchange fact b (.ask relation input output)) (j + 1) rest
      else usedBy fact b (j + 1) rest
  | b, j, (.ask _ _ _, false) :: rest => usedBy fact b (j + 1) rest
  | b, j, (.query _, _) :: rest => usedBy fact b (j + 1) rest

/-- **A stage of parts as a weighted stage**, with the size facts of the relations. -/
def partStage (fact : ℕ → Option ℤ) (program : List Clause) (s : ClauseStages.Stage) : Stage (List Bool) where
  measure := partMeasure
  level := s.level
  start := s.path
  asked := fun _ => []
  answered := fun _ => []
  slack := fun relation => (fact relation).getD 0
  bounded := fun index => program[index]?.any fun c => (fact c.relation).isSome
  uses := fun index passed target => match program[index]? with
    | some c => match c.body[passed]? with
        | some (.ask _ input _) => usedBy fact (startAt (s.path index) c) 0
            (plan fact (unknowns (partTm (s.path target) input)) (c.body.take passed))
        | _ => []
    | none => []
  usesAtEnd := fun index => match program[index]? with
    | some c => usedBy fact (startAt [] c) 0 (plan fact (unknowns c.output) (c.body.take c.body.length))
    | none => []

section Contained

variable {fact : ℕ → Option ℤ} {program : List Clause} {s : ClauseStages.Stage}

theorem bounded_of_fact {relation : ℕ} {k : ℤ} (known : fact relation = some k) (input : Tm) :
    (targets program relation input).all (partStage fact program s).bounded = true := by
  refine List.all_eq_true.mpr fun index inside => ?_
  obtain ⟨d, found, same⟩ := of_mem_targets inside
  simp [partStage, found, same, known]

/-- The size fact of a question whose relation has one. -/
theorem reads_gap {relation : ℕ} {k : ℤ} (known : fact relation = some k) (input output : Tm) :
    ∃ g, (partStage fact program s).gap program (.ask relation input output) = some g ∧
      Reads g (unknowns input : Multiset ℕ) (unknowns output : Multiset ℕ) (k + shape input - shape output) := by
  obtain ⟨i, isI, -⟩ := reads_formAt input []
  obtain ⟨o, isO, -⟩ := reads_formAt output []
  have atEnd : ∀ t : Tm, exactPart [] t = true := fun t => by cases t <;> rfl
  have whole : ∀ t : Tm, partTm [] t = t := fun t => by cases t <;> rfl
  have inputReads := reads_above isI
  have outputReads := reads_exact isO (atEnd output)
  rw [whole] at inputReads outputReads
  refine ⟨(Form.addTimes ⟨k, []⟩ 1 (i.atStates partMeasure.above)).addTimes (-1) o, ?_, ?_⟩
  · simp only [Stage.gap]
    rw [ite_eq_left (bounded_of_fact known input)]
    simp [partStage, partMeasure, isI, isO, known]
  · have start : Reads (Form.addTimes ⟨k, []⟩ 1 (i.atStates partMeasure.above)) (unknowns input : Multiset ℕ) 0
        (k + shape input) := by
      refine ⟨by simp [Form.addTimes, inputReads.number], fun x => ?_, ?_, fun t inside => ?_⟩
      · rw [load_addTimes, inputReads.load]
        simp [load]
      · rw [coefficients_addTimes, inputReads.coefficients]
        simp [coefficients]
      · simp only [Form.addTimes, List.nil_append, List.mem_map] at inside
        obtain ⟨u, inI, rfl⟩ := inside
        exact inputReads.atEnd u inI
    exact (start.less outputReads).congr (by simp) rfl

/-- **Spending the size facts of the exchanged answers** gives the budget after the exchanges. -/
theorem spend_usedBy {goals : List Goal} {lent : Multiset ℕ} {n : ℤ} : ∀ (marked : List (Goal × Bool)) (b : Budget)
    (j : ℕ) (f : Form (List Bool)), (∀ i p, marked[i]? = some p → goals[j + i]? = some p.1) →
      Reads f b.held lent (b.number - n) → ∃ f', (partStage fact program s).spend program goals
        (usedBy fact b j marked) f = some f' ∧
          Reads f' (DescentCheck.spend fact b marked).held lent ((DescentCheck.spend fact b marked).number - n)
  | [], b, j, f, _, reads => ⟨f, rfl, reads⟩
  | (.ask relation input output, true) :: rest, b, j, f, places, reads => by
      have later : ∀ i p, rest[i]? = some p → goals[j + 1 + i]? = some p.1 := fun i p found => by
        have := places (i + 1) p (by simpa using found)
        rwa [show j + (i + 1) = j + 1 + i by omega] at this
      by_cases exchanges : (fact relation).isSome ∧ (unknowns input : Multiset ℕ) ≤ b.held
      · obtain ⟨some_, held⟩ := exchanges
        obtain ⟨k, known⟩ := Option.isSome_iff_exists.mp some_
        obtain ⟨g, isGap, gapReads⟩ := reads_gap (program := program) (s := s) known input output
        have changed : exchange fact b (.ask relation input output) =
            ⟨b.held - unknowns input + unknowns output, b.number + shape output - shape input - k⟩ := by
          simp [exchange, known, held]
        have next : Reads (f.addTimes (-1) g) (exchange fact b (.ask relation input output)).held lent
            ((exchange fact b (.ask relation input output)).number - n) := by
          rw [changed]
          refine (reads.less gapReads).congr ?_ (by ring)
          have split : b.held = b.held - (unknowns input : Multiset ℕ) + unknowns input :=
            (tsub_add_cancel_of_le held).symm
          conv_lhs => rw [split]
          dsimp only
          ac_rfl
        obtain ⟨f', found, final⟩ := spend_usedBy rest _ (j + 1) _ later next
        refine ⟨f', ?_, by simpa only [DescentCheck.spend] using final⟩
        have here : goals[j]? = some (.ask relation input output) := by simpa using places 0 _ rfl
        simp only [usedBy, known, Option.isSome_some, held, and_self, ite_true, Stage.spend, here, Option.bind_some,
          isGap]
        exact found
      · have unchanged : exchange fact b (.ask relation input output) = b := by
          simp only [not_and_or, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at exchanges
          rcases exchanges with none | notHeld
          · simp [exchange, none]
          · cases known : fact relation <;> simp [exchange, known, notHeld]
        obtain ⟨f', found, final⟩ := spend_usedBy rest b (j + 1) f later reads
        refine ⟨f', ?_, by simpa only [DescentCheck.spend, unchanged] using final⟩
        simp only [usedBy, exchanges, ite_false]
        exact found
  | (.ask relation input output, false) :: rest, b, j, f, places, reads => by
      obtain ⟨f', found, final⟩ := spend_usedBy rest b (j + 1) f (fun i p found => by
        have := places (i + 1) p (by simpa using found)
        rwa [show j + (i + 1) = j + 1 + i by omega] at this) reads
      exact ⟨f', found, by simpa only [DescentCheck.spend] using final⟩
  | (.query condition, mark) :: rest, b, j, f, places, reads => by
      obtain ⟨f', found, final⟩ := spend_usedBy rest b (j + 1) f (fun i p found => by
        have := places (i + 1) p (by simpa using found)
        rwa [show j + (i + 1) = j + 1 + i by omega] at this) reads
      refine ⟨f', found, ?_⟩
      cases mark <;> simpa only [DescentCheck.spend, exchange] using final

theorem total_eq_load {f : Form (List Bool)} (ends : ∀ t ∈ f.addends, t.2.1 = []) (x : ℕ) :
    Form.total f.addends ([], x) = load f x := by
  have each : ∀ l : List (ℤ × List Bool × ℕ), (∀ t ∈ l, t.2.1 = []) →
      (l.map fun t => if t.2 = ([], x) then t.1 else 0).sum = (l.map fun t => if t.2.2 = x then t.1 else 0).sum := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons t l ih =>
        intro atEnd
        have here : (t.2 = ([], x)) = (t.2.2 = x) := by
          have := atEnd t List.mem_cons_self
          obtain ⟨a, p, y⟩ := t
          simp only at this
          subst this
          simp
        simp only [List.map_cons, List.sum_cons, here, ih fun u inL => atEnd u (List.mem_cons_of_mem _ inL)]
  exact each f.addends ends

/-- **A comparison by budgets is a comparison by the size of a part.** -/
theorem exceeds_of_budget {c : Clause} {passed : ℕ} {path path' : List Bool} {pattern : Tm} {k : ℤ}
    (exact : exactPart path c.input = true)
    (held : (unknowns (partTm path' pattern) : Multiset ℕ) ≤ (budgetAt fact path c passed (partTm path' pattern)).held)
    (enough : (shape (partTm path' pattern) : ℤ) + k ≤ (budgetAt fact path c passed (partTm path' pattern)).number +
      Multiset.card ((budgetAt fact path c passed (partTm path' pattern)).held - (unknowns (partTm path' pattern) :
        Multiset ℕ))) :
    (partStage fact program s).exceeds program c passed path path' pattern
      (usedBy fact (startAt path c) 0 (plan fact (unknowns (partTm path' pattern)) (c.body.take passed))) k = true := by
  obtain ⟨whole, isWhole, -⟩ := reads_formAt c.input path
  obtain ⟨part, isPart, -⟩ := reads_formAt pattern path'
  have start := ((reads_exact isWhole exact).less (reads_above isPart)).congr
    (held' := (startAt path c).held) (lent' := (unknowns (partTm path' pattern) : Multiset ℕ))
    (n' := (startAt path c).number - shape (partTm path' pattern)) (by simp [startAt]) rfl
  obtain ⟨rest, isRest, reads⟩ := spend_usedBy (program := program) (s := s) (goals := c.body.take passed)
    (plan fact (unknowns (partTm path' pattern)) (c.body.take passed)) (startAt path c) 0 _ (fun i p found => by
      have same : (plan fact (unknowns (partTm path' pattern)) (c.body.take passed)).map Prod.fst =
          c.body.take passed := by rw [plan, List.map_reverse, planBack_goals, List.reverse_reverse]
      rw [← same, Nat.zero_add, List.getElem?_map, found]
      rfl) start
  have final : (partStage fact program s).spend program (c.body.take passed) (usedBy fact (startAt path c) 0
      (plan fact (unknowns (partTm path' pattern)) (c.body.take passed)))
      (whole.addTimes (-1) (part.atStates partMeasure.above)) = some rest := isRest
  have checked : rest.atLeast partMeasure k = true := by
    simp only [Form.atLeast, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨fun t inside => ?_, ?_⟩
    · obtain ⟨a, p, x⟩ := t
      have atEnd := reads.atEnd _ inside
      simp only at atEnd
      subst atEnd
      rw [total_eq_load reads.atEnd, reads.load]
      have := Multiset.count_le_of_le x held
      simp only [budgetAt] at this
      omega
    · have sum : (rest.addends.map fun t => t.1 * (partMeasure.least t.2.1 : ℤ)).sum = coefficients rest := by
        simp [coefficients, partMeasure]
      have cards := Multiset.card_sub held
      have fewer := Multiset.card_le_card held
      rw [sum, reads.coefficients, reads.number]
      simp only [budgetAt] at enough cards fewer
      omega
  have wholeAt : (partStage fact program s).measure.formAt path c.input = some whole := isWhole
  have partAt : (partStage fact program s).measure.formAt path' pattern = some part := isPart
  have restAt : (partStage fact program s).spend program (c.body.take passed) (usedBy fact (startAt path c) 0
      (plan fact (unknowns (partTm path' pattern)) (c.body.take passed)))
      (whole.addTimes (-1) (part.atStates (partStage fact program s).measure.above)) = some rest := final
  simp only [Stage.exceeds, wholeAt, partAt, restAt, Option.any_some]
  exact checked

/-- **A question ordered by parts is ordered by the weighted stage.** -/
theorem orderedBy_of_parts {index : ℕ} {c : Clause} {passed relation : ℕ} {input output : Tm} {k : ℤ}
    (found : program[index]? = some c) (goalFound : c.body[passed]? = some (.ask relation input output))
    (each : ∀ target ∈ targets program relation input, s.level target < s.level index ∨
      s.level target = s.level index ∧ exactPart (s.path index) c.input = true ∧
        (unknowns (partTm (s.path target) input) : Multiset ℕ) ≤
          (budgetAt fact (s.path index) c passed (partTm (s.path target) input)).held ∧
        (shape (partTm (s.path target) input) : ℤ) + k ≤
          (budgetAt fact (s.path index) c passed (partTm (s.path target) input)).number +
            Multiset.card ((budgetAt fact (s.path index) c passed (partTm (s.path target) input)).held -
              (unknowns (partTm (s.path target) input) : Multiset ℕ))) :
    (partStage fact program s).orderedBy program index c passed relation input k = true := by
  simp only [Stage.orderedBy, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  intro target inside
  rcases each target inside with lower | ⟨same, exact, held, enough⟩
  · exact .inl lower
  · refine .inr ⟨same, ?_⟩
    have compared := exceeds_of_budget (program := program) (s := s) exact held enough
    simpa only [partStage, found, goalFound] using compared

theorem orient_of_parts {index : ℕ} {c : Clause} {passed relation : ℕ} {input output : Tm}
    (found : program[index]? = some c) (goalFound : c.body[passed]? = some (.ask relation input output)) :
    ∀ {stages : List ClauseStages.Stage}, ClauseStages.orient fact program index c passed relation input stages = true →
      orient program index c passed relation input (stages.map (partStage fact program)) = true
  | [], checked => by simp [ClauseStages.orient] at checked
  | s :: rest, checked => by
      simp only [ClauseStages.orient, Bool.or_eq_true, Bool.and_eq_true] at checked
      simp only [List.map_cons, orient, Bool.or_eq_true, Bool.and_eq_true]
      refine checked.imp (fun strict => orderedBy_of_parts found goalFound fun target inside => ?_)
        fun ⟨weak, later⟩ => ⟨orderedBy_of_parts found goalFound fun target inside => ?_, orient_of_parts found goalFound later⟩
      · have atTarget := List.all_eq_true.mp strict target inside
        simp only [smallerCheck, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at atTarget
        refine atTarget.imp_right fun ⟨same, ⟨exact, held⟩, fewer⟩ => ⟨same, exact, held, by omega⟩
      · have atTarget := List.all_eq_true.mp weak target inside
        simp only [ClauseStages.notLargerCheck, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at atTarget
        refine atTarget.imp_right fun ⟨same, ⟨exact, held⟩, fewer⟩ => ⟨same, exact, held, by omega⟩

end Contained

end Parts

/-- **Where the staged check passes, the weighted check passes**, with the size of a part as the measure of each stage. -/
theorem weightedCheck_of_stagesCheck {fact : ℕ → Option ℤ} {stages : List ClauseStages.Stage} {within settled : List ℕ}
    {program : List Clause} {seeded top : List ℕ}
    (checked : ClauseStages.stagesCheck fact stages within settled program seeded top = true) :
    weightedCheck (stages.map (partStage fact program)) within settled program seeded top = true := by
  simp only [ClauseStages.stagesCheck, Bool.and_eq_true, List.all_eq_true] at checked
  obtain ⟨⟨clauses, seeds⟩, hosted⟩ := checked
  simp only [weightedCheck, orderedCheck, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨fun p member => ?_, seeds⟩, hosted⟩
  obtain ⟨c, index⟩ := p
  have found : program[index]? = some c := List.mem_zipIdx_iff_getElem?.mp member
  have clause := clauses (c, index) member
  simp only [ClauseStages.stagesClauseCheck, Bool.and_eq_true] at clause
  obtain ⟨⟨fact_, inWithin⟩, inSettled⟩ := clause
  simp only [orderedClauseCheck, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨fun s inside => ?_, ?_⟩, inSettled⟩
  · obtain ⟨s, -, rfl⟩ := List.mem_map.mp inside
    cases known : fact c.relation with
    | none => simp [Stage.factCheck, partStage, found, known]
    | some k =>
        rw [known] at fact_
        simp only [boundedCheck, Bool.and_eq_true, decide_eq_true_eq] at fact_
        have whole : ∀ t : Tm, partTm [] t = t := fun t => by cases t <;> rfl
        have compared := exceeds_of_budget (program := program) (s := s) (path := []) (path' := []) (c := c)
          (passed := c.body.length) (pattern := c.output) (fact := fact) (k := -k) (by cases c.input <;> rfl)
          (by rw [whole]; exact fact_.1) (by rw [whole]; linarith [fact_.2])
        rw [whole] at compared
        simp only [Stage.factCheck, Bool.or_eq_true]
        refine .inr ?_
        simpa only [partStage, found, known, Option.getD_some] using compared
  · simp only [Bool.or_eq_true, Bool.and_eq_true] at inWithin ⊢
    refine inWithin.imp_right fun ⟨⟨asks, descends⟩, moded⟩ => ⟨⟨asks, ?_⟩, moded⟩
    simp only [ClauseStages.asksDescendStaged, List.all_eq_true] at descends
    simp only [asksOrdered, List.all_eq_true]
    intro passed inRange
    have atPassed := descends passed inRange
    cases goalFound : c.body[passed]? with
    | none => rfl
    | some g =>
        cases g with
        | query condition => rfl
        | ask relation input output =>
            rw [goalFound] at atPassed
            simp only [Bool.or_eq_true] at atPassed ⊢
            exact atPassed.elim (fun outside => .inl (.inl outside)) fun oriented =>
              .inr (orient_of_parts found goalFound oriented)

/-! ## Controls -/

namespace Controls

open Mettapedia.GSLT.Compilation.Hosting.Premises.Descent.Controls (loop loop_no_descent grow_no_descent)
open Mettapedia.GSLT.Compilation.Hosting.Premises.Saturation.Controls (grow)
open Mettapedia.GSLT.Compilation.Hosting.Premises.DescentCheck.Controls (noConditions noConditions_finite
  nothingSettled)

/-! ### A constructor that counts for more than two others -/

/-- `a(x) ⇝ y if b(b(x)) ⇝ y`: `a` the symbol 50, `b` the symbol 51. -/
def aClause : Clause :=
  { relation := 0, input := appTerm (symTerm 50) (.var 0), output := .var 1,
    body := [.ask 0 (appTerm (symTerm 51) (appTerm (symTerm 51) (.var 0))) (.var 1)] }

/-- `b(x) ⇝ y if x ⇝ y`. -/
def bClause : Clause :=
  { relation := 0, input := appTerm (symTerm 51) (.var 0), output := .var 1, body := [.ask 0 (.var 0) (.var 1)] }

/-- A question with one constructor more than its call. -/
def twice : List Clause := [aClause, bClause]

/-- An `a` weighs three and a `b` one; nothing else weighs anything. -/
def twiceWeights : Weights Unit :=
  ⟨fun _ => 0, fun _ => (0, 1, ()), fun _ => ⟨0, (1, ()), (1, ())⟩,
    fun _ => [(50, ⟨3, (0, ()), (1, ())⟩), (51, ⟨1, (0, ()), (1, ())⟩)]⟩

/-- A stage of one measure, with every clause at one level and no size facts. -/
def measured (w : Weights Unit) : Stage Unit :=
  ⟨w.measure, fun _ => 0, fun _ => (), fun _ => (), fun _ => (), fun _ => 0, fun _ => false, fun _ _ _ => [], fun _ => []⟩

/-- **The weighted check passes** where a question has more constructors than its call. -/
theorem twice_weightedCheck : weightedCheck [measured twiceWeights] [0] [] twice [0] [] = true := by
  decide

/-- **The tables are finite at every term**, by the weighted check. -/
theorem twice_finiteTables (x : Expr) : FiniteTables noConditions twice [0] [] x :=
  finiteTables_of_weightedCheck noConditions_finite nothingSettled twice_weightedCheck x

/-- The budget at the first goal of a clause is the part of its input. -/
theorem budgetAt_zero (fact : ℕ → Option ℤ) (path : List Bool) (c : Clause) (target : Tm) :
    budgetAt fact path c 0 target = startAt path c := by
  simp [budgetAt, plan, planBack, DescentCheck.spend]

/-- **A comparison at the first goal**, of a clause whose input is a constructor on the unknown `0`: the part it measures
is the whole input or its argument, or the pattern does not mention the unknown. -/
theorem first_goal {fact : ℕ → Option ℤ} {path : List Bool} {c : Clause} {k : ℕ}
    (isInput : c.input = appTerm (symTerm k) (.var 0)) {target : Tm} (mentions : unknowns target = [0])
    (checked : ClauseStages.notLargerCheck fact path c 0 target = true) :
    (path = [] ∧ shape target ≤ 2) ∨ (path = [true] ∧ shape target = 0) := by
  simp only [ClauseStages.notLargerCheck, budgetAt_zero, startAt, isInput, mentions, Bool.and_eq_true,
    decide_eq_true_eq] at checked
  obtain ⟨⟨exact, held⟩, fewer⟩ := checked
  match path with
  | [] =>
      refine .inl ⟨rfl, ?_⟩
      have number : (shape target : ℤ) ≤ 2 + Multiset.card ((([0] : List ℕ) : Multiset ℕ) - (([0] : List ℕ) : Multiset ℕ)) := fewer
      simp at number
      exact_mod_cast number
  | [true] =>
      refine .inr ⟨rfl, ?_⟩
      have number : (shape target : ℤ) ≤ 0 + Multiset.card ((([0] : List ℕ) : Multiset ℕ) - (([0] : List ℕ) : Multiset ℕ)) := fewer
      simp at number
      exact number
  | true :: b :: rest =>
      have exact' : exactPart (b :: rest) (.var 0 : Tm) = true := exact
      simp [exactPart] at exact'
  | false :: rest =>
      have whole : partTm (false :: rest) (appTerm (symTerm k) (.var 0)) = symTerm k := by cases rest <;> rfl
      rw [whole] at held
      exact absurd held (by simp)

/-- A part smaller than another is at most it. -/
theorem notLarger_of_smaller {fact : ℕ → Option ℤ} {path : List Bool} {c : Clause} {passed : ℕ} {target : Tm}
    (checked : smallerCheck fact path c passed target = true) :
    ClauseStages.notLargerCheck fact path c passed target = true := by
  simp only [smallerCheck, ClauseStages.notLargerCheck, Bool.and_eq_true, decide_eq_true_eq] at checked ⊢
  exact ⟨checked.1, checked.2.le⟩

/-- **At no stage of parts do both questions stay at most their calls with one of them below its call**: `b` would be
measured by its argument and `a` whole, and then each question is as large as its call. -/
theorem twice_stage {fact : ℕ → Option ℤ} {s : ClauseStages.Stage}
    (first : ClauseStages.strictAt fact twice 0 aClause 0 0 (appTerm (symTerm 51) (appTerm (symTerm 51) (.var 0))) s = true ∨
      ClauseStages.weakAt fact twice 0 aClause 0 0 (appTerm (symTerm 51) (appTerm (symTerm 51) (.var 0))) s = true)
    (second : ClauseStages.strictAt fact twice 1 bClause 0 0 (.var 0) s = true ∨
      ClauseStages.weakAt fact twice 1 bClause 0 0 (.var 0) s = true) :
    ClauseStages.strictAt fact twice 0 aClause 0 0 (appTerm (symTerm 51) (appTerm (symTerm 51) (.var 0))) s ≠ true ∧
      ClauseStages.strictAt fact twice 1 bClause 0 0 (.var 0) s ≠ true := by
  have firstTargets : targets twice 0 (appTerm (symTerm 51) (appTerm (symTerm 51) (.var 0))) = [1] := by decide
  have secondTargets : targets twice 0 (.var 0) = [0, 1] := by decide
  have atUnknown : ∀ path : List Bool, partTm path (.var 0 : Tm) = .var 0 := fun path => by cases path <;> rfl
  simp only [ClauseStages.strictAt, ClauseStages.weakAt, firstTargets, secondTargets, List.all_cons, List.all_nil,
    Bool.and_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, lt_self_iff_false, false_or, true_and,
    atUnknown, ne_eq] at first second ⊢
  have weakFirst : s.level 1 < s.level 0 ∨ s.level 1 = s.level 0 ∧ ClauseStages.notLargerCheck fact (s.path 0) aClause 0
      (partTm (s.path 1) (appTerm (symTerm 51) (appTerm (symTerm 51) (.var 0)))) = true :=
    first.elim (·.imp_right fun h => ⟨h.1, notLarger_of_smaller h.2⟩) id
  have weakSecond : s.level 0 ≤ s.level 1 ∧ ClauseStages.notLargerCheck fact (s.path 1) bClause 0 (.var 0) = true :=
    second.elim (fun h => ⟨h.1.elim Nat.le_of_lt fun h' => h'.1.le, notLarger_of_smaller h.2⟩)
      fun h => ⟨h.1.elim Nat.le_of_lt fun h' => h'.1.le, h.2⟩
  obtain ⟨levels, atSecond⟩ := weakSecond
  obtain ⟨same, atFirst⟩ := weakFirst.resolve_left (by omega)
  have byArgument : s.path 1 = [true] := by
    rcases first_goal (k := 51) rfl rfl atSecond with ⟨whole, -⟩ | ⟨argument, -⟩
    · rw [whole] at atFirst
      rcases first_goal (k := 50) rfl (target := appTerm (symTerm 51) (appTerm (symTerm 51) (.var 0))) rfl atFirst with
        ⟨-, few⟩ | ⟨-, none⟩
      · exact absurd few (by decide)
      · exact absurd none (by decide)
    · exact argument
  rw [byArgument] at atFirst
  have whole : s.path 0 = [] := by
    rcases first_goal (k := 50) rfl (target := appTerm (symTerm 51) (.var 0)) rfl atFirst with ⟨whole, -⟩ | ⟨-, none⟩
    · exact whole
    · exact absurd none (by decide)
  have notFirst : smallerCheck fact [] aClause 0 (appTerm (symTerm 51) (.var 0)) ≠ true := by
    simp only [smallerCheck, budgetAt_zero]
    decide
  have notSecond : smallerCheck fact [true] bClause 0 (.var 0) ≠ true := by
    simp only [smallerCheck, budgetAt_zero]
    decide
  rw [byArgument, whole]
  refine ⟨fun strict => strict.elim (by omega) fun h => notFirst h.2, fun strict => notSecond strict.2⟩

/-- **The staged check fails** for every fact, list of stages and set of relations. -/
theorem twice_stagesFails (fact : ℕ → Option ℤ) (stages : List ClauseStages.Stage) (within : List ℕ) :
    ClauseStages.stagesCheck fact stages within [] twice [0] [] = false := by
  cases checked : ClauseStages.stagesCheck fact stages within [] twice [0] [] with
  | false => rfl
  | true =>
      exfalso
      simp only [ClauseStages.stagesCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at checked
      obtain ⟨⟨clauses, seeds⟩, -⟩ := checked
      have inside : 0 ∈ within := (seeds 0 List.mem_cons_self).resolve_right List.not_mem_nil
      have questions : ∀ (index : ℕ) (c : Clause), twice[index]? = some c → c.relation = 0 →
          ClauseStages.asksDescendStaged fact stages within twice index c = true := by
        intro index c found isZero
        have clause := clauses (c, index) (List.mem_zipIdx_iff_getElem?.mpr found)
        exact ((ClauseStages.of_stagesClauseCheck clause).2.1 (isZero ▸ inside)).2.1
      have first := List.all_eq_true.mp (questions 0 aClause rfl rfl) 0 (by decide)
      have second := List.all_eq_true.mp (questions 1 bClause rfl rfl) 0 (by decide)
      simp only [aClause, bClause, List.getElem?_cons_zero, inside, decide_true, Bool.not_true, Bool.false_or] at first second
      have never : ∀ stages : List ClauseStages.Stage,
          ClauseStages.orient fact twice 0 aClause 0 0 (appTerm (symTerm 51) (appTerm (symTerm 51) (.var 0))) stages = true →
            ClauseStages.orient fact twice 1 bClause 0 0 (.var 0) stages = true → False := by
        intro stages
        induction stages with
        | nil => intro first; simp [ClauseStages.orient] at first
        | cons s rest ih =>
            intro first second
            simp only [ClauseStages.orient, Bool.or_eq_true, Bool.and_eq_true] at first second
            obtain ⟨notFirst, notSecond⟩ := twice_stage (first.imp_right (·.1)) (second.imp_right (·.1))
            exact ih (first.resolve_left notFirst).2 (second.resolve_left notSecond).2
      exact never stages first second

/-! ### An answer with more constructors than its call -/

/-- `c(x) ⇝₁ ((w w) x)`: `c` the symbol 52, `w` the symbol 53. -/
def unwrapClause : Clause :=
  { relation := 1, input := appTerm (symTerm 52) (.var 0), output := appTerm (appTerm (symTerm 53) (symTerm 53)) (.var 0),
    body := [] }

/-- `c(x) ⇝ y if c(x) ⇝₁ ((w u) v), v ⇝ y`. -/
def useClause : Clause :=
  { relation := 0, input := appTerm (symTerm 52) (.var 0), output := .var 3,
    body := [.ask 1 (appTerm (symTerm 52) (.var 0)) (appTerm (appTerm (symTerm 53) (.var 1)) (.var 2)),
      .ask 0 (.var 2) (.var 3)] }

/-- A question built from an answer that has more constructors than its call. -/
def unwrap : List Clause := [unwrapClause, useClause]

/-- A `c` weighs one, and nothing else weighs anything. -/
def unwrapWeights : Weights Unit :=
  ⟨fun _ => 0, fun _ => (0, 1, ()), fun _ => ⟨0, (1, ()), (1, ())⟩, fun _ => [(52, ⟨1, (0, ()), (1, ())⟩)]⟩

/-- A stage of one measure, with the second clause above the first, and the size fact that an answer to relation `1` is one
less than its call, used for the second question of the second clause. -/
def unwrapStage : Stage Unit :=
  { measured unwrapWeights with
    level := id
    slack := fun _ => -1
    bounded := fun index => index == 0
    uses := fun index passed _ => if index = 1 ∧ passed = 1 then [0] else [] }

/-- **The weighted check passes** with the size fact of the answers. -/
theorem unwrap_weightedCheck : weightedCheck [unwrapStage] [0, 1] [] unwrap [0] [] = true := by
  decide

/-- **Without the size fact it fails**: the question is not bounded by its call. -/
theorem unwrap_needs_fact :
    weightedCheck [{ unwrapStage with uses := fun _ _ _ => [] }] [0, 1] [] unwrap [0] [] = false := by
  decide

/-- **The tables are finite at every term**, by the weighted check. -/
theorem unwrap_finiteTables (x : Expr) : FiniteTables noConditions unwrap [0] [] x :=
  finiteTables_of_weightedCheck noConditions_finite nothingSettled unwrap_weightedCheck x

/-! ### What no weights order -/

/-- **With nothing settled, the clause that asks its own call fails the weighted check** for every list of stages and set
of relations. -/
theorem loop_weightedFails {σ : Type} [DecidableEq σ] (stages : List (Stage σ)) (within : List ℕ) :
    weightedCheck stages within [] loop [0] [] = false := by
  cases checked : weightedCheck stages within [] loop [0] [] with
  | false => rfl
  | true =>
      exact absurd ⟨_, _, callsDescend_of_weightedCheck noConditions_finite nothingSettled checked⟩
        (loop_no_descent noConditions fun _ inside => List.not_mem_nil inside)

/-- **With nothing settled, growing calls fail the weighted check** for every list of stages and set of relations. -/
theorem grow_weightedFails {σ : Type} [DecidableEq σ] (stages : List (Stage σ)) (within : List ℕ) :
    weightedCheck stages within [] grow [] [0] = false := by
  cases checked : weightedCheck stages within [] grow [] [0] with
  | false => rfl
  | true =>
      exact absurd ⟨_, _, _, callsDescend_of_weightedCheck noConditions_finite nothingSettled checked⟩
        (grow_no_descent noConditions)

end Controls

#print axioms callsDescend_of_weightedCheck
#print axioms finiteTables_of_weightedCheck
#print axioms perRule_saturates_of_weightedCheck
#print axioms perRule_saturates_of_libraryWeightedCheck
#print axioms weightedCheck_of_stagesCheck
#print axioms Controls.twice_weightedCheck
#print axioms Controls.twice_finiteTables
#print axioms Controls.twice_stagesFails
#print axioms Controls.unwrap_weightedCheck
#print axioms Controls.unwrap_needs_fact
#print axioms Controls.unwrap_finiteTables
#print axioms Controls.loop_weightedFails
#print axioms Controls.grow_weightedFails

end Mettapedia.GSLT.Compilation.Hosting.Premises.WeightedStages
