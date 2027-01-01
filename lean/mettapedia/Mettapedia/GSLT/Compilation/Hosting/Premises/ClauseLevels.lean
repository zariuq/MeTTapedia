module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.UnificationTables

/-!
# Levels of clauses: calls ranked by the clauses that can answer them

`DescentCheck.descentCheck` ranks a call by its relation. A call is answered only by the clauses of its relation whose
input it is an instance of, so a finer rank reads those clauses. Each clause gets a level, and a call's level is one
more than the highest level of a clause whose input it is an instance of, zero when there is none (`callLevel`). Calls
are ordered by their level, then by the size of the part of their input at a path chosen per relation and level
(`byLevel`). This is the estimated dependency graph of dependency pairs (Arts and Giesl 2000) on the clauses of a
program: a question is linked only to the clauses whose input it can match.

* **Clashing patterns** (`mayMatch`): two patterns that clash at a constant or a former have no common instance,
  whatever the values of their unknowns (`mayMatch_of_inst_eq`). The clauses a question may be answered by are the
  clauses of its relation whose input does not clash with the question's (`targets`).
* **The check** (`levelCheck`). A question of a clause to a relation in `within` descends when every clause it may be
  answered by has a lower level, or when none has a higher level and the part of the question is smaller than the part
  of the clause's input, at the paths of the level one above the clause's. Sizes are compared as in `descentCheck`, with
  the same size facts and budgets.
* **Soundness** (`callsDescend_of_levelCheck`): a passing check gives descent in `byLevel`, hence finite tables at every
  term (`finiteTables_of_levelCheck`); for the run rule by rule, saturation (`perRule_saturates_of_levelCheck`), and with
  the library of unification settled, saturation from the check alone (`perRule_saturates_of_libraryLevelCheck`).
* **The check by rank is a case** (`levelCheck_of_descentCheck`): where `descentCheck` passes, the level check passes
  with each clause at the rank of its relation.

Controls (`Controls`):
* `mayMatch` tells clashing constants apart (`mayMatch_controls`). It reads the unknowns of a pattern apart, so it is
  sufficient, not necessary: `(x x)` and `(1 2)` may match by it but have no common instance (`mayMatch_nonlinear`).
* `eq a b ⇝ yes if cmp a b ⇝ eq`, beside a comparison that recurses on both arguments: the question has the size of the
  call it comes from, so the check by rank fails for every fact, rank, path and set of relations
  (`eqByCompare_fails`), and the level check passes (`eqByCompare_levelCheck`, `eqByCompare_finiteTables`).
* A quantified premise inside another, over a list the outer one holds in its context: the inner question is as large
  as the outer call, so the check by rank fails for every choice (`nested_fails`); the two quantified premises are keyed
  apart, and the level check passes (`nested_levelCheck`, `nested_finiteTables`).
* With nothing settled, `x ⇝ y if x ⇝ y` and `x ⇝ y if s(x) ⇝ y` fail the level check for every choice
  (`loop_levelFails`, `grow_levelFails`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.ClauseLevels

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
open Mettapedia.GSLT.Compilation.Hosting.Premises.UnificationTables (librarySettled library_callFinite
  compiled_libraryOnly premiseRelations_apart)

/-! ## Patterns that clash -/

/-- **Two patterns may have a common instance**: they do not clash at a constant or a former. Their unknowns are read
apart, so an unknown on either side matches anything. -/
def mayMatch : Tm → Tm → Bool
  | .var _, _ => true
  | _, .var _ => true
  | .const a, .const b => decide (a = b)
  | .app .app ts, .app .app us => mayMatch (ts head) (us head) && mayMatch (ts tail) (us tail)
  | .app .code ts, .app .code us => mayMatch (ts body) (us body)
  | _, _ => false

/-- **Patterns with a common instance do not clash.** -/
theorem mayMatch_of_inst_eq {θ θ' : ℕ → Expr} : ∀ (t u : Tm), inst θ t = inst θ' u → mayMatch t u = true
  | .var _, _, _ => by simp [mayMatch]
  | .const _, .var _, _ => by simp [mayMatch]
  | .app _ _, .var _, _ => by simp [mayMatch]
  | .const (.sym _), .const (.sym _), same => by simpa [mayMatch, inst] using same
  | .const (.sym _), .const (.name _), same => by simp [inst] at same
  | .const (.name _), .const (.sym _), same => by simp [inst] at same
  | .const (.name _), .const (.name _), same => by simpa [mayMatch, inst] using same
  | .const (.sym _), .app .app _, same => by simp [inst] at same
  | .const (.sym _), .app .code _, same => by simp [inst] at same
  | .const (.name _), .app .app _, same => by simp [inst] at same
  | .const (.name _), .app .code _, same => by simp [inst] at same
  | .app .app _, .const (.sym _), same => by simp [inst] at same
  | .app .app _, .const (.name _), same => by simp [inst] at same
  | .app .code _, .const (.sym _), same => by simp [inst] at same
  | .app .code _, .const (.name _), same => by simp [inst] at same
  | .app .app _, .app .code _, same => by simp [inst] at same
  | .app .code _, .app .app _, same => by simp [inst] at same
  | .app .app ts, .app .app us, same => by
      simp only [inst, Expr.app.injEq] at same
      simp [mayMatch, mayMatch_of_inst_eq (ts head) (us head) same.1, mayMatch_of_inst_eq (ts tail) (us tail) same.2]
  | .app .code ts, .app .code us, same => by
      simp only [inst, Expr.code.injEq] at same
      simp [mayMatch, mayMatch_of_inst_eq (ts body) (us body) same]

/-! ## The level of a call -/

/-- **A clause answers a call** when it is a clause of the call's relation whose input the call's input is an instance
of. -/
def Answers (program : List Clause) (call : ℕ × Expr) (index : ℕ) : Prop :=
  ∃ d, program[index]? = some d ∧ d.relation = call.1 ∧ ∃ θ : ℕ → Expr, inst θ d.input = call.2

open Classical in
/-- **The level of a call**: one more than the highest level of a clause that answers it, zero when none does. -/
noncomputable def callLevel (program : List Clause) (level : ℕ → ℕ) (call : ℕ × Expr) : ℕ :=
  ((Finset.range program.length).filter (Answers program call)).sup fun index => level index + 1

/-- A call is above every clause that answers it. -/
theorem le_callLevel {program : List Clause} {level : ℕ → ℕ} {call : ℕ × Expr} {index : ℕ} {d : Clause}
    (found : program[index]? = some d) (same : d.relation = call.1) (θ : ℕ → Expr) (atInput : inst θ d.input = call.2) :
    level index + 1 ≤ callLevel program level call := by
  classical
  exact Finset.le_sup (f := fun index => level index + 1)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (List.getElem?_eq_some_iff.mp found).1, d, found, same, θ, atInput⟩)

/-- A call is at most a bound above every clause that answers it. -/
theorem callLevel_le {program : List Clause} {level : ℕ → ℕ} {call : ℕ × Expr} {bound : ℕ}
    (below : ∀ (index : ℕ) (d : Clause), program[index]? = some d → d.relation = call.1 →
      (∃ θ : ℕ → Expr, inst θ d.input = call.2) → level index + 1 ≤ bound) :
    callLevel program level call ≤ bound := by
  classical
  refine Finset.sup_le_iff.mpr fun index inside => ?_
  obtain ⟨-, d, found, same, answered⟩ := Finset.mem_filter.mp inside
  exact below index d found same answered

/-- **Calls ordered by their level, then by the size of the part of their input at the path of their relation and
level.** -/
noncomputable def byLevel (program : List Clause) (level : ℕ → ℕ) (path : ℕ → ℕ → List Bool) :
    ℕ × Expr → ℕ × Expr → Prop :=
  InvImage (Prod.Lex (· < ·) (· < ·)) fun call =>
    (callLevel program level call, nodes (part (path call.1 (callLevel program level call)) call.2))

theorem byLevel_wf (program : List Clause) (level : ℕ → ℕ) (path : ℕ → ℕ → List Bool) :
    WellFounded (byLevel program level path) :=
  InvImage.wf _ (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf

/-! ## The clauses a question may be answered by -/

/-- **The clauses a question may be answered by**: the indices of the clauses of its relation whose input does not
clash with the question's. -/
def targets (program : List Clause) (relation : ℕ) (input : Tm) : List ℕ :=
  (program.zipIdx.filter fun p => p.1.relation == relation && mayMatch input p.1.input).map Prod.snd

theorem mem_targets {program : List Clause} {relation : ℕ} {input : Tm} {index : ℕ} {d : Clause}
    (found : program[index]? = some d) (same : d.relation = relation) (clashFree : mayMatch input d.input = true) :
    index ∈ targets program relation input :=
  List.mem_map.mpr ⟨(d, index), List.mem_filter.mpr ⟨List.mem_zipIdx_iff_getElem?.mpr found, by simp [same, clashFree]⟩,
    rfl⟩

/-- A target is a clause of the relation asked. -/
theorem of_mem_targets {program : List Clause} {relation : ℕ} {input : Tm} {index : ℕ}
    (inside : index ∈ targets program relation input) : ∃ d, program[index]? = some d ∧ d.relation = relation := by
  obtain ⟨⟨d, index'⟩, member, rfl⟩ := List.mem_map.mp inside
  obtain ⟨atIndex, keep⟩ := List.mem_filter.mp member
  simp only [Bool.and_eq_true, beq_iff_eq] at keep
  exact ⟨d, List.mem_zipIdx_iff_getElem?.mp atIndex, keep.1⟩

/-- **The level of a question is bounded by its targets**: every clause that answers it is one of them. -/
theorem callLevel_le_of_targets {program : List Clause} {level : ℕ → ℕ} {relation : ℕ} {input : Tm} {θ : ℕ → Expr}
    {bound : ℕ} (below : ∀ index ∈ targets program relation input, level index + 1 ≤ bound) :
    callLevel program level (relation, inst θ input) ≤ bound :=
  callLevel_le fun index d found same ⟨_, atInput⟩ =>
    below index (mem_targets found same (mayMatch_of_inst_eq input d.input atInput.symm))

/-! ## The check -/

/-- **Each question of a clause to a relation in `within` descends**: every clause it may be answered by is at a lower
level, or none is higher and its part is smaller, at the paths of the level one above the clause's. -/
def asksDescendAt (fact : ℕ → Option ℤ) (level : ℕ → ℕ) (path : ℕ → ℕ → List Bool) (within : List ℕ)
    (program : List Clause) (index : ℕ) (c : Clause) : Bool :=
  (List.range c.body.length).all fun passed => match c.body[passed]? with
    | some (.ask relation input _) =>
        !decide (relation ∈ within) ||
          (targets program relation input).all (fun target => decide (level target < level index)) ||
          ((targets program relation input).all (fun target => decide (level target ≤ level index)) &&
            smallerCheck fact (path c.relation (level index + 1)) c passed
              (partTm (path relation (level index + 1)) input))
    | _ => true

theorem descends_of_levelCheck {R : Relations} {fact : ℕ → Option ℤ} {derived : ℕ → Expr → Expr → Prop}
    (facts : SizeFacts fact derived) {level : ℕ → ℕ} {path : ℕ → ℕ → List Bool} {within : List ℕ}
    {program : List Clause} {index : ℕ} {c : Clause} (found : program[index]? = some c)
    (checked : asksDescendAt fact level path within program index c = true) {θ : ℕ → Expr} {passed relation : ℕ}
    {input output : Tm} (goalFound : c.body[passed]? = some (.ask relation input output)) (inNext : relation ∈ within)
    (goals : ∀ g ∈ c.body.take passed, goalHolds R derived θ g) :
    byLevel program level path (relation, inst θ input) (c.relation, inst θ c.input) := by
  have bound : passed < c.body.length := (List.getElem?_eq_some_iff.mp goalFound).1
  have atPassed := List.all_eq_true.mp checked passed (List.mem_range.mpr bound)
  rw [goalFound] at atPassed
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.all_eq_true,
    decide_eq_true_eq] at atPassed
  have above : level index + 1 ≤ callLevel program level (c.relation, inst θ c.input) :=
    le_callLevel found rfl θ rfl
  show Prod.Lex _ _ (callLevel program level (relation, inst θ input), _)
    (callLevel program level (c.relation, inst θ c.input), _)
  rcases atPassed with (outside | lower) | ⟨atMost, smaller⟩
  · exact absurd inNext outside
  · have below : callLevel program level (relation, inst θ input) ≤ level index :=
      callLevel_le_of_targets fun target inside => lower target inside
    exact Prod.Lex.left _ _ (by omega)
  · have below : callLevel program level (relation, inst θ input) ≤ level index + 1 :=
      callLevel_le_of_targets fun target inside => Nat.succ_le_succ (atMost target inside)
    rcases below.lt_or_eq with less | same
    · exact Prod.Lex.left _ _ (by omega)
    · rcases above.lt_or_eq with more | same'
      · exact Prod.Lex.left _ _ (by omega)
      · rw [same, ← same']
        exact Prod.Lex.right _ ((part_inst_le θ _ input).trans_lt (smaller_of_check facts smaller goals))

/-- **What the level check asks of one clause**: the clause of a relation with a size fact bounds its output by it;
the clause of a relation in `within` asks only relations in `within` or settled, descends at its level and is moded;
the clause of a settled relation asks only settled relations. -/
def levelClauseCheck (fact : ℕ → Option ℤ) (level : ℕ → ℕ) (path : ℕ → ℕ → List Bool) (within settled : List ℕ)
    (program : List Clause) (index : ℕ) (c : Clause) : Bool :=
  (match fact c.relation with
    | some k => boundedCheck fact c k
    | none => true) &&
    (!decide (c.relation ∈ within) ||
      ((asked c).all (fun relation => decide (relation ∈ within ∨ relation ∈ settled)) &&
        asksDescendAt fact level path within program index c && modedCheck c)) &&
    (!decide (c.relation ∈ settled) || (asked c).all (· ∈ settled))

/-- **The level check**: every clause passes `levelClauseCheck` at its index, the seeded relations are in `within` or
settled, and every hosted clause passes `hostedCheck`. -/
def levelCheck (fact : ℕ → Option ℤ) (level : ℕ → ℕ) (path : ℕ → ℕ → List Bool) (within settled : List ℕ)
    (program : List Clause) (seeded top : List ℕ) : Bool :=
  program.zipIdx.all (fun p => levelClauseCheck fact level path within settled program p.2 p.1) &&
    seeded.all (fun relation => decide (relation ∈ within ∨ relation ∈ settled)) &&
    top.all fun index => match program[index]? with
      | some c => hostedCheck within settled c
      | none => true

section Check

variable {fact : ℕ → Option ℤ} {level : ℕ → ℕ} {path : ℕ → ℕ → List Bool} {within settled : List ℕ}
  {program : List Clause} {seeded top : List ℕ}

/-- What `levelClauseCheck` says of a clause. -/
theorem of_levelClauseCheck {index : ℕ} {c : Clause}
    (checked : levelClauseCheck fact level path within settled program index c = true) :
    (∀ k, fact c.relation = some k → boundedCheck fact c k = true) ∧
      (c.relation ∈ within → (∀ r ∈ asked c, r ∈ within ∨ r ∈ settled) ∧
        asksDescendAt fact level path within program index c = true ∧ Moded c) ∧
      (c.relation ∈ settled → ∀ r ∈ asked c, r ∈ settled) := by
  simp only [levelClauseCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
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

/-- **Soundness of the level check**: when the conditions are finitely valued and the settled calls finite, a passing
check gives descent in the order by level and part. -/
theorem callsDescend_of_levelCheck
    (valued : ∀ (name : ℕ) (arguments : List Expr), {value | R name arguments value}.Finite)
    (settledFinite : ∀ relation ∈ settled, ∀ v : Expr, CallFinite R program (relation, v))
    (checked : levelCheck fact level path within settled program seeded top = true) :
    CallsDescend R program seeded top (byLevel program level path) (· ∈ within) (· ∈ settled) := by
  simp only [levelCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨clauses, seeds⟩, hosted⟩ := checked
  have clauseAt : ∀ (index : ℕ) (c : Clause), program[index]? = some c →
      levelClauseCheck fact level path within settled program index c = true :=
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
    | some k => exact (of_levelClauseCheck (clauseAt index c found)).1 k known
  exact {
    wf := byLevel_wf program level path
    seeds := seeds
    hosted := fun index inTop c found _ relation _ _ goalFound =>
      (of_hostedCheck (hostedAt index inTop c found)).1 relation (mem_asked goalFound)
    closed := fun index c found inside _ relation _ _ goalFound =>
      ((of_levelClauseCheck (clauseAt index c found)).2.1 inside).1 relation (mem_asked goalFound)
    settledClosed := fun index c found settledHere _ relation _ _ goalFound =>
      (of_levelClauseCheck (clauseAt index c found)).2.2 settledHere relation (mem_asked goalFound)
    settledFinite := fun relation v settledHere => settledFinite relation settledHere v
    descends := fun index c found inside _ _ _ _ _ goalFound inNext goals =>
      descends_of_levelCheck facts found ((of_levelClauseCheck (clauseAt index c found)).2.1 inside).2.1 goalFound
        inNext goals
    moded := fun index c found relevant => relevant.elim
      (fun inside => ((of_levelClauseCheck (clauseAt index c found)).2.1 inside).2.2)
      fun inTop => (of_hostedCheck (hostedAt index inTop c found)).2
    valued := fun _ _ _ _ condition _ arguments => valued condition.name arguments }

/-- **A passing level check gives finite tables at every term.** -/
theorem finiteTables_of_levelCheck
    (valued : ∀ (name : ℕ) (arguments : List Expr), {value | R name arguments value}.Finite)
    (settledFinite : ∀ relation ∈ settled, ∀ v : Expr, CallFinite R program (relation, v))
    (checked : levelCheck fact level path within settled program seeded top = true) (x : Expr) :
    FiniteTables R program seeded top x :=
  finiteTables_of_descent (callsDescend_of_levelCheck valued settledFinite checked) x

end Check

/-! ## The run rule by rule -/

/-- **A passing level check saturates the run rule by rule**, at every term, when the settled calls are finite. -/
theorem perRule_saturates_of_levelCheck (relEnv : RelationEnv) (language : LanguageDef.Source) (clauses : List Clause)
    {fact : ℕ → Option ℤ} {level : ℕ → ℕ} {path : ℕ → ℕ → List Bool} {within settled : List ℕ}
    (settledFinite : ∀ relation ∈ settled, ∀ v : Expr, CallFinite (DemandRules.premiseRelations relEnv language)
      (Compiler.perRuleProgram language clauses) (relation, v))
    (checked : levelCheck fact level path within settled (Compiler.perRuleProgram language clauses) []
      (Compiler.hostedIndices language clauses) = true) (terms : Expr → Prop) :
    Saturation.Saturates (DemandRules.premiseRelations relEnv language) terms
      (Compiler.perRuleRules language clauses) :=
  saturates_iff.mpr fun x _ =>
    finiteTables_of_levelCheck (premiseRelations_finite relEnv language) settledFinite checked x

/-- **A level check that passes with the library of unification settled saturates the run rule by rule**, at every
term: the settled calls are finite by `library_callFinite`. -/
theorem perRule_saturates_of_libraryLevelCheck (relEnv : RelationEnv) {language : LanguageDef.Source}
    {supply : List String} {program : List Clause} (computed : EquationRules.clausesOf language supply = .ok program)
    {fact : ℕ → Option ℤ} {level : ℕ → ℕ} {path : ℕ → ℕ → List Bool} {within : List ℕ}
    (checked : levelCheck fact level path within librarySettled (Compiler.perRuleProgram language program) []
      (Compiler.hostedIndices language program) = true) (terms : Expr → Prop) :
    Saturation.Saturates (DemandRules.premiseRelations relEnv language) terms
      (Compiler.perRuleRules language program) := by
  refine perRule_saturates_of_levelCheck relEnv language program (fun relation inside v => ?_) checked terms
  have bounds : 7 ≤ relation ∧ relation ≤ 16 := by
    simp only [librarySettled, List.mem_cons, List.not_mem_nil, or_false] at inside
    omega
  exact library_callFinite (compiled_libraryOnly computed) (premiseRelations_apart relEnv language)
    (premiseRelations_finite relEnv language 0) bounds.1 bounds.2 v

/-! ## The check by rank is a case -/

/-- The level of each clause at the rank of its relation. -/
def rankLevel (program : List Clause) (rank : ℕ → ℕ) (index : ℕ) : ℕ :=
  (program[index]?.map fun c => rank c.relation).getD 0

theorem rankLevel_of_found {program : List Clause} {rank : ℕ → ℕ} {index : ℕ} {c : Clause}
    (found : program[index]? = some c) : rankLevel program rank index = rank c.relation := by
  simp [rankLevel, found]

/-- The rank of a relation at every target of a question to it. -/
theorem rankLevel_of_target {program : List Clause} {rank : ℕ → ℕ} {relation : ℕ} {input : Tm} {index : ℕ}
    (inside : index ∈ targets program relation input) : rankLevel program rank index = rank relation := by
  obtain ⟨d, found, same⟩ := of_mem_targets inside
  rw [rankLevel_of_found found, same]

/-- **Where the check by rank passes, the level check passes**, with each clause at the rank of its relation and each
relation at its path at every level. -/
theorem levelCheck_of_descentCheck {fact : ℕ → Option ℤ} {rank : ℕ → ℕ} {path : ℕ → List Bool}
    {within settled : List ℕ} {program : List Clause} {seeded top : List ℕ}
    (checked : descentCheck fact rank path within settled program seeded top = true) :
    levelCheck fact (rankLevel program rank) (fun relation _ => path relation) within settled program seeded top =
      true := by
  simp only [descentCheck, Bool.and_eq_true, List.all_eq_true] at checked
  obtain ⟨⟨clauses, seeds⟩, hosted⟩ := checked
  simp only [levelCheck, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨fun p member => ?_, seeds⟩, hosted⟩
  obtain ⟨c, index⟩ := p
  have found : program[index]? = some c := List.mem_zipIdx_iff_getElem?.mp member
  have byRank := clauses c (List.mem_of_getElem? found)
  simp only [clauseCheck, Bool.and_eq_true] at byRank
  obtain ⟨⟨bounded, inWithin⟩, inSettled⟩ := byRank
  simp only [levelClauseCheck, Bool.and_eq_true]
  refine ⟨⟨bounded, ?_⟩, inSettled⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true] at inWithin ⊢
  rcases inWithin with outside | ⟨⟨asks, descends⟩, moded⟩
  · exact .inl outside
  refine .inr ⟨⟨asks, ?_⟩, moded⟩
  simp only [asksDescend, List.all_eq_true] at descends
  simp only [asksDescendAt, List.all_eq_true]
  intro passed inRange
  have atPassed := descends passed inRange
  cases goalFound : c.body[passed]? with
  | none => rfl
  | some g =>
      cases g with
      | query condition => rfl
      | ask relation input output =>
          rw [goalFound] at atPassed
          simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at atPassed ⊢
          rw [rankLevel_of_found found]
          rcases atPassed with (outside | lower) | ⟨same, smaller⟩
          · exact .inl (.inl outside)
          · refine .inl (.inr fun target inside => ?_)
            rw [rankLevel_of_target inside]
            exact lower
          · refine .inr ⟨fun target inside => ?_, smaller⟩
            rw [rankLevel_of_target inside]
            exact same.le

/-! ## Controls -/

namespace Controls

open Mettapedia.GSLT.Compilation.Hosting.Premises.Descent.Controls (loop loop_no_descent grow_no_descent)
open Mettapedia.GSLT.Compilation.Hosting.Premises.Saturation.Controls (grow)
open Mettapedia.GSLT.Compilation.Hosting.Premises.DescentCheck.Controls (noConditions noConditions_finite
  nothingSettled)

/-- **Clashing constants are told apart**, an unknown matches anything, and a former clashes with a constant. -/
theorem mayMatch_controls :
    mayMatch (symTerm 1) (symTerm 2) = false ∧ mayMatch (.var 0) (symTerm 2) = true ∧
      mayMatch (appTerm (symTerm 1) (.var 0)) (appTerm (.var 3) (symTerm 4)) = true ∧
      mayMatch (appTerm (symTerm 1) (.var 0)) (symTerm 1) = false := by
  decide

/-- **The unknowns of a pattern are read apart**: `(x x)` and `(1 2)` may match by `mayMatch`, but have no common
instance. -/
theorem mayMatch_nonlinear :
    mayMatch (appTerm (.var 0) (.var 0)) (appTerm (symTerm 1) (symTerm 2)) = true ∧
      ¬ ∃ θ θ' : ℕ → Expr, inst θ (appTerm (.var 0) (.var 0)) = inst θ' (appTerm (symTerm 1) (symTerm 2)) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨θ, θ', same⟩
  simp only [RootRewritesOnTheStep.inst_appTerm, RootRewritesOnTheStep.inst_symTerm, inst_unknown,
    Expr.app.injEq] at same
  exact absurd (same.1.symm.trans same.2) (by simp)

/-- A path stops at a symbol. -/
theorem part_sym (k : ℕ) : ∀ path : List Bool, part path (.sym k) = .sym k
  | [] => rfl
  | _ :: _ => rfl

/-- Two values that differ only in the symbol at the head of their function part have parts of the same size at every
path. -/
theorem nodes_part_relabel (a b : ℕ) (x y : Expr) :
    ∀ path : List Bool, nodes (part path (.app (.app (.sym a) x) y)) = nodes (part path (.app (.app (.sym b) x) y))
  | [] => by simp [part, nodes]
  | true :: _ => by simp [part]
  | [false] => by simp [part, nodes]
  | false :: true :: _ => by simp [part]
  | false :: false :: _ => by simp [part, part_sym, nodes]

/-- A call is not below another of the same rank whose part has the same size. -/
theorem not_byPart_of_same {rank : ℕ → ℕ} {path : ℕ → List Bool} {call next : ℕ × Expr} (sameRelation : next.1 = call.1)
    (sameSize : nodes (part (path next.1) next.2) = nodes (part (path call.1) call.2)) :
    ¬ byPart rank path next call := by
  intro lower
  have lex : Prod.Lex (· < ·) (· < ·) (rank next.1, nodes (part (path next.1) next.2))
      (rank call.1, nodes (part (path call.1) call.2)) := lower
  rw [sameSize, sameRelation] at lex
  rcases (Prod.lex_def).mp lex with less | ⟨-, less⟩
  · exact lt_irrefl _ less
  · exact lt_irrefl _ less

/-- `cmp z z ⇝ eq`, with the comparison keyed by the symbol 34. -/
def cmpZero : Clause :=
  { relation := 0, input := appTerm (appTerm (symTerm 34) (symTerm 30)) (symTerm 30), output := symTerm 32, body := [] }

/-- `cmp (s a) (s b) ⇝ r if cmp a b ⇝ r`. -/
def cmpSucc : Clause :=
  { relation := 0,
    input := appTerm (appTerm (symTerm 34) (appTerm (symTerm 31) (.var 0))) (appTerm (symTerm 31) (.var 1)),
    output := .var 2, body := [.ask 0 (appTerm (appTerm (symTerm 34) (.var 0)) (.var 1)) (.var 2)] }

/-- `eq a b ⇝ yes if cmp a b ⇝ eq`, with equality keyed by the symbol 33. -/
def eqClause : Clause :=
  { relation := 0, input := appTerm (appTerm (symTerm 33) (.var 0)) (.var 1), output := symTerm 35,
    body := [.ask 0 (appTerm (appTerm (symTerm 34) (.var 0)) (.var 1)) (symTerm 32)] }

/-- Equality by a comparison, all in one relation. -/
def eqByCompare : List Clause := [cmpZero, cmpSucc, eqClause]

/-- Equality above the comparison. -/
def eqLevel (index : ℕ) : ℕ := if index = 2 then 1 else 0

/-- **The level check passes for equality by a comparison**, with equality above the comparison and every call measured
whole. -/
theorem eqByCompare_levelCheck :
    levelCheck (fun _ => none) eqLevel (fun _ _ => []) [0] [] eqByCompare [0] [] = true := by
  decide

/-- **Equality by a comparison has finite tables at every term**, by the level check. -/
theorem eqByCompare_finiteTables (x : Expr) : FiniteTables noConditions eqByCompare [0] [] x :=
  finiteTables_of_levelCheck noConditions_finite nothingSettled eqByCompare_levelCheck x

/-- **The check by rank fails for equality by a comparison**, for every fact, rank, path and set of relations: the
question of equality is as large as its call at every path. -/
theorem eqByCompare_fails (fact : ℕ → Option ℤ) (rank : ℕ → ℕ) (path : ℕ → List Bool) (within : List ℕ) :
    descentCheck fact rank path within [] eqByCompare [0] [] = false := by
  cases checked : descentCheck fact rank path within [] eqByCompare [0] [] with
  | false => rfl
  | true =>
      have descent := callsDescend_of_check noConditions_finite nothingSettled checked
      have inside : (0 : ℕ) ∈ within :=
        (descent.seeds 0 List.mem_cons_self).resolve_right (List.not_mem_nil)
      have lower := descent.descends 2 eqClause rfl inside (fun _ => .sym 0) 0 0
        (appTerm (appTerm (symTerm 34) (.var 0)) (.var 1)) (symTerm 32) rfl inside
        (fun _ inLater => absurd inLater (by simp))
      refine absurd lower (not_byPart_of_same rfl ?_)
      simpa [eqClause, RootRewritesOnTheStep.inst_appTerm, RootRewritesOnTheStep.inst_symTerm] using
        nodes_part_relabel 34 33 (.sym 0) (.sym 0) (path 0)

/-- The inner quantified premise, keyed by the symbol 41, for no elements. -/
def innerNil : Clause :=
  { relation := 35, input := appTerm (appTerm (symTerm 41) (symTerm 0)) (.var 0), output := symTerm 0, body := [] }

/-- The inner quantified premise for a first element: the other elements. -/
def innerCons : Clause :=
  { relation := 35, input := appTerm (appTerm (symTerm 41) (appTerm (.var 1) (.var 2))) (.var 0),
    output := symTerm 0, body := [.ask 35 (appTerm (appTerm (symTerm 41) (.var 2)) (.var 0)) (symTerm 0)] }

/-- The outer quantified premise, keyed by the symbol 40, for no elements. -/
def outerNil : Clause :=
  { relation := 35, input := appTerm (appTerm (symTerm 40) (symTerm 0)) (.var 0), output := symTerm 0, body := [] }

/-- The outer quantified premise for a first element: the inner one over the whole list its context holds, then the
other elements. -/
def outerCons : Clause :=
  { relation := 35, input := appTerm (appTerm (symTerm 40) (appTerm (.var 1) (.var 2))) (.var 0),
    output := symTerm 0,
    body := [.ask 35 (appTerm (appTerm (symTerm 41) (.var 0)) (.var 0)) (symTerm 0),
      .ask 35 (appTerm (appTerm (symTerm 40) (.var 2)) (.var 0)) (symTerm 0)] }

/-- A quantified premise inside another, over a list the outer one holds in its context. -/
def nested : List Clause := [innerNil, innerCons, outerNil, outerCons]

/-- The outer quantified premise above the inner one. -/
def nestedLevel (index : ℕ) : ℕ := if index = 3 then 1 else 0

/-- **The level check passes for the nested quantified premises**, measured whole. -/
theorem nested_levelCheck :
    levelCheck (fun _ => none) nestedLevel (fun _ _ => []) [35] [] nested [35] [] = true := by
  decide

/-- **The nested quantified premises have finite tables at every term**, by the level check. -/
theorem nested_finiteTables (x : Expr) : FiniteTables noConditions nested [35] [] x :=
  finiteTables_of_levelCheck noConditions_finite nothingSettled nested_levelCheck x

/-- **The check by rank fails for the nested quantified premises**, for every fact, rank, path and set of relations:
the inner question is as large as the outer call at every path, when the list held is the list worked on. -/
theorem nested_fails (fact : ℕ → Option ℤ) (rank : ℕ → ℕ) (path : ℕ → List Bool) (within : List ℕ) :
    descentCheck fact rank path within [] nested [35] [] = false := by
  cases checked : descentCheck fact rank path within [] nested [35] [] with
  | false => rfl
  | true =>
      have descent := callsDescend_of_check noConditions_finite nothingSettled checked
      have inside : (35 : ℕ) ∈ within :=
        (descent.seeds 35 List.mem_cons_self).resolve_right (List.not_mem_nil)
      let θ : ℕ → Expr := fun x => if x = 0 then .app (.sym 0) (.sym 0) else .sym 0
      have lower := descent.descends 3 outerCons rfl inside θ 0 35
        (appTerm (appTerm (symTerm 41) (.var 0)) (.var 0)) (symTerm 0) rfl inside
        (fun _ inLater => absurd inLater (by simp))
      refine absurd lower (not_byPart_of_same rfl ?_)
      simpa [outerCons, θ, RootRewritesOnTheStep.inst_appTerm, RootRewritesOnTheStep.inst_symTerm] using
        nodes_part_relabel 41 40 (.app (.sym 0) (.sym 0)) (.app (.sym 0) (.sym 0)) (path 35)

/-- **With nothing settled, the clause that asks its own call fails the level check** for every fact, level, path and
set of relations. -/
theorem loop_levelFails (fact : ℕ → Option ℤ) (level : ℕ → ℕ) (path : ℕ → ℕ → List Bool) (within : List ℕ) :
    levelCheck fact level path within [] loop [0] [] = false := by
  cases checked : levelCheck fact level path within [] loop [0] [] with
  | false => rfl
  | true =>
      exact absurd ⟨_, _, callsDescend_of_levelCheck noConditions_finite nothingSettled checked⟩
        (loop_no_descent noConditions fun _ inside => List.not_mem_nil inside)

/-- **With nothing settled, growing calls fail the level check** for every fact, level, path and set of relations. -/
theorem grow_levelFails (fact : ℕ → Option ℤ) (level : ℕ → ℕ) (path : ℕ → ℕ → List Bool) (within : List ℕ) :
    levelCheck fact level path within [] grow [] [0] = false := by
  cases checked : levelCheck fact level path within [] grow [] [0] with
  | false => rfl
  | true =>
      exact absurd ⟨_, _, _, callsDescend_of_levelCheck noConditions_finite nothingSettled checked⟩
        (grow_no_descent noConditions)

end Controls

#print axioms mayMatch_of_inst_eq
#print axioms callsDescend_of_levelCheck
#print axioms finiteTables_of_levelCheck
#print axioms perRule_saturates_of_levelCheck
#print axioms perRule_saturates_of_libraryLevelCheck
#print axioms levelCheck_of_descentCheck
#print axioms Controls.mayMatch_controls
#print axioms Controls.mayMatch_nonlinear
#print axioms Controls.eqByCompare_levelCheck
#print axioms Controls.eqByCompare_finiteTables
#print axioms Controls.eqByCompare_fails
#print axioms Controls.nested_levelCheck
#print axioms Controls.nested_finiteTables
#print axioms Controls.nested_fails
#print axioms Controls.loop_levelFails
#print axioms Controls.grow_levelFails

end Mettapedia.GSLT.Compilation.Hosting.Premises.ClauseLevels
