module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.FiniteCalls

/-!
# Finite tables at a term, by computation

The run saturates at a term exactly when its tables are finite, and where steps can run for ever no check of the clauses
decides it. At one term it can be computed: a tabled evaluation that ends leaves a finite table of calls with their answers,
and the table is closed under the clauses. This module checks such a table (`closedTable`) and proves that a closed table
holding the calls a term makes first gives finite tables there (`finiteTables_of_closedTable`). The evaluation that found it
is not trusted.

* A table lists calls with answers. For each call and each clause of its relation, the clause's goals are run on the table
  (`runGoals`): every question they ask is a call of the table, and the output of every instance that passes them is among
  the call's answers.
* So the table holds every answer to each of its calls (`answer_mem_of_closedTable`), and every call they reach.
* Conditions with two arguments hold at `.sym 0` at most, as the freshness check of a presentation does. A table whose
  evaluation tests another condition is refused.

Controls (`Controls`): for `hd x ⇝ t if wr x ⇝ y, hd y ⇝ t` with `wr x ⇝ s(x)`, the table of the one call at `wr a` is closed
(`feed_table`), and no table is closed at `hd a`, from which the calls never end (`feed_no_table`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.ComputedTables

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
open Mettapedia.GSLT.Compilation.Hosting.Premises.FiniteCalls

/-! ## Matching a value -/

/-- The values of some unknowns. -/
abbrev Values := List (ℕ × Expr)

/-- **A pattern matched against a value**, extending the values of some unknowns. -/
def matchValue : Tm → Expr → Values → Option Values
  | .var x, e, values => match values.lookup x with
      | some e' => if e' = e then some values else none
      | none => some ((x, e) :: values)
  | .const (.sym k), .sym k', values => if k = k' then some values else none
  | .const (.name n), .name n', values => if n = n' then some values else none
  | .app .app ts, .app f a, values => (matchValue (ts head) f values).bind (matchValue (ts tail) a)
  | .app .code ts, .code e, values => matchValue (ts body) e values
  | _, _, _ => none

/-- A pattern at the values of its unknowns. -/
def valueOf (values : Values) (t : Tm) : Expr := inst (fun x => (values.lookup x).getD (.sym 0)) t

/-- An assignment has some values. -/
def Has (θ : ℕ → Expr) (values : Values) : Prop := ∀ x e, values.lookup x = some e → θ x = e

/-- **An instance matches its pattern**, and the match gives each unknown its value. -/
theorem matchValue_inst {θ : ℕ → Expr} : ∀ (t : Tm) {values : Values}, Has θ values →
    ∃ more, matchValue t (inst θ t) values = some more ∧ Has θ more ∧
      (∀ x ∈ unknowns t, (more.lookup x).isSome) ∧ ∀ x, (values.lookup x).isSome → (more.lookup x).isSome
  | .var x, values, has => by
      cases known : values.lookup x with
      | some e =>
          refine ⟨values, ?_, has, fun y inside => ?_, fun _ given => given⟩
          · simp [matchValue, inst, known, has x e known]
          · rw [List.mem_singleton.mp inside, known]
            rfl
      | none =>
          refine ⟨(x, θ x) :: values, ?_, fun y e found => ?_, fun y inside => ?_, fun y given => ?_⟩
          · simp [matchValue, inst, known]
          · by_cases same : y = x
            · subst same
              simpa using found
            · rw [List.lookup_cons, show (y == x) = false from by simpa using same] at found
              exact has y e found
          · rw [List.mem_singleton.mp inside]
            simp
          · rw [List.lookup_cons]
            split
            · rfl
            · exact given
  | .const (.sym _), values, has => ⟨values, by simp [matchValue, inst], has, by simp [unknowns], fun _ given => given⟩
  | .const (.name _), values, has => ⟨values, by simp [matchValue, inst], has, by simp [unknowns], fun _ given => given⟩
  | .app .app ts, values, has => by
      obtain ⟨more, first, hasMore, covers, keeps⟩ := matchValue_inst (ts head) has
      obtain ⟨all, second, hasAll, covers', keeps'⟩ := matchValue_inst (ts tail) hasMore
      refine ⟨all, by simp [matchValue, inst, first, second], hasAll, fun x inside => ?_, fun x given => keeps' x (keeps x given)⟩
      rcases List.mem_append.mp inside with inHead | inTail
      · exact keeps' x (covers x inHead)
      · exact covers' x inTail
  | .app .code ts, values, has => by
      obtain ⟨more, found, hasMore, covers, keeps⟩ := matchValue_inst (ts body) has
      exact ⟨more, by simpa [matchValue, inst] using found, hasMore, covers, keeps⟩

/-- A pattern whose unknowns have values is the instance. -/
theorem valueOf_eq {θ : ℕ → Expr} {values : Values} (has : Has θ values) {t : Tm}
    (covers : ∀ x ∈ unknowns t, (values.lookup x).isSome) : valueOf values t = inst θ t :=
  inst_agree t fun x inside => by
    obtain ⟨e, found⟩ := Option.isSome_iff_exists.mp (covers x inside)
    rw [found, Option.getD_some, has x e found]

/-! ## Tables -/

/-- **A table**: calls with their answers. -/
abbrev Table := List ((ℕ × Expr) × List Expr)

/-- One goal run on a table, from the values so far; nothing when its question is not in the table, or it tests a condition
that has not two arguments. -/
def runGoal (table : Table) (values : Values) : Goal → Option (List Values)
  | .ask relation input output => (table.lookup (relation, valueOf values input)).map fun answers =>
      answers.filterMap fun y => matchValue output y values
  | .query condition => if condition.arguments.length = 2 then
      some ((matchValue condition.value (.sym 0) values).toList) else none

/-- Goals run on a table, from some values. -/
def runGoals (table : Table) : List Goal → List Values → Option (List Values)
  | [], ends => some ends
  | g :: goals, starts => (starts.mapM fun values => runGoal table values g).bind fun next => runGoals table goals next.flatten

/-- The instances of a clause at a value that pass its goals on a table; nothing when a question is missing. -/
def runClause (table : Table) (c : Clause) (v : Expr) : Option (List Values) :=
  match matchValue c.input v [] with
  | some values => runGoals table c.body [values]
  | none => some []

/-- **A closed table**: at each of its calls, the goals of each clause of the relation run on the table, and the outputs are
among the call's answers. -/
def closedTable (program : List Clause) (table : Table) : Bool :=
  table.all fun entry => program.all fun c => c.relation != entry.1.1 || match runClause table c entry.1.2 with
    | some ends => ends.all fun values => entry.2.contains (valueOf values c.output)
    | none => false

/-- **A table holds the calls a term makes first**: those of the seeded relations at the term, and the questions of the hosted
clauses there. -/
def startsAt (program : List Clause) (seeded top : List ℕ) (table : Table) (x : Expr) : Bool :=
  seeded.all (fun relation => (table.lookup (relation, x)).isSome) && top.all fun index => match program[index]? with
    | some c => (runClause table c x).isSome
    | none => true

section Sound

variable {R : Relations} {program : List Clause} {table : Table}

/-- A list whose elements are all computed has the result of each. -/
theorem mem_of_mapM {α β : Type} {f : α → Option β} {l : List α} {results : List β} (found : l.mapM f = some results)
    {a : α} (inside : a ∈ l) : ∃ b, f a = some b ∧ b ∈ results := by
  rw [List.mapM_eq_some_iff_forall₂] at found
  induction found with
  | nil => cases inside
  | cons here _ ih =>
      rcases List.mem_cons.mp inside with rfl | later
      · exact ⟨_, here, List.mem_cons_self⟩
      · obtain ⟨b, isB, inRest⟩ := ih later
        exact ⟨b, isB, List.mem_cons_of_mem _ inRest⟩

/-- What holds of a condition with two arguments: its value is `.sym 0`. -/
def Fresh (R : Relations) : Prop := ∀ (name : ℕ) (a b value : Expr), R name [a, b] value → value = .sym 0

/-- **Goals that hold pass on a table that holds their answers**, and each question they ask is in the table. -/
theorem runGoals_complete (fresh : Fresh R) {derived : ℕ → Expr → Expr → Prop}
    (holds : ∀ (relation : ℕ) (v : Expr) (answers : List Expr), table.lookup (relation, v) = some answers →
      ∀ y, derived relation v y → y ∈ answers) {θ : ℕ → Expr} :
    ∀ (goals : List Goal) (starts : List Values) {bound : List ℕ}, InputsBound bound goals →
      (∃ values ∈ starts, Has θ values ∧ ∀ x ∈ bound, (values.lookup x).isSome) → ∀ {ends : List Values},
      runGoals table goals starts = some ends →
        (∀ passed relation input output, goals[passed]? = some (.ask relation input output) →
          (∀ g ∈ goals.take passed, goalHolds R derived θ g) → (table.lookup (relation, inst θ input)).isSome) ∧
        ((∀ g ∈ goals, goalHolds R derived θ g) → ∃ values ∈ ends, Has θ values ∧
          ∀ x ∈ bound ++ goals.flatMap goalUnknowns, (values.lookup x).isSome)
  | [], starts, bound, _, start, ends, found => by
      obtain rfl := Option.some.inj found
      exact ⟨fun _ _ _ _ goalFound => by simp at goalFound, fun _ => by simpa using start⟩
  | g :: goals, starts, bound, inputs, start, ends, found => by
      obtain ⟨next, isNext, later⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨values, inStarts, has, covers⟩ := start
      obtain ⟨first, rest⟩ : (∀ x ∈ goalInputs g, x ∈ bound) ∧ InputsBound (bound ++ goalUnknowns g) goals := by
        cases inputs with
        | cons first rest => exact ⟨first, rest⟩
      -- the goal run at these values
      obtain ⟨here, isHere, hereIn⟩ := mem_of_mapM isNext inStarts
      have asked : ∀ relation input output, g = .ask relation input output →
          valueOf values input = inst θ input ∧ (table.lookup (relation, inst θ input)).isSome := by
        rintro relation input output rfl
        have same := valueOf_eq has fun x inside => covers x (first x inside)
        refine ⟨same, ?_⟩
        rw [← same]
        simp only [runGoal, Option.map_eq_some_iff] at isHere
        obtain ⟨answers, known, -⟩ := isHere
        rw [known]
        rfl
      have passes : goalHolds R derived θ g → ∃ more ∈ next.flatten, Has θ more ∧
          ∀ x ∈ bound ++ goalUnknowns g, (more.lookup x).isSome := by
        intro holdsHere
        cases g with
        | ask relation input output =>
            obtain ⟨same, -⟩ := asked relation input output rfl
            simp only [runGoal, same, Option.map_eq_some_iff] at isHere
            obtain ⟨answers, known, rfl⟩ := isHere
            obtain ⟨more, matched, hasMore, coversOutput, keeps⟩ := matchValue_inst output has
            have inAnswers := holds relation _ answers known _ holdsHere
            refine ⟨more, List.mem_flatten.mpr ⟨_, hereIn, List.mem_filterMap.mpr ⟨_, inAnswers, matched⟩⟩, hasMore,
              fun x inside => ?_⟩
            rcases List.mem_append.mp inside with inBound | inGoal
            · exact keeps x (covers x inBound)
            · rcases List.mem_append.mp inGoal with inInput | inOutput
              · exact keeps x (covers x (first x inInput))
              · exact coversOutput x inOutput
        | query condition =>
            simp only [runGoal] at isHere
            split at isHere
            · rename_i two
              obtain rfl := Option.some.inj isHere
              obtain ⟨a, b, arguments⟩ := List.length_eq_two.mp two
              have holdsAt : R condition.name (condition.arguments.map (inst θ)) (inst θ condition.value) := holdsHere
              rw [arguments, List.map_cons, List.map_cons, List.map_nil] at holdsAt
              have zero := fresh _ _ _ _ holdsAt
              obtain ⟨more, matched, hasMore, coversValue, keeps⟩ := matchValue_inst condition.value has
              rw [zero] at matched
              refine ⟨more, List.mem_flatten.mpr ⟨_, hereIn, by simp [matched]⟩, hasMore, fun x inside => ?_⟩
              rcases List.mem_append.mp inside with inBound | inGoal
              · exact keeps x (covers x inBound)
              · rcases List.mem_append.mp inGoal with inArguments | inValue
                · exact keeps x (covers x (first x inArguments))
                · exact coversValue x inValue
            · cases isHere
      refine ⟨fun passed relation input output goalFound before => ?_, fun all => ?_⟩
      · cases passed with
        | zero =>
            obtain rfl := Option.some.inj goalFound
            exact (asked relation input output rfl).2
        | succ passed =>
            have holdsHere := before g (by simp)
            exact (runGoals_complete fresh holds goals next.flatten rest (passes holdsHere) later).1 passed relation input
              output (by simpa using goalFound) fun g' inside => before g' (by simp [inside])
      · obtain ⟨final, inEnds, hasFinal, coversFinal⟩ := (runGoals_complete fresh holds goals next.flatten rest
          (passes (all g List.mem_cons_self)) later).2 fun g' inside => all g' (List.mem_cons_of_mem _ inside)
        exact ⟨final, inEnds, hasFinal, fun x inside => coversFinal x (by simpa [List.append_assoc] using inside)⟩

/-- A moded clause whose instance is at a value runs on a closed table: the questions it reaches are in the table, and its
output is computed when its goals hold. -/
theorem runClause_complete (fresh : Fresh R) {derived : ℕ → Expr → Expr → Prop}
    (holds : ∀ (relation : ℕ) (v : Expr) (answers : List Expr), table.lookup (relation, v) = some answers →
      ∀ y, derived relation v y → y ∈ answers) {c : Clause} (moded : Moded c) {θ : ℕ → Expr} {ends : List Values}
    (found : runClause table c (inst θ c.input) = some ends) :
    (∀ passed relation input output, c.body[passed]? = some (.ask relation input output) →
      (∀ g ∈ c.body.take passed, goalHolds R derived θ g) → (table.lookup (relation, inst θ input)).isSome) ∧
    ((∀ g ∈ c.body, goalHolds R derived θ g) → ∃ values ∈ ends, valueOf values c.output = inst θ c.output) := by
  obtain ⟨values, matched, has, covers, -⟩ := matchValue_inst (θ := θ) c.input (values := []) fun _ _ none => by simp at none
  simp only [runClause, matched] at found
  have inputs : InputsBound (unknowns c.input) c.body := inputsBound_iff.mpr fun passed g goalFound x inside => by
    simpa [boundAt] using moded.1 passed g goalFound x inside
  obtain ⟨questions, outputs⟩ := runGoals_complete (R := R) fresh holds c.body [values] inputs
    ⟨values, List.mem_singleton_self _, has, covers⟩ found
  refine ⟨questions, fun goals => ?_⟩
  obtain ⟨final, inEnds, hasFinal, coversFinal⟩ := outputs goals
  exact ⟨final, inEnds, valueOf_eq hasFinal fun x inside => coversFinal x (by simpa [boundAt] using moded.2 x inside)⟩

/-- What a closed table says of a clause at one of its calls. -/
theorem of_closedTable (closed : closedTable program table = true) {relation : ℕ} {v : Expr} {answers : List Expr}
    (known : table.lookup (relation, v) = some answers) {c : Clause} (member : c ∈ program) (same : c.relation = relation) :
    ∃ ends, runClause table c v = some ends ∧ ∀ values ∈ ends, valueOf values c.output ∈ answers := by
  obtain ⟨before, after, isTable, -⟩ := List.lookup_eq_some_iff.mp known
  have inTable : ((relation, v), answers) ∈ table := isTable ▸ List.mem_append_right _ List.mem_cons_self
  have clause := List.all_eq_true.mp (List.all_eq_true.mp closed _ inTable) c member
  simp only [same, bne_self_eq_false, Bool.false_or] at clause
  split at clause
  · rename_i ends found
    exact ⟨ends, found, fun values inEnds => by simpa using List.all_eq_true.mp clause values inEnds⟩
  · cases clause

/-- **A closed table holds every answer to its calls.** -/
theorem answer_mem_of_closedTable (fresh : Fresh R) (moded : ∀ c ∈ program, Moded c)
    (closed : closedTable program table = true) {relation : ℕ} {v y : Expr} {answers : List Expr}
    (known : table.lookup (relation, v) = some answers) (derived : Derives R program relation v y) : y ∈ answers := by
  obtain ⟨depth, derivedAt⟩ := derived
  induction depth generalizing relation v y answers with
  | zero => exact derivedAt.elim
  | succ depth ih =>
      obtain ⟨c, member, same, θ, rfl, rfl, goals⟩ := derivedAt
      obtain ⟨ends, found, inAnswers⟩ := of_closedTable closed known member same
      obtain ⟨-, outputs⟩ := runClause_complete (R := R) fresh (derived := DerivesAt R program depth)
        (fun relation v answers known y derived => ih known derived) (moded c member) found
      obtain ⟨values, inEnds, isOutput⟩ := outputs goals
      exact isOutput ▸ inAnswers values inEnds

/-- **A closed table that holds the calls a term makes first gives finite tables there.** -/
theorem finiteTables_of_closedTable {seeded top : List ℕ} (fresh : Fresh R) (moded : ∀ c ∈ program, Moded c)
    (valued : ∀ (name : ℕ) (arguments : List Expr), {value | R name arguments value}.Finite)
    (closed : closedTable program table = true) {x : Expr} (starts : startsAt program seeded top table x = true) :
    FiniteTables R program seeded top x := by
  have holds : ∀ (relation : ℕ) (v : Expr) (answers : List Expr), table.lookup (relation, v) = some answers →
      ∀ y, Derives R program relation v y → y ∈ answers := fun relation v answers known y derived =>
    answer_mem_of_closedTable fresh moded closed known derived
  simp only [startsAt, Bool.and_eq_true, List.all_eq_true] at starts
  have inTable : ∀ (relation : ℕ) (v : Expr), Called R program seeded top x relation v →
      (table.lookup (relation, v)).isSome := by
    intro relation v called
    induction called with
    | seed inSeeds => exact starts.1 _ inSeeds
    | @hosted index c passed relation input output θ inTop found _ atInput goalFound before =>
        have here := starts.2 index inTop
        simp only [found] at here
        obtain ⟨ends, ran⟩ := Option.isSome_iff_exists.mp here
        rw [← atInput] at ran
        exact (runClause_complete fresh holds (moded c (List.mem_of_getElem? found)) ran).1 passed relation input output
          goalFound before
    | @called index c passed relation input output θ found _ goalFound before ih =>
        obtain ⟨answers, known⟩ := Option.isSome_iff_exists.mp ih
        obtain ⟨ends, ran, -⟩ := of_closedTable closed known (List.mem_of_getElem? found) rfl
        exact (runClause_complete fresh holds (moded c (List.mem_of_getElem? found)) ran).1 passed relation input output
          goalFound before
  have answered : ∀ call : ℕ × Expr, Called R program seeded top x call.1 call.2 →
      {y | Derives R program call.1 call.2 y}.Finite := by
    intro call called
    obtain ⟨answers, known⟩ := Option.isSome_iff_exists.mp (inTable call.1 call.2 called)
    exact (List.finite_toSet answers).subset fun y derived => holds _ _ _ known y derived
  refine finiteTables_of_calls ?_ (fun call called => ⟨fun index c found same => ?_, answered call called⟩)
    (fun index _ c found => moded c (List.mem_of_getElem? found)) valued
  · refine ((List.finite_toSet table).image fun entry => entry.1).subset fun call called => ?_
    obtain ⟨answers, known⟩ := Option.isSome_iff_exists.mp (inTable call.1 call.2 called)
    obtain ⟨before, after, isTable, -⟩ := List.lookup_eq_some_iff.mp known
    exact ⟨(call, answers), isTable ▸ List.mem_append_right _ List.mem_cons_self, rfl⟩
  · exact values_finite_of_asks (moded c (List.mem_of_getElem? found)) found same valued fun next asks =>
      answered next (called_of_asks called asks)

end Sound

/-! ## The run rule by rule -/

/-- The conditions of the run rule by rule with two arguments are freshness checks. -/
theorem premiseRelations_fresh (relEnv : RelationEnv) (language : LanguageDef.Source) :
    Fresh (DemandRules.premiseRelations relEnv language) := by
  rintro name a b value (⟨_, _, _, _, arguments, -, -⟩ | ⟨_, _, _, rfl, _⟩)
  · simp at arguments
  · rfl

/-- **The run rule by rule saturates at a term with a closed table** that holds the calls the term makes first. -/
theorem perRule_saturates_of_closedTable (relEnv : RelationEnv) {language : LanguageDef.Source} {supply : List String}
    {program : List Clause} (computed : EquationRules.clausesOf language supply = .ok program) {terms : Expr → Prop}
    (tables : ∀ x, terms x → ∃ table, closedTable (Compiler.perRuleProgram language program) table = true ∧
      startsAt (Compiler.perRuleProgram language program) [] (Compiler.hostedIndices language program) table x = true) :
    Saturation.Saturates (DemandRules.premiseRelations relEnv language) terms
      (Compiler.perRuleRules language program) :=
  saturates_iff.mpr fun x inTerms => by
    obtain ⟨table, closed, starts⟩ := tables x inTerms
    exact finiteTables_of_closedTable (premiseRelations_fresh relEnv language) (Compiler.perRule_moded computed)
      (premiseRelations_finite relEnv language) closed starts

/-! ## Controls -/

namespace Controls

open Mettapedia.GSLT.Compilation.Hosting.Premises.Saturation.Controls (tower)
open Mettapedia.GSLT.Compilation.Hosting.Premises.DescentCheck.Controls (noConditions noConditions_finite)
open Mettapedia.GSLT.Compilation.Hosting.Premises.DescentLimits.Controls (feed feed_not_finiteTables)

theorem noConditions_fresh : Fresh noConditions := fun _ _ _ _ holds => holds.elim

theorem feed_moded : ∀ c ∈ feed, Moded c := by
  intro c member
  exact moded_of_check (List.all_eq_true.mp (by decide : feed.all modedCheck = true) c member)

/-- The table of `wr a`: its one call, answered by `s(a)`. -/
def feedTable : Table := [((0, .app (.sym 41) (.sym 20)), [.app (.sym 5) (.sym 20)])]

/-- **The table of `wr a` is closed**, so the tables there are finite. -/
theorem feed_table : FiniteTables noConditions feed [0] [] (.app (.sym 41) (.sym 20)) :=
  finiteTables_of_closedTable (table := feedTable) noConditions_fresh feed_moded noConditions_finite (by decide) (by decide)

/-- **At `hd a` no table is closed**: the calls from it never end. -/
theorem feed_no_table (table : Table) : ¬ (closedTable feed table = true ∧
    startsAt feed [0] [] table (.app (.sym 40) (tower 0)) = true) := fun ⟨closed, starts⟩ =>
  feed_not_finiteTables noConditions
    (finiteTables_of_closedTable noConditions_fresh feed_moded noConditions_finite closed starts)

end Controls

#print axioms answer_mem_of_closedTable
#print axioms finiteTables_of_closedTable
#print axioms perRule_saturates_of_closedTable
#print axioms Controls.feed_table
#print axioms Controls.feed_no_table

end Mettapedia.GSLT.Compilation.Hosting.Premises.ComputedTables
