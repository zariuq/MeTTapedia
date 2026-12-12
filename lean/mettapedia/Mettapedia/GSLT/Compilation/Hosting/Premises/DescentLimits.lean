module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.ClauseStages

/-!
# Where calls cannot descend: cycles, calls fed by answers, generators

A check of descent (`DescentCheck`, `ClauseLevels`, `ClauseStages`) proves `Descent.CallsDescend`, which gives finite
tables and is not needed for them. Three shapes of clauses stop every such check, whatever the order:

* **A call that reaches itself** (`no_descent_of_cycle`): a call in `within` that asks, through calls in `within`, a
  chain of calls ending at itself. No well-founded order lets each of them descend. Tabled evaluation answers the call
  with what the rest of the cycle derives, so its tables may well be finite (`Descent.Controls.loop_finiteTables`):
  such clauses need a finiteness argument other than descent, or other clauses.
* **Calls fed by answers that grow** (`feed_not_finiteTables`): when the answer of a question is the input of the next
  question to the same clause, and the answer is larger than the input, the calls from one term never end: the tables
  are infinite, so no check of any kind can pass.
* **A call answered by an answer of itself** (`count_not_finiteTables`): a generator, such as a clause read from an
  equation whose one side has an unknown the other lacks, answers a single call with infinitely many terms: the calls
  are finite, the answers are not.

Controls (`Controls`):
* `div d D ⇝ r if sub d D ⇝ e, div e D ⇝ r` with `sub d 0 ⇝ d`, division by repeated subtraction: by a zero divisor
  the call `div a 0` asks itself, after its subtraction answers `a`. With nothing settled no order makes it descend
  (`divide_no_descent`), and the staged check fails for every list of stages (`divide_stagesFails`).
* `hd x ⇝ t if wr x ⇝ y, hd y ⇝ t` with `wr x ⇝ s(x)`: from `hd a` the calls `hd (sⁿ a)` for every `n`
  (`feed_called`), so the tables at `hd a` are infinite (`feed_not_finiteTables`), and no descent exists whatever is
  settled (`feed_no_descent`).
* `z ⇝ z` and `z ⇝ s(x) if z ⇝ x`: the one call `z` has every numeral as an answer (`count_answers_infinite`), so its
  tables are infinite (`count_not_finiteTables`) and no descent exists (`count_no_descent`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.DescentLimits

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
open Mettapedia.GSLT.Compilation.Hosting.Premises.Tabling
open Mettapedia.GSLT.Compilation.Hosting.Premises.Descent
open Mettapedia.GSLT.Compilation.Hosting.Premises.ClauseStages

/-- **A call that reaches itself admits no descent**: if a call asks, through calls of relations in `within`, a chain
of calls that ends at itself, no well-founded order lets every question descend. -/
theorem no_descent_of_cycle {R : Relations} {program : List Clause} {seeded top : List ℕ}
    {lt : ℕ × Expr → ℕ × Expr → Prop} {within settled : ℕ → Prop}
    (descent : CallsDescend R program seeded top lt within settled) {call : ℕ × Expr}
    (cycle : Relation.TransGen (fun a b => within a.1 ∧ within b.1 ∧ Asks R program a b) call call) : False := by
  have back : Relation.TransGen (Function.swap lt) call call :=
    Relation.TransGen.mono (fun _ _ step => lt_of_asks descent step.1 step.2.2 step.2.1) call call cycle
  exact descent.wf.transGen.irrefl.irrefl call (Relation.transGen_swap.mp back)

namespace Controls

open Mettapedia.GSLT.Compilation.Hosting.Premises.Saturation.Controls (tower tower_succ tower_injective)
open Mettapedia.GSLT.Compilation.Hosting.Premises.DescentCheck.Controls (noConditions noConditions_finite
  nothingSettled)

/-! ### Division by a zero divisor -/

/-- `div d D ⇝ r if sub d D ⇝ e, div e D ⇝ r`: `div` keyed by the symbol 40, `sub` by 41. -/
def divClause : Clause :=
  { relation := 0, input := appTerm (appTerm (symTerm 40) (.var 0)) (.var 1), output := .var 3,
    body := [.ask 0 (appTerm (appTerm (symTerm 41) (.var 0)) (.var 1)) (.var 2),
      .ask 0 (appTerm (appTerm (symTerm 40) (.var 2)) (.var 1)) (.var 3)] }

/-- `sub d 0 ⇝ d`, the divisor `0` the symbol 30. -/
def subZero : Clause :=
  { relation := 0, input := appTerm (appTerm (symTerm 41) (.var 0)) (symTerm 30), output := .var 0, body := [] }

/-- Division by repeated subtraction, with subtraction of zero. -/
def divide : List Clause := [divClause, subZero]

/-- The value `div d D`. -/
def divAt (d divisor : Expr) : Expr := .app (.app (.sym 40) d) divisor

/-- **Subtracting zero answers the dividend.** -/
theorem subZero_derives (R : Relations) (d : Expr) :
    Derives R divide 0 (.app (.app (.sym 41) d) (.sym 30)) d :=
  ⟨1, subZero, by simp [divide], rfl, fun _ => d, by simp [subZero], by simp [subZero], by simp [subZero]⟩

/-- **By a zero divisor, `div d 0` asks itself.** -/
theorem divide_asks_itself (R : Relations) (d : Expr) :
    Asks R divide (0, divAt d (.sym 30)) (0, divAt d (.sym 30)) := by
  refine ⟨0, divClause, rfl, rfl, fun x => if x = 1 then .sym 30 else d, 1,
    appTerm (appTerm (symTerm 40) (.var 2)) (.var 1), .var 3, by simp [divClause, divAt], rfl, ?_,
    by simp [divAt]⟩
  intro g inside
  simp only [divClause, List.take_succ_cons, List.take_zero, List.mem_singleton] at inside
  subst inside
  simpa [goalHolds] using subZero_derives R d

/-- **With nothing settled, division by repeated subtraction admits no descent**: by a zero divisor the call asks
itself. -/
theorem divide_no_descent (R : Relations) {settled : ℕ → Prop} (nothing : ∀ relation, ¬ settled relation) :
    ¬ ∃ (lt : ℕ × Expr → ℕ × Expr → Prop) (within : ℕ → Prop), CallsDescend R divide [0] [] lt within settled := by
  rintro ⟨lt, within, descent⟩
  have inside : within 0 := (descent.seeds 0 List.mem_cons_self).resolve_right (nothing 0)
  exact no_descent_of_cycle descent (.single ⟨inside, inside, divide_asks_itself R (.sym 20)⟩)

/-- **With nothing settled, division by repeated subtraction fails the staged check** for every fact, list of stages
and set of relations. -/
theorem divide_stagesFails (fact : ℕ → Option ℤ) (stages : List Stage) (within : List ℕ) :
    stagesCheck fact stages within [] divide [0] [] = false := by
  cases checked : stagesCheck fact stages within [] divide [0] [] with
  | false => rfl
  | true =>
      exact absurd ⟨_, _, callsDescend_of_stagesCheck noConditions_finite nothingSettled checked⟩
        (divide_no_descent noConditions fun _ inside => List.not_mem_nil inside)

/-! ### Calls fed by answers that grow -/

/-- `hd x ⇝ t if wr x ⇝ y, hd y ⇝ t`: `hd` keyed by the symbol 40, `wr` by 41. -/
def feedClause : Clause :=
  { relation := 0, input := appTerm (symTerm 40) (.var 0), output := .var 2,
    body := [.ask 0 (appTerm (symTerm 41) (.var 0)) (.var 1), .ask 0 (appTerm (symTerm 40) (.var 1)) (.var 2)] }

/-- `wr x ⇝ s(x)`, the successor the symbol 5. -/
def wrapClause : Clause :=
  { relation := 0, input := appTerm (symTerm 41) (.var 0), output := appTerm (symTerm 5) (.var 0), body := [] }

/-- A question whose input is the answer of the question before it, an answer one larger. -/
def feed : List Clause := [feedClause, wrapClause]

/-- **Wrapping answers the successor.** -/
theorem wrap_derives (R : Relations) (x : Expr) : Derives R feed 0 (.app (.sym 41) x) (.app (.sym 5) x) :=
  ⟨1, wrapClause, by simp [feed], rfl, fun _ => x, by simp [wrapClause], by simp [wrapClause], by simp [wrapClause]⟩

/-- `hd a` calls `hd (sⁿ a)` for every `n`. -/
theorem feed_called (R : Relations) (n : ℕ) :
    Called R feed [0] [] (.app (.sym 40) (tower 0)) 0 (.app (.sym 40) (tower n)) := by
  induction n with
  | zero => exact .seed List.mem_cons_self
  | succ n ih =>
      have step := Called.called (R := R) (program := feed) (seeded := [0]) (top := [])
        (x := .app (.sym 40) (tower 0)) (index := 0) (c := feedClause) (passed := 1) (relation := 0)
        (input := appTerm (symTerm 40) (.var 1)) (output := .var 2)
        (θ := fun x => if x = 0 then tower n else tower (n + 1)) rfl (by simpa [feedClause] using ih) rfl
        (fun g inside => by
          simp only [feedClause, List.take_succ_cons, List.take_zero, List.mem_singleton] at inside
          subst inside
          simpa [goalHolds, tower_succ] using wrap_derives R (tower n))
      simpa using step

/-- **From `hd a` the calls never end.** -/
theorem feed_calls_infinite (R : Relations) :
    {call : ℕ × Expr | Called R feed [0] [] (.app (.sym 40) (tower 0)) call.1 call.2}.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun n => (0, .app (.sym 40) (tower n)))
    (fun n m same => tower_injective (by simpa using same)) (feed_called R)

/-- **The tables at `hd a` are infinite.** -/
theorem feed_not_finiteTables (R : Relations) : ¬ FiniteTables R feed [0] [] (.app (.sym 40) (tower 0)) :=
  fun finite => feed_calls_infinite R finite.1

/-- **Calls fed by growing answers admit no descent**, whatever is settled. -/
theorem feed_no_descent (R : Relations) :
    ¬ ∃ (lt : ℕ × Expr → ℕ × Expr → Prop) (within settled : ℕ → Prop), CallsDescend R feed [0] [] lt within settled := by
  rintro ⟨lt, within, settled, descent⟩
  exact feed_not_finiteTables R (finiteTables_of_descent descent _)

/-! ### A call answered by every numeral -/

/-- `z ⇝ z`, the symbol 20 for `z`. -/
def zeroClause : Clause := { relation := 0, input := symTerm 20, output := symTerm 20, body := [] }

/-- `z ⇝ s(x) if z ⇝ x`. -/
def succClause : Clause :=
  { relation := 0, input := symTerm 20, output := appTerm (symTerm 5) (.var 0), body := [.ask 0 (symTerm 20) (.var 0)] }

/-- A generator: its one call `z` asks itself and is answered by every numeral. -/
def count : List Clause := [zeroClause, succClause]

/-- **`z` is answered by every numeral.** -/
theorem count_derives (R : Relations) (n : ℕ) : Derives R count 0 (.sym 20) (tower n) := by
  induction n with
  | zero => exact ⟨1, zeroClause, by simp [count], rfl, fun _ => .sym 20, by simp [zeroClause],
      by simp [zeroClause, tower], by simp [zeroClause]⟩
  | succ n ih =>
      obtain ⟨depth, derived⟩ := ih
      refine ⟨depth + 1, succClause, by simp [count], rfl, fun _ => tower n, by simp [succClause],
        by simp [succClause, tower_succ], fun g inside => ?_⟩
      simp only [succClause, List.mem_singleton] at inside
      subst inside
      simpa [goalHolds] using derived

/-- Every numeral above zero is an answer of the second clause at `z`. -/
theorem count_answer (R : Relations) (n : ℕ) :
    (Expr.sym 20, tower (n + 1)) ∈ Answers R count [0] [] (.sym 20) 1 succClause :=
  ⟨fun _ => tower n, .inr (by simpa [succClause] using Called.seed List.mem_cons_self),
    fun g inside => by
      simp only [succClause, List.mem_singleton] at inside
      subst inside
      simpa [goalHolds] using count_derives R n,
    by simp [succClause, tower_succ]⟩

/-- **The answers at `z` never end.** -/
theorem count_answers_infinite (R : Relations) : (Answers R count [0] [] (.sym 20) 1 succClause).Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun n => (Expr.sym 20, tower (n + 1)))
    (fun n m same => by
      have := tower_injective (congrArg Prod.snd same)
      omega)
    (count_answer R)

/-- **The tables at `z` are infinite**, though `z` is the only call. -/
theorem count_not_finiteTables (R : Relations) : ¬ FiniteTables R count [0] [] (.sym 20) :=
  fun finite => count_answers_infinite R ((finite.2 1 succClause rfl).2)

/-- **A generator admits no descent**, whatever is settled. -/
theorem count_no_descent (R : Relations) :
    ¬ ∃ (lt : ℕ × Expr → ℕ × Expr → Prop) (within settled : ℕ → Prop), CallsDescend R count [0] [] lt within settled := by
  rintro ⟨lt, within, settled, descent⟩
  exact count_not_finiteTables R (finiteTables_of_descent descent _)

end Controls

#print axioms no_descent_of_cycle
#print axioms Controls.divide_no_descent
#print axioms Controls.divide_stagesFails
#print axioms Controls.feed_not_finiteTables
#print axioms Controls.feed_no_descent
#print axioms Controls.count_not_finiteTables
#print axioms Controls.count_no_descent

end Mettapedia.GSLT.Compilation.Hosting.Premises.DescentLimits
