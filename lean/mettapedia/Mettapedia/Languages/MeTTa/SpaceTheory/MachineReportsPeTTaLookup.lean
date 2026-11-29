import Mettapedia.Languages.MeTTa.SpaceTheory.MachineReportsPeTTaRows

/-!
# PeTTa on the machine: an equation lookup answered by the enumeration

The program holds one equation, `(= (f) done)`, and the evaluation of `(f)` asks two questions of
the live program: whether `f` is callable, and then the application of `f`, the equation lookup,
whose table row holds the alternatives the equation selects. On the machine both are computed
conditions, answered by `PeTTaRows.enumeration`.

* `lookup_checked`: the machine computes, by its own evaluator on the rule list PeTTa's presentation
  lowers to, its whole run from the store holding `(f)`: one firing at each store, six firings to
  the store holding the returned `done`, and no firing there. At the store holding the finished
  call of `f`, the one firing asks the application question.
* `lookup_on_machine`: **the machine reports the answer**: at the timed demand,
  `[[], [], [], [], [], [done]]`, read off its own run.
* `lookup_evaluates`: by `petta_machine_reports_unconditional`, PeTTa's evaluation reports the same.
* `lookup_needs_answers`: with no answers the machine has no firing at the lookup.
* Control: `lookupDropped`, the enumeration without the first row it offers for the application
  question, is still sound, yet **the machine running with it does not report the answer**
  (`lookupDropped_changes_report`): a lost row changes a report.
* Control on the rule check: a rule asking with an input its premises do not bind is rejected
  (`unbound_rejected`).
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.MachineReports.Enumerations.PeTTaLookup

open Mettapedia.GSLT
open Mettapedia.GSLT.Contracts.OccurrenceExecution (completed readCompleted reports ofTerm)
open Mettapedia.GSLT.Compilation.Uniform
open Mettapedia.GSLT.Compilation.RootRewritesOnTheStep (labelCode)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.MeTTa.PeTTa.ProgramReplay
open Mettapedia.Machines.TIsa.Derivation (Store)
open Mettapedia.Machines.TIsa.Derivation.Conditions (Fires Sound firings)
open Mettapedia.Machines.TIsa.Derivation.Conditions.Rows (Bindings matcher semantics answers machineSystem
  noAnswers)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.Presentation.Schematic (Tm)
open RuleSyntax.ComputedConditions (Condition RuleWithCondition relationGraph rows)
open EvaluationObservations (pettaView pettaEmit)
open PeTTaRows (enumeration enumeration_sound petta_machine_reports_unconditional ruleAskedBound)

/-! ## The program and the run -/

/-- The answer. -/
def done : Atom := .symbol "done"

/-- The program's one equation, `(= (f) done)`. -/
def equation : Atom := .expression [.symbol "=", .expression [.symbol "f"], done]

/-- The store whose `&self` space holds the equation. -/
def program : Effects.State := NamedSpaces.Store.new [equation] []

/-- The evaluation of `(f)`. -/
def call : Eval.Configuration := ⟨program, .evaluate [] (.expression [.symbol "f"]), [], [], []⟩

/-- The call of `f` with its arguments finished: the equation lookup is next. -/
def lookup : Eval.Configuration := ⟨program, .arguments [] (.function "f") [] [] 0, [], [], []⟩

/-- The alternatives the equation selects. -/
def selected : Eval.Configuration := ⟨program, .sequence [.evaluate [] done] [], [], [], []⟩

/-- The alternative entered. -/
def entered : Eval.Configuration := ⟨program, .evaluate [] done, [.sequence [] []], [], []⟩

/-- The alternative's answer. -/
def answered : Eval.Configuration := ⟨program, .returned [done], [.sequence [] []], [], []⟩

/-- The answers collected. -/
def collected : Eval.Configuration := ⟨program, .sequence [] [done], [], [], []⟩

/-- The returned answer. -/
def returned : Eval.Configuration := ⟨program, .returned [done], [], [], []⟩

/-- The configurations of the run, in order. -/
def configurations : List Eval.Configuration := [call, lookup, selected, entered, answered, collected, returned]

/-- The store holding the `i`-th configuration of the run, as the machine publishes it. -/
def storeAt (i : ℕ) (configuration : Eval.Configuration) : Store Expr :=
  ⟨[(i, PeTTaLiveOnTheStep.configurationCode configuration [])], i + 1⟩

/-- The stores of the run, in order. -/
def stores : List (Store Expr) := configurations.zipIdx.map fun entry => storeAt entry.2 entry.1

theorem start_store : storeAt 0 call = single (PeTTaLiveOnTheStep.configurationCode call []) := rfl

/-! ## The machine's run, computed by its evaluator -/

/-- **The enumeration without the first row it offers for the application question.** -/
def lookupDropped (c : Condition ℕ Tm) (θ : Bindings) : List Expr :=
  if c.name = labelCode "petta-application" then (enumeration c θ).drop 1 else enumeration c θ

/-- Whether a firing asks the application question. -/
def asksApplication (ρ : RuleWithCondition ℕ Tm) : Bool :=
  ρ.conditions.any fun c => c.name == labelCode "petta-application"

/-- The run and the controls, as one computation over a rule list. -/
def lookupCheck (rules : List (RuleWithCondition ℕ Tm)) : Bool :=
  Enumerations.successors enumeration rules (storeAt 0 call) == [storeAt 1 lookup] &&
  Enumerations.successors enumeration rules (storeAt 1 lookup) == [storeAt 2 selected] &&
  Enumerations.successors enumeration rules (storeAt 2 selected) == [storeAt 3 entered] &&
  Enumerations.successors enumeration rules (storeAt 3 entered) == [storeAt 4 answered] &&
  Enumerations.successors enumeration rules (storeAt 4 answered) == [storeAt 5 collected] &&
  Enumerations.successors enumeration rules (storeAt 5 collected) == [storeAt 6 returned] &&
  (Enumerations.successors enumeration rules (storeAt 6 returned)).isEmpty &&
  ((firings matcher (answers enumeration) rules (storeAt 1 lookup)).all fun f =>
    asksApplication f.1 && !f.2.points.isEmpty) &&
  (Enumerations.successors noAnswers rules (storeAt 1 lookup)).isEmpty &&
  Enumerations.successors lookupDropped rules (storeAt 0 call) == [storeAt 1 lookup] &&
  (Enumerations.successors lookupDropped rules (storeAt 1 lookup)).isEmpty

/-- **The machine's run on the rules PeTTa's presentation lowers to**, decided by evaluation. -/
theorem lookupCheck_compiled :
    (match QueryRulesOnTheStep.compile EvalOnTheStep.inputs ConfigurationLanguageDef.language with
      | .ok rules => lookupCheck (rules.map PeTTaLiveOnTheStep.scopeRule)
      | .error _ => false) = true := by
  decide +kernel

theorem lookup_checked : lookupCheck PeTTaLiveOnTheStep.rules = true := by
  have checked := lookupCheck_compiled
  rw [EvalOnTheStep.compiledRules_compiled] at checked
  exact checked

theorem fires_of_successors {list : Condition ℕ Tm → Bindings → List Expr} {s s' : Store Expr}
    (computed : Enumerations.successors list PeTTaLiveOnTheStep.rules s = [s']) :
    Fires matcher (answers list) PeTTaLiveOnTheStep.rules s s' :=
  (Enumerations.fires_iff_mem_successors _ _ _ _).mpr (by rw [computed]; exact List.mem_singleton_self _)

theorem stuck_of_successors {list : Condition ℕ Tm → Bindings → List Expr} {s : Store Expr}
    (computed : Enumerations.successors list PeTTaLiveOnTheStep.rules s = []) (s' : Store Expr) :
    ¬ Fires matcher (answers list) PeTTaLiveOnTheStep.rules s s' := by
  rw [Enumerations.fires_iff_mem_successors, computed]
  simp

theorem only_successor {list : Condition ℕ Tm → Bindings → List Expr} {s s' t : Store Expr}
    (computed : Enumerations.successors list PeTTaLiveOnTheStep.rules s = [s'])
    (fired : Fires matcher (answers list) PeTTaLiveOnTheStep.rules s t) : t = s' := by
  rw [Enumerations.fires_iff_mem_successors, computed, List.mem_singleton] at fired
  exact fired

/-! ## The machine reports the answer -/

theorem reads_at (i : ℕ) (configuration : Eval.Configuration) (state : configuration.state = program) :
    ofTerm pettaStoreShows pettaView (storeAt i configuration) (pettaView configuration) := by
  refine ⟨configuration, ⟨[], ?_, ?_, rfl⟩, rfl⟩
  · rw [state]
    exact NamedSpaces.Store.new_emptyTail _ _
  · intro name _
    rw [state]
    rfl

/-- **The machine, running PeTTa's rules with the enumeration, reports the answer**: from the store
holding `(f)`, at the timed demand it reports `[[], [], [], [], [], [done]]`, read off its own run. -/
theorem lookup_on_machine :
    reports (readCompleted (sys := machineSystem enumeration PeTTaLiveOnTheStep.rules)
      (ofTerm pettaStoreShows pettaView) (·.isSome = true) pettaEmit (storeAt 0 call))
      .timed [[], [], [], [], [], [done]] := by
  have checked := lookup_checked
  simp only [lookupCheck, Bool.and_eq_true, beq_iff_eq] at checked
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨first, second⟩, third⟩, fourth⟩, fifth⟩, sixth⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := checked
  let run : IndexedOperational.ExecutionPath (machineSystem enumeration PeTTaLiveOnTheStep.rules)
      (storeAt 0 call) (storeAt 6 returned) :=
    .cons ⟨fires_of_successors first⟩ (.cons ⟨fires_of_successors second⟩
      (.cons ⟨fires_of_successors third⟩ (.cons ⟨fires_of_successors fourth⟩
        (.cons ⟨fires_of_successors fifth⟩ (.cons ⟨fires_of_successors sixth⟩ (.refl _))))))
  refine ⟨[[], [], [], [], [], [done]], ⟨storeAt 6 returned, run,
    configurations.map pettaView, ?_, ⟨pettaView returned, reads_at 6 returned rfl, rfl⟩, rfl⟩, rfl⟩
  exact .cons (reads_at 0 call rfl) (.cons (reads_at 1 lookup rfl) (.cons (reads_at 2 selected rfl)
    (.cons (reads_at 3 entered rfl) (.cons (reads_at 4 answered rfl) (.cons (reads_at 5 collected rfl)
      (.cons (reads_at 6 returned rfl) .nil))))))

/-- **PeTTa's evaluation reports the same answer**, by the unconditional report. -/
theorem lookup_evaluates :
    reports (completed (sys := LiveRegistry.theory) pettaView (·.isSome = true) pettaEmit call)
      .timed [[], [], [], [], [], [done]] :=
  (petta_machine_reports_unconditional call [] (NamedSpaces.Store.new_emptyTail _ _) (fun _ _ => rfl)
    .timed _).mpr lookup_on_machine

/-- **The firing at the lookup asks the application question**, and the enumeration answers it: every
firing there asks it and records a point. -/
theorem lookup_asked :
    ∀ f ∈ firings matcher (answers enumeration) PeTTaLiveOnTheStep.rules (storeAt 1 lookup),
      asksApplication f.1 = true ∧ f.2.points ≠ [] := by
  have checked := lookup_checked
  simp only [lookupCheck, Bool.and_eq_true, beq_iff_eq] at checked
  intro f inside
  have each := List.all_eq_true.mp checked.1.1.1.2 f inside
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at each
  exact each

/-- **With no answers, the lookup has no firing.** -/
theorem lookup_needs_answers (s' : Store Expr) :
    ¬ Fires matcher (answers noAnswers) PeTTaLiveOnTheStep.rules (storeAt 1 lookup) s' := by
  have checked := lookup_checked
  simp only [lookupCheck, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at checked
  exact stuck_of_successors checked.1.1.2 s'

/-! ## Control: a lost row changes a report -/

/-- The enumeration without the first application row is still sound. -/
theorem lookupDropped_sound :
    Sound semantics (answers lookupDropped) (relationGraph PeTTaLiveOnTheStep.operations) := by
  intro c θ point inside
  change point ∈ lookupDropped c θ at inside
  unfold lookupDropped at inside
  split at inside
  · exact enumeration_sound c θ point (List.mem_of_mem_drop inside)
  · exact enumeration_sound c θ point inside

/-- **A lost row changes a report**: the machine running PeTTa's rules with `lookupDropped` stops at
the lookup and does not report the answer the full enumeration reports. -/
theorem lookupDropped_changes_report :
    ¬ reports (readCompleted (sys := machineSystem lookupDropped PeTTaLiveOnTheStep.rules)
      (ofTerm pettaStoreShows pettaView) (·.isSome = true) pettaEmit (storeAt 0 call))
      .timed [[], [], [], [], [], [done]] := by
  have checked := lookup_checked
  simp only [lookupCheck, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at checked
  have toLookup := checked.1.2
  have stopped := checked.2
  rintro ⟨trace, ⟨finish, run, views, readings, _, traceEq⟩, observed⟩
  change trace = _ at observed
  subst observed
  cases run with
  | refl =>
      cases readings with
      | cons _ rest =>
          cases rest
          exact absurd traceEq (fun same => by cases same)
  | cons first rest =>
      have atLookup := only_successor toLookup first.down
      subst atLookup
      cases rest with
      | refl =>
          cases readings with
          | cons _ more =>
              cases more with
              | cons _ last =>
                  cases last
                  exact absurd (List.cons.inj traceEq).2 (fun same => by cases same)
      | cons second _ => exact stuck_of_successors stopped _ second.down

/-! ## Control: the rule check rejects an unbound input -/

/-- A rule that takes one row and asks whether the head held by unknown `field` is callable. -/
def askWith (field : ℕ) : RuleWithCondition ℕ Tm where
  rule := ⟨PUnit.unit, ⟨[.var 0], [], [], [], [.var 0]⟩, []⟩
  conditions := [⟨Mettapedia.GSLT.Compilation.RootRewritesOnTheStep.appTerm (.var field)
    (Mettapedia.GSLT.Compilation.RootRewritesOnTheStep.symTerm 0), labelCode "petta-callable", []⟩]

/-- **Positive**: asked with the unknown the premise binds, the rule passes the check. -/
theorem bound_accepted : ruleAskedBound (askWith 0) = true := by
  decide +kernel

/-- **Negative**: asked with an unknown the premise does not bind, at an input position of the
question, the rule fails the check. -/
theorem unbound_rejected : ruleAskedBound (askWith 1) = false := by
  decide +kernel

end Mettapedia.Languages.MeTTa.SpaceTheory.MachineReports.Enumerations.PeTTaLookup
