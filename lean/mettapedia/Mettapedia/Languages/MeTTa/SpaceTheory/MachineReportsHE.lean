module

public import Mettapedia.Languages.MeTTa.SpaceTheory.MachineReports
public import Mettapedia.Machines.TIsa.Derivation.Conditions.Unmatched

/-!
# HE on the machine: two publications, and a rule dropped

At the root, HE publishes the waiting answers one occurrence at a time
(`EvaluationObservations.he_two_publications`). This module runs that evaluation on the machine with
HE's rules, for every presentation, environment, policy, world, scope and answer.

* The stores the machine reaches hold returning configurations with no stack and no parents: at the
  positions of the tag, the stack and the parents they carry `2`, the empty stack and the empty
  parents (`Quiet`). Every rule of HE either has a first premise that clashes with these positions or
  has no condition and makes only such rows (`he_rules_quiet`, checked on the rules' syntax). So the
  machine's firings keep the stores quiet (`fires_quiet`) and no rule with conditions reaches its
  conditions there: **no condition is asked, so the empty answers are sound and complete**
  (`completeAt_quiet`).
* `he_publications_on_machine`: **the machine reports the two publications**: at the timed demand,
  `[[answer], [answer]]`, the trace HE's evaluation reports.
* `without_publish_reports_nothing`: **a wrong presentation fails**: dropping the publication rule
  (HE's third rule, `third_rule`) leaves the machine no firing at the root, and it cannot report the
  two publications.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.MachineReports.HEExample

open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational (ExecutionPath)
open Mettapedia.GSLT.Contracts.OccurrenceExecution (completed readCompleted reports ofTerm nodes batches)
open Mettapedia.Machines.TIsa.Derivation (Store publish publish_occurrences attemptAll attempt)
open Mettapedia.Machines.TIsa.Derivation.Conditions (Fires fires_iff Sound CompleteAt PointedMatch mem_firings)
open Mettapedia.Machines.TIsa.Derivation.Conditions.Rows (Bindings matcher semantics answers machineSystem
  clash extend_none_of_clash_at completeAt_of_unmatched firing_made instance_at noAnswers noAnswers_sound)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed (Result Policy WorldEnvironment)
open Mettapedia.Languages.MeTTa.HE.RecursiveTasks.Contextual (WorldConfiguration)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.Presentation.Schematic (toTerm)
open RuleSyntax.ComputedConditions (Condition RuleWithCondition relationGraph)
open Mettapedia.GSLT.Compilation.Uniform.ScopedQueriesOnTheStep (Side termAt expressionAt)
open HENativeOnTransform (Presentation returnAtom)
open EvaluationObservations (heView heEmit)

/-- Rows with unknowns. -/
local notation "RTm" => RuleSyntax.Presentation.Schematic.Tm

/-! ## Quiet rows -/

/-- The position of a configuration's tag. -/
def tagPath : List Side := [.left]

/-- The position of a configuration's stack. -/
def stackPath : List Side := [.right, .right, .right, .left]

/-- The position of a configuration's parents. -/
def parentsPath : List Side := [.right, .right, .right, .right, .left]

/-- **A quiet row**: the tag of a returning configuration, an empty stack and no parents. -/
def Quiet (e : Expr) : Prop :=
  expressionAt tagPath e = some (.sym 2) ∧ expressionAt stackPath e = some (.sym 0) ∧
    expressionAt parentsPath e = some (.sym 0)

/-- A store whose rows are quiet. -/
def QuietStore (s : Store Expr) : Prop := ∀ x ∈ s.occurrences, Quiet x.2

/-- Whether a pattern's subterm at a path clashes with a symbol. -/
def clashesAt (path : List Side) (k : ℕ) (p : RTm) : Bool :=
  match termAt path p with
  | some q => clash q (.sym k)
  | none => false

/-- Whether a term has a symbol at a path. -/
def symbolAt (path : List Side) (k : ℕ) (t : RTm) : Bool :=
  match termAt path t with
  | some (.const (.sym k')) => k' == k
  | _ => false

/-- A pattern clashing with every quiet row. -/
def clashesQuiet (p : RTm) : Bool :=
  clashesAt tagPath 2 p || clashesAt stackPath 0 p || clashesAt parentsPath 0 p

/-- A rule whose first premise clashes with every quiet row. -/
def premiseClashes (ρ : RuleWithCondition ℕ RTm) : Bool :=
  match ρ.rule.body.take with
  | p :: _ => clashesQuiet p
  | [] => false

/-- A rule without conditions that makes only quiet rows. -/
def makesQuiet (ρ : RuleWithCondition ℕ RTm) : Bool :=
  ρ.conditions.isEmpty && ρ.rule.body.produce.all fun t =>
    symbolAt tagPath 2 t && symbolAt stackPath 0 t && symbolAt parentsPath 0 t

/-- **Every rule of HE either clashes with quiet rows or makes only quiet rows**, checked on the
rules' syntax. -/
theorem he_rules_quiet :
    HEControlOnTransform.rules.all (fun ρ => premiseClashes ρ || makesQuiet ρ) = true := by
  decide

theorem termAt_of_symbolAt {path : List Side} {k : ℕ} {t : RTm} (symbol : symbolAt path k t = true) :
    termAt path t = some (toTerm (.sym k)) := by
  unfold symbolAt at symbol
  split at symbol
  · rename_i k' found
    rw [found, beq_iff_eq.mp symbol]
    rfl
  · cases symbol

theorem refuses_of_clashesQuiet {p : RTm} (clashes : clashesQuiet p = true) {e : Expr} (quiet : Quiet e)
    (θ : Bindings) : matcher.extend θ p e = none := by
  obtain ⟨tag, stack, parents⟩ := quiet
  simp only [clashesQuiet, Bool.or_eq_true] at clashes
  rcases clashes with (here | here) | here
  · unfold clashesAt at here
    split at here
    · rename_i q found
      exact extend_none_of_clash_at θ tagPath found tag here
    · cases here
  · unfold clashesAt at here
    split at here
    · rename_i q found
      exact extend_none_of_clash_at θ stackPath found stack here
    · cases here
  · unfold clashesAt at here
    split at here
    · rename_i q found
      exact extend_none_of_clash_at θ parentsPath found parents here
    · cases here

theorem exists_of_forall₂_mem {α β : Type*} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ b ∈ l₂, ∃ a ∈ l₁, R a b
  | _, _, .nil, _, inside => absurd inside List.not_mem_nil
  | a :: _, _ :: _, .cons head tail, b, inside => by
      rcases List.mem_cons.mp inside with rfl | later
      · exact ⟨a, List.mem_cons_self, head⟩
      · obtain ⟨a', member, related⟩ := exists_of_forall₂_mem tail b later
        exact ⟨a', List.mem_cons_of_mem _ member, related⟩

/-! ## The machine keeps stores quiet, and asks no condition there -/

/-- **The machine's firings keep the stores quiet**, under any answers. -/
theorem fires_quiet (list : Condition ℕ RTm → Bindings → List Expr) {s s' : Store Expr}
    (quiet : QuietStore s) (fired : Fires matcher (answers list) HEControlOnTransform.rules s s') :
    QuietStore s' := by
  obtain ⟨⟨ρ, m⟩, found, rfl⟩ := (fires_iff matcher (answers list) HEControlOnTransform.rules s s').mp fired
  obtain ⟨θ, xs, m₁, xsIn, takes, inhabited, made⟩ := firing_made found
  have listed : ρ ∈ HEControlOnTransform.rules := ((mem_firings _ s ρ m).mp found).1
  have checked := List.all_eq_true.mp he_rules_quiet ρ listed
  simp only [Bool.or_eq_true] at checked
  rcases checked with clashing | making
  · exfalso
    unfold premiseClashes at clashing
    split at clashing
    · rename_i p rest takeEq
      rw [takeEq] at takes
      cases xs with
      | nil => simp [attemptAll] at takes
      | cons x xs =>
          have refused := refuses_of_clashesQuiet clashing (quiet x (xsIn x List.mem_cons_self)) []
          simp only [attemptAll, attempt] at takes
          split at takes
          · change ((matcher.extend [] p x.2).map _).bind _ = _ at takes
            rw [refused] at takes
            cases takes
          · cases takes
    · cases clashing
  · simp only [makesQuiet, Bool.and_eq_true, List.all_eq_true] at making
    obtain ⟨_, templates⟩ := making
    intro x inside
    rw [(publish_occurrences s m.base).1, List.mem_append] at inside
    rcases inside with kept | new
    · exact quiet x (List.mem_filter.mp kept).1
    · obtain ⟨y, member, rfl⟩ := List.mem_map.mp new
      have inMade : y.1 ∈ m.base.made := List.fst_mem_of_mem_zipIdx member
      obtain ⟨t, tIn, instantiated⟩ := exists_of_forall₂_mem made y.1 inMade
      obtain ⟨⟨tag, stack⟩, parents⟩ := templates t tIn
      exact ⟨instance_at inhabited instantiated tagPath (.sym 2) (termAt_of_symbolAt tag),
        instance_at inhabited instantiated stackPath (.sym 0) (termAt_of_symbolAt stack),
        instance_at inhabited instantiated parentsPath (.sym 0) (termAt_of_symbolAt parents)⟩

/-- **At a quiet store no rule of HE reaches its conditions**, so every answers are complete there. -/
theorem completeAt_quiet (list : Condition ℕ RTm → Bindings → List Expr) (G : Set RTm) {s : Store Expr}
    (quiet : QuietStore s) : CompleteAt semantics (answers list) G HEControlOnTransform.rules s := by
  apply completeAt_of_unmatched
  intro ρ listed conditioned
  have checked := List.all_eq_true.mp he_rules_quiet ρ listed
  simp only [Bool.or_eq_true] at checked
  rcases checked with clashing | making
  · unfold premiseClashes at clashing
    split at clashing
    · rename_i p rest takeEq
      exact ⟨p, rest, takeEq, fun x inside => refuses_of_clashesQuiet clashing (quiet x inside) []⟩
    · cases clashing
  · simp only [makesQuiet, Bool.and_eq_true, List.isEmpty_iff] at making
    exact absurd making.1 conditioned

/-! ## Two publications on the machine -/

variable {Context World : Type}

/-- The root returning configuration with waiting answers and the published ones. -/
def root (world : World) (scope : Context) (waiting seen : List Result) : WorldConfiguration Context World :=
  HEFocused.restore ⟨world, scope, .returning waiting, [], [], seen⟩

theorem encode_root (code : Presentation Context World) (world : World) (scope : Context)
    (waiting seen : List Result) :
    HEControlOnTransform.encodeFocus code (HEFocused.focus (root world scope waiting seen)) =
      returnAtom code world scope waiting [] [] seen := by
  rw [root, HEFocused.focus_restore]
  rfl

theorem quiet_root (code : Presentation Context World) (world : World) (scope : Context)
    (waiting seen : List Result) :
    QuietStore (MachineReports.single (returnAtom code world scope waiting [] [] seen)) := by
  intro x inside
  simp only [MachineReports.single, List.mem_singleton] at inside
  subst inside
  exact ⟨rfl, rfl, rfl⟩

/-- **The machine, running HE's rules, reports the two publications**: from the store holding the root
with two equal waiting answers, at the timed demand it reports `[[answer], [answer]]`, for every
presentation, environment, policy, world, scope, answer and published prefix. -/
theorem he_publications_on_machine (env : WorldEnvironment Context World) (policy : Policy)
    (code : Presentation Context World) (world : World) (scope : Context) (answer : Result)
    (prior : List Result) :
    reports (readCompleted (sys := machineSystem noAnswers HEControlOnTransform.rules)
      (ofTerm (heStoreShows code) heView) (·.finished = true) heEmit
      (MachineReports.single (returnAtom code world scope [answer, answer] [] [] prior)))
      .timed [[answer], [answer]] := by
  have evaluated := EvaluationObservations.he_two_publications env policy world scope answer prior
  have onMachine := (he_machine_reports_iff env policy code noAnswers (noAnswers_sound _)
    (root world scope [answer, answer] prior) ?_ .timed [[answer], [answer]]).mp evaluated
  · rw [encode_root] at onMachine
    exact onMachine
  · intro s reached
    rw [encode_root] at reached
    apply completeAt_quiet
    induction reached with
    | refl => exact quiet_root code world scope [answer, answer] prior
    | tail _ fired ih => exact fires_quiet noAnswers ih fired

/-! ## A rule dropped -/

/-- HE's third rule is the publication rule. -/
theorem third_rule : HEControlOnTransform.rules[2]? = some HEControlOnTransform.publishRule := rfl

/-- HE's rules without the publication rule. -/
def withoutPublish : List (RuleWithCondition ℕ RTm) := HEControlOnTransform.rules.eraseIdx 2

/-- **Without the publication rule, every rule's first premise clashes with quiet rows.** -/
theorem withoutPublish_clashes : withoutPublish.all premiseClashes = true := by
  decide

/-- **Without the publication rule the machine has no firing at a quiet store.** -/
theorem withoutPublish_stuck (list : Condition ℕ RTm → Bindings → List Expr) {s s' : Store Expr}
    (quiet : QuietStore s) : ¬ Fires matcher (answers list) withoutPublish s s' := by
  intro fired
  obtain ⟨⟨ρ, m⟩, found, rfl⟩ := (fires_iff matcher (answers list) withoutPublish s s').mp fired
  obtain ⟨_, xs, _, xsIn, takes, _, _⟩ := firing_made found
  have listed : ρ ∈ withoutPublish := ((mem_firings _ s ρ m).mp found).1
  have clashing := List.all_eq_true.mp withoutPublish_clashes ρ listed
  unfold premiseClashes at clashing
  split at clashing
  · rename_i p rest takeEq
    rw [takeEq] at takes
    cases xs with
    | nil => simp [attemptAll] at takes
    | cons x xs =>
        have refused := refuses_of_clashesQuiet clashing (quiet x (xsIn x List.mem_cons_self)) []
        simp only [attemptAll, attempt] at takes
        split at takes
        · change ((matcher.extend [] p x.2).map _).bind _ = _ at takes
          rw [refused] at takes
          cases takes
        · cases takes
  · cases clashing

/-- **A wrong presentation fails**: the machine running HE's rules without the publication rule cannot
report the two publications HE's evaluation reports, under any answers. -/
theorem without_publish_reports_nothing (list : Condition ℕ RTm → Bindings → List Expr)
    (code : Presentation Context World) (world : World) (scope : Context) (answer : Result)
    (prior : List Result) :
    ¬ reports (readCompleted (sys := machineSystem list withoutPublish)
      (ofTerm (heStoreShows code) heView) (·.finished = true) heEmit
      (MachineReports.single (returnAtom code world scope [answer, answer] [] [] prior)))
      .timed [[answer], [answer]] := by
  rintro ⟨trace, ⟨finish, run, views, readings, _, traceEq⟩, observed⟩
  change trace = [[answer], [answer]] at observed
  subst observed
  cases run with
  | refl =>
      cases readings with
      | cons _ rest =>
          cases rest
          exact absurd traceEq (fun same => by cases same)
  | cons first _ =>
      exact withoutPublish_stuck list (quiet_root code world scope [answer, answer] prior) first.down

end Mettapedia.Languages.MeTTa.SpaceTheory.MachineReports.HEExample
