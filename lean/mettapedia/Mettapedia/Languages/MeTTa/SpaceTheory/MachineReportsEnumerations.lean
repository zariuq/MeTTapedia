module

public import Mettapedia.Languages.MeTTa.SpaceTheory.MachineReports

/-!
# Enumerations of relation rows on the machine: what every enumeration shares

The machine of `Conditions.Machine` answers a condition by a finite list of values, the enumeration
of the rows of its relation at the call. This module collects the facts about the machine that do
not depend on which relation is enumerated.

* `ground_of_extend`: a call row that matches a ground row is instantiated to it by one ground
  instantiation, and every term whose unknowns the bindings already bind is instantiated by the
  bindings to its instance there.
* `successors`, `fires_iff_mem_successors`: **the machine branches finitely**: the stores one firing
  reaches from a store are the publications of a finite list of firings, under every enumeration.
* `readCompleted_of_machine`, `reports_of_machine`: **with sound answers alone, the machine reports
  only what the program reports**: every completed run of the machine is read off a completed run of
  the program. Completeness is not needed for this direction.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.MachineReports.Enumerations

open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational (ExecutionPath)
open Mettapedia.GSLT.Contracts.OccurrenceObservers (Demand Trace)
open Mettapedia.GSLT.Contracts.OccurrenceExecution (readCompleted reports nodes)
open Mettapedia.Machines.TIsa.Derivation (Store publish publish_wellFormed)
open Mettapedia.Machines.TIsa.Derivation.Conditions (Fires fires_iff Sound firings)
open Mettapedia.Machines.TIsa.Derivation.Conditions.Rows (Bindings matcher semantics answers bagOf ofGround
  machineSystem Fragment theory_step_of_fires program)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.Presentation.Schematic (inst groundPart inst_groundPart SState)
open RuleSyntax.Machines (ReadsBag)
open RuleSyntax.ComputedConditions (Condition RuleWithCondition Relations relationGraph programSystem)

/-- Rows with unknowns. -/
local notation "RTm" => RuleSyntax.Presentation.Schematic.Tm

/-! ## Matching against a ground row -/

/-- **A row with unknowns that matches a ground row** is instantiated to it by one ground
instantiation `g`; the bindings before the match instantiate every term whose unknowns they bind to
its instance at `g`. -/
theorem ground_of_extend {θ θ' : Bindings} {p : RTm} {e : Expr} (extended : matcher.extend θ p e = some θ') :
    ∃ g : ℕ → Expr, inst g p = e ∧
      ∀ t : RTm, (∀ x ∈ t.freeVars, ∃ v, (x, v) ∈ θ) → matcher.instantiate θ t = some (inst g t) := by
  obtain ⟨σ, denoted'⟩ := semantics.extend_inhabited θ p e θ' extended
  obtain ⟨denoted, solved⟩ := (semantics.extend_iff θ p e σ).mp ⟨θ', extended, denoted'⟩
  refine ⟨groundPart σ, (inst_groundPart σ p e solved).1, fun t bound => ?_⟩
  have defined := Mettapedia.Machines.TIsa.Derivation.FirstOrderTerms.instantiate_isSome θ t bound
  obtain ⟨w, found⟩ := Option.isSome_iff_exists.mp defined
  have instantiated : matcher.instantiate θ t = some (ofGround w) := by
    change (Mettapedia.Machines.TIsa.Derivation.FirstOrderTerms.instantiate θ t).map ofGround = _
    rw [found]
    rfl
  have applied := semantics.instantiate_sound θ t _ σ instantiated denoted
  rw [instantiated, (inst_groundPart σ t _ applied).1]

/-! ## The machine branches finitely -/

/-- **The stores one firing of the machine reaches from a store**: the publications of its firings. -/
def successors (list : Condition ℕ RTm → Bindings → List Expr) (rules : List (RuleWithCondition ℕ RTm))
    (s : Store Expr) : List (Store Expr) :=
  (firings matcher (answers list) rules s).map fun f => publish s f.2.base

/-- **The machine branches finitely**: one firing leads exactly to a member of `successors`. -/
theorem fires_iff_mem_successors (list : Condition ℕ RTm → Bindings → List Expr)
    (rules : List (RuleWithCondition ℕ RTm)) (s s' : Store Expr) :
    Fires matcher (answers list) rules s s' ↔ s' ∈ successors list rules s := by
  rw [fires_iff, successors, List.mem_map]
  constructor
  · rintro ⟨f, inside, rfl⟩
    exact ⟨f, inside, rfl⟩
  · rintro ⟨f, inside, rfl⟩
    exact ⟨f, inside, rfl⟩

/-! ## Sound answers: the machine reports only what the program reports -/

section Sound

variable {R : Relations} {rules : List (RuleWithCondition ℕ RTm)}
  {list : Condition ℕ RTm → Bindings → List Expr}

theorem forall₂_trans_iff {α β γ : Type*} {first : α → β → Prop} {second : α → γ → Prop}
    {third : β → γ → Prop} (same : ∀ a b c, first a b → (second a c ↔ third b c)) :
    ∀ (as : List α) (bs : List β) (cs : List γ), List.Forall₂ first as bs →
      List.Forall₂ third bs cs → List.Forall₂ second as cs
  | [], [], [], .nil, .nil => .nil
  | a :: as, b :: bs, c :: cs, .cons head tail, .cons here rest =>
      .cons ((same a b c head).mpr here) (forall₂_trans_iff same as bs cs tail rest)

/-- **Every run of the machine is read off a run of the program**, with sound answers: from a
well-formed store whose bag a state reads as, the program runs alongside, each state reading as the
bag of the store it stands beside. -/
theorem reflect_run {O : Type} [DecidableEq O] [Infinite O] (fragment : Fragment rules)
    (sound : Sound semantics (answers list) (relationGraph R)) :
    ∀ {s final : Store Expr} (run : ExecutionPath (machineSystem list rules) s final) {st : SState O},
      ReadsBag st (bagOf s) → s.WellFormed →
      ∃ finish, ∃ reflected : ExecutionPath (programSystem O (program R rules)) st finish,
        ReadsBag finish (bagOf final) ∧
          List.Forall₂ (fun a b => ReadsBag a (bagOf b)) (nodes reflected) (nodes run)
  | _, _, .refl _, st, reads, _ => ⟨st, .refl st, reads, .cons reads .nil⟩
  | s, _, .cons (middle := middle) step rest, st, reads, wf => by
      obtain ⟨st', stepped, reads'⟩ := theory_step_of_fires fragment sound wf reads step.down
      have published : middle.WellFormed := by
        obtain ⟨f, _, same⟩ := (fires_iff matcher (answers list) rules s middle).mp step.down
        rw [same]
        exact publish_wellFormed wf f.2.base
      obtain ⟨finish, tail, last, states⟩ := reflect_run fragment sound rest reads' published
      exact ⟨finish, .cons ⟨stepped⟩ tail, last, .cons reads states⟩

/-- **With sound answers, a completed observation of the machine is one of the program**, for
readings that agree on a state and a store whose bag it reads as. -/
theorem readCompleted_of_machine {O : Type} [DecidableEq O] [Infinite O] (fragment : Fragment rules)
    (sound : Sound semantics (answers list) (relationGraph R)) {start : SState O} {s₀ : Store Expr}
    (wf : s₀.WellFormed) (reads : ReadsBag start (bagOf s₀)) {View : Type*} {Answer : Type}
    (readTheory : SState O → View → Prop) (readMachine : Store Expr → View → Prop)
    (compatible : ∀ {st s x}, ReadsBag st (bagOf s) → (readTheory st x ↔ readMachine s x))
    (done : View → Prop) (emit : View → View → List Answer) (trace : Trace Answer)
    (onMachine : readCompleted (sys := machineSystem list rules) readMachine done emit s₀ trace) :
    readCompleted (sys := programSystem O (program R rules)) readTheory done emit start trace := by
  obtain ⟨final, run, views, readings, ⟨finalView, lastRead, finished⟩, traceEq⟩ := onMachine
  obtain ⟨finish, reflected, last, states⟩ := reflect_run fragment sound run reads wf
  exact ⟨finish, reflected, views,
    forall₂_trans_iff (second := readTheory) (third := readMachine) (fun _ _ _ related => compatible related)
      _ _ _ states readings,
    ⟨finalView, (compatible last).mpr lastRead, finished⟩, traceEq⟩

/-- **With sound answers, the machine reports only what the program reports**, at every demand. -/
theorem reports_of_machine {O : Type} [DecidableEq O] [Infinite O] (fragment : Fragment rules)
    (sound : Sound semantics (answers list) (relationGraph R)) {start : SState O} {s₀ : Store Expr}
    (wf : s₀.WellFormed) (reads : ReadsBag start (bagOf s₀)) {View : Type*} {Answer : Type}
    (readTheory : SState O → View → Prop) (readMachine : Store Expr → View → Prop)
    (compatible : ∀ {st s x}, ReadsBag st (bagOf s) → (readTheory st x ↔ readMachine s x))
    (done : View → Prop) (emit : View → View → List Answer) (demand : Demand)
    (answer : Contracts.OccurrenceObservers.Result Answer demand)
    (onMachine : reports (readCompleted (sys := machineSystem list rules) readMachine done emit s₀)
      demand answer) :
    reports (readCompleted (sys := programSystem O (program R rules)) readTheory done emit start)
      demand answer := by
  obtain ⟨trace, completedRun, observed⟩ := onMachine
  exact ⟨trace, readCompleted_of_machine fragment sound wf reads readTheory readMachine compatible done emit
    trace completedRun, observed⟩

end Sound

end Mettapedia.Languages.MeTTa.SpaceTheory.MachineReports.Enumerations
