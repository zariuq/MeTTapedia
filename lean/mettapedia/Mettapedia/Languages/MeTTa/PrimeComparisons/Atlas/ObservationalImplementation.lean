module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.StrategySelection
public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.DemandErasure
public import Mettapedia.GSLT.Scope.InteractionStructures

/-!
# Observational implementation: when an executor correctly implements a semantics

A reference semantics comes with a declared observation: programs, their
reference outcomes, and what an observer can see of an outcome
(`ObservedSemantics`).  An executor implements it when every run, as observed,
equals the reference outcome as observed (`Implements`).  This is semantics
preservation, or behavioural refinement, relative to a declared observation
(Leroy, CACM 2009; Patterson and Ahmed, ICFP 2019), and behavioural
equivalence with respect to observable sorts in algebraic specification
(Sannella and Tarlecki, JCSS 1987).  It is not adequacy or full abstraction,
which relate a model to an operational semantics.

* **Correctness survives coarsening the observation** (`Implements.coarsen`).
  More generally it transfers along any translation of semantics that
  preserves meaning and respects observational indistinguishability
  (`Implements.translate`).
* **The need machine implements both strategy programs at the trace
  observation**: sharing realizes call-by-need and re-application realizes
  call-by-name (`needMachine_implements`).  The observation compares event
  traces only; returned values are not compared, and the machine is a separate
  model, not the candidate's own execution.
* **The declaration-free executor implements the typed `select-second`
  semantics** at the observation of answers and events, for every number and
  symbol as first argument (`elaborated_implements`).
* **An executor that implements the concrete interaction structure implements
  every abstract program**: a simulation along an abstraction function is a
  translation of semantics (`view_programs_implemented`).
* **Control: correctness depends on the declared observation.**  Deleting the
  declarations is correct for answers and events, and not for an observation
  that also counts the declarations
  (`deletion_correctness_depends_on_observation`).
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Machines.BranchLocalNeed
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.UniverseLevel
open Mettapedia.Logic.MetaInterpretiveLearning.CumulativeTheory
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.ObservationalImplementation

open Mettapedia.GSLT.Dynamics.EffectfulDemandAgreement

universe u v w

/-- **A reference semantics with a declared observation**: programs, their reference meaning, and a declared
observer. -/
structure ObservedSemantics where
  Program : Type u
  Outcome : Type v
  Observation : Type w
  meaning : Program → Outcome
  observe : Outcome → Observation

/-- **An executor implements the semantics** when its observed runs equal the
observed reference outcomes. -/
def Implements (c : ObservedSemantics.{u, v, w}) (run : c.Program → c.Outcome) : Prop :=
  ∀ program, c.observe (run program) = c.observe (c.meaning program)

/-- The same semantics observed more coarsely. -/
def ObservedSemantics.coarsen (c : ObservedSemantics.{u, v, w}) {Coarse : Type w}
    (forget : c.Observation → Coarse) : ObservedSemantics.{u, v, w} where
  Program := c.Program
  Outcome := c.Outcome
  Observation := Coarse
  meaning := c.meaning
  observe := forget ∘ c.observe

/-- **Correctness survives coarsening the observation.** -/
theorem Implements.coarsen {c : ObservedSemantics.{u, v, w}} {run : c.Program → c.Outcome}
    (correct : Implements c run) {Coarse : Type w} (forget : c.Observation → Coarse) :
    Implements (c.coarsen forget) run :=
  fun program => congrArg forget (correct program)

/-- **A translation between semantics**: programs go one way, outcomes
the other; the translated meaning is the meaning, and outcomes the source
observer cannot tell apart stay indistinguishable. -/
structure Translation (source target : ObservedSemantics.{u, v, w}) where
  program : source.Program → target.Program
  outcome : target.Outcome → source.Outcome
  meaning : ∀ p, source.observe (outcome (target.meaning (program p))) = source.observe (source.meaning p)
  respects : ∀ first second, target.observe first = target.observe second →
    source.observe (outcome first) = source.observe (outcome second)

/-- **Correctness along a translation**: an executor implementing the target
semantics implements the source through the translation. -/
theorem Implements.translate {source target : ObservedSemantics.{u, v, w}}
    (translation : Translation source target) {run : target.Program → target.Outcome}
    (correct : Implements target run) :
    Implements source fun p => translation.outcome (run (translation.program p)) :=
  fun p => (translation.respects _ _ (correct (translation.program p))).trans (translation.meaning p)

/-- Coarsening the observation is a translation. -/
def ObservedSemantics.coarsening (c : ObservedSemantics.{u, v, w}) {Coarse : Type w}
    (forget : c.Observation → Coarse) : Translation (c.coarsen forget) c where
  program p := p
  outcome o := o
  meaning _ := rfl
  respects _ _ same := congrArg forget same

/-! ## The need machine implements both strategies -/

section NeedMachine

open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased
open PolarizedNeedProviderWorkload
open Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.StrategySelection

/-- The two strategy programs of the provider workload. -/
inductive StrategyProgram where
  | shared
  | fresh
  deriving DecidableEq, Repr

/-- The strategies' reference meaning, observed by its traces. -/
def strategySemantics : ObservedSemantics.{0, 0, 0} where
  Program := StrategyProgram
  Outcome := List (List Bool × List Event)
  Observation := List (List Event)
  meaning
    | .shared => run call [] selection .lazy 2
    | .fresh => run call [] selection .resample 2
  observe outcomes := List.map Prod.snd outcomes

/-- The need machine's run of each program, observed by its event list only: the answer field is
left empty, so this compares event traces and not returned values. -/
def needMachine : StrategyProgram → List (List Bool × List Event)
  | .shared => (observations scope 64 sharedWorkload).map fun outcome => ([], outcome.2)
  | .fresh => (observations scope 64 freshWorkload).map fun outcome => ([], outcome.2)

/-- **The need machine implements both strategy programs at the trace
observer.** -/
theorem needMachine_implements : Implements strategySemantics needMachine := by
  intro program
  cases program with
  | shared =>
      change List.map Prod.snd ((observations scope 64 sharedWorkload).map fun outcome => ([], outcome.2)) =
        List.map Prod.snd (run call [] selection .lazy 2)
      rw [List.map_map]
      exact prime_shared_traces
  | fresh =>
      change List.map Prod.snd ((observations scope 64 freshWorkload).map fun outcome => ([], outcome.2)) =
        List.map Prod.snd (run call [] selection .resample 2)
      rw [List.map_map]
      exact prime_fresh_traces

end NeedMachine

/-! ## An executor without the declarations -/

section Elaborated

open Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.DemandErasure
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.Elaboration (Mode)

variable {D E : Type}

/-- The typed `select-second` semantics over a fixed second operand,
observed by its answers and events. -/
noncomputable def typedSemantics (fallback : Mode) (second : Operand D E) : ObservedSemantics.{0, 0, 0} where
  Program := Comp E Input
  Outcome := Comp E D
  Observation := Comp E D
  meaning first := checkedRun fallback first second
  observe := id

/-- **The executor that never consults the declarations implements the typed
semantics.** -/
theorem elaborated_implements (fallback : Mode) (second : Operand D E) :
    Implements (typedSemantics fallback second) fun first => elaboratedRun' first second :=
  fun first => (elaborated_agrees fallback first second).symm

/-- The typed semantics observed together with a count of its
declarations. -/
noncomputable def reflectiveSemantics (fallback : Mode) (second : Operand D E) :
    ObservedSemantics.{0, 0, 0} where
  Program := Comp E Input
  Outcome := Comp E D × Nat
  Observation := Comp E D × Nat
  meaning first := (checkedRun fallback first second, (declaredTypes selectSecond "sx").length)
  observe := id

/-- Running elaborated programs after deleting the declarations. -/
def afterDeletion (second : Operand D E) (first : Comp E Input) : Comp E D × Nat :=
  (elaboratedRun' first second, (declaredTypes [] "sx").length)

/-- **Control: correctness depends on the observation.**  After deleting the
declarations, runs agree with the meaning on answers and events, but not once
the observer also counts the declarations. -/
theorem deletion_correctness_depends_on_observation (fallback : Mode) (second : Operand D E) :
    Implements ((reflectiveSemantics fallback second).coarsen Prod.fst) (afterDeletion second) ∧
      ¬ Implements (reflectiveSemantics fallback second) (afterDeletion second) := by
  refine ⟨fun first => ?_, fun correct => ?_⟩
  · show elaboratedRun' (first : Comp E Input) second = checkedRun fallback first second
    exact (elaborated_agrees fallback first second).symm
  · have counted : (declaredTypes [] "sx").length = (declaredTypes selectSecond "sx").length :=
      congrArg Prod.snd (correct [])
    exact absurd counted (by decide)

end Elaborated

/-! ## Abstract programs on a concrete executor -/

section Views

open Mettapedia.GSLT.Scope.InteractionStructures

variable {W V Answer : Type} {m : W → V} {I : InteractionStructure.{0, 0, 0} W} {Q : InteractionStructure.{0, 0, 0} V}

/-- The concrete semantics: programs in a state, run by an environment,
observed through the view. -/
def worldSemantics (respond : ∀ w a, I.Response w a) (w : W) : ObservedSemantics.{0, 0, 0} where
  Program := Program I Answer w
  Outcome := Answer × W
  Observation := Answer × V
  meaning program := program.run respond w
  observe := Prod.map id m

/-- The abstract semantics: programs at an abstract state, run by the responses
read in the view. -/
def viewSemantics (viewed : ∀ v a, Q.Response v a) (v : V) : ObservedSemantics.{0, 0, 0} where
  Program := Program Q Answer v
  Outcome := Answer × V
  Observation := Answer × V
  meaning program := program.run viewed v
  observe := id

/-- **A simulation is a translation from the abstract semantics to the
concrete one**, when the responses read abstractly depend only on the abstract
state. -/
noncomputable def simulationTranslation (S : Simulation m I Q) (respond : ∀ w a, I.Response w a)
    (viewed : ∀ v a, Q.Response v a)
    (consistent : ∀ w a, S.observe w a (respond w (S.realize w a)) = viewed (m w) a) (w : W) :
    Translation (viewSemantics (Answer := Answer) viewed (m w))
      (worldSemantics (Answer := Answer) (m := m) respond w) where
  program p := S.lift p w rfl
  outcome := Prod.map id m
  meaning p := S.run_lift respond viewed consistent _ p w rfl
  respects _ _ same := same

/-- **Every executor implementing the concrete semantics implements the
abstract programs.** -/
theorem view_programs_implemented (S : Simulation m I Q) (respond : ∀ w a, I.Response w a)
    (viewed : ∀ v a, Q.Response v a)
    (consistent : ∀ w a, S.observe w a (respond w (S.realize w a)) = viewed (m w) a) (w : W)
    {run : Program I Answer w → Answer × W}
    (correct : Implements (worldSemantics (m := m) respond w) run) :
    Implements (viewSemantics viewed (m w)) fun p => Prod.map id m (run (S.lift p w rfl)) :=
  Implements.translate (simulationTranslation S respond viewed consistent w) correct

end Views

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.ObservationalImplementation
