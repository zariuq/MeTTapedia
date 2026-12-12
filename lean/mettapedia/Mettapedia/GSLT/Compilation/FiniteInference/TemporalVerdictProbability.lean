module

public import Mettapedia.GSLT.Compilation.FiniteInference.RegularObservationLaw
public import Mettapedia.GSLT.Compilation.TemporalVerdictMonitor
public import Mettapedia.Logic.ReachableMonitorTable

/-! # Computing the probability that observations settle a temporal query

A deterministic observation policy is indexed using only its reachable
memories. The option to examine the empty prefix distinguishes asking
before the first observation from starting with the first sampled state.
For a temporal query, the stochastic law sampling reports and the
transition graph admitted by the observer are separate parameters.
-/

@[expose] public section

namespace Mettapedia.GSLT.Compilation.FiniteInference.TemporalVerdictProbability

open MeasureTheory Mettapedia.InformationTheory
open Mettapedia.ProbabilityTheory.Hypercube
open Mettapedia.ProbabilityTheory.Exchangeability.MarkovDeFinettiSequenceKernel (markovSequenceMeasure)
open Mettapedia.Logic.FutureLTL
open ExactFirstPassage (Table Represents Stochastic)
open ObserverPathMeasure (wordAt)
namespace Memory

variable {R : Type} [DecidableEq R] {n : Nat}

def event (δ : R → Fin n → R) (initial : R) (wanted : R → Bool) (emptyPrefix : Bool) : Set (Nat → Fin n) :=
  {w | (emptyPrefix && wanted initial) = true ∨ ∃ t, wanted ((wordAt w (t+1)).foldl δ initial) = true}

def compile? (a : ExactFirstPassage.Table n) (s : Fin n) (δ : R → Fin n → R) (initial : R)
    (wanted : R → Bool) (emptyPrefix : Bool) (fuel : Nat) : Option (List (Instruction ℚ)) :=
  if Stochastic a then
    if emptyPrefix && wanted initial then some (Instruction.compile (.literal 1))
    else do
      let t ← Mettapedia.Logic.ReachableMonitorTable.compile δ initial fuel
      RegularFirstPassage.compile? a t.delta t.initial s (wanted ∘ t.read)
  else none

theorem exact (a : ExactFirstPassage.Table n) (K : Fin n → Prob (Fin n)) (rep : Represents a K) (s : Fin n)
    (δ : R → Fin n → R) (initial : R) (wanted : R → Bool) (emptyPrefix : Bool) (fuel : Nat)
    {program : List (Instruction ℚ)} (emitted : compile? a s δ initial wanted emptyPrefix fuel = some program) (v : ℚ) :
    Relation.ReflTransGen Transform.Firing {Transform.Fact.running program []} {.answer (.value v)} ↔
      (v : ℝ) = (markovSequenceMeasure (FirstPassagePathLaw.model K s) (event δ initial wanted emptyPrefix)).toReal := by
  have valid := ExactFirstPassage.stochastic_of_represents rep
  simp only [compile?,ite_eq_left valid] at emitted
  by_cases already : (emptyPrefix && wanted initial) = true
  · simp only [ite_eq_left already,Option.some.injEq] at emitted
    subst program
    have univ : event δ initial wanted emptyPrefix = Set.univ := by ext; simp [event,already]
    rw [univ,measure_univ,ENNReal.toReal_one,Transform.compiled_answer_iff]
    change Transform.Answer.value v = .value 1 ↔ _
    simp only [Transform.Answer.value.injEq]
    exact_mod_cast Iff.rfl (a := v = 1)
  · rw [ite_eq_right already] at emitted
    cases discovered : Mettapedia.Logic.ReachableMonitorTable.compile δ initial fuel with
    | none => simp [discovered] at emitted
    | some t =>
      simp only [discovered] at emitted
      obtain ⟨code,eq,correct⟩ := RegularObservationLaw.compiled a K rep t.delta t.initial s (wanted ∘ t.read)
      obtain rfl := Option.some.inj (eq.symm.trans emitted)
      simpa only [event,already,Bool.false_eq_true,false_or,Function.comp_apply,t.read_run] using correct v

theorem eventually (a : ExactFirstPassage.Table n) (valid : Stochastic a) (s : Fin n)
    (δ : R → Fin n → R) (initial : R) (wanted : R → Bool) (emptyPrefix : Bool)
    (finite : {r | Mettapedia.Logic.ReachableMonitorTable.Reachable δ initial r}.Finite) :
    ∃ fuel, (compile? a s δ initial wanted emptyPrefix fuel).isSome = true := by
  by_cases already : (emptyPrefix && wanted initial) = true
  · exact ⟨0,by simp [compile?,valid,already]⟩
  · obtain ⟨fuel,good⟩ := Mettapedia.Logic.ReachableMonitorTable.complete_reachable δ initial finite
    cases found : Mettapedia.Logic.ReachableMonitorTable.compile δ initial fuel with
    | none => simp [found] at good
    | some t =>
      exact ⟨fuel,by simpa [compile?,valid,already,found] using
        (RegularFirstPassage.accepts_iff a t.delta t.initial s (wanted ∘ t.read)).mpr valid⟩

end Memory

variable {X P : Type} [Fintype X] [DecidableEq X] [DecidableEq P] {n : Nat}

/-- Probability of receiving reports on which the specified verdict policy
fires, including the empty report when selected. -/
theorem temporal (a : ExactFirstPassage.Table n) (K : Fin n → Prob (Fin n)) (rep : Represents a K) (s : Fin n)
    (next : X → Finset X) (start : Finset X) (read : X → P → Bool) (f : Formula P)
    (sensor : Fin n → X → Bool) (wanted : Option PrefixVerdicts.Verdict → Bool) (emptyPrefix : Bool) :
    let m := TemporalVerdictMonitor.monitor next start read f sensor wanted
    let accept := fun r => wanted (TemporalVerdictMonitor.answer next read f r)
    let verdict := fun w : List (Fin n) => PrefixVerdicts.verdict (TemporalPrefixVerdicts.Compatible next start)
      (fun path => Holds read path f 0) (w.map sensor)
    ∃ fuel program, Memory.compile? a s m.step m.start accept emptyPrefix fuel = some program ∧ ∀ v : ℚ,
      Relation.ReflTransGen Transform.Firing {Transform.Fact.running program []} {.answer (.value v)} ↔
        (v : ℝ) = (markovSequenceMeasure (FirstPassagePathLaw.model K s)
          {w | (emptyPrefix && wanted (verdict [])) = true ∨ ∃ t, wanted (verdict (wordAt w (t+1))) = true}).toReal := by
  intro m accept verdict
  have readback (w : List (Fin n)) : accept (w.foldl m.step m.start) = wanted (verdict w) := by
    apply Bool.eq_iff_iff.mpr
    exact TemporalVerdictMonitor.accepts_iff next start read f sensor wanted w
  obtain ⟨fuel,someCode⟩ := Memory.eventually a (ExactFirstPassage.stochastic_of_represents rep) s
    m.step m.start accept emptyPrefix (Set.toFinite _)
  obtain ⟨program,made⟩ := Option.isSome_iff_exists.mp someCode
  refine ⟨fuel,program,made,fun v => ?_⟩
  have early := readback []
  change accept m.start = wanted (verdict []) at early
  simpa only [Memory.event,early,readback] using Memory.exact a K rep s m.step m.start accept emptyPrefix fuel made v

end Mettapedia.GSLT.Compilation.FiniteInference.TemporalVerdictProbability
