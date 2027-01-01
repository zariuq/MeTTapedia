module

public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.RuntimePathRefinement

/-!
# Causal receipts preserve the choices of cost rho

A configuration lists individual occurrences in a fixed order. The plain
transition removes the selected participants and purse heads by occurrence,
then puts back the contractum and purse tails. The decorated transition in
`Runtime` also propagates producer labels and emits direct causes.

Erasure commutes with the entire ordered candidate list, including repeats.
Every finite undecorated run lifts to a causal path. Its input labels and
selected occurrences uniquely determine the emitted events, even when two
choices produce the same public residual.
-/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.ReceiptTransparency

abbrev Marked := List RawTraceComponent

def erase (s : Marked) : RawCostConfig := s.map RawTraceComponent.term

/-- Keep the component order used by the next occurrence lookup. -/
def successor (s : RawCostConfig) (u : RawRuntimeStep) : RawCostConfig :=
  let spent := u.participantIndices ++ u.selectedPurses.map RawIndexedPurse.index
  let tails := u.selectedPurses.map fun p => RawCostTerm.purse p.location p.tail
  stableKeySort RawCostTerm.key
    (eraseIndices s spent ++ u.contractum.normalize.components ++ tails)

theorem erase_step (s : Marked) (u : RawRuntimeStep) (i : ℕ) :
    erase (applyTracedStep s u i) = successor (erase s) u :=
  applyTracedStep_terms s u i

/-- A public residual can identify several different choices in this list. -/
def plain (s : RawCostConfig) : List (RawRuntimeStep × RawCostConfig) :=
  (runtimeCostCandidatesFromConfig s).map fun u => (u, successor s u)

def recorded (i : ℕ) (s : Marked) : List (RawRuntimeStep × RawEmittedEvent × Marked) :=
  (runtimeCostCandidatesFromConfig (erase s)).map fun u =>
    (u, eventFor s u i, applyTracedStep s u i)

theorem frontier (i : ℕ) (s : Marked) :
    (recorded i s).map (fun p => (p.1, erase p.2.2)) = plain (erase s) := by
  simp [recorded, plain, List.map_map, Function.comp_def, erase_step]

theorem initial (term : RawCostTerm) : erase (initialTraceComponents term) = term.normalizeConfig := by
  simp [erase, initialTraceComponents, Function.comp_def]

/-- The selected list indexes each firing into the current configuration.
There is no event number or producer lookup in this relation. -/
def Run : RawCostConfig → List RawRuntimeStep → RawCostConfig → Prop
  | s, [], t => s = t
  | s, u :: us, t => u ∈ runtimeCostCandidatesFromConfig s ∧ Run (successor s u) us t

variable {i j : ℕ} {s t : Marked}

/-- A recorded run cannot introduce a new firing. -/
theorem forget (path : CostPath i s j t) : Run (erase s) path.steps (erase t) := by
  induction path with
  | done => exact Eq.refl _
  | fire _ _ u enabled rest ih =>
    rw [erase_step] at ih
    exact ⟨enabled, ih⟩

/-- Nor can it lose a firing. The decoration uses one successive fresh ID
per step, retaining all producer labels on untouched components. -/
theorem decorate {us : List RawRuntimeStep} {r : RawCostConfig}
    (good : TraceComponentsWellFormed s) (fresh : TraceComponentsBefore i s)
    (run : Run (erase s) us r) :
    ∃ (j : ℕ) (t : Marked) (path : CostPath i s j t), path.steps = us ∧ erase t = r := by
  induction us generalizing s i with
  | nil => exact ⟨i,s,.done good fresh,rfl,run⟩
  | cons u us ih =>
    rw [Run] at run
    obtain ⟨ok,tail⟩ := run
    have formed := applyTracedStep_wellFormed good ok i
    have later := applyTracedStep_before fresh u
    rw [← erase_step s u i] at tail
    obtain ⟨j,t,path,steps,terms⟩ := ih formed later tail
    exact ⟨j,t,.fire good fresh u ok path,congrArg (u :: ·) steps,terms⟩

/-- With no initial producers the lifted run carries an actual valid
causal receipt, including every repeated incoming cause. -/
theorem initialized_iff {term : RawCostTerm} (good : term.wellFormed = true)
    (us : List RawRuntimeStep) (r : RawCostConfig) :
    Run term.normalizeConfig us r ↔
      ∃ (n : ℕ) (t : Marked) (path : CostPath 0 (initialTraceComponents term) n t),
        path.steps = us ∧ erase t = r ∧ path.emission.Valid := by
  constructor
  · intro run
    rw [← initial] at run
    obtain ⟨n,t,path,steps,result⟩ :=
      decorate (initialTraceComponents_wellFormed good) (initialTraceComponents_before term) run
    exact ⟨n,t,path,steps,result,path.emitted_receipt_valid⟩
  · rintro ⟨n,t,path,rfl,rfl,_⟩
    simpa only [initial] using forget path

/-- Decorations of a fixed stream of choices are deterministic. -/
theorem unique {j' : ℕ} {t' : Marked} (p : CostPath i s j t) (q : CostPath i s j' t')
    (same : p.steps = q.steps) : j = j' ∧ t = t' ∧ p.rawEmission = q.rawEmission := by
  induction p generalizing j' t' with
  | done =>
    cases q with
    | done => exact ⟨rfl,rfl,rfl⟩
    | fire => simp [CostPath.steps] at same
  | fire _ _ u _ tail ih =>
    cases q with
    | done => simp [CostPath.steps] at same
    | fire _ _ v _ rest =>
      simp only [CostPath.steps, List.cons.injEq] at same
      obtain ⟨rfl,steps⟩ := same
      obtain ⟨n,config,events⟩ := ih rest steps
      exact ⟨n,config,congrArg (_ :: ·) events⟩

end Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.ReceiptTransparency
