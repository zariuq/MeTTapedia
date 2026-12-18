module

public import Mettapedia.GSLT.Termination.Controls
public import Mettapedia.GSLT.Core.OperationalColimitExecutionExamples

/-!
# A growing language compiled with silent work

The source is the counter of `OperationalColimits.Counter`: from a positive value there is always
a step to zero, and stage `k` may also increment a value up to `k`. Every stage terminates; the
realization may always terminate and also has an infinite run, which no stage contains.

The target implements every source step in two phases: a silent preparation, then a visible
commitment (`Phase`). The rank, one before preparation and zero after, is the same at every stage,
so transport does not raise it (`compiled`). The induced correspondence of the realizations is
then termination exact (`realization_exact`): the compiled realization may always terminate and
diverges exactly where the source does (`growing_with_silent_work`). Reading back a given infinite
compiled run along that run is `Filtered.CompatibleRankedReadback.infinite_run_read_back`. The
boundary control (`Controls.Boundary`) is the same shape with a rank that grows with the stage.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Termination.GrowingInstance

open _root_.CategoryTheory
open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.GSLT.IndexedOperational.OperationalColimits
open Mettapedia.GSLT.Termination.Filtered
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open Relation (TransGen)

/-- The counter's stages as a growing relation. -/
def counter : Growing ℕ where
  step := Counter.step
  mono := by
    rintro k k' le x y ⟨positive, zero | ⟨small, rfl⟩⟩
    · exact ⟨positive, .inl zero⟩
    · exact ⟨positive, .inr ⟨small.trans le, rfl⟩⟩

/-- The stages are those of `OperationalColimits.Counter.system`. -/
theorem counter_diagram : counter.diagram = Counter.system := rfl

/-- **Two phases**: prepare silently, then commit one source step. -/
inductive Phase (k : ℕ) : ℕ × Bool → ℕ × Bool → Prop
  | prepare {x : ℕ} : 0 < x → Phase k (x, false) (x, true)
  | commit {x y : ℕ} : Counter.step k x y → Phase k (x, true) (y, false)

def compiledProgram : Growing (ℕ × Bool) where
  step := Phase
  mono := by
    intro k k' le s s' phase
    cases phase with
    | prepare positive => exact .prepare positive
    | commit step => exact .commit (counter.mono le step)

/-- At each stage a compiled state stands for its value. -/
def stage (k : ℕ) :
    OperationalCorrespondence (counter.diagram.obj k).theory (compiledProgram.diagram.obj k).theory where
  related x s := s.1 = x
  readStep := by
    intro x s s' here phase
    cases phase with
    | prepare _ => exact .inl here
    | commit step =>
        subst here
        exact .inr ⟨_, step, rfl⟩
  forward := by
    rintro x y ⟨value, prepared⟩ rfl step
    cases prepared with
    | false =>
        refine ⟨(y, false), (executionPath_nonempty_iff_multiStep _ _ _).mpr ?_, rfl⟩
        exact .step (Phase.prepare step.1) (.step (Phase.commit step) (.refl _))
    | true =>
        refine ⟨(y, false), (executionPath_nonempty_iff_multiStep _ _ _).mpr ?_, rfl⟩
        exact .step (Phase.commit step) (.refl _)

theorem stage_positive (k : ℕ) : PositiveImplementation (stage k).related := by
  rintro x y ⟨value, prepared⟩ rfl step
  cases prepared with
  | false => exact ⟨(y, false), .tail (.single (Phase.prepare step.1)) (Phase.commit step), rfl⟩
  | true => exact ⟨(y, false), .single (Phase.commit step), rfl⟩

def compiled : StagewiseCorrespondence counter.diagram compiledProgram.diagram where
  stage := stage
  natural := by
    intro _ _ _ _ _ here
    exact here

/-- One before preparation, zero after. -/
def rank (_ : ℕ) (_ : ℕ) (s : ℕ × Bool) : ℕ := if s.2 then 0 else 1

/-- **The rank is the same at every stage**, so transport does not raise it. -/
def compatibleRank : CompatibleRankedReadback compiled ℕ where
  rank := rank
  ranked := by
    intro k x s s' here phase
    cases phase with
    | prepare _ =>
        refine .inl ⟨here, ?_⟩
        simp [rank]
    | commit step =>
        subst here
        exact .inr ⟨_, step, rfl⟩
  transport := by
    intro _ _ _ _ _ _
    exact le_rfl

/-- **The realized compiled counter is termination exact.** -/
theorem realization_exact : TerminationExact (A := theory counter.diagram)
    (B := theory compiledProgram.diagram) compiled.Related :=
  compatibleRank.terminationExact stage_positive

/-! ## What the realization does -/

/-- Each counter stage terminates: a value above the stage only returns to zero. -/
theorem counter_stage_stronglyNormalizing (k x : ℕ) :
    StronglyNormalizing (counter.diagram.obj k).theory x := by
  let measure : ℕ → ℕ := fun x => if x = 0 then 0 else if x ≤ k + 1 then k + 2 - x else 1
  suffices key : ∀ d x, measure x = d → StronglyNormalizing (counter.diagram.obj k).theory x from
    key _ x rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
      intro x atD
      refine Acc.intro x fun y step => ?_
      obtain ⟨positive, rfl | ⟨small, rfl⟩⟩ := step
      · refine ih (measure 0) ?_ 0 rfl
        subst atD
        simp only [measure]
        split_ifs <;> omega
      · refine ih (measure (x + 1)) ?_ (x + 1) rfl
        subst atD
        simp only [measure]
        split_ifs <;> omega

theorem counter_limit_iff (x y : ℕ) : counter.union x y ↔ 0 < x ∧ (y = 0 ∨ y = x + 1) := by
  constructor
  · rintro ⟨k, positive, zero | ⟨_, increment⟩⟩
    · exact ⟨positive, .inl zero⟩
    · exact ⟨positive, .inr increment⟩
  · rintro ⟨positive, zero | increment⟩
    · exact ⟨0, positive, .inl zero⟩
    · exact ⟨x, positive, .inr ⟨le_rfl, increment⟩⟩

theorem counter_limit_weaklyNormalizing (x : ℕ) : WeaklyNormalizing counter.limit x := by
  have zeroNormal : counter.limit.IsNormalForm (0 : ℕ) := fun ⟨_, step⟩ =>
    Nat.lt_irrefl 0 ((counter_limit_iff 0 _).mp step).1
  rcases Nat.eq_zero_or_pos x with rfl | positive
  · exact weaklyNormalizing_of_isNormalForm zeroNormal
  · exact ⟨(0 : ℕ), .step (show counter.limit.Step x (0 : ℕ) from
      (counter_limit_iff x 0).mpr ⟨positive, .inl rfl⟩) (.refl _), zeroNormal⟩

theorem counter_limit_diverges {x : ℕ} (positive : 0 < x) : Diverges counter.limit x :=
  ⟨fun i => x + i, Nat.add_zero x, fun i => (counter_limit_iff (x + i) (x + (i + 1))).mpr
    ⟨by omega, .inr (by omega)⟩⟩

/-- **A genuinely growing compilation with silent work and visible commitments.** Every stage
terminates on both sides. In the realization the counter at one may terminate and may also run
forever, and so does the compiled state that stands for it. -/
theorem growing_with_silent_work :
    (∀ k x, StronglyNormalizing (counter.diagram.obj k).theory x) ∧
      (∀ k (s : ℕ × Bool), StronglyNormalizing (compiledProgram.diagram.obj k).theory s) ∧
      compiled.Related (counter.cls 1) (compiledProgram.cls (1, false)) ∧
      WeaklyNormalizing (theory counter.diagram) (counter.cls 1) ∧
      Diverges (theory counter.diagram) (counter.cls 1) ∧
      WeaklyNormalizing (theory compiledProgram.diagram) (compiledProgram.cls (1, false)) ∧
      Diverges (theory compiledProgram.diagram) (compiledProgram.cls (1, false)) := by
  have related : compiled.Related (counter.cls 1) (compiledProgram.cls (1, false)) :=
    ⟨0, (1 : ℕ), ((1, false) : ℕ × Bool), rfl, rfl, rfl⟩
  have sourceWeak : WeaklyNormalizing (theory counter.diagram) (counter.cls 1) :=
    (counter.weaklyNormalizing_iff 1).mpr (counter_limit_weaklyNormalizing 1)
  have sourceDiverges : Diverges (theory counter.diagram) (counter.cls 1) :=
    (counter.diverges_iff 1).mpr (counter_limit_diverges Nat.one_pos)
  refine ⟨counter_stage_stronglyNormalizing, fun k s => ?_, related, sourceWeak, sourceDiverges,
    (realization_exact.weak related).mp sourceWeak,
    (realization_exact.diverges_iff related).mp sourceDiverges⟩
  exact stronglyNormalizing_preserved_of_ranked (stage k).toOperationalReadback
    (compatibleRank.ranked k) (show (stage k).related s.1 s from rfl)
    (counter_stage_stronglyNormalizing k s.1)

#print axioms counter_diagram
#print axioms realization_exact
#print axioms counter_stage_stronglyNormalizing
#print axioms growing_with_silent_work

end Mettapedia.GSLT.Termination.GrowingInstance
