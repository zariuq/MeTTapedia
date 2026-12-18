module

public import Mettapedia.GSLT.Termination.Silence
public import Mettapedia.GSLT.Termination.Controls

/-!
# Deferred classification of stage steps

A step of the realized target is classified in the realization: it is the image of a source step
of the realization, or it is silent there. A stage may not see the source step yet. A target step
that is silent at stage `j` can be explained by a source step that arrives at a later stage.

* **A deferred rank** (`DeferredRank`) asks of every stage step from a related pair in a scope of
  realized source classes that, at some later stage, it be a silent step with a lower rank or the
  image of a source step, and that transport not raise the rank.
* **Exact criterion.** A deferred rank in any well-founded preorder stops silence of the realization
  on its scope (`DeferredRank.silence`). Conversely, where silence of the realization stops, its
  ordinal rank read at representatives is a deferred rank (`DeferredRank.ofSilence`). Hence:
  - strong normalization of the realization is preserved exactly when a deferred ordinal rank
    exists on strongly normalizing source classes
    (`stronglyNormalizing_preserved_iff_deferredRank`);
  - with nonempty blocks at every stage, or only after transport (`EventuallyPositive`), the
    realization is termination exact exactly when such a rank exists
    (`terminationExact_iff_deferredRank`);
  - silence of the realization stops everywhere exactly when a deferred ordinal rank exists on all
    classes (`terminatingSilence_iff_deferredRank`), and then every infinite target run of the
    realization is read back (`DeferredRank.infinite_run_read_back`).
* **What the criterion is.** Sufficiency is a test: given ranks at the stages, each stage step is
  classified at some later stage. The converse is completeness of the ranking method: its ranks
  are read off the realization, so it is not a test that can be run at the stages.
* **The scope matters.** On all classes the criterion characterizes silence stopping everywhere,
  which is strictly stronger than exactness: at every stage of `Controls.DriftStages` the
  realization is exact, yet no deferred rank on all classes exists in any well-founded order. The
  exact criterion needs the scope of strongly normalizing realized source classes, a property of
  the realization. Nonempty blocks cannot be dropped either: in `Controls.ErasedStages` a deferred
  rank exists and the realization is not exact.
* **The stagewise criteria are special cases.** `CompatibleSilentRank` is `CompatibleRank` with
  administrative steps replaced by silent ones. A compatible administrative rank and a compatible
  ranked readback are compatible silent ranks (`CompatibleRank.silent`,
  `CompatibleRankedReadback.silent`), and a compatible silent rank is a deferred rank that
  classifies every step at its own stage (`CompatibleSilentRank.deferred`). The converses fail:
  - the identity at every stage of a looping system has no compatible administrative rank, yet it
    has a compatible silent rank and is exact (`Controls.IdentityStages`);
  - when source steps arrive later than the target steps that implement them, no stage admits a
    ranked readback, no compatible silent rank exists and no stage is termination exact, yet a
    deferred rank zero exists and the realization is exact (`Controls.LateSource`).
* **The boundary control has no deferred rank** in any well-founded order
  (`Controls.Boundary.no_deferred_rank`): its realization adds divergence.

The equivalence between terminating administration of the realization and a compatible ordinal
rank (`StagewiseCorrespondence.terminatingAdministration_iff`) characterizes that stronger
condition, not exactness.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Termination.Filtered

open _root_.CategoryTheory
open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.GSLT.IndexedOperational.OperationalColimits
open Relation (TransGen ReflTransGen)

universe u v

variable {J : Type u} [SmallCategory J] {D E : J ⥤ OperationalTheory.{u}}

theorem mapTerm_id (F : J ⥤ OperationalTheory.{u}) (j : J) (x : (F.obj j).theory.Term) :
    (F.map (𝟙 j)).mapTerm x = x := by
  rw [F.map_id]
  rfl

/-- **A deferred ranked classification** on a scope of realized source classes. Every stage step
from a related pair whose source class lies in the scope becomes, at some later stage, a silent
step that lowers the rank, or the image of a source step. Transport does not raise the rank. -/
structure DeferredRank (C : StagewiseCorrespondence D E) (scope : Term D → Prop) (W : Type v)
    [Preorder W] where
  rank : ∀ j, (D.obj j).theory.Term → (E.obj j).theory.Term → W
  classify : ∀ {j : J} {a : (D.obj j).theory.Term} {t t' : (E.obj j).theory.Term},
    scope (inject D j a) → (C.stage j).related a t → (E.obj j).theory.Step t t' →
      (∃ k, ∃ g : j ⟶ k,
          (C.stage k).related ((D.map g).mapTerm a) ((E.map g).mapTerm t') ∧
          rank k ((D.map g).mapTerm a) ((E.map g).mapTerm t') < rank j a t) ∨
      ∃ k, ∃ g : j ⟶ k, ∃ b, (D.obj k).theory.Step ((D.map g).mapTerm a) b ∧
          (C.stage k).related b ((E.map g).mapTerm t')
  transport : ∀ {j k : J} (f : j ⟶ k) {a : (D.obj j).theory.Term} {t : (E.obj j).theory.Term},
    scope (inject D j a) → (C.stage j).related a t →
      rank k ((D.map f).mapTerm a) ((E.map f).mapTerm t) ≤ rank j a t

namespace DeferredRank

variable {C : StagewiseCorrespondence D E} {scope : Term D → Prop}

/-- A deferred rank on a scope is one on every smaller scope. -/
def restrict {W : Type v} [Preorder W] (r : DeferredRank C scope W) {smaller : Term D → Prop}
    (inside : ∀ x, smaller x → scope x) : DeferredRank C smaller W where
  rank := r.rank
  classify := fun inScope => r.classify (inside _ inScope)
  transport := fun {_ _} f {_ _} inScope => r.transport f (inside _ inScope)

variable [IsFilteredOrEmpty J]

/-- **A deferred rank stops silence of the realization on its scope.** The induction runs on the
rank of some representative; a step that is silent in the realization cannot be explained at any
later stage, so the classification lowers the rank. -/
theorem silence {W : Type v} [Preorder W] [WellFoundedLT W] (r : DeferredRank C scope W)
    {x : Term D} {y : Term E} (inScope : scope x) (here : C.Related x y) :
    Acc (fun next state => Silent C.readback x state next) y := by
  have key : ∀ w : W, ∀ (j : J) (a : (D.obj j).theory.Term) (t : (E.obj j).theory.Term),
      (C.stage j).related a t → r.rank j a t = w → inject D j a = x →
        Acc (fun next state => Silent C.readback x state next) (inject E j t) := by
    intro w
    induction w using WellFoundedLT.induction with
    | ind w ih =>
        intro j a t related atRank sameX
        refine Acc.intro _ fun y' silent => ?_
        obtain ⟨k, g, t', stageStep, rfl⟩ := (reduction_from_stage_iff E t y').mp silent.2.1
        have startScope : scope (inject D j a) := by
          rw [sameX]
          exact inScope
        have moved : (C.stage k).related ((D.map g).mapTerm a) ((E.map g).mapTerm t) :=
          C.natural g related
        have movedScope : scope (inject D k ((D.map g).mapTerm a)) := by
          rw [← inject_along D g a]
          exact startScope
        rcases r.classify movedScope moved stageStep with
            ⟨l, h, after, lower⟩ | ⟨l, h, b, sourceStep, after⟩
        · have bound : r.rank l ((D.map h).mapTerm ((D.map g).mapTerm a)) ((E.map h).mapTerm t') <
              w := atRank ▸ lt_of_lt_of_le lower (r.transport g startScope related)
          have sameL : inject D l ((D.map h).mapTerm ((D.map g).mapTerm a)) = x := by
            rw [← inject_along D h, ← inject_along D g, sameX]
          rw [inject_along E h t']
          exact ih _ bound l _ _ after rfl sameL
        · refine (silent.2.2.2 ⟨inject D l b, ?_, ?_⟩).elim
          · rw [← sameX, inject_along D g a, inject_along D h ((D.map g).mapTerm a)]
            exact (inclusion D l).mapStep sourceStep
          · rw [inject_along E h t']
            exact C.related_inject after
  obtain ⟨j, a, t, sameX, rfl, related⟩ := here
  exact key _ j a t related rfl sameX

/-- **No added divergence in the realization** from a deferred rank on strongly normalizing source
classes. -/
theorem stronglyNormalizing_preserved {W : Type v} [Preorder W] [WellFoundedLT W]
    (r : DeferredRank C (StronglyNormalizing (theory D)) W) {x : Term D} {y : Term E}
    (here : C.Related x y) (normalizing : StronglyNormalizing (theory D) x) :
    StronglyNormalizing (theory E) y :=
  stronglyNormalizing_preserved_of_silence C.readback
    (fun related normalizing => r.silence normalizing related) here normalizing

/-- **Silence of the realization stops everywhere** under a deferred rank on all classes. -/
theorem terminatingSilence {W : Type v} [Preorder W] [WellFoundedLT W] (r : DeferredRank C ⊤ W) :
    TerminatingSilence C.readback :=
  fun here => r.silence trivial here

/-- **The given infinite target run of the realization is read back** under a deferred rank on
all classes. -/
theorem infinite_run_read_back {W : Type v} [Preorder W] [WellFoundedLT W]
    (r : DeferredRank C ⊤ W) {x : Term D} (targetRun : ℕ → Term E)
    (start : C.Related x (targetRun 0))
    (steps : ∀ n, (theory E).Step (targetRun n) (targetRun (n + 1))) :
    ∃ (sourceRun : ℕ → Term D) (times : ℕ → ℕ), StrictMono times ∧ sourceRun 0 = x ∧
      (∀ i, (theory D).Step (sourceRun i) (sourceRun (i + 1))) ∧
      ∀ i, C.Related (sourceRun i) (targetRun (times i)) :=
  infinite_run_read_back_of_silence C.readback r.terminatingSilence targetRun start steps

open Classical in
/-- **The rank of silence in the realization, read at representatives, is a deferred rank.** A
stage step that is silent in the realization is silent after transport to a stage where the
endpoints are related; one that is explained in the realization is explained at a later stage. -/
noncomputable def ofSilence (C : StagewiseCorrespondence D E) (scope : Term D → Prop)
    (silence : ∀ {x y}, scope x → C.Related x y →
      Acc (fun next state => Silent C.readback x state next) y) :
    DeferredRank C scope Ordinal.{u} where
  rank j a t := silenceRank C.readback scope silence (inject D j a) (inject E j t)
  classify := by
    intro j a t t' inScope related step
    have start : C.Related (inject D j a) (inject E j t) := C.related_inject related
    have realized : (theory E).Step (inject E j t) (inject E j t') := (inclusion E j).mapStep step
    rcases step_classified (R := C.readback) start realized with
        ⟨x', sourceStep, after⟩ | silent
    · right
      obtain ⟨k, g, b, stageStep, rfl⟩ := (reduction_from_stage_iff D a x').mp sourceStep
      have after' : C.Related (inject D k b) (inject E k ((E.map g).mapTerm t')) := by
        rw [← inject_along E g t']
        exact after
      obtain ⟨n, s, relatedN⟩ := C.related_eventually after'
      refine ⟨n, g ≫ s, (D.map s).mapTerm b, ?_, ?_⟩
      · rw [mapTerm_comp D g s]
        exact (D.map s).mapStep stageStep
      · rw [mapTerm_comp E g s]
        exact relatedN
    · left
      obtain ⟨n, s, relatedN⟩ := C.related_eventually silent.2.2.1
      refine ⟨n, s, relatedN, ?_⟩
      rw [← inject_along D s a, ← inject_along E s t']
      rcases silenceRank_rankedOn C.readback scope silence inScope start realized with
          ⟨_, lower⟩ | visible
      · exact lower
      · exact absurd visible silent.2.2.2
  transport := by
    intro j k f a t _ _
    rw [← inject_along D f a, ← inject_along E f t]

end DeferredRank

namespace StagewiseCorrespondence

variable (C : StagewiseCorrespondence D E) [IsFilteredOrEmpty J]

/-- **Silence of the realization stops on a scope exactly when a deferred ordinal rank exists
there.** -/
theorem silence_iff_deferredRank (scope : Term D → Prop) :
    (∀ {x y}, scope x → C.Related x y →
        Acc (fun next state => Silent C.readback x state next) y) ↔
      Nonempty (DeferredRank C scope Ordinal.{u}) :=
  ⟨fun silence => ⟨DeferredRank.ofSilence C scope silence⟩,
    fun ⟨r⟩ {_ _} inScope here => r.silence inScope here⟩

/-- **Silence of the realization stops everywhere exactly when a deferred ordinal rank exists on
all classes.** -/
theorem terminatingSilence_iff_deferredRank :
    TerminatingSilence C.readback ↔ Nonempty (DeferredRank C ⊤ Ordinal.{u}) :=
  ⟨fun silence => ⟨DeferredRank.ofSilence C ⊤ fun _ here => silence here⟩,
    fun ⟨r⟩ => r.terminatingSilence⟩

/-- **Strong normalization of the realization is preserved exactly when a deferred ordinal rank
exists on strongly normalizing source classes.** -/
theorem stronglyNormalizing_preserved_iff_deferredRank :
    (∀ {x y}, C.Related x y → StronglyNormalizing (theory D) x →
        StronglyNormalizing (theory E) y) ↔
      Nonempty (DeferredRank C (StronglyNormalizing (theory D)) Ordinal.{u}) := by
  constructor
  · intro preserved
    have silence : ∀ {x : Term D} {y : Term E}, C.Related x y → StronglyNormalizing (theory D) x →
        Acc (fun next state => Silent C.readback x state next) y :=
      (stronglyNormalizing_preserved_iff_silence C.readback).mp preserved
    exact ⟨DeferredRank.ofSilence C _ fun normalizing here => silence here normalizing⟩
  · rintro ⟨r⟩ x y here normalizing
    exact r.stronglyNormalizing_preserved here normalizing

/-! ## Nonempty blocks after transport -/

omit [IsFilteredOrEmpty J] in
/-- **Nonempty blocks after transport**: a source step at a stage, from a related pair, is
implemented at some later stage by a nonempty target path ending at a state related to the
transported successor. -/
def EventuallyPositive : Prop :=
  ∀ {j : J} {a b : (D.obj j).theory.Term} {t : (E.obj j).theory.Term},
    (C.stage j).related a t → (D.obj j).theory.Step a b →
      ∃ k, ∃ g : j ⟶ k, ∃ t', TransGen (E.obj k).theory.Step ((E.map g).mapTerm t) t' ∧
        (C.stage k).related ((D.map g).mapTerm b) t'

omit [IsFilteredOrEmpty J] in
theorem eventuallyPositive_of_stages (stagePositive : ∀ j, PositiveImplementation (C.stage j).related) :
    C.EventuallyPositive := by
  intro j a b t here step
  obtain ⟨t', path, after⟩ := stagePositive j here step
  refine ⟨j, 𝟙 j, t', ?_, ?_⟩
  · rw [mapTerm_id E j t]
    exact path
  · rw [mapTerm_id D j b]
    exact after

/-- **Nonempty blocks after transport give nonempty blocks in the realization.** -/
theorem positive_of_eventually (eventually : C.EventuallyPositive) :
    PositiveImplementation (A := theory D) (B := theory E) C.Related := by
  rintro x x' y ⟨j, a, t, rfl, rfl, here⟩ step
  obtain ⟨k, g, b, stageStep, rfl⟩ := (reduction_from_stage_iff D a x').mp step
  obtain ⟨l, h, t', path, after⟩ := eventually (C.natural g here) stageStep
  refine ⟨inject E l t', ?_, ⟨l, (D.map h).mapTerm b, t', (inject_along D h b).symm, rfl, after⟩⟩
  rw [inject_along E (g ≫ h) t, mapTerm_comp E g h]
  exact TransGen.lift (inject E l) (fun _ _ edge => (inclusion E l).mapStep edge) _ _ path

/-- **Termination exactness of the realization from nonempty blocks after transport is exactly a
deferred ordinal rank on strongly normalizing source classes.** From right to left this is a test
on the stages. From left to right it is completeness of the ranking method: the ranks are read off
the realization. The scope, strongly normalizing realized source classes, is a property of the
realization and cannot be widened to all classes (`Controls.DriftStages.no_total_deferred_rank`);
the nonempty blocks cannot be dropped (`Controls.ErasedStages.not_exact`). -/
theorem terminationExact_iff_deferredRank (eventually : C.EventuallyPositive) :
    TerminationExact (A := theory D) (B := theory E) C.Related ↔
      Nonempty (DeferredRank C (StronglyNormalizing (theory D)) Ordinal.{u}) :=
  (terminationExact_iff_stronglyNormalizing_preserved C.correspondence
    (C.positive_of_eventually eventually)).trans C.stronglyNormalizing_preserved_iff_deferredRank

end StagewiseCorrespondence

/-- **Termination exactness of the realization** from nonempty blocks after transport and a
deferred rank, in any well-founded preorder, on strongly normalizing source classes. -/
theorem DeferredRank.terminationExact [IsFilteredOrEmpty J] {C : StagewiseCorrespondence D E}
    {W : Type v} [Preorder W] [WellFoundedLT W]
    (r : DeferredRank C (StronglyNormalizing (theory D)) W) (eventually : C.EventuallyPositive) :
    TerminationExact (A := theory D) (B := theory E) C.Related :=
  (terminationExact_iff_stronglyNormalizing_preserved C.correspondence
    (C.positive_of_eventually eventually)).mpr fun here normalizing =>
      r.stronglyNormalizing_preserved here normalizing

/-! ## The earlier criteria classify at the stage itself -/

/-- A compatible ranked readback is a deferred rank that classifies each step at its own stage. -/
def CompatibleRankedReadback.deferred {C : StagewiseCorrespondence D E} {W : Type v} [Preorder W]
    (r : CompatibleRankedReadback C W) (scope : Term D → Prop) : DeferredRank C scope W where
  rank := r.rank
  classify := by
    intro j a t t' _ related step
    rcases r.ranked j related step with ⟨same, lower⟩ | ⟨b, sourceStep, after⟩
    · refine .inl ⟨j, 𝟙 j, ?_, ?_⟩
      · rw [mapTerm_id D j a, mapTerm_id E j t']
        exact same
      · rw [mapTerm_id D j a, mapTerm_id E j t']
        exact lower
    · refine .inr ⟨j, 𝟙 j, b, ?_, ?_⟩
      · rw [mapTerm_id D j a]
        exact sourceStep
      · rw [mapTerm_id E j t']
        exact after
  transport := fun {_ _} f {_ _} _ related => r.transport f related

/-- **A stagewise silent rank that transport does not increase**: at each stage the rank falls on
every silent step of the stage readback. This is `CompatibleRank` with administrative steps
replaced by silent ones. -/
structure CompatibleSilentRank (C : StagewiseCorrespondence D E) (W : Type v) [Preorder W] where
  rank : ∀ j, (D.obj j).theory.Term → (E.obj j).theory.Term → W
  decreases : ∀ {j : J} {a : (D.obj j).theory.Term} {t t' : (E.obj j).theory.Term},
    Silent (C.stage j).toOperationalReadback a t t' → rank j a t' < rank j a t
  transport : ∀ {j k : J} (f : j ⟶ k) {a : (D.obj j).theory.Term} {t : (E.obj j).theory.Term},
    (C.stage j).related a t → rank k ((D.map f).mapTerm a) ((E.map f).mapTerm t) ≤ rank j a t

/-- A compatible administrative rank falls on silent steps. -/
def CompatibleRank.silent {C : StagewiseCorrespondence D E} {W : Type v} [Preorder W]
    (r : CompatibleRank C W) : CompatibleSilentRank C W where
  rank := r.rank
  decreases := fun silent => r.decreases silent.1 silent.2.1 silent.2.2.1
  transport := fun {_ _} f {_ _} related => r.transport f related

/-- A compatible ranked readback falls on silent steps. -/
def CompatibleRankedReadback.silent {C : StagewiseCorrespondence D E} {W : Type v} [Preorder W]
    (r : CompatibleRankedReadback C W) : CompatibleSilentRank C W where
  rank := r.rank
  decreases := by
    intro j a t t' silent
    rcases r.ranked j silent.1 silent.2.1 with ⟨_, lower⟩ | visible
    · exact lower
    · exact absurd visible silent.2.2.2
  transport := fun {_ _} f {_ _} related => r.transport f related

/-- A compatible silent rank is a deferred rank that classifies each step at its own stage. -/
def CompatibleSilentRank.deferred {C : StagewiseCorrespondence D E} {W : Type v} [Preorder W]
    (r : CompatibleSilentRank C W) (scope : Term D → Prop) : DeferredRank C scope W where
  rank := r.rank
  classify := by
    intro j a t t' _ related step
    rcases step_classified (R := (C.stage j).toOperationalReadback) related step with
        ⟨b, sourceStep, after⟩ | silent
    · refine .inr ⟨j, 𝟙 j, b, ?_, ?_⟩
      · rw [mapTerm_id D j a]
        exact sourceStep
      · rw [mapTerm_id E j t']
        exact after
    · refine .inl ⟨j, 𝟙 j, ?_, ?_⟩
      · rw [mapTerm_id D j a, mapTerm_id E j t']
        exact silent.2.2.1
      · rw [mapTerm_id D j a, mapTerm_id E j t']
        exact r.decreases silent
  transport := fun {_ _} f {_ _} _ related => r.transport f related

/-- A compatible administrative rank is a deferred rank that classifies each step at its own
stage. -/
def CompatibleRank.deferred {C : StagewiseCorrespondence D E} {W : Type v} [Preorder W]
    (r : CompatibleRank C W) (scope : Term D → Prop) : DeferredRank C scope W where
  rank := r.rank
  classify := by
    intro j a t t' _ related step
    rcases (C.stage j).readStep related step with same | ⟨b, sourceStep, after⟩
    · refine .inl ⟨j, 𝟙 j, ?_, ?_⟩
      · rw [mapTerm_id D j a, mapTerm_id E j t']
        exact same
      · rw [mapTerm_id D j a, mapTerm_id E j t']
        exact r.decreases related step same
    · refine .inr ⟨j, 𝟙 j, b, ?_, ?_⟩
      · rw [mapTerm_id D j a]
        exact sourceStep
      · rw [mapTerm_id E j t']
        exact after
  transport := fun {_ _} f {_ _} _ related => r.transport f related

/-- **Under a compatible ranked readback, the given infinite target run of the realization is read
back.** -/
theorem CompatibleRankedReadback.infinite_run_read_back [IsFilteredOrEmpty J]
    {C : StagewiseCorrespondence D E} {W : Type v} [Preorder W] [WellFoundedLT W]
    (r : CompatibleRankedReadback C W) {x : Term D} (targetRun : ℕ → Term E)
    (start : C.Related x (targetRun 0))
    (steps : ∀ n, (theory E).Step (targetRun n) (targetRun (n + 1))) :
    ∃ (sourceRun : ℕ → Term D) (times : ℕ → ℕ), StrictMono times ∧ sourceRun 0 = x ∧
      (∀ i, (theory D).Step (sourceRun i) (sourceRun (i + 1))) ∧
      ∀ i, C.Related (sourceRun i) (targetRun (times i)) :=
  (r.deferred ⊤).infinite_run_read_back targetRun start steps

end Mettapedia.GSLT.Termination.Filtered

/-! ## Controls -/

namespace Mettapedia.GSLT.Termination.Controls

open _root_.CategoryTheory
open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.GSLT.IndexedOperational.OperationalColimits
open Mettapedia.GSLT.Termination.Filtered

/-- **The boundary control has no deferred rank**, with values in any well-founded preorder: the
realization adds divergence at the terminal source. -/
theorem Boundary.no_deferred_rank (W : Type*) [Preorder W] [WellFoundedLT W] :
    IsEmpty (DeferredRank Boundary.correspondence (StronglyNormalizing (theory terminal.diagram)) W) := by
  refine ⟨fun r => ?_⟩
  obtain ⟨-, normalizing, related, diverges, -⟩ := Boundary.realization_adds_divergence
  exact (stronglyNormalizing_iff_not_diverges _).mp
    (r.stronglyNormalizing_preserved related normalizing) diverges

/-! ### The identity at every stage of a looping system -/

namespace IdentityStages

/-- Every state loops, at every stage. -/
def loops : Growing ℕ where
  step _ x y := x = y
  mono := by
    intro _ _ _ _ _ same
    exact same

/-- The identity compilation at every stage. -/
def correspondence : StagewiseCorrespondence loops.diagram loops.diagram where
  stage _ := SilenceControls.identity _
  natural := by
    intro _ _ _ _ _ here
    exact here

theorem related (x : ℕ) : correspondence.Related (loops.cls x) (loops.cls x) :=
  ⟨0, x, x, rfl, rfl, rfl⟩

/-- **No compatible administrative rank exists**, in any well-founded preorder: the loop is an
administrative step of the realization at every state. -/
theorem no_compatible_rank (W : Type*) [Preorder W] [WellFoundedLT W] :
    IsEmpty (CompatibleRank correspondence W) := by
  refine ⟨fun rank => ?_⟩
  have accessible := rank.administration_terminates (related 0)
  exact (not_acc_iff_exists_descending_chain.mpr
    ⟨fun _ => loops.cls 0, rfl,
      fun _ => ⟨related 0, loops.stage_step 0 (show (0 : ℕ) = 0 from rfl), related 0⟩⟩) accessible

/-- **The identity has a compatible silent rank**: it has no silent step at all. -/
def silentRank : CompatibleSilentRank correspondence ℕ where
  rank _ _ _ := 0
  decreases := by
    intro j a t t' silent
    obtain ⟨here, step, _, unexplained⟩ := silent
    change a = t at here
    subst here
    exact absurd ⟨t', step, rfl⟩ unexplained
  transport := by
    intro _ _ _ _ _ _
    exact le_rfl

/-- The constant rank zero is a compatible ranked readback. -/
def ranked : CompatibleRankedReadback correspondence ℕ where
  rank _ _ _ := 0
  ranked _ := SilenceControls.identity_ranked _
  transport := by
    intro _ _ _ _ _ _
    exact le_rfl

/-- **A deferred rank exists and the realization is termination exact.** -/
theorem exact :
    TerminationExact (A := theory loops.diagram) (B := theory loops.diagram)
      correspondence.Related :=
  (ranked.deferred _).terminationExact
    (correspondence.eventuallyPositive_of_stages fun _ => SilenceControls.identity_positive _)

/-- Both sides of the related pair diverge. -/
theorem diverges (x : ℕ) : Diverges (theory loops.diagram) (loops.cls x) :=
  (loops.diverges_iff x).mpr ⟨fun _ => x, rfl, fun _ => ⟨0, rfl⟩⟩

end IdentityStages

/-! ### Source steps that arrive later than their implementations -/

namespace LateSource

/-- At stage `m` the source state `x` loops once `x ≤ m`. -/
def source : Growing ℕ where
  step m x y := x = y ∧ x ≤ m
  mono := by
    intro _ _ le _ _ step
    exact ⟨step.1, step.2.trans le⟩

/-- The target loops at every state at every stage. -/
abbrev target : Growing ℕ := IdentityStages.loops

/-- Stage `m` relates each state to itself and reads every target loop as staying put. -/
def stage (m : ℕ) :
    OperationalCorrespondence (source.diagram.obj m).theory (target.diagram.obj m).theory where
  related a t := a = t
  readStep := by
    intro a t t' here step
    exact .inl (here.trans step)
  forward := by
    intro a b t here step
    obtain ⟨same, -⟩ := step
    subst same
    subst here
    exact ⟨_, (executionPath_nonempty_iff_multiStep _ _ _).mpr (.step rfl (.refl _)), rfl⟩

def correspondence : StagewiseCorrespondence source.diagram target.diagram where
  stage := stage
  natural := by
    intro _ _ _ _ _ here
    exact here

theorem stage_positive (m : ℕ) : PositiveImplementation (stage m).related := by
  intro a b t here step
  obtain ⟨same, -⟩ := step
  subst same
  change a = t at here
  subst here
  exact ⟨_, .single rfl, rfl⟩

/-- At stage `m` the loop at `m + 1` is silent: the source state `m + 1` has no step yet. -/
theorem stage_silent (m : ℕ) :
    Silent (stage m).toOperationalReadback (m + 1 : ℕ) (m + 1 : ℕ) (m + 1 : ℕ) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  rintro ⟨b, ⟨-, small⟩, -⟩
  omega

/-- **No stage admits a ranked readback**, in any preorder. -/
theorem stage_unranked (m : ℕ) {W : Type*} [Preorder W] (rank : ℕ → ℕ → W) :
    ¬ RankedReadback (stage m).toOperationalReadback rank := by
  intro ranked
  rcases ranked (a := (m + 1 : ℕ)) (t := (m + 1 : ℕ)) (t' := (m + 1 : ℕ)) rfl rfl with
      ⟨_, lower⟩ | ⟨b, ⟨-, small⟩, _⟩
  · exact lt_irrefl _ lower
  · omega

/-- Hence no compatible ranked readback exists, in any preorder. -/
theorem no_compatible_ranked (W : Type*) [Preorder W] :
    IsEmpty (CompatibleRankedReadback correspondence W) :=
  ⟨fun r => stage_unranked 0 (r.rank 0) (r.ranked 0)⟩

/-- **No compatible silent rank exists**, in any preorder: the silent loop at stage zero would
lower the rank at a fixed pair. -/
theorem no_compatible_silent_rank (W : Type*) [Preorder W] :
    IsEmpty (CompatibleSilentRank correspondence W) :=
  ⟨fun r => lt_irrefl _ (r.decreases (stage_silent 0))⟩

/-- **No stage is termination exact**: at stage `m` the source state `m + 1` is normal while the
target state `m + 1` loops. -/
theorem stage_not_exact (m : ℕ) : ¬ TerminationExact (stage m).related := by
  intro exactAt
  have normal : StronglyNormalizing (source.diagram.obj m).theory (m + 1 : ℕ) := by
    refine stronglyNormalizing_of_isNormalForm ?_
    rintro ⟨b, -, small⟩
    omega
  have looping := (exactAt.strong (a := (m + 1 : ℕ)) (t := (m + 1 : ℕ)) rfl).mp normal
  have chain : ¬ Acc (fun next state => (target.diagram.obj m).theory.Step state next)
      (m + 1 : ℕ) :=
    not_acc_iff_exists_descending_chain.mpr ⟨fun _ => (m + 1 : ℕ), rfl, fun _ => rfl⟩
  exact chain looping

/-- **A deferred rank zero on all classes**: the target loop at `a` from stage `j` is the image of
the source loop at stage `max j a`. -/
def deferred : DeferredRank correspondence ⊤ ℕ where
  rank _ _ _ := 0
  classify := by
    intro j a t t' _ here step
    change a = t at here
    change t = t' at step
    subst here
    subst step
    refine .inr ⟨max j a, homOfLE (le_max_left j a), a, ?_, rfl⟩
    have arrived : ∀ n : ℕ, n = n ∧ n ≤ max j n := fun n => ⟨rfl, le_max_right j n⟩
    exact arrived a
  transport := by
    intro _ _ _ _ _ _ _
    exact le_rfl

/-- **The realization is termination exact.** -/
theorem exact :
    TerminationExact (A := theory source.diagram) (B := theory target.diagram)
      correspondence.Related :=
  (deferred.restrict fun _ _ => trivial).terminationExact
    (correspondence.eventuallyPositive_of_stages stage_positive)

/-- Related classes exist and diverge on both sides. -/
theorem related_diverges (n : ℕ) :
    correspondence.Related (source.cls n) (target.cls n) ∧
      Diverges (theory source.diagram) (source.cls n) ∧
      Diverges (theory target.diagram) (target.cls n) :=
  ⟨⟨0, n, n, rfl, rfl, rfl⟩,
    (source.diverges_iff n).mpr ⟨fun _ => n, rfl, fun _ => ⟨n, rfl, le_rfl⟩⟩,
    IdentityStages.diverges n⟩

end LateSource

/-! ### Without the scope a deferred rank is not necessary -/

namespace DriftStages

/-- At every stage `false` steps to `true`, and `true` to itself. -/
def source : Growing Bool where
  step _ _ y := y = true
  mono := by
    intro _ _ _ _ _ step
    exact step

/-- At every stage a chain `some 0 → some 1 → ⋯`, an exit from every link to `none`, and a loop
at `none`. -/
def target : Growing (Option ℕ) where
  step _ x y := (∃ i, x = some i ∧ y = some (i + 1)) ∨ y = none
  mono := by
    intro _ _ _ _ _ step
    exact step

/-- The chain stands for `false`, the exit for `true`. -/
def stage (n : ℕ) :
    OperationalCorrespondence (source.diagram.obj n).theory (target.diagram.obj n).theory where
  related b y := (b = false ∧ y ≠ none) ∨ (b = true ∧ y = none)
  readStep := by
    intro a t t' here step
    rcases step with ⟨i, rfl, rfl⟩ | rfl
    · rcases here with ⟨rfl, _⟩ | ⟨_, impossible⟩
      · exact .inl (.inl ⟨rfl, Option.some_ne_none (i + 1)⟩)
      · exact absurd impossible (Option.some_ne_none i)
    · exact .inr ⟨true, rfl, .inr ⟨rfl, rfl⟩⟩
  forward := by
    intro a b t _ step
    have arrived : b = true := step
    subst arrived
    exact ⟨none, (executionPath_nonempty_iff_multiStep _ _ _).mpr
      (.step (show (target.diagram.obj n).theory.Step t none from .inr rfl) (.refl _)),
      .inr ⟨rfl, rfl⟩⟩

def correspondence : StagewiseCorrespondence source.diagram target.diagram where
  stage := stage
  natural := by
    intro _ _ _ _ _ here
    exact here

theorem stage_positive (n : ℕ) : PositiveImplementation (stage n).related := by
  intro a b t _ step
  have arrived : b = true := step
  subst arrived
  exact ⟨none, .single (show (target.diagram.obj n).theory.Step t none from .inr rfl),
    .inr ⟨rfl, rfl⟩⟩

theorem source_not_stronglyNormalizing (x : Bool) :
    ¬ StronglyNormalizing (theory source.diagram) (source.cls x) := by
  intro normalizing
  have limit := (source.stronglyNormalizing_iff x).mp normalizing
  have stuck : ¬ StronglyNormalizing source.limit true :=
    not_acc_iff_exists_descending_chain.mpr ⟨fun _ => true, rfl, fun _ => ⟨0, rfl⟩⟩
  exact stuck (limit.inv (show source.limit.Step x true from ⟨0, rfl⟩))

/-- **The realization is termination exact**: no source class is strongly normalizing. -/
theorem exact :
    TerminationExact (A := theory source.diagram) (B := theory target.diagram)
      correspondence.Related :=
  (terminationExact_iff_stronglyNormalizing_preserved correspondence.correspondence
    (correspondence.positive stage_positive)).mpr fun {x _} _ normalizing => by
      obtain ⟨b, rfl⟩ := source.cls_surjective x
      exact absurd normalizing (source_not_stronglyNormalizing b)

theorem related (n : ℕ) : correspondence.Related (source.cls false) (target.cls (some n)) :=
  ⟨0, false, some n, rfl, rfl, .inl ⟨rfl, Option.some_ne_none n⟩⟩

/-- Each link of the chain is silent in the realization. -/
theorem link (n : ℕ) :
    Silent correspondence.readback (source.cls false) (target.cls (some n))
      (target.cls (some (n + 1))) := by
  refine ⟨related n, target.stage_step 0 (.inl ⟨n, rfl, rfl⟩), related (n + 1), ?_⟩
  rintro ⟨x', step, there⟩
  obtain ⟨y, ⟨k, arrived⟩, rfl⟩ := (source.step_iff false x').mp step
  change y = true at arrived
  subst arrived
  obtain ⟨j, a, t, sameA, sameT, here⟩ := there
  have isTrue : a = true := source.cls_injective ((source.inject_eq j a).symm.trans sameA)
  have isLink : t = some (n + 1) := target.cls_injective ((target.inject_eq j t).symm.trans sameT)
  subst isTrue
  subst isLink
  rcases here with ⟨impossible, _⟩ | ⟨_, impossible⟩
  · exact Bool.noConfusion impossible
  · exact Option.some_ne_none (n + 1) impossible

/-- **No deferred rank on all classes exists**, in any well-founded preorder. -/
theorem no_total_deferred_rank (W : Type*) [Preorder W] [WellFoundedLT W] :
    IsEmpty (DeferredRank correspondence ⊤ W) :=
  ⟨fun r => (not_acc_iff_exists_descending_chain.mpr
    ⟨fun n => target.cls (some n), rfl, fun n => link n⟩) (r.terminatingSilence (related 0))⟩

end DriftStages

/-! ### Without nonempty blocks a deferred rank is not sufficient -/

namespace ErasedStages

/-- The source loops at every stage. -/
def source : Growing Unit where
  step _ x y := x = y
  mono := by
    intro _ _ _ _ _ step
    exact step

/-- The target has no step at any stage. -/
def target : Growing Unit where
  step _ _ _ := False
  mono := by
    intro _ _ _ _ _ impossible
    exact impossible

/-- Every source step is implemented by the empty path. -/
def stage (n : ℕ) :
    OperationalCorrespondence (source.diagram.obj n).theory (target.diagram.obj n).theory where
  related a t := a = t
  readStep := fun _ impossible => False.elim impossible
  forward := fun {_ _ t} _ _ => ⟨t, (executionPath_nonempty_iff_multiStep _ _ _).mpr (.refl _),
    rfl⟩

def correspondence : StagewiseCorrespondence source.diagram target.diagram where
  stage := stage
  natural := by
    intro _ _ _ _ _ here
    exact here

/-- A deferred rank zero exists: the target has no step to classify. -/
def deferred : DeferredRank correspondence ⊤ ℕ where
  rank _ _ _ := 0
  classify := by
    intro _ _ _ _ _ _ impossible
    exact False.elim impossible
  transport := by
    intro _ _ _ _ _ _ _
    exact le_rfl

/-- **The realization is not termination exact**: the source loops, the target is normal. -/
theorem not_exact :
    ¬ TerminationExact (A := theory source.diagram) (B := theory target.diagram)
      correspondence.Related := by
  intro exactAt
  have related : correspondence.Related (source.cls ()) (target.cls ()) := ⟨0, (), (), rfl, rfl, rfl⟩
  have targetNormal : StronglyNormalizing (theory target.diagram) (target.cls ()) :=
    (target.stronglyNormalizing_iff ()).mpr
      (stronglyNormalizing_of_isNormalForm fun ⟨_, _, impossible⟩ => impossible)
  have sourceLoops : ¬ StronglyNormalizing source.limit () :=
    not_acc_iff_exists_descending_chain.mpr ⟨fun _ => (), rfl, fun _ => ⟨0, rfl⟩⟩
  exact sourceLoops ((source.stronglyNormalizing_iff ()).mp ((exactAt.strong related).mpr targetNormal))

end ErasedStages

end Mettapedia.GSLT.Termination.Controls

#print axioms Mettapedia.GSLT.Termination.Filtered.DeferredRank.silence
#print axioms Mettapedia.GSLT.Termination.Filtered.DeferredRank.ofSilence
#print axioms Mettapedia.GSLT.Termination.Filtered.DeferredRank.infinite_run_read_back
#print axioms Mettapedia.GSLT.Termination.Filtered.StagewiseCorrespondence.silence_iff_deferredRank
#print axioms Mettapedia.GSLT.Termination.Filtered.StagewiseCorrespondence.terminatingSilence_iff_deferredRank
#print axioms Mettapedia.GSLT.Termination.Filtered.StagewiseCorrespondence.stronglyNormalizing_preserved_iff_deferredRank
#print axioms Mettapedia.GSLT.Termination.Filtered.StagewiseCorrespondence.positive_of_eventually
#print axioms Mettapedia.GSLT.Termination.Filtered.StagewiseCorrespondence.terminationExact_iff_deferredRank
#print axioms Mettapedia.GSLT.Termination.Filtered.DeferredRank.terminationExact
#print axioms Mettapedia.GSLT.Termination.Filtered.CompatibleRankedReadback.deferred
#print axioms Mettapedia.GSLT.Termination.Filtered.CompatibleRank.deferred
#print axioms Mettapedia.GSLT.Termination.Filtered.CompatibleRank.silent
#print axioms Mettapedia.GSLT.Termination.Filtered.CompatibleRankedReadback.silent
#print axioms Mettapedia.GSLT.Termination.Filtered.CompatibleSilentRank.deferred
#print axioms Mettapedia.GSLT.Termination.Controls.IdentityStages.silentRank
#print axioms Mettapedia.GSLT.Termination.Controls.LateSource.no_compatible_silent_rank
#print axioms Mettapedia.GSLT.Termination.Controls.Boundary.no_deferred_rank
#print axioms Mettapedia.GSLT.Termination.Controls.IdentityStages.no_compatible_rank
#print axioms Mettapedia.GSLT.Termination.Controls.IdentityStages.exact
#print axioms Mettapedia.GSLT.Termination.Controls.LateSource.stage_silent
#print axioms Mettapedia.GSLT.Termination.Controls.LateSource.stage_unranked
#print axioms Mettapedia.GSLT.Termination.Controls.LateSource.no_compatible_ranked
#print axioms Mettapedia.GSLT.Termination.Controls.LateSource.stage_not_exact
#print axioms Mettapedia.GSLT.Termination.Controls.LateSource.exact
#print axioms Mettapedia.GSLT.Termination.Controls.LateSource.related_diverges
#print axioms Mettapedia.GSLT.Termination.Controls.DriftStages.exact
#print axioms Mettapedia.GSLT.Termination.Controls.DriftStages.no_total_deferred_rank
#print axioms Mettapedia.GSLT.Termination.Controls.ErasedStages.not_exact
#print axioms Mettapedia.GSLT.Termination.Filtered.CompatibleRankedReadback.infinite_run_read_back
