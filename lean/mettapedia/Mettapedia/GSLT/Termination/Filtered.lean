module

public import Mettapedia.GSLT.Termination.Transfer
public import Mettapedia.GSLT.Core.OperationalColimitStageFactorization
public import Mathlib.SetTheory.Ordinal.Rank

/-!
# Termination of compiled filtered growth

A filtered diagram of source theories and one of target theories carry, stage by stage, an
operational correspondence. The relation is natural: transport along a stage map keeps related
states related (`StagewiseCorrespondence`). The realizations are the constructed filtered colimits
(`OperationalColimits.theory`).

* **The induced correspondence.** Two classes are related when some stage relates representatives
  of both. This is an operational correspondence between the realizations (`correspondence`),
  with no further condition. A relation at one pair of representatives holds, after transport,
  at every other pair (`related_eventually`).
* **Nonempty blocks survive** (`positive`). Strong normalization is then reflected and every
  infinite source execution, moving through stages, is realized.
* **Administration may diverge in the limit even when it stops at every stage.** A rank that
  decreases on administrative steps at every stage and does not increase along transport keeps
  administration terminating in the realization (`administration_terminates`). The values may lie
  in any preorder with well-founded strict order. For a linear order, the minimum over the
  representatives of a pair is a rank of the realization (`minRank_lt`). Natural numbers suffice
  for this direction.
* **Ordinal ranks characterize terminating administration of the realization**
  (`terminatingAdministration_iff`): when administration in the realization terminates, the
  ordinal rank of the realization, read at representatives, is a stagewise rank that transport
  leaves unchanged. This is completeness of the ranking method relative to that condition, not a
  test run at the stages, and the condition is stronger than exactness: the identity at every
  stage of a looping language is exact and has no compatible rank (`Controls.IdentityStages`).
  The exact criterion is the deferred classification of `Deferred.lean`. Natural-number ranks are
  not necessary (`Controls.Branching`).
* **A rank that may also read a step as visible** (`CompatibleRankedReadback`, the form of
  `WeakCorrespondence`) also gives no added divergence and finite evaluation at source normal
  forms of the realization (`CompatibleRankedReadback.stronglyNormalizing_preserved`,
  `CompatibleRankedReadback.terminal_reached`, `CompatibleRankedReadback.terminationExact`). It
  classifies each step at its own stage; when source steps arrive later than the target steps
  that implement them, no stage admits one (`Controls.LateSource`).

Each conclusion concerns the realized systems. Stagewise termination is not inherited by the
realization (`Controls.Chain`), and a normal form at one stage can gain a step at a later one
(`Controls.Extension`).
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

variable {J : Type u} [SmallCategory J]

/-- Transport along a composite route is transport along each route in turn. -/
theorem mapTerm_comp (F : J ⥤ OperationalTheory.{u}) {i j k : J} (f : i ⟶ j) (g : j ⟶ k)
    (x : (F.obj i).theory.Term) :
    (F.map (f ≫ g)).mapTerm x = (F.map g).mapTerm ((F.map f).mapTerm x) := by
  rw [F.map_comp]
  rfl

/-- **Stagewise compilation correspondences**, natural in the stage: transport along a stage map
keeps related states related. -/
structure StagewiseCorrespondence (D E : J ⥤ OperationalTheory.{u}) where
  stage : ∀ j, OperationalCorrespondence (D.obj j).theory (E.obj j).theory
  natural : ∀ {j k : J} (f : j ⟶ k) {a : (D.obj j).theory.Term} {t : (E.obj j).theory.Term},
    (stage j).related a t → (stage k).related ((D.map f).mapTerm a) ((E.map f).mapTerm t)

variable {D E : J ⥤ OperationalTheory.{u}}

namespace StagewiseCorrespondence

variable (C : StagewiseCorrespondence D E)

/-- **Related in the realization**: some stage relates representatives of both classes. -/
def Related (x : Term D) (y : Term E) : Prop :=
  ∃ j a t, inject D j a = x ∧ inject E j t = y ∧ (C.stage j).related a t

theorem related_inject {j : J} {a : (D.obj j).theory.Term} {t : (E.obj j).theory.Term}
    (here : (C.stage j).related a t) : C.Related (inject D j a) (inject E j t) :=
  ⟨j, a, t, rfl, rfl, here⟩

variable [IsFilteredOrEmpty J]

/-- **Representative stability**: if classes are related through some representatives, the
representatives at any stage become related after transport to a later stage. -/
theorem related_eventually {k : J} {a : (D.obj k).theory.Term} {t : (E.obj k).theory.Term}
    (related : C.Related (inject D k a) (inject E k t)) :
    ∃ n, ∃ s : k ⟶ n, (C.stage n).related ((D.map s).mapTerm a) ((E.map s).mapTerm t) := by
  obtain ⟨m, a', t', sameA, sameT, here⟩ := related
  obtain ⟨n₁, v, u, equalA⟩ := (inject_eq_iff_eventually_equal D a' a).mp sameA
  obtain ⟨n₂, v', u', equalT⟩ := (inject_eq_iff_eventually_equal E t' t).mp sameT
  obtain ⟨n₃, p₁, p₂, -⟩ := IsFilteredOrEmpty.cocone_objs n₁ n₂
  obtain ⟨n₄, e, fromK⟩ := IsFilteredOrEmpty.cocone_maps (u ≫ p₁) (u' ≫ p₂)
  obtain ⟨n₅, e', fromM⟩ := IsFilteredOrEmpty.cocone_maps (v ≫ p₁ ≫ e) (v' ≫ p₂ ≫ e)
  have routeM : v ≫ p₁ ≫ e ≫ e' = v' ≫ p₂ ≫ e ≫ e' := by
    simpa only [Category.assoc] using fromM
  have routeK : u ≫ p₁ ≫ e ≫ e' = u' ≫ p₂ ≫ e ≫ e' := by
    have := congrArg (fun route => route ≫ e') fromK
    simpa only [Category.assoc] using this
  have transported := C.natural (v ≫ p₁ ≫ e ≫ e') here
  have onSource : (D.map (v ≫ p₁ ≫ e ≫ e')).mapTerm a' = (D.map (u ≫ p₁ ≫ e ≫ e')).mapTerm a := by
    rw [mapTerm_comp D v, equalA, ← mapTerm_comp D u]
  have onTarget : (E.map (v ≫ p₁ ≫ e ≫ e')).mapTerm t' = (E.map (u ≫ p₁ ≫ e ≫ e')).mapTerm t := by
    rw [routeM, routeK, mapTerm_comp E v', equalT, ← mapTerm_comp E u']
  rw [onSource, onTarget] at transported
  exact ⟨n₅, u ≫ p₁ ≫ e ≫ e', transported⟩

/-- **The induced readback**: a step of the realized target, read at a later stage, is
administrative there or a source step there. -/
def readback : OperationalReadback (theory D) (theory E) where
  related := C.Related
  readStep := by
    rintro x y y' ⟨j, a, t, rfl, rfl, here⟩ step
    obtain ⟨k, g, t', stageStep, rfl⟩ := (reduction_from_stage_iff E t y').mp step
    rcases (C.stage k).readStep (C.natural g here) stageStep with same | ⟨b, sourceStep, after⟩
    · exact .inl ⟨k, (D.map g).mapTerm a, t', (inject_along D g a).symm, rfl, same⟩
    · refine .inr ⟨inject D k b, ?_, ⟨k, b, t', rfl, rfl, after⟩⟩
      rw [inject_along D g a]
      exact (inclusion D k).mapStep sourceStep

/-- **The induced correspondence on the realized systems.** Naturality is the only condition. -/
def correspondence : OperationalCorrespondence (theory D) (theory E) where
  toOperationalReadback := C.readback
  forward := by
    rintro x x' y ⟨j, a, t, rfl, rfl, here⟩ step
    obtain ⟨k, g, b, stageStep, rfl⟩ := (reduction_from_stage_iff D a x').mp step
    obtain ⟨final, ⟨path⟩, after⟩ := (C.stage k).forward (C.natural g here) stageStep
    refine ⟨inject E k final, ?_, ⟨k, b, final, rfl, rfl, after⟩⟩
    have carried : (theory E).MultiStep (inject E k ((E.map g).mapTerm t)) (inject E k final) :=
      carryPath (inclusion E k) (executionPathToMultiStep path)
    rw [← inject_along E g t] at carried
    exact (executionPath_nonempty_iff_multiStep _ _ _).mpr carried

@[simp] theorem correspondence_related : C.correspondence.related = C.Related := rfl

/-- **Nonempty blocks survive in the realization.** -/
theorem positive (stagePositive : ∀ j, PositiveImplementation (C.stage j).related) :
    PositiveImplementation (A := theory D) (B := theory E) C.Related := by
  rintro x x' y ⟨j, a, t, rfl, rfl, here⟩ step
  obtain ⟨k, g, b, stageStep, rfl⟩ := (reduction_from_stage_iff D a x').mp step
  obtain ⟨final, path, after⟩ := stagePositive k (C.natural g here) stageStep
  refine ⟨inject E k final, ?_, ⟨k, b, final, rfl, rfl, after⟩⟩
  rw [inject_along E g t]
  exact TransGen.lift (inject E k) (fun _ _ edge => (inclusion E k).mapStep edge) _ _ path

/-- With nonempty blocks, strong normalization of the realized target reflects to the source, and
every infinite source execution of the realization is realized by one in the target. -/
theorem stronglyNormalizing_reflected
    (stagePositive : ∀ j, PositiveImplementation (C.stage j).related)
    {x : Term D} {y : Term E} (here : C.Related x y)
    (normalizing : StronglyNormalizing (theory E) y) : StronglyNormalizing (theory D) x :=
  Termination.stronglyNormalizing_reflected
    (PositiveImplementation.measured (C.positive stagePositive) (fun _ => (0 : ℕ))) here normalizing

end StagewiseCorrespondence

/-! ## Ranks compatible with transport -/

/-- **A stagewise administrative rank that transport does not increase.** At each stage the rank
falls on every administrative step; along a stage map it does not grow. -/
structure CompatibleRank (C : StagewiseCorrespondence D E) (W : Type v) [Preorder W] where
  rank : ∀ j, (D.obj j).theory.Term → (E.obj j).theory.Term → W
  decreases : ∀ {j : J} {a : (D.obj j).theory.Term} {t t' : (E.obj j).theory.Term},
    (C.stage j).related a t → (E.obj j).theory.Step t t' → (C.stage j).related a t' →
      rank j a t' < rank j a t
  transport : ∀ {j k : J} (f : j ⟶ k) {a : (D.obj j).theory.Term} {t : (E.obj j).theory.Term},
    (C.stage j).related a t → rank k ((D.map f).mapTerm a) ((E.map f).mapTerm t) ≤ rank j a t

namespace CompatibleRank

variable {C : StagewiseCorrespondence D E} [IsFilteredOrEmpty J]

/-- An administrative step of the realization is an administrative step at some stage, from
transported representatives of a given related pair. -/
theorem administrative_at_stage {j : J} {a : (D.obj j).theory.Term} {t : (E.obj j).theory.Term}
    (here : (C.stage j).related a t) {y' : Term E}
    (step : (theory E).Step (inject E j t) y') (there : C.Related (inject D j a) y') :
    ∃ n, ∃ r : j ⟶ n, ∃ t' : (E.obj n).theory.Term, inject E n t' = y' ∧
      (C.stage n).related ((D.map r).mapTerm a) ((E.map r).mapTerm t) ∧
      (E.obj n).theory.Step ((E.map r).mapTerm t) t' ∧
      (C.stage n).related ((D.map r).mapTerm a) t' := by
  obtain ⟨k, g, t', stageStep, rfl⟩ := (reduction_from_stage_iff E t y').mp step
  rw [inject_along D g a] at there
  obtain ⟨n, s, related⟩ := C.related_eventually there
  refine ⟨n, g ≫ s, (E.map s).mapTerm t', (inject_along E s t').symm, ?_, ?_, ?_⟩
  · exact C.natural (g ≫ s) here
  · rw [mapTerm_comp E g s]
    exact (E.map s).mapStep stageStep
  · rw [mapTerm_comp D g s]
    exact related

/-- **Administration of the realization terminates** when a compatible rank with well-founded
strict order exists. The induction runs on the rank of some representative; no single stage
bounds the administrative runs of the realization. -/
theorem administration_terminates {W : Type v} [Preorder W] [WellFoundedLT W]
    (r : CompatibleRank C W) : TerminatingAdministration C.readback := by
  rintro x y ⟨j, a, t, rfl, rfl, here⟩
  have key : ∀ w : W, ∀ (j : J) (a : (D.obj j).theory.Term) (t : (E.obj j).theory.Term),
      (C.stage j).related a t → r.rank j a t = w → ∀ (x : Term D), inject D j a = x →
        Acc (fun next state => Administrative C.readback x state next) (inject E j t) := by
    intro w
    induction w using WellFoundedLT.induction with
    | ind w ih =>
        intro j a t here atRank x sameX
        subst sameX
        refine Acc.intro _ fun y' administrative => ?_
        obtain ⟨n, route, t', rfl, startRelated, stageStep, endRelated⟩ :=
          administrative_at_stage here administrative.2.1 administrative.2.2
        have lower : r.rank n ((D.map route).mapTerm a) t' < w :=
          lt_of_lt_of_le (r.decreases startRelated stageStep endRelated)
            (atRank ▸ r.transport route here)
        exact ih _ lower n _ t' endRelated rfl _ (inject_along D route a).symm
  exact key _ j a t here rfl _ rfl

/-! ### The minimum over representatives -/

section Minimum

variable {W : Type v} [LinearOrder W] [WellFoundedLT W] (r : CompatibleRank C W)

/-- The ranks of all representatives of a related pair. -/
def representativeRanks (x : Term D) (y : Term E) : Set W :=
  {w | ∃ j a t, inject D j a = x ∧ inject E j t = y ∧ (C.stage j).related a t ∧ r.rank j a t = w}

omit [IsFilteredOrEmpty J] [WellFoundedLT W] in
theorem representativeRanks_nonempty {x : Term D} {y : Term E} (here : C.Related x y) :
    (representativeRanks r x y).Nonempty := by
  obtain ⟨j, a, t, sameX, sameY, related⟩ := here
  exact ⟨r.rank j a t, j, a, t, sameX, sameY, related, rfl⟩

/-- **The minimum over representatives**, defined on related pairs. It depends only on the
classes. -/
noncomputable def minRank {x : Term D} {y : Term E} (here : C.Related x y) : W :=
  (wellFounded_lt (α := W)).min (representativeRanks r x y) (representativeRanks_nonempty r here)

omit [IsFilteredOrEmpty J] in
theorem minRank_le {x : Term D} {y : Term E} (here : C.Related x y) {j : J}
    {a : (D.obj j).theory.Term} {t : (E.obj j).theory.Term} (sameX : inject D j a = x)
    (sameY : inject E j t = y) (related : (C.stage j).related a t) :
    minRank r here ≤ r.rank j a t :=
  not_lt.mp ((wellFounded_lt (α := W)).not_lt_min (representativeRanks r x y)
    (show r.rank j a t ∈ representativeRanks r x y from ⟨j, a, t, sameX, sameY, related, rfl⟩))

omit [IsFilteredOrEmpty J] in
theorem minRank_mem {x : Term D} {y : Term E} (here : C.Related x y) :
    minRank r here ∈ representativeRanks r x y :=
  (wellFounded_lt (α := W)).min_mem _ _

/-- **The minimum over representatives is a strict rank of the realization**: it falls on every
administrative step of the realization. Monotonicity along transport is what makes the minimum
fall; the boundary control in `Controls` shows the minimum failing without it. -/
theorem minRank_lt {x : Term D} {y y' : Term E} (here : C.Related x y) (there : C.Related x y')
    (step : (theory E).Step y y') : minRank r there < minRank r here := by
  obtain ⟨j, a, t, rfl, rfl, related, atMin⟩ := minRank_mem r here
  obtain ⟨n, route, t', rfl, startRelated, stageStep, endRelated⟩ :=
    administrative_at_stage related step there
  calc minRank r there ≤ r.rank n ((D.map route).mapTerm a) t' :=
        minRank_le r there (inject_along D route a).symm rfl endRelated
    _ < r.rank n ((D.map route).mapTerm a) ((E.map route).mapTerm t) :=
        r.decreases startRelated stageStep endRelated
    _ ≤ r.rank j a t := r.transport route related
    _ = minRank r here := atMin

end Minimum

end CompatibleRank

/-! ## Necessity of ordinal ranks -/

namespace StagewiseCorrespondence

variable (C : StagewiseCorrespondence D E) [IsFilteredOrEmpty J]

open Classical in
/-- The ordinal rank of administration in the realization, at a related pair. -/
noncomputable def realizedRank (terminating : TerminatingAdministration C.readback)
    (x : Term D) (y : Term E) : Ordinal.{u} :=
  if here : C.Related x y then (terminating here).rank else 0

/-- **The realization's rank, read at representatives, is a compatible rank**: it falls on
stage administrative steps and is unchanged by transport. -/
noncomputable def rankOfTerminating (terminating : TerminatingAdministration C.readback) :
    CompatibleRank C Ordinal.{u} where
  rank j a t := C.realizedRank terminating (inject D j a) (inject E j t)
  decreases := by
    intro j a t t' here step there
    have start : C.Related (inject D j a) (inject E j t) := C.related_inject here
    have finish : C.Related (inject D j a) (inject E j t') := C.related_inject there
    have administrative :
        Administrative C.readback (inject D j a) (inject E j t) (inject E j t') :=
      ⟨start, (inclusion E j).mapStep step, finish⟩
    unfold realizedRank
    rw [dite_eq_left finish, dite_eq_left start]
    exact Acc.rank_lt_of_rel (terminating start) administrative
  transport := by
    intro j k f a t _
    rw [← inject_along D f a, ← inject_along E f t]

/-- **Terminating administration in the realization is equivalent to a compatible ordinal rank.**
Sufficiency holds for every well-founded preorder (`CompatibleRank.administration_terminates`);
ordinals are what necessity needs. Terminating administration is stronger than exactness; the
exact criterion is `StagewiseCorrespondence.terminationExact_iff_deferredRank`. -/
theorem terminatingAdministration_iff :
    TerminatingAdministration C.readback ↔ Nonempty (CompatibleRank C Ordinal.{u}) :=
  ⟨fun terminating => ⟨C.rankOfTerminating terminating⟩,
    fun ⟨rank⟩ => rank.administration_terminates⟩

/-- **Termination exactness of the realization** from nonempty blocks at every stage and a
compatible rank. -/
theorem terminationExact {W : Type v} [Preorder W] [WellFoundedLT W]
    (stagePositive : ∀ j, PositiveImplementation (C.stage j).related)
    (rank : CompatibleRank C W) : TerminationExact (A := theory D) (B := theory E) C.Related :=
  terminationExact_of_administration C.correspondence (C.positive stagePositive)
    rank.administration_terminates

end StagewiseCorrespondence

/-! ## Ranks that may read a step as visible -/

/-- **Stagewise ranked readbacks, compatible with transport.** Each stage step from a related
state stays related with a lower rank or is read back as a source step; transport does not raise
the rank. A `WeakCorrespondence` potential has this form. -/
structure CompatibleRankedReadback (C : StagewiseCorrespondence D E) (W : Type v) [Preorder W] where
  rank : ∀ j, (D.obj j).theory.Term → (E.obj j).theory.Term → W
  ranked : ∀ j, RankedReadback (C.stage j).toOperationalReadback (rank j)
  transport : ∀ {j k : J} (f : j ⟶ k) {a : (D.obj j).theory.Term} {t : (E.obj j).theory.Term},
    (C.stage j).related a t → rank k ((D.map f).mapTerm a) ((E.map f).mapTerm t) ≤ rank j a t

namespace CompatibleRankedReadback

variable {C : StagewiseCorrespondence D E} [IsFilteredOrEmpty J]
  {W : Type v} [Preorder W] [WellFoundedLT W] (r : CompatibleRankedReadback C W)

omit [WellFoundedLT W] in
/-- A step of the realized target from a representative is, at a later stage, a lower-ranked
administrative step from the transported representative, or a source step of the realization. -/
theorem step_cases {j : J} {a : (D.obj j).theory.Term} {t : (E.obj j).theory.Term}
    (here : (C.stage j).related a t) {y' : Term E} (step : (theory E).Step (inject E j t) y') :
    (∃ k, ∃ g : j ⟶ k, ∃ t' : (E.obj k).theory.Term, inject E k t' = y' ∧
        (C.stage k).related ((D.map g).mapTerm a) t' ∧
        r.rank k ((D.map g).mapTerm a) t' < r.rank j a t) ∨
      ∃ x', (theory D).Step (inject D j a) x' ∧ C.Related x' y' := by
  obtain ⟨k, g, t', stageStep, rfl⟩ := (reduction_from_stage_iff E t y').mp step
  rcases r.ranked k (C.natural g here) stageStep with ⟨same, lower⟩ | ⟨b, sourceStep, after⟩
  · exact .inl ⟨k, g, t', rfl, same, lt_of_lt_of_le lower (r.transport g here)⟩
  · refine .inr ⟨inject D k b, ?_, C.related_inject after⟩
    rw [inject_along D g a]
    exact (inclusion D k).mapStep sourceStep

include r in
/-- **No added divergence in the realization** from compatible ranked readbacks. -/
theorem stronglyNormalizing_preserved {x : Term D} {y : Term E} (here : C.Related x y)
    (normalizing : StronglyNormalizing (theory D) x) : StronglyNormalizing (theory E) y := by
  induction normalizing generalizing y with
  | intro x _ outer =>
      have key : ∀ w : W, ∀ (j : J) (a : (D.obj j).theory.Term) (t : (E.obj j).theory.Term),
          (C.stage j).related a t → r.rank j a t = w → inject D j a = x →
            StronglyNormalizing (theory E) (inject E j t) := by
        intro w
        induction w using WellFoundedLT.induction with
        | ind w ih =>
            intro j a t related atRank sameX
            refine Acc.intro _ fun y' step => ?_
            rcases r.step_cases related step with
                ⟨k, g, t', rfl, after, lower⟩ | ⟨x', sourceStep, after⟩
            · exact ih _ (atRank ▸ lower) k _ t' after rfl
                ((inject_along D g a).symm.trans sameX)
            · exact outer x' (sameX ▸ sourceStep) after
      obtain ⟨j, a, t, sameX, rfl, related⟩ := here
      exact key _ j a t related rfl sameX

include r in
/-- **Finite evaluation at normal forms of the realization**: a target state related to a source
normal form of the realization reaches a target normal form related to it. -/
theorem terminal_reached {n : Term D} (normal : (theory D).IsNormalForm n) {y : Term E}
    (here : C.Related n y) :
    ∃ final, (theory E).MultiStep y final ∧ (theory E).IsNormalForm final ∧ C.Related n final := by
  have key : ∀ w : W, ∀ (j : J) (a : (D.obj j).theory.Term) (t : (E.obj j).theory.Term),
      (C.stage j).related a t → r.rank j a t = w → inject D j a = n →
        ∃ final, (theory E).MultiStep (inject E j t) final ∧ (theory E).IsNormalForm final ∧
          C.Related n final := by
    intro w
    induction w using WellFoundedLT.induction with
    | ind w ih =>
        intro j a t related atRank sameN
        by_cases stopped : (theory E).IsNormalForm (inject E j t)
        · exact ⟨_, .refl _, stopped, sameN ▸ C.related_inject related⟩
        · obtain ⟨y', step⟩ := not_not.mp stopped
          rcases r.step_cases related step with
              ⟨k, g, t', rfl, after, lower⟩ | ⟨x', sourceStep, _⟩
          · obtain ⟨final, path, finished, result⟩ := ih _ (atRank ▸ lower) k _ t' after rfl
              ((inject_along D g a).symm.trans sameN)
            exact ⟨final, .step step path, finished, result⟩
          · exact False.elim (normal ⟨x', sameN ▸ sourceStep⟩)
  obtain ⟨j, a, t, sameN, rfl, related⟩ := here
  exact key _ j a t related rfl sameN

include r in
/-- **Termination exactness of the realization** from nonempty blocks at every stage and
compatible ranked readbacks. -/
theorem terminationExact (stagePositive : ∀ j, PositiveImplementation (C.stage j).related) :
    TerminationExact (A := theory D) (B := theory E) C.Related where
  weak := by
    intro x y here
    constructor
    · rintro ⟨n, path, normal⟩
      obtain ⟨y', targetPath, there⟩ := C.correspondence.liftMultiStep here path
      obtain ⟨final, rest, finished, _⟩ := r.terminal_reached normal there
      exact ⟨final, multiStepAppend targetPath rest, finished⟩
    · rintro ⟨final, path, finished⟩
      obtain ⟨n, sourcePath, normal, _⟩ :=
        evaluation_reflected C.correspondence (C.positive stagePositive) here path finished
      exact ⟨n, sourcePath, normal⟩
  strong := by
    intro x y here
    exact ⟨r.stronglyNormalizing_preserved here, C.stronglyNormalizing_reflected stagePositive here⟩

end CompatibleRankedReadback

/-! ## Stages see less than the realization -/

/-- **Strong normalization of the realization restricts to every stage**: an infinite stage run
is an infinite run of the realization. The converse fails (`Controls.Chain`). -/
theorem stronglyNormalizing_at_stage (F : J ⥤ OperationalTheory.{u}) {i : J}
    {x : (F.obj i).theory.Term} (normalizing : StronglyNormalizing (theory F) (inject F i x)) :
    StronglyNormalizing (F.obj i).theory x := by
  have positive : PositiveImplementation (A := (F.obj i).theory) (B := theory F)
      (fun a y => inject F i a = y) := by
    intro a b y here step
    subst here
    exact ⟨inject F i b, .single ((inclusion F i).mapStep step), rfl⟩
  exact Termination.stronglyNormalizing_reflected
    (PositiveImplementation.measured positive (fun _ => (0 : ℕ))) rfl normalizing

#print axioms StagewiseCorrespondence.related_eventually
#print axioms StagewiseCorrespondence.correspondence
#print axioms StagewiseCorrespondence.positive
#print axioms StagewiseCorrespondence.stronglyNormalizing_reflected
#print axioms CompatibleRank.administration_terminates
#print axioms CompatibleRank.minRank_lt
#print axioms StagewiseCorrespondence.terminatingAdministration_iff
#print axioms StagewiseCorrespondence.terminationExact
#print axioms CompatibleRankedReadback.stronglyNormalizing_preserved
#print axioms CompatibleRankedReadback.terminal_reached
#print axioms CompatibleRankedReadback.terminationExact
#print axioms stronglyNormalizing_at_stage

end Mettapedia.GSLT.Termination.Filtered
