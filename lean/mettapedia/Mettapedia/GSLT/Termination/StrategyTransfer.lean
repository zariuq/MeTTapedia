module

public import Mettapedia.GSLT.Termination.Strategies
public import Mettapedia.GSLT.Termination.Deferred

/-!
# Transfer of strategy termination through compilation

A selected strategy is read through the system of its own proposed steps (`steps`). A
correspondence of two systems says nothing yet about two strategies: the identity of a system with
a loop and an exit is termination exact, while the strategy that loops does not implement the one
that exits, and the one that exits does not follow the one that loops
(`StrategyControls.identity_separates_strategies`).

* **Determinism.** A deterministic strategy may terminate exactly when it must
  (`DeterministicStrategy.weaklyNormalizing_iff`). Its normal forms are those of the system
  (`steps_isNormalForm_iff`); a run to one is reported by some budget (`reports_of_path`), and a
  reported normal form is reached along the strategy (`run_normal_steps`).
* **Transfer.** A target strategy *follows* a source strategy when each of its proposals from a
  related state stays related to the same source state or is read as the source proposal, and
  *implements* it when each source proposal is realized by a nonempty run of the target strategy.
  These give a correspondence of the strategies' systems (`strategyCorrespondence`), and
  - the strategies terminate together exactly when the silent proposals of the target strategy
    stop at states related to states where the source strategy terminates
    (`strategies_exact_iff_silence`);
  - some budget then reports a normal form for one runner exactly when some budget does for the
    other (`runs_agree`), and the reported results are related in both directions
    (`results_related`, `results_reflected`).
* **Relational strategies.** A strategy may propose several steps, provided it proposes one
  wherever the system has one (`RelationalStrategy`). Its normal forms are those of the system,
  and the same following and implementation conditions give a correspondence of the strategies'
  systems that is exact exactly when silence stops (`relational_exact_iff_silence`). May- and
  must-termination of a relational strategy differ, as for any system; a deterministic strategy is
  the case where they agree.
* **The selected strategy decides.** Through one correspondence that preserves weak but not strong
  normalization, the target strategy that exits transfers termination and the one that loops does
  not (`StrategyControls.exit_transfers`, `StrategyControls.loop_does_not_transfer`).
* **Growth.** Stage strategies whose proposals survive transport form a diagram
  (`CompatibleStrategies.diagram`). Its realization is deterministic (`realized_deterministic`),
  takes steps of the realized system (`realized_step`) and stops exactly at its normal forms
  (`realized_isNormalForm_iff`). Natural stagewise strategy correspondences give a correspondence
  of the strategy diagrams (`stagewiseStrategyCorrespondence`); its realization is termination
  exact exactly when a deferred ordinal rank exists (`realized_strategies_exact_iff`). Every stage
  strategy may terminate while the realized one diverges (`StrategyControls.climb`), and a stage
  extension can change a strategy's choice, which breaks compatibility
  (`StrategyControls.choice_changes`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Termination.Strategies

open _root_.CategoryTheory
open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.GSLT.IndexedOperational.OperationalColimits
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open Relation (ReflTransGen TransGen)

universe u uA uB

namespace DeterministicStrategy

variable {S : GSLT.{uA}} (s : DeterministicStrategy S)

/-- The normal forms of the strategy are those of the system. -/
theorem steps_isNormalForm_iff (x : S.Term) : s.steps.IsNormalForm x ↔ S.IsNormalForm x := by
  rw [s.isNormalForm_iff x]
  constructor
  · intro normal
    cases proposal : s.next x with
    | none => rfl
    | some y => exact (normal ⟨y, proposal⟩).elim
  · rintro stopped ⟨y, proposal⟩
    have proposed : s.next x = some y := proposal
    rw [stopped] at proposed
    cases proposed

/-- **A deterministic strategy may terminate exactly when it must.** -/
theorem weaklyNormalizing_iff (x : S.Term) :
    WeaklyNormalizing s.steps x ↔ StronglyNormalizing s.steps x := by
  refine ⟨?_, weaklyNormalizing_of_stronglyNormalizing⟩
  rintro ⟨n, path, normal⟩
  have chain := reflTransGen_of_multiStep path
  clear path
  induction chain using Relation.ReflTransGen.head_induction_on with
  | refl => exact stronglyNormalizing_of_isNormalForm normal
  | @head a c first _ ih =>
      refine Acc.intro a fun z proposal => ?_
      have chosen : s.next a = some c := first
      have proposed : s.next a = some z := proposal
      have same : z = c := Option.some.inj (proposed.symm.trans chosen)
      subst same
      exact ih

/-- **A reported normal form is reached along the strategy.** -/
theorem run_normal_steps {fuel : ℕ} {x n : S.Term} (reported : s.run fuel x = .normal n) :
    s.steps.MultiStep x n ∧ S.IsNormalForm n := by
  induction fuel generalizing x with
  | zero =>
      unfold run at reported
      cases proposal : s.next x with
      | none =>
          rw [proposal] at reported
          cases reported
          exact ⟨.refl _, s.stopsAtNormal proposal⟩
      | some y =>
          rw [proposal] at reported
          cases reported
  | succ fuel ih =>
      unfold run at reported
      cases proposal : s.next x with
      | none =>
          rw [proposal] at reported
          cases reported
          exact ⟨.refl _, s.stopsAtNormal proposal⟩
      | some y =>
          rw [proposal] at reported
          obtain ⟨path, normal⟩ := ih reported
          exact ⟨.step (show s.steps.Step x y from proposal) path, normal⟩

/-- **A run of the strategy to a normal form is reported by some budget.** -/
theorem reports_of_path {x n : S.Term} (path : s.steps.MultiStep x n) (normal : S.IsNormalForm n) :
    ∃ fuel, s.run fuel x = .normal n := by
  have chain := reflTransGen_of_multiStep path
  clear path
  induction chain using Relation.ReflTransGen.head_induction_on with
  | refl =>
      refine ⟨0, ?_⟩
      have stopped : s.next n = none := (s.isNormalForm_iff n).mp normal
      unfold run
      rw [stopped]
  | @head a c first _ ih =>
      obtain ⟨fuel, reported⟩ := ih
      refine ⟨fuel + 1, ?_⟩
      have chosen : s.next a = some c := first
      unfold run
      rw [chosen]
      exact reported

end DeterministicStrategy

/-! ## Correspondences of strategies -/

variable {A : GSLT.{uA}} {B : GSLT.{uB}}

/-- **A target strategy follows a source strategy**: each proposal of the target strategy from a
related state stays related to the same source state or is read as the source proposal. -/
def Follows (C : OperationalCorrespondence A B) (s : DeterministicStrategy A)
    (u : DeterministicStrategy B) : Prop :=
  ∀ {a : A.Term} {t t' : B.Term}, C.related a t → u.next t = some t' →
    C.related a t' ∨ ∃ b, s.next a = some b ∧ C.related b t'

/-- **A target strategy implements a source strategy**: each source proposal from a related state
is realized by a nonempty run of the target strategy to a state related to the proposed
successor. -/
def Implements (C : OperationalCorrespondence A B) (s : DeterministicStrategy A)
    (u : DeterministicStrategy B) : Prop :=
  ∀ {a b : A.Term} {t : B.Term}, C.related a t → s.next a = some b →
    ∃ t', TransGen u.steps.Step t t' ∧ C.related b t'

/-- **The correspondence of the strategies' own systems.** -/
def strategyCorrespondence (C : OperationalCorrespondence A B) (s : DeterministicStrategy A)
    (u : DeterministicStrategy B) (follows : Follows C s u) (implements : Implements C s u) :
    OperationalCorrespondence s.steps u.steps where
  related := C.related
  readStep := fun here proposal => follows here proposal
  forward := by
    intro a b t here proposal
    obtain ⟨t', path, there⟩ := implements here proposal
    exact ⟨t', (executionPath_nonempty_iff_multiStep _ _ _).mpr (multiStep_of_transGen path), there⟩

section Transfer

variable {C : OperationalCorrespondence A B} {s : DeterministicStrategy A}
  {u : DeterministicStrategy B}

theorem strategyCorrespondence_positive (follows : Follows C s u) (implements : Implements C s u) :
    PositiveImplementation (strategyCorrespondence C s u follows implements).related :=
  fun here proposal => implements here proposal

/-- **Strategy termination transfers exactly when the silent proposals of the target strategy
stop** at states related to states where the source strategy terminates. -/
theorem strategies_exact_iff_silence (follows : Follows C s u) (implements : Implements C s u) :
    TerminationExact (A := s.steps) (B := u.steps) C.related ↔
      ∀ {a t}, C.related a t → StronglyNormalizing s.steps a →
        Acc (fun next state =>
          Silent (strategyCorrespondence C s u follows implements).toOperationalReadback
            a state next) t :=
  terminationExact_iff_silence (strategyCorrespondence C s u follows implements)
    (strategyCorrespondence_positive follows implements)

/-- **The runners agree**: when the strategies terminate together, some budget reports a normal
form for the source runner exactly when some budget reports one for the target runner. -/
theorem runs_agree (exact : TerminationExact (A := s.steps) (B := u.steps) C.related)
    {a : A.Term} {t : B.Term} (here : C.related a t) :
    (∃ fuel n, s.run fuel a = .normal n) ↔ ∃ fuel n, u.run fuel t = .normal n := by
  rw [s.run_normal_iff a, u.run_normal_iff t]
  exact exact.strong here

/-- **The reported results are related**: when the silent proposals of the target strategy stop at
states related to normal forms, a normal form reported for the source runner has a related normal
form reported for the target runner. -/
theorem results_related (follows : Follows C s u) (implements : Implements C s u)
    (silence : ∀ {n t}, C.related n t → A.IsNormalForm n →
      Acc (fun next state =>
        Silent (strategyCorrespondence C s u follows implements).toOperationalReadback
          n state next) t)
    {a : A.Term} {t : B.Term} (here : C.related a t) {fuel : ℕ} {n : A.Term}
    (reported : s.run fuel a = .normal n) :
    ∃ fuel' final, u.run fuel' t = .normal final ∧ C.related n final := by
  obtain ⟨path, normal⟩ := s.run_normal_steps reported
  obtain ⟨final, targetPath, finished, result⟩ :=
    evaluation_preserved_of_silence (strategyCorrespondence C s u follows implements)
      (fun there stopped => silence there ((s.steps_isNormalForm_iff _).mp stopped)) here path
      ((s.steps_isNormalForm_iff n).mpr normal)
  obtain ⟨fuel', reported'⟩ :=
    u.reports_of_path targetPath ((u.steps_isNormalForm_iff final).mp finished)
  exact ⟨fuel', final, reported', result⟩

/-- **A reported target result reflects back to the source strategy's result**: a normal form
reported for the target runner has a related normal form reported for the source runner. -/
theorem results_reflected (follows : Follows C s u) (implements : Implements C s u)
    {a : A.Term} {t : B.Term} (here : C.related a t) {fuel : ℕ} {final : B.Term}
    (reported : u.run fuel t = .normal final) :
    ∃ fuel' n, s.run fuel' a = .normal n ∧ C.related n final := by
  obtain ⟨path, normal⟩ := u.run_normal_steps reported
  obtain ⟨n, sourcePath, sourceNormal, result⟩ :=
    evaluation_reflected (strategyCorrespondence C s u follows implements)
      (strategyCorrespondence_positive follows implements) here path
      ((u.steps_isNormalForm_iff final).mpr normal)
  obtain ⟨fuel', reported'⟩ :=
    s.reports_of_path sourcePath ((s.steps_isNormalForm_iff n).mp sourceNormal)
  exact ⟨fuel', n, reported', result⟩

end Transfer

/-! ## Relational strategies -/

/-- **A relational strategy**: a choice among the steps of the system, possibly of several, that
proposes some step wherever the system has one. -/
structure RelationalStrategy (S : GSLT.{uA}) where
  proposes : S.Term → S.Term → Prop
  sound : ∀ {x y : S.Term}, proposes x y → S.Step x y
  complete : ∀ {x : S.Term}, S.IsRedex x → ∃ y, proposes x y

namespace RelationalStrategy

variable {S : GSLT.{uA}} (r : RelationalStrategy S)

/-- The system of the steps the strategy proposes. -/
abbrev steps : GSLT.{uA} := equalityGSLT S.Term r.proposes

/-- The normal forms of a relational strategy are those of the system. -/
theorem steps_isNormalForm_iff (x : S.Term) : r.steps.IsNormalForm x ↔ S.IsNormalForm x := by
  constructor
  · intro stopped redex
    obtain ⟨y, proposal⟩ := r.complete redex
    exact stopped ⟨y, proposal⟩
  · rintro normal ⟨y, proposal⟩
    exact normal ⟨y, r.sound proposal⟩

/-- Strong normalization of the system makes every run of the strategy finite. -/
theorem stronglyNormalizing_strategy {x : S.Term} (normalizing : StronglyNormalizing S x) :
    StronglyNormalizing r.steps x :=
  Subrelation.accessible (fun proposal => r.sound proposal) normalizing

/-- A run of the strategy to a normal form is a run of the system to a normal form. -/
theorem weaklyNormalizing_of_strategy {x : S.Term} (finishes : WeaklyNormalizing r.steps x) :
    WeaklyNormalizing S x := by
  obtain ⟨n, path, normal⟩ := finishes
  exact ⟨n, multiStep_of_reflTransGen (Relation.ReflTransGen.lift id
      (fun _ _ proposal => r.sound proposal) _ _ (reflTransGen_of_multiStep path)),
    (r.steps_isNormalForm_iff n).mp normal⟩

/-- A deterministic strategy is a relational one. -/
def ofDeterministic (s : DeterministicStrategy S) : RelationalStrategy S where
  proposes x y := s.next x = some y
  sound := s.sound
  complete := by
    intro x redex
    cases proposal : s.next x with
    | none => exact absurd redex (s.stopsAtNormal proposal)
    | some y => exact ⟨y, rfl⟩

end RelationalStrategy

/-- **A target relational strategy follows a source one**: each of its proposals from a related
state stays related to the same source state or is read as one of the source proposals. -/
def RelationalFollows (C : OperationalCorrespondence A B) (s : RelationalStrategy A)
    (u : RelationalStrategy B) : Prop :=
  ∀ {a : A.Term} {t t' : B.Term}, C.related a t → u.proposes t t' →
    C.related a t' ∨ ∃ b, s.proposes a b ∧ C.related b t'

/-- **A target relational strategy implements a source one**: each source proposal from a related
state is realized by a nonempty run of the target strategy. -/
def RelationalImplements (C : OperationalCorrespondence A B) (s : RelationalStrategy A)
    (u : RelationalStrategy B) : Prop :=
  ∀ {a b : A.Term} {t : B.Term}, C.related a t → s.proposes a b →
    ∃ t', TransGen u.steps.Step t t' ∧ C.related b t'

/-- **The correspondence of two relational strategies' systems.** -/
def relationalCorrespondence (C : OperationalCorrespondence A B) (s : RelationalStrategy A)
    (u : RelationalStrategy B) (follows : RelationalFollows C s u)
    (implements : RelationalImplements C s u) : OperationalCorrespondence s.steps u.steps where
  related := C.related
  readStep := fun here proposal => follows here proposal
  forward := by
    intro a b t here proposal
    obtain ⟨t', path, there⟩ := implements here proposal
    exact ⟨t', (executionPath_nonempty_iff_multiStep _ _ _).mpr (multiStep_of_transGen path), there⟩

/-- **Relational strategies terminate together, in both senses, exactly when the silent proposals
of the target strategy stop** at states related to states where the source strategy must
terminate. -/
theorem relational_exact_iff_silence {C : OperationalCorrespondence A B}
    {s : RelationalStrategy A} {u : RelationalStrategy B} (follows : RelationalFollows C s u)
    (implements : RelationalImplements C s u) :
    TerminationExact (A := s.steps) (B := u.steps) C.related ↔
      ∀ {a t}, C.related a t → StronglyNormalizing s.steps a →
        Acc (fun next state =>
          Silent (relationalCorrespondence C s u follows implements).toOperationalReadback
            a state next) t :=
  terminationExact_iff_silence (relationalCorrespondence C s u follows implements)
    (fun here proposal => implements here proposal)

/-! ## Strategies of growing languages -/

section Growth

variable {J : Type u} [SmallCategory J]

/-- **Stage strategies whose proposals survive transport.** -/
structure CompatibleStrategies (D : J ⥤ OperationalTheory.{u}) where
  strategy : ∀ j, DeterministicStrategy (D.obj j).theory
  compatible : ∀ {j k : J} (f : j ⟶ k) {a b : (D.obj j).theory.Term},
    (strategy j).next a = some b →
      (strategy k).next ((D.map f).mapTerm a) = some ((D.map f).mapTerm b)

namespace CompatibleStrategies

variable {D : J ⥤ OperationalTheory.{u}} (S : CompatibleStrategies D)

/-- **The diagram of the stage strategies' own steps.** -/
def diagram : J ⥤ OperationalTheory.{u} where
  obj j := ⟨(S.strategy j).steps⟩
  map f :=
    { mapTerm := (D.map f).mapTerm
      mapEquiv := fun same => congrArg (D.map f).mapTerm same
      mapStep := fun proposal => S.compatible f proposal }
  map_id j := OperationalTranslation.ext (funext fun x => Filtered.mapTerm_id D j x)
  map_comp f g := OperationalTranslation.ext (funext fun x => Filtered.mapTerm_comp D f g x)

/-- The class of a realized strategy state in the realized system. -/
def toRealization : Term S.diagram → Term D :=
  Quot.lift (fun p => inject D p.1 p.2) (by
    intro x y transport
    cases transport with
    | along route term => exact inject_along D route term)

@[simp] theorem toRealization_inject (j : J) (a : (D.obj j).theory.Term) :
    S.toRealization (inject S.diagram j a) = inject D j a := rfl

variable [IsFilteredOrEmpty J]

/-- **The realized strategy takes steps of the realized system.** -/
theorem realized_step {x y : Term S.diagram} (step : (theory S.diagram).Step x y) :
    (theory D).Step (S.toRealization x) (S.toRealization y) := by
  obtain ⟨j, a, rfl⟩ := term_from_stage S.diagram x
  obtain ⟨k, g, b, proposal, rfl⟩ := (reduction_from_stage_iff S.diagram a y).mp step
  have proposed : (S.strategy k).next ((D.map g).mapTerm a) = some b := proposal
  have stageStep : (D.obj k).theory.Step ((D.map g).mapTerm a) b := (S.strategy k).sound proposed
  show (theory D).Step (inject D j a) (inject D k b)
  rw [inject_along D g a]
  exact (inclusion D k).mapStep stageStep

/-- **The realized strategy is deterministic.** Two proposals from one class meet at a common
later stage, where compatibility makes them one proposal. -/
theorem realized_deterministic {x y y' : Term S.diagram} (first : (theory S.diagram).Step x y)
    (second : (theory S.diagram).Step x y') : y = y' := by
  obtain ⟨j, a, rfl⟩ := term_from_stage S.diagram x
  obtain ⟨k, g, b, proposal, rfl⟩ := (reduction_from_stage_iff S.diagram a y).mp first
  obtain ⟨k', g', b', proposal', rfl⟩ := (reduction_from_stage_iff S.diagram a y').mp second
  have proposed : (S.strategy k).next ((D.map g).mapTerm a) = some b := proposal
  have proposed' : (S.strategy k').next ((D.map g').mapTerm a) = some b' := proposal'
  obtain ⟨m₀, p, p', -⟩ := IsFilteredOrEmpty.cocone_objs k k'
  obtain ⟨m, e, equal⟩ := IsFilteredOrEmpty.cocone_maps (g ≫ p) (g' ≫ p')
  have route : g ≫ p ≫ e = g' ≫ p' ≫ e := by simpa only [Category.assoc] using equal
  have left := S.compatible (p ≫ e) proposed
  have right := S.compatible (p' ≫ e) proposed'
  rw [← Filtered.mapTerm_comp D g (p ≫ e) a] at left
  rw [← Filtered.mapTerm_comp D g' (p' ≫ e) a, ← route, left] at right
  have same : (D.map (p ≫ e)).mapTerm b = (D.map (p' ≫ e)).mapTerm b' := Option.some.inj right
  rw [inject_along S.diagram (p ≫ e) b, inject_along S.diagram (p' ≫ e) b']
  exact congrArg (inject S.diagram m) same

/-- **The realized strategy stops exactly at the normal forms of the realized system.** -/
theorem realized_isNormalForm_iff (x : Term S.diagram) :
    (theory S.diagram).IsNormalForm x ↔ (theory D).IsNormalForm (S.toRealization x) := by
  obtain ⟨j, a, rfl⟩ := term_from_stage S.diagram x
  constructor
  · rintro normal ⟨z, step⟩
    obtain ⟨k, g, b, stageStep, rfl⟩ := (reduction_from_stage_iff D a z).mp step
    cases proposal : (S.strategy k).next ((D.map g).mapTerm a) with
    | none => exact (S.strategy k).stopsAtNormal proposal ⟨b, stageStep⟩
    | some c =>
        refine normal ⟨inject S.diagram k c, ?_⟩
        rw [inject_along S.diagram g a]
        exact (inclusion S.diagram k).mapStep proposal
  · rintro normal ⟨y, step⟩
    exact normal ⟨_, S.realized_step step⟩

/-- Strong normalization of the realized system gives termination of the realized strategy. -/
theorem realized_stronglyNormalizing {x : Term S.diagram}
    (normalizing : StronglyNormalizing (theory D) (S.toRealization x)) :
    StronglyNormalizing (theory S.diagram) x :=
  Subrelation.accessible (fun step => S.realized_step step)
    (InvImage.accessible S.toRealization normalizing)

/-- A terminating realized strategy reaches a normal form of the realized system. -/
theorem realized_weaklyNormalizing {x : Term S.diagram}
    (terminates : StronglyNormalizing (theory S.diagram) x) :
    WeaklyNormalizing (theory D) (S.toRealization x) := by
  induction terminates with
  | intro x _ ih =>
      by_cases stopped : (theory S.diagram).IsNormalForm x
      · exact weaklyNormalizing_of_isNormalForm ((S.realized_isNormalForm_iff x).mp stopped)
      · obtain ⟨y, step⟩ := not_not.mp stopped
        exact weaklyNormalizing_of_multiStep (.step (S.realized_step step) (.refl _)) (ih y step)

end CompatibleStrategies

/-- **Natural stagewise strategy correspondences give a correspondence of the strategy
diagrams.** -/
def stagewiseStrategyCorrespondence {D E : J ⥤ OperationalTheory.{u}}
    (S : CompatibleStrategies D) (U : CompatibleStrategies E)
    (C : Filtered.StagewiseCorrespondence D E)
    (follows : ∀ j, Follows (C.stage j) (S.strategy j) (U.strategy j))
    (implements : ∀ j, Implements (C.stage j) (S.strategy j) (U.strategy j)) :
    Filtered.StagewiseCorrespondence S.diagram U.diagram where
  stage j := strategyCorrespondence (C.stage j) (S.strategy j) (U.strategy j) (follows j)
    (implements j)
  natural := fun {_ _} f {_ _} here => C.natural f here

/-- **The realized strategies terminate together exactly when a deferred ordinal rank exists** on
the classes where the realized source strategy terminates. -/
theorem realized_strategies_exact_iff [IsFilteredOrEmpty J] {D E : J ⥤ OperationalTheory.{u}}
    (S : CompatibleStrategies D) (U : CompatibleStrategies E)
    (C : Filtered.StagewiseCorrespondence D E)
    (follows : ∀ j, Follows (C.stage j) (S.strategy j) (U.strategy j))
    (implements : ∀ j, Implements (C.stage j) (S.strategy j) (U.strategy j)) :
    TerminationExact (A := theory S.diagram) (B := theory U.diagram)
        (stagewiseStrategyCorrespondence S U C follows implements).Related ↔
      Nonempty (Filtered.DeferredRank (stagewiseStrategyCorrespondence S U C follows implements)
        (StronglyNormalizing (theory S.diagram)) Ordinal.{u}) :=
  (stagewiseStrategyCorrespondence S U C follows implements).terminationExact_iff_deferredRank
    ((stagewiseStrategyCorrespondence S U C follows implements).eventuallyPositive_of_stages
      fun j => strategyCorrespondence_positive (follows j) (implements j))

end Growth

/-! ## Controls -/

namespace StrategyControls

open Controls.Branches (system true_normal)
open SilenceControls (identity identity_exact)

theorem looping_stays {t' : Bool} (path : TransGen looping.steps.Step false t') : t' = false := by
  induction path with
  | single step => exact (Option.some.inj (show looping.next false = some _ from step)).symm
  | tail _ step ih =>
      subst ih
      exact (Option.some.inj (show looping.next false = some _ from step)).symm

/-- **A termination exact correspondence of systems need not relate their strategies.** The
identity of the system with a loop and an exit is exact; the looping strategy does not implement
the exiting one, and the exiting strategy does not follow the looping one. -/
theorem identity_separates_strategies :
    TerminationExact (identity system).related ∧
      ¬ Implements (identity system) exiting looping ∧
      ¬ Follows (identity system) looping exiting := by
  refine ⟨identity_exact system, fun implements => ?_, fun follows => ?_⟩
  · obtain ⟨t', path, there⟩ := implements (a := false) (b := true) (t := false) rfl rfl
    have reached : true = t' := there
    rw [looping_stays path] at reached
    exact Bool.noConfusion reached
  · rcases follows (a := false) (t := false) (t' := true) rfl rfl with same | ⟨b, proposal, there⟩
    · exact Bool.noConfusion (show false = true from same)
    · have chosen : some false = some b := proposal
      cases chosen
      exact Bool.noConfusion (show false = true from there)

open Controls.AdministrativeLoop (quiet spinOrExit quiet_normal)

/-- The only strategy of the system without steps. -/
def stopping : DeterministicStrategy quiet where
  next _ := none
  sound := by
    intro _ _ proposal
    cases proposal
  stopsAtNormal := fun _ => quiet_normal

theorem stopping_terminates : StronglyNormalizing stopping.steps () :=
  stronglyNormalizing_of_isNormalForm ((stopping.steps_isNormalForm_iff ()).mpr quiet_normal)

/-- Both strategies of the target follow the stopping strategy: every target state is related. -/
theorem follows (u : DeterministicStrategy system) : Follows spinOrExit stopping u :=
  fun _ _ => .inl trivial

/-- Both implement it, vacuously: the stopping strategy proposes nothing. -/
theorem implements (u : DeterministicStrategy system) : Implements spinOrExit stopping u := by
  intro _ _ _ _ proposal
  cases proposal

theorem exiting_terminates (b : Bool) : StronglyNormalizing exiting.steps b := by
  cases b with
  | false => exact (exiting.run_normal_iff false).mp ⟨1, true, exiting_reports⟩
  | true =>
      exact stronglyNormalizing_of_isNormalForm ((exiting.steps_isNormalForm_iff true).mpr true_normal)

/-- **The exiting strategy transfers termination** through the correspondence that preserves weak
but not strong normalization of the systems. -/
theorem exit_transfers :
    TerminationExact (A := stopping.steps) (B := exiting.steps) spinOrExit.related :=
  (strategies_exact_iff_silence (follows exiting) (implements exiting)).mpr
    fun {_ t} _ _ => Subrelation.accessible (fun silent => silent.2.1) (exiting_terminates t)

/-- **The looping strategy does not**, through the same correspondence. -/
theorem loop_does_not_transfer :
    ¬ TerminationExact (A := stopping.steps) (B := looping.steps) spinOrExit.related := by
  intro exactAt
  exact twoStrategies.1 ((exactAt.strong (a := ()) (t := false) trivial).mp stopping_terminates)

/-! ### Strategies of growing languages -/

theorem climb_spec {n k y : ℕ} (proposal : (if k < n then some (k + 1) else none) = some y) :
    y = k + 1 ∧ k < n := by
  by_cases lt : k < n
  · simp only [lt, ite_true, Option.some.injEq] at proposal
    exact ⟨proposal.symm, lt⟩
  · simp [lt] at proposal

theorem climb_stop {n k : ℕ} (stopped : (if k < n then some (k + 1) else none) = none) :
    ¬ k < n := by
  intro lt
  simp [lt] at stopped

theorem climb_compatible {j k : ℕ} (le : j ≤ k) {a b : ℕ}
    (proposal : (if a < j then some (a + 1) else none) = some b) :
    (if a < k then some (a + 1) else none) = some b := by
  obtain ⟨rfl, lt⟩ := climb_spec proposal
  simp [lt_of_lt_of_le lt le]

/-- **Climbing the chain while the stage allows it**: compatible stage strategies of the chain. -/
def climb : CompatibleStrategies Controls.Chain.growing.diagram where
  strategy n :=
    { next := fun (k : ℕ) => if k < n then some (k + 1) else none
      sound := fun proposal => climb_spec proposal
      stopsAtNormal := by
        intro k stopped
        rintro ⟨y, _, lt⟩
        exact climb_stop stopped lt }
  compatible := fun {_ _} f {_ _} proposal => climb_compatible (leOfHom f) proposal

/-- **Every stage strategy terminates, while the realized strategy diverges.** -/
theorem climb_stages_terminate_realization_diverges :
    (∀ n (k : ℕ), StronglyNormalizing (climb.strategy n).steps k) ∧
      Diverges (theory climb.diagram) (inject climb.diagram 0 (0 : ℕ)) := by
  refine ⟨fun n k => (climb.strategy n).stronglyNormalizing_strategy
    (Controls.Chain.stage_stronglyNormalizing n k), fun i => inject climb.diagram 0 (i : ℕ),
    rfl, fun i => ?_⟩
  have proposal : (climb.strategy (i + 1)).next (i : ℕ) = some (i + 1 : ℕ) := by
    show (if i < i + 1 then some (i + 1) else none) = some (i + 1)
    simp
  have step := (inclusion climb.diagram (i + 1)).mapStep proposal
  have start : inject climb.diagram 0 (i : ℕ) = inject climb.diagram (i + 1) (i : ℕ) :=
    inject_along climb.diagram (homOfLE (Nat.zero_le (i + 1))) (i : ℕ)
  have finish : inject climb.diagram 0 (i + 1 : ℕ) = inject climb.diagram (i + 1) (i + 1 : ℕ) :=
    inject_along climb.diagram (homOfLE (Nat.zero_le (i + 1))) (i + 1 : ℕ)
  exact Eq.mpr (congrArg₂ (theory climb.diagram).Step start finish) step

/-- From stage one on, `false` may also step to itself. -/
def widening : Growing Bool where
  step n x y := x = false ∧ (y = true ∨ 0 < n)
  mono := by
    intro _ _ le _ _ step
    exact ⟨step.1, step.2.imp_right fun pos => lt_of_lt_of_le pos le⟩

theorem choose_spec {n : ℕ} {y : Bool}
    (proposal : (if n = 0 then some true else some false) = some y) : y = true ∨ 0 < n := by
  split at proposal
  · exact .inl (Option.some.inj proposal).symm
  · rename_i zero
    exact .inr (Nat.pos_of_ne_zero zero)

theorem choose_proposes {n : ℕ} (stopped : (if n = 0 then some true else some false) = none) :
    False := by
  split at stopped <;> cases stopped

/-- At stage zero the strategy exits; from stage one on it follows the new loop. -/
def choose (n : ℕ) : DeterministicStrategy (widening.diagram.obj n).theory where
  next := fun (b : Bool) => match b with
    | false => if n = 0 then some true else some false
    | true => none
  sound := by
    intro x y proposal
    cases x with
    | true => cases proposal
    | false => exact ⟨rfl, choose_spec proposal⟩
  stopsAtNormal := by
    intro x stopped
    cases x with
    | true =>
        rintro ⟨y, impossible, _⟩
        exact Bool.noConfusion impossible
    | false => exact (choose_proposes stopped).elim

/-- **An extension changes the strategy's choice.** The stage strategies are not compatible: the
stage-zero strategy terminates at `false`, every later one loops there. -/
theorem choice_changes :
    StronglyNormalizing (choose 0).steps false ∧
      (∀ n, 0 < n → ¬ StronglyNormalizing (choose n).steps false) ∧
      ¬ ∀ {j k : ℕ} (f : j ⟶ k) {a b : Bool}, (choose j).next a = some b →
        (choose k).next ((widening.diagram.map f).mapTerm a) =
          some ((widening.diagram.map f).mapTerm b) := by
  refine ⟨?_, fun n pos normalizing => ?_, fun compatible => ?_⟩
  · refine Acc.intro false fun y proposal => ?_
    have chosen : some true = some y := proposal
    cases chosen
    refine Acc.intro true fun z impossible => ?_
    have stopped : (none : Option Bool) = some z := impossible
    cases stopped
  · have loops : (choose n).next false = some false := by
      show (if n = 0 then some true else some false) = some false
      simp [Nat.pos_iff_ne_zero.mp pos]
    exact (not_acc_iff_exists_descending_chain.mpr
      ⟨fun _ => false, rfl, fun _ => loops⟩) normalizing
  · have later := compatible (homOfLE (Nat.zero_le 1)) (a := false) (b := true) rfl
    have chosen : some false = some true := later
    exact Bool.noConfusion (Option.some.inj chosen)

end StrategyControls

#print axioms DeterministicStrategy.weaklyNormalizing_iff
#print axioms DeterministicStrategy.run_normal_steps
#print axioms DeterministicStrategy.reports_of_path
#print axioms strategyCorrespondence
#print axioms strategies_exact_iff_silence
#print axioms runs_agree
#print axioms results_related
#print axioms results_reflected
#print axioms RelationalStrategy.steps_isNormalForm_iff
#print axioms RelationalStrategy.weaklyNormalizing_of_strategy
#print axioms RelationalStrategy.ofDeterministic
#print axioms relational_exact_iff_silence
#print axioms CompatibleStrategies.realized_step
#print axioms CompatibleStrategies.realized_deterministic
#print axioms CompatibleStrategies.realized_isNormalForm_iff
#print axioms CompatibleStrategies.realized_stronglyNormalizing
#print axioms CompatibleStrategies.realized_weaklyNormalizing
#print axioms realized_strategies_exact_iff
#print axioms StrategyControls.identity_separates_strategies
#print axioms StrategyControls.exit_transfers
#print axioms StrategyControls.loop_does_not_transfer
#print axioms StrategyControls.climb_stages_terminate_realization_diverges
#print axioms StrategyControls.choice_changes

end Mettapedia.GSLT.Termination.Strategies
