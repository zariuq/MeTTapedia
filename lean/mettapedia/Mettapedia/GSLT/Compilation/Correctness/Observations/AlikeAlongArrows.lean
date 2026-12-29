module

public import Mettapedia.GSLT.Core.SemanticCoverage
public import Mettapedia.OSLF.SatisfactionUndecidable

/-!
# Do points that behave alike stay alike along an arrow?

An arrow sends each step to a step, and the receiver can have further steps. So two points that behave alike in the
source can behave differently in the receiver. If the arrow covers the steps this cannot happen. Without covering

* **exactly the new steps count** (`keeps_iff`). A step of the receiver from the image of a point is new if no step of
  this point leads to something like it (`New`). Points that behave alike stay alike exactly if every new step from the
  image of one of them is answered by a step from the image of the other, and the ends behave alike.
* **The arrow alone does not decide it** (`Controls.same_arrow`). The same map can keep it into one receiver and not
  into another one, which has one step more.
* **No test decides it** (`no_test`), not even for one receiver, a source with two constants and no steps, and arrows
  that send them to closed terms.

If the constructor of a point decides how it behaves, a finite test of the constructors is sufficient and necessary
(`BehavioralFamilies.Stage.Interpretation.check_iff`).
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.IndexedOperational.OperationalTranslation

universe u
variable {S T : GSLT.{u}} (f : OperationalTranslation S T)

/-- **Points that behave alike stay alike.** -/
def KeepsAlike : Prop := ∀ x y, S.Bisimilar x y → T.Bisimilar (f.mapTerm x) (f.mapTerm y)

/-- **A new step** from the image of a point: no step of the point leads to something that behaves like its end. -/
def New (x : S.Term) (b : T.Term) : Prop :=
  T.Step (f.mapTerm x) b ∧ ∀ next, S.Step x next → ¬ T.Bisimilar (f.mapTerm next) b

/-- **Points that behave alike stay alike exactly if their new steps are answered.** -/
theorem keeps_iff : f.KeepsAlike ↔ ∀ x y, S.Bisimilar x y → ∀ b, f.New x b →
    ∃ c, T.Step (f.mapTerm y) c ∧ T.Bisimilar b c := by
  constructor
  · intro keeps x y alike b new
    obtain ⟨relation, bisimulation, related⟩ := keeps x y alike
    obtain ⟨c, step, ends⟩ := bisimulation.1 related new.1
    exact ⟨c, step, relation, bisimulation, ends⟩
  · intro answered x y alike
    -- One direction of the simulation, for points that behave like images of alike points.
    have forth : ∀ {x y : S.Term} {a b next : T.Term}, S.Bisimilar x y → T.Bisimilar a (f.mapTerm x) →
        T.Bisimilar (f.mapTerm y) b → T.Step a next → ∃ after, T.Step b after ∧
          (T.Bisimilar next after ∨ ∃ x y, S.Bisimilar x y ∧ T.Bisimilar next (f.mapTerm x) ∧
            T.Bisimilar (f.mapTerm y) after) := by
      intro x y a b next alike one two step
      obtain ⟨relation, bisimulation, related⟩ := one
      obtain ⟨image, imageStep, close⟩ := bisimulation.1 related step
      have close : T.Bisimilar next image := ⟨relation, bisimulation, close⟩
      obtain ⟨relation', bisimulation', related'⟩ := two
      by_cases old : ∃ x', S.Step x x' ∧ T.Bisimilar (f.mapTerm x') image
      · obtain ⟨x', move, same⟩ := old
        obtain ⟨origin, between, there⟩ := alike
        obtain ⟨y', move', there⟩ := between.1 there move
        obtain ⟨after, last, ends⟩ := bisimulation'.1 related' (f.mapStep move')
        exact ⟨after, last, .inr ⟨x', y', ⟨origin, between, there⟩, T.bisimilar_trans close (T.bisimilar_symm same),
          relation', bisimulation', ends⟩⟩
      · push Not at old
        obtain ⟨c, move, same⟩ := answered x y alike image ⟨imageStep, old⟩
        obtain ⟨after, last, ends⟩ := bisimulation'.1 related' move
        exact ⟨after, last, .inl (T.bisimilar_trans close
          (T.bisimilar_trans same ⟨relation', bisimulation', ends⟩))⟩
    refine ⟨fun a b => T.Bisimilar a b ∨ ∃ x y, S.Bisimilar x y ∧ T.Bisimilar a (f.mapTerm x) ∧
      T.Bisimilar (f.mapTerm y) b, ⟨?_, ?_⟩, .inr ⟨x, y, alike, T.bisimilar_refl _, T.bisimilar_refl _⟩⟩
    · rintro a b (same | ⟨x, y, alike, one, two⟩) next step
      · obtain ⟨relation, bisimulation, related⟩ := same
        obtain ⟨after, last, ends⟩ := bisimulation.1 related step
        exact ⟨after, last, .inl ⟨relation, bisimulation, ends⟩⟩
      · exact forth alike one two step
    · rintro a b (same | ⟨x, y, alike, one, two⟩) next step
      · obtain ⟨relation, bisimulation, related⟩ := same
        obtain ⟨before, first, ends⟩ := bisimulation.2 related step
        exact ⟨before, first, .inl ⟨relation, bisimulation, ends⟩⟩
      · obtain ⟨before, first, ends⟩ :=
          forth (S.bisimilar_symm alike) (T.bisimilar_symm two) (T.bisimilar_symm one) step
        refine ⟨before, first, ends.imp T.bisimilar_symm ?_⟩
        rintro ⟨y, x, alike, one, two⟩
        exact ⟨x, y, S.bisimilar_symm alike, T.bisimilar_symm two, T.bisimilar_symm one⟩

/-- Equal points behave alike. -/
theorem alike_of_equiv {a b : T.Term} (same : T.Equiv a b) : T.Bisimilar a b := by
  refine ⟨T.Equiv, ⟨fun same _ step => ?_, fun same _ step => ?_⟩, same⟩
  · exact T.rewrites_resp_left same step
  · obtain ⟨after, last, ends⟩ := T.rewrites_resp_left (T.equations.iseqv.symm same) step
    exact ⟨after, last, T.equations.iseqv.symm ends⟩

/-- **An arrow that covers the steps** has no new ones, so it keeps what behaves alike. -/
theorem keeps_of_covers (covers : f.CoversClasses) : f.KeepsAlike :=
  f.keeps_iff.mpr fun x _ _ b new => by
    obtain ⟨next, step, same⟩ := covers x b new.1
    exact absurd (alike_of_equiv same) (new.2 next step)

end Mettapedia.GSLT.IndexedOperational.OperationalTranslation

namespace Mettapedia.GSLT.Compilation.Correctness.Observations.AlikeAlongArrows

open Mettapedia.GSLT.IndexedOperational
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open Mettapedia.OSLF.Framework.TypeSynthesis (langGSLT)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.SatisfactionUndecidable (ReachesIrreducible reachesIrreducible_probe_iff_halts)
open Mettapedia.Languages.PartrecMachine

/-- Two constants and no steps. -/
abbrev constants : GSLT.{0} := equalityGSLT Bool fun _ _ => False

/-- All constants behave alike, as nothing happens to them. -/
theorem constants_alike (x y : constants.Term) : constants.Bisimilar x y :=
  ⟨fun _ _ => True, ⟨fun _ _ step => step.elim, fun _ _ step => step.elim⟩, trivial⟩

/-- Every choice of two points of a theory is an arrow from the two constants. -/
def choose (T : GSLT.{0}) (first second : T.Term) : OperationalTranslation constants T where
  mapTerm := Bool.rec first second
  mapEquiv := by rintro x _ rfl; exact T.equations.iseqv.refl _
  mapStep step := step.elim

theorem keeps_choose {T : GSLT.{0}} {first second : T.Term} :
    (choose T first second).KeepsAlike ↔ T.Bisimilar first second :=
  ⟨fun keeps => keeps false true (constants_alike _ _), fun same x y _ => match x, y with
    | false, false | true, true => T.bisimilar_refl _
    | false, true => same
    | true, false => T.bisimilar_symm same⟩

namespace Controls

/-- Two constants, and one of them goes to itself. -/
abbrev turning : GSLT.{0} := equalityGSLT Bool fun x y => x = true ∧ y = true

/-- **The same arrow into two receivers.** The constants stay alike if the receiver has no steps, and not if it has one
step for one of them. -/
theorem same_arrow : (choose constants false true).KeepsAlike ∧ ¬ (choose turning false true).KeepsAlike ∧
    (choose constants false true).mapTerm = (choose turning false true).mapTerm := by
  refine ⟨keeps_choose.mpr (constants_alike _ _), fun keeps => ?_, rfl⟩
  obtain ⟨_, bisimulation, related⟩ := keeps_choose.mp keeps
  obtain ⟨_, step, _⟩ := bisimulation.2 related (u' := true) ⟨rfl, rfl⟩
  exact absurd step.1 (by decide)

/-- **An arrow that adds a step can keep what behaves alike**, if it adds it to all of them. -/
theorem without_covering : (choose turning true true).KeepsAlike ∧ ¬ (choose turning true true).CoversClasses := by
  refine ⟨keeps_choose.mpr (turning.bisimilar_refl _), fun covers => ?_⟩
  obtain ⟨_, step, _⟩ := covers false true (show true = true ∧ true = true from ⟨rfl, rfl⟩)
  exact step

end Controls

/-! ## No test decides it -/

/-- The machine that computes every partial recursive function, as a definition. -/
noncomputable abbrev machine : GSLT.{0} := langGSLT partrecMachine

/-- The arrow that sends the constants to two programs. -/
noncomputable abbrev programs (first second : ℕ) : OperationalTranslation constants machine :=
  choose machine (probe first) (probe second)

/-- Some program does not end. -/
theorem endless : ∃ index, ¬ Halts (probe index) := by
  by_contra all
  push Not at all
  exact probe_halts_not_computable ((ComputablePred.of_eq (p := fun _ : ℕ => True)
    ⟨fun _ => .isTrue trivial, by simpa using Computable.const true⟩) fun index => by simp [all index])

/-- **A program behaves like one that does not end exactly if it does not end either.** -/
theorem alike_iff {index other : ℕ} (runs : ¬ Halts (probe other)) :
    machine.Bisimilar (probe index) (probe other) ↔ ¬ Halts (probe index) := by
  have step : ∀ a b : Pattern, machine.Step a b ↔ Reduces a b := fun a b => by
    rw [reduces_eq_generatedStep]
  rw [← reachesIrreducible_probe_iff_halts] at runs ⊢
  constructor
  · rintro ⟨relation, bisimulation, related⟩ ⟨last, path, final⟩
    refine runs ?_
    clear runs
    generalize probe index = here at path related
    generalize probe other = there at related ⊢
    induction path using Relation.ReflTransGen.head_induction_on generalizing there with
    | refl =>
      refine ⟨there, .refl, fun ⟨next, go⟩ => ?_⟩
      obtain ⟨next, go, _⟩ := bisimulation.2 related ((step _ _).mpr go)
      exact final ⟨next, (step _ _).mp go⟩
    | head go _ earlier =>
      obtain ⟨next, go, related⟩ := bisimulation.1 related ((step _ _).mpr go)
      obtain ⟨last, path, final⟩ := earlier next related
      exact ⟨last, .head ((step _ _).mp go) path, final⟩
  · intro runs'
    refine ⟨fun a b => ¬ ReachesIrreducible Reduces a ∧ ¬ ReachesIrreducible Reduces b,
      ⟨?_, ?_⟩, runs', runs⟩
    all_goals
      rintro a b ⟨one, two⟩ next go
      have go := (step _ _).mp go
    · have more : ∃ after, Reduces b after := by
        by_contra none
        exact two ⟨b, .refl, none⟩
      obtain ⟨after, last⟩ := more
      exact ⟨after, (step _ _).mpr last, fun ⟨final, path, still⟩ => one ⟨final, .head go path, still⟩,
        fun ⟨final, path, still⟩ => two ⟨final, .head last path, still⟩⟩
    · have more : ∃ after, Reduces a after := by
        by_contra none
        exact one ⟨a, .refl, none⟩
      obtain ⟨after, last⟩ := more
      exact ⟨after, (step _ _).mpr last, fun ⟨final, path, still⟩ => one ⟨final, .head last path, still⟩,
        fun ⟨final, path, still⟩ => two ⟨final, .head go path, still⟩⟩

/-- **No test decides whether points that behave alike stay alike.** The receiver is one definition, the source has two
constants and no steps, and only the program to which an arrow sends the first constant varies. -/
theorem no_test : ∃ other : ℕ, ¬ ComputablePred fun index : ℕ => (programs index other).KeepsAlike := by
  obtain ⟨other, runs⟩ := endless
  refine ⟨other, fun decided => probe_halts_not_computable ?_⟩
  exact decided.not.of_eq fun index => (not_congr (keeps_choose.trans (alike_iff runs))).trans not_not

end Mettapedia.GSLT.Compilation.Correctness.Observations.AlikeAlongArrows
