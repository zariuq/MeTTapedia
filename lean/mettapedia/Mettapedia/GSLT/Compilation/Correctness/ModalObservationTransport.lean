module

public import Mettapedia.GSLT.Compilation.Correctness.CompilationMorphisms
public import Mettapedia.GSLT.Compilation.Correctness.ModalCompilation

/-!
# S8: Modal observation transport through compilation and stage maps

Characterizes exactly which OSLF / Hennessy–Milner / reachability / inevitability modal
observations transfer through single-stage compilation (`A.source ≅ A.execution`), through
each of the three stage-morphism classes in `CompilationMorphisms` (`PathPreserving`,
`StepPreserving`, `Covered`) plus incoming-lifting `ModalCovered`, and through their
`IndDiagram` filtered colimits:

| Morphism class | `◇*` (`semanticReach`) | `◇₁` (`semanticDiamond`) | `□₁` (`allNext`) | `□*` (`mustReach`) | HM & `Bisim` | `■₁` (`semanticBox`) |
|---|---|---|---|---|---|---|
| Stage compilation `A.source ≅ A.execution` | `↔` | `↔` | `↔` | `↔` | `↔` | `↔` |
| `PathPreserving A B` | `→` | **NO** | **NO** | **NO** | **NO** | **NO** |
| `StepPreserving A B` | `→` | `→` (`←` fails) | `←` (`→` fails) | **NO** | **NO** | `←` (`→` fails) |
| `Covered A B` | `↔` | `↔` | `↔` | `↔` | `↔` | `←` (`→` iff `LiftsPredecessors`) |
| `ModalCovered A B` (`Covered` + `liftIncoming`) | `↔` | `↔` | `↔` | `↔` | `↔` | `↔` |

Each non-transfer boundary is witnessed by a concrete, choice-free counterexample in `Counterexamples`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ModalObservationTransport

open _root_.CategoryTheory
open scoped _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (Represents)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open Mettapedia.OSLF.Framework.LanguageIndexedModalFunctor (ModalTranslation)
open Mettapedia.GSLT
open Mettapedia.GSLT.Ultrainfinite (StepCover)
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.GSLT.IndexedOperational.OperationalColimits (Test)
open Mettapedia.GSLT.Compilation.Correctness.AuthoredStages (Stage)
open Mettapedia.GSLT.Compilation.Correctness.CompilationMorphisms
  (StageInterpretation StepPreserving PathPreserving Covered ind_step_carry ind_path_carry ind_covered_modal)

/-! ## Generic directional modal laws for operational translations -/

/-- Any `OperationalTranslation` lifts finite multi-step paths (`MultiStep`), hence transfers
existential reachability (`semanticReach`, `◇*`) forward. -/
theorem mapMultiStep {S T : GSLT.{0}}
    (f : OperationalTranslation S T) {x y : S.Term} (h : S.MultiStep x y) :
    T.MultiStep (f.mapTerm x) (f.mapTerm y) := by
  induction h with
  | refl z => exact .refl (f.mapTerm z)
  | step edge _ ih => exact .step (f.mapStep edge) ih

theorem preserves_semanticReach {S T : GSLT.{0}}
    (f : OperationalTranslation S T) (P : EquationPredicate T) (x : S.Term) :
    semanticReach S (f.equationMap.pullback P) x →
      f.equationMap.pullback (semanticReach T P) x := by
  rintro ⟨y, path, hy⟩
  exact ⟨f.mapTerm y, mapMultiStep f path, hy⟩

/-- Any `OperationalTranslation` pulls back the OSLF predecessor box (`semanticBox`, `■₁`)
contravariantly from target to source. -/
theorem semanticBox_of_map {S T : GSLT.{0}}
    (f : OperationalTranslation S T) (P : EquationPredicate T) (x : S.Term) :
    semanticBox T P (f.mapTerm x) → semanticBox S (f.equationMap.pullback P) x := by
  change gsltBox T P.val (f.mapTerm x) → gsltBox S (f.equationMap.pullback P).val x
  rw [gsltBox_spec, gsltBox_spec]
  exact fun h y edge => h (f.mapTerm y) (f.mapStep edge)

/-- Every `GSLT.MultiStep` in `S` is a step in `S.closure`, and vice versa when `P` is
equation-invariant: `semanticReach S P` is equivalent to `∃ y, S.closure.Step x y ∧ P y`. -/
theorem semanticReach_iff_closure_step {S : GSLT.{0}} (P : EquationPredicate S) (x : S.Term) :
    semanticReach S P x ↔ ∃ y, S.closure.Step x y ∧ P.val y :=
  ⟨fun ⟨y, path, hy⟩ => ⟨y, ⟨y, path, S.equations.iseqv.refl y⟩, hy⟩,
   fun ⟨_, ⟨r, path, eq⟩, hy⟩ => ⟨r, path, (P.property eq).mpr hy⟩⟩

/-! ## Part 1: Single-stage compilation preserves and reflects ALL modal observations -/

/-- Forward modal translation realizing compilation `A.source ≅ A.execution` (`mapTerm = id`). -/
def compileModal (A : Stage) : ModalTranslation A.source A.execution :=
  OperationalTheory.modal A.comparison

/-- Backward modal translation realizing readback `A.execution ≅ A.source` (`mapTerm = id`). -/
def readbackModal (A : Stage) : ModalTranslation A.execution A.source :=
  OperationalTheory.modal A.comparison.symm

/-- **Single-stage compilation modal adequacy:** across `A.source ≅ A.execution`, all five modal
operators (`semanticDiamond`, `semanticReach`, `allNext`, `mustReach`, and the right-adjoint
predecessor box `semanticBox`) commute bidirectionally. -/
theorem Stage.compile_modal_observations_iff (A : Stage)
    (P : EquationPredicate A.execution) (x : Pattern) :
    let Q := (compileModal A).toOperational.equationMap.pullback P
    (semanticDiamond A.source Q x ↔ semanticDiamond A.execution P x) ∧
    (semanticReach A.source Q x ↔ semanticReach A.execution P x) ∧
    (allNext Q x ↔ allNext P x) ∧
    (mustReach Q x ↔ mustReach P x) ∧
    (semanticBox A.source Q x ↔ semanticBox A.execution P x) :=
  ⟨(compileModal A).toCoveredTranslation.semanticDiamond_iff P x,
   (compileModal A).toCoveredTranslation.semanticReach_iff P x,
   (compileModal A).toCoveredTranslation.allNext_iff P x,
   (compileModal A).toCoveredTranslation.mustReach_iff P x,
   box_of_incoming (compileModal A) P x⟩

/-- **Single-stage compilation Hennessy–Milner, bisimilarity, and `Test` adequacy:** arbitrary
finitary modal formulas, observed bisimilarity, and finite operational tests commute bidirectionally
between `A.source` and `A.execution`. -/
theorem Stage.compile_hennessyMilner_and_test_iff {Atom : Type} (A : Stage)
    (V : Atom → EquationPredicate A.execution)
    (φ : Mettapedia.GSLT.HennessyMilner.Formula Atom Unit) (t : Test) (x y : Pattern) :
    ((logic V).sat φ x ↔ (logic ((compileModal A).toCoveredTranslation.valuation V)).sat φ x) ∧
    ((observed V).Bisimilar x y ↔
      (observed ((compileModal A).toCoveredTranslation.valuation V)).Bisimilar x y) ∧
    (t.holds A.source x y ↔ t.holds A.execution x y) :=
  ⟨(compileModal A).toCoveredTranslation.formula_iff V φ x,
   (compileModal A).toCoveredTranslation.observed_iff V x y,
   ⟨t.carry A.comparison.hom, t.carry A.comparison.inv⟩⟩

/-! ## Part 2: Exact modal transfer for each stage-morphism class -/

/-! ### Class 1: `PathPreserving A B` -/

/-- **Path-preserving modal transfer (single stage):**
A `PathPreserving` stage map transfers:
1. existential reachability (`semanticReach`, `◇*`) forward (`→`) on compiled executions,
2. the same reachability transfer on source theories (commuting strictly with `Stage.paths`),
3. closure-level universal successors (`allNext` on `closure`) and closure-level predecessor box
   (`semanticBox` on `closure`) backward (`←`).
(One-step `semanticDiamond` forward and `allNext` backward on primitive steps both FAIL; see
`Counterexamples.pathPreserving_fails_diamond_and_allNext`.) -/
theorem PathPreserving.modal_observations_transfer {A B : Stage} (f : PathPreserving A B)
    (P : EquationPredicate B.execution) (x : Pattern) :
    let Qexec : EquationPredicate A.execution :=
      ⟨fun z => P.val (f.mapTerm z), fun {_ _} h => P.property (f.compiledHom.mapEquiv h)⟩
    let Psrc : EquationPredicate B.source := (compileModal B).toOperational.equationMap.pullback P
    let Qsrc : EquationPredicate A.source := (compileModal A).toOperational.equationMap.pullback Qexec
    (semanticReach A.execution Qexec x → semanticReach B.execution P (f.mapTerm x)) ∧
    (semanticReach A.source Qsrc x → semanticReach B.source Psrc (f.mapTerm x)) ∧
    (∀ (Pc : EquationPredicate B.execution.closure),
      let Qc := (PathTheory.closure.map f.compiledHom).equationMap.pullback Pc
      (allNext Pc (f.mapTerm x) → allNext Qc x) ∧
      (semanticBox B.execution.closure Pc (f.mapTerm x) → semanticBox A.execution.closure Qc x)) := by
  dsimp only
  let Qexec : EquationPredicate A.execution :=
    ⟨fun z => P.val (f.mapTerm z), fun {_ _} h => P.property (f.compiledHom.mapEquiv h)⟩
  let Psrc : EquationPredicate B.source := (compileModal B).toOperational.equationMap.pullback P
  let Qsrc : EquationPredicate A.source := (compileModal A).toOperational.equationMap.pullback Qexec
  refine ⟨?_, ?_, fun Pc => ⟨?_, ?_⟩⟩
  · intro h
    obtain ⟨y, hStep, hy⟩ := (semanticReach_iff_closure_step Qexec x).mp h
    exact (semanticReach_iff_closure_step P (f.mapTerm x)).mpr ⟨f.mapTerm y, f.reach_compiled hStep, hy⟩
  · intro h
    obtain ⟨y, hStep, hy⟩ := (semanticReach_iff_closure_step Qsrc x).mp h
    exact (semanticReach_iff_closure_step Psrc (f.mapTerm x)).mpr ⟨f.mapTerm y, f.sourceHom.mapPath hStep, hy⟩
  · exact (PathTheory.closure.map f.compiledHom).allNext_of_map Pc x
  · exact semanticBox_of_map (PathTheory.closure.map f.compiledHom) Pc x

/-- **Path-preserving modal transfer on `IndDiagram AuthoredStages.Paths.Language`:**
building on `ind_path_carry`, any represented ind-morphism carries compiled reachability forward. -/
theorem ind_path_observations {X Y : IndDiagram AuthoredStages.Paths.Language}
    {m : X.value ⟶ Y.value} {i j : X.I} {u v : Y.I}
    (f : PathPreserving (X.F.obj i) (Y.F.obj u))
    (g : PathPreserving (X.F.obj j) (Y.F.obj v))
    (repL : Represents m i u f.toPathsHom)
    (repR : Represents m j v g.toPathsHom)
    (x y : Pattern) :
    IndexedOperational.OperationalColimits.Reduction (AuthoredStages.Paths.system X)
      (AuthoredStages.Paths.atStage X i x) (AuthoredStages.Paths.atStage X j y) →
    IndexedOperational.OperationalColimits.Reduction (AuthoredStages.Paths.system Y)
      (AuthoredStages.Paths.atStage Y u (f.mapTerm x))
      (AuthoredStages.Paths.atStage Y v (g.mapTerm y)) :=
  ind_path_carry f g repL repR x y

/-! ### Class 2: `StepPreserving A B` -/

/-- **Step-preserving modal transfer (single stage):**
A `StepPreserving` stage map transfers:
1. one-step existential `semanticDiamond` (`◇₁`) forward (`→`),
2. existential reachability `semanticReach` (`◇*`) forward (`→`),
3. universal next `allNext` (`□₁`) backward (`←`),
4. predecessor box `semanticBox` (`■₁`) backward (`←`),
5. finite positive tests `Test` forward (`→`),
and all five transfers commute identically with compilation `A.source ≅ A.execution` and
`B.source ≅ B.execution` via `f.compile_square`.
(Forward `allNext`, forward `mustReach`, and backward `semanticDiamond`/`semanticReach` all FAIL;
see `Counterexamples.stepPreserving_fails_allNext_must_and_converse_diamond`.) -/
theorem StepPreserving.modal_observations_transfer {A B : Stage} (f : StepPreserving A B)
    (P : EquationPredicate B.execution) (t : Test) (x y : Pattern) :
    let Q := f.compiledHom.equationMap.pullback P
    (semanticDiamond A.execution Q x → semanticDiamond B.execution P (f.mapTerm x)) ∧
    (semanticReach A.execution Q x → semanticReach B.execution P (f.mapTerm x)) ∧
    (allNext P (f.mapTerm x) → allNext Q x) ∧
    (semanticBox B.execution P (f.mapTerm x) → semanticBox A.execution Q x) ∧
    (t.holds A.execution x y → t.holds B.execution (f.mapTerm x) (f.mapTerm y)) :=
  ⟨f.compiledHom.preserves_semanticDiamond P x,
   preserves_semanticReach f.compiledHom P x,
   f.compiledHom.allNext_of_map P x,
   semanticBox_of_map f.compiledHom P x,
   t.carry f.compiledHom⟩

/-- **Step-preserving source/compiled transfer agreement:** the source-side modal transfer of `f`
agrees with the compiled-side transfer via `Stage.compile_modal_observations_iff`. -/
theorem StepPreserving.modal_observations_compile_commute {A B : Stage} (f : StepPreserving A B)
    (P : EquationPredicate B.execution) (x : Pattern) :
    let Psrc := (compileModal B).toOperational.equationMap.pullback P
    let Qsrc := f.sourceHom.equationMap.pullback Psrc
    (semanticDiamond A.source Qsrc x → semanticDiamond B.source Psrc (f.mapTerm x)) ∧
    (semanticReach A.source Qsrc x → semanticReach B.source Psrc (f.mapTerm x)) ∧
    (allNext Psrc (f.mapTerm x) → allNext Qsrc x) ∧
    (semanticBox B.source Psrc (f.mapTerm x) → semanticBox A.source Qsrc x) := by
  let Psrc := (compileModal B).toOperational.equationMap.pullback P
  exact ⟨f.sourceHom.preserves_semanticDiamond Psrc x,
    preserves_semanticReach f.sourceHom Psrc x,
    f.sourceHom.allNext_of_map Psrc x,
    semanticBox_of_map f.sourceHom Psrc x⟩

/-- **Step-preserving modal transfer on `IndDiagram AuthoredStages.Language`:**
extends `ind_step_carry` to the full realized colimit transport `act := transport AuthoredStages.program m`:
`semanticDiamond` (`→`), `semanticReach` (`→`), `allNext` (`←`), `semanticBox` (`←`), and `Test` (`→`). -/
theorem ind_step_observations {X Y : IndDiagram AuthoredStages.Language}
    {m : X.value ⟶ Y.value} {i : X.I} {j : Y.I}
    (f : StepPreserving (X.F.obj i) (Y.F.obj j))
    (rep : Represents m i j f.toStageHom)
    (P : EquationPredicate (IndexedOperational.OperationalColimits.theory (AuthoredStages.system Y)))
    (t : Test) (x y : Pattern) :
    let S := IndexedOperational.OperationalColimits.theory (AuthoredStages.system X)
    let T := IndexedOperational.OperationalColimits.theory (AuthoredStages.system Y)
    let act := IndexedOperational.OperationalColimits.transport AuthoredStages.program m
    let Q := act.equationMap.pullback P
    let ux := AuthoredStages.atStage X i x
    let vy := AuthoredStages.atStage Y j (f.mapTerm x)
    (semanticDiamond S Q ux → semanticDiamond T P vy) ∧
    (semanticReach S Q ux → semanticReach T P vy) ∧
    (allNext P vy → allNext Q ux) ∧
    (semanticBox T P vy → semanticBox S Q ux) ∧
    (t.holds S ux (AuthoredStages.atStage X i y) →
      t.holds T vy (AuthoredStages.atStage Y j (f.mapTerm y))) := by
  have hMap : (IndexedOperational.OperationalColimits.transport AuthoredStages.program m).mapTerm
      (AuthoredStages.atStage X i x) = AuthoredStages.atStage Y j (f.mapTerm x) := by
    unfold AuthoredStages.atStage AuthoredStages.system
    erw [IndexedOperational.OperationalColimits.transport_inject AuthoredStages.program rep]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ind_step_carry f rep t x y⟩
  · intro h; rw [← hMap]; exact (IndexedOperational.OperationalColimits.transport AuthoredStages.program m).preserves_semanticDiamond P _ h
  · intro h; rw [← hMap]; exact preserves_semanticReach (IndexedOperational.OperationalColimits.transport AuthoredStages.program m) P _ h
  · intro h; rw [← hMap] at h; exact (IndexedOperational.OperationalColimits.transport AuthoredStages.program m).allNext_of_map P _ h
  · intro h; rw [← hMap] at h; exact semanticBox_of_map (IndexedOperational.OperationalColimits.transport AuthoredStages.program m) P _ h

/-! ### Class 3: `Covered A B` and Incoming-Lifting `ModalCovered A B` -/

/-- **Covered modal transfer (single stage, building on `Covered.modal_observations_iff`):**
A `Covered` stage map transfers:
1. `semanticDiamond` (`◇₁`), `semanticReach` (`◇*`), `allNext` (`□₁`), and `mustReach` (`□*`)
   bidirectionally (`↔`) on both compiled executions and source theories,
2. arbitrary finite Hennessy–Milner formulas and observed bisimilarity bidirectionally (`↔`),
3. predecessor box `semanticBox` (`■₁`) backward (`←`) unconditionally, and bidirectionally (`↔`)
   *if and only if* `LiftsPredecessors f.compiledHom.toOperational`.
(Forward `semanticBox` FAILS without `LiftsPredecessors`; see `Counterexamples.covered_fails_forward_semanticBox`.) -/
theorem Covered.modal_observations_complete {Atom : Type} {A B : Stage} (f : Covered A B)
    (P : EquationPredicate B.execution) (V : Atom → EquationPredicate B.execution)
    (φ : Mettapedia.GSLT.HennessyMilner.Formula Atom Unit) (x y : Pattern) :
    let Q := f.compiledHom.toOperational.equationMap.pullback P
    (semanticDiamond A.execution Q x ↔ semanticDiamond B.execution P (f.mapTerm x)) ∧
    (semanticReach A.execution Q x ↔ semanticReach B.execution P (f.mapTerm x)) ∧
    (allNext Q x ↔ allNext P (f.mapTerm x)) ∧
    (mustReach Q x ↔ mustReach P (f.mapTerm x)) ∧
    ((logic V).sat φ (f.mapTerm x) ↔ (logic (f.compiledHom.valuation V)).sat φ x) ∧
    ((observed V).Bisimilar (f.mapTerm x) (f.mapTerm y) ↔
      (observed (f.compiledHom.valuation V)).Bisimilar x y) ∧
    (semanticBox B.execution P (f.mapTerm x) → semanticBox A.execution Q x) ∧
    ((∀ (R : EquationPredicate B.execution) (z : Pattern),
        semanticBox A.execution (f.compiledHom.toOperational.equationMap.pullback R) z ↔
          semanticBox B.execution R (f.mapTerm z)) ↔
      LiftsPredecessors f.compiledHom.toOperational) := by
  let m := f.modal_observations_iff P x
  let hm := f.hennessyMilner_and_bisim_iff V φ x y
  exact ⟨m.1, m.2.1, m.2.2.1, m.2.2.2, hm.1, hm.2,
    semanticBox_of_map f.compiledHom.toOperational P x,
    box_iff_lifts f.compiledHom.toOperational⟩

/-- **Covered modal transfer on `IndDiagram AuthoredStages.Covered.Language`**
(building directly on `ind_covered_modal`): all four forward modalities, arbitrary finite
Hennessy–Milner formulas, and observed bisimilarity commute bidirectionally on the realized
compiled colimit, while `semanticBox` transfers backward and is exact iff `LiftsPredecessors`. -/
theorem ind_covered_observations {Atom : Type}
    {X Y : IndDiagram AuthoredStages.Covered.Language} (m : X.value ⟶ Y.value)
    (P : EquationPredicate (IndexedOperational.OperationalColimits.theory (AuthoredStages.Covered.system Y)))
    (V : Atom → EquationPredicate (IndexedOperational.OperationalColimits.theory (AuthoredStages.Covered.system Y)))
    (φ : Mettapedia.GSLT.HennessyMilner.Formula Atom Unit)
    (x y : IndexedOperational.OperationalColimits.Term (AuthoredStages.Covered.system X)) :
    let S := IndexedOperational.OperationalColimits.theory (AuthoredStages.Covered.system X)
    let T := IndexedOperational.OperationalColimits.theory (AuthoredStages.Covered.system Y)
    let act := AuthoredStages.Covered.action m
    let Q := act.toOperational.equationMap.pullback P
    (semanticDiamond S Q x ↔ semanticDiamond T P (act.mapTerm x)) ∧
    (semanticReach S Q x ↔ semanticReach T P (act.mapTerm x)) ∧
    (allNext Q x ↔ allNext P (act.mapTerm x)) ∧
    (mustReach Q x ↔ mustReach P (act.mapTerm x)) ∧
    ((logic V).sat φ (act.mapTerm x) ↔ (logic (act.valuation V)).sat φ x) ∧
    ((observed V).Bisimilar (act.mapTerm x) (act.mapTerm y) ↔
      (observed (act.valuation V)).Bisimilar x y) ∧
    (semanticBox T P (act.mapTerm x) → semanticBox S Q x) ∧
    ((∀ (R : EquationPredicate T) (z : IndexedOperational.OperationalColimits.Term (AuthoredStages.Covered.system X)),
        semanticBox S (act.toOperational.equationMap.pullback R) z ↔ semanticBox T R (act.mapTerm z)) ↔
      LiftsPredecessors act.toOperational) := by
  let base := ind_covered_modal m P x
  let act := AuthoredStages.Covered.action m
  exact ⟨base.1, base.2.1, base.2.2.1, base.2.2.2,
    act.formula_iff V φ x,
    act.observed_iff V x y,
    semanticBox_of_map act.toOperational P x,
    box_iff_lifts act.toOperational⟩

/-- **Class 3+ (`ModalCovered A B`):** a `Covered` stage morphism that additionally lifts incoming
target steps at image states (`liftIncoming`), making the right-adjoint predecessor box
`semanticBox` (`■₁`) bidirectional as well. -/
structure ModalCovered (A B : Stage) extends Covered A B where
  liftIncoming : ∀ {x y}, B.source.Step y (mapTerm x) → ∃ z, A.source.Step z x ∧ mapTerm z = y

namespace ModalCovered

/-- Compiled modal translation `A.execution → B.execution` in `ModallyCoveredTheory`. -/
def compiledModal {A B : Stage} (f : ModalCovered A B) :
    ModalTranslation A.execution B.execution where
  toCoveredTranslation := f.toCovered.compiledHom
  liftIncoming h := by
    obtain ⟨z, hz, eq⟩ := f.liftIncoming ((B.fires_iff _ _).mp h)
    exact ⟨z, (A.fires_iff _ _).mpr hz, eq⟩

/-- Source modal translation `A.source → B.source` in `ModallyCoveredTheory`. -/
def sourceModal {A B : Stage} (f : ModalCovered A B) :
    ModalTranslation A.source B.source where
  toCoveredTranslation := f.toCovered.sourceHom
  liftIncoming := f.liftIncoming

/-- **Modal compile-on-morphisms square:** compilation commutes strictly with `ModalCovered` maps
in `ModallyCoveredTheory`. -/
theorem compile_square {A B : Stage} (f : ModalCovered A B) :
    (OperationalTheory.modalIso A.comparison).hom ≫ f.compiledModal =
      f.sourceModal ≫ (OperationalTheory.modalIso B.comparison).hom :=
  ModalTranslation.ext rfl

/-- **All five modal operators commute bidirectionally** across `ModalCovered A B`, including
the right-adjoint predecessor box `semanticBox` (`■₁`). -/
theorem all_five_modal_observations_iff {A B : Stage} (f : ModalCovered A B)
    (P : EquationPredicate B.execution) (x : Pattern) :
    let Q := f.compiledHom.toOperational.equationMap.pullback P
    (semanticDiamond A.execution Q x ↔ semanticDiamond B.execution P (f.mapTerm x)) ∧
    (semanticReach A.execution Q x ↔ semanticReach B.execution P (f.mapTerm x)) ∧
    (allNext Q x ↔ allNext P (f.mapTerm x)) ∧
    (mustReach Q x ↔ mustReach P (f.mapTerm x)) ∧
    (semanticBox A.execution Q x ↔ semanticBox B.execution P (f.mapTerm x)) := by
  let base := f.toCovered.modal_observations_iff P x
  exact ⟨base.1, base.2.1, base.2.2.1, base.2.2.2, box_of_incoming f.compiledModal P x⟩

/-- View a `ModalCovered` morphism as an arrow in `ModalCompilation.Language AuthoredStages.operational`. -/
def toModalHom {A B : ModalCompilation.Language AuthoredStages.operational}
    (f : ModalCovered A B) : A ⟶ B :=
  ⟨f.sourceModal⟩

end ModalCovered

/-- **Incoming-lifting modal transfer on `IndDiagram (ModalCompilation.Language AuthoredStages.operational)`**
(directly specializing `ModalCompilation.modal_at`): every represented `ModalCovered` ind-morphism
transfers all five modal operators (`semanticDiamond`, `semanticReach`, `allNext`, `mustReach`, and
`semanticBox`) bidirectionally on the realized compiled colimit. -/
theorem ind_modal_observations
    {X Y : IndDiagram (ModalCompilation.Language AuthoredStages.operational)}
    {m : X.value ⟶ Y.value} {i : X.I} {j : Y.I}
    (f : ModalCovered (X.F.obj i) (Y.F.obj j))
    (rep : Represents m i j f.toModalHom)
    (x : Pattern)
    (P : EquationPredicate (IndexedOperational.OperationalColimits.theory
      (ModalCompilation.system (T := fun A : Stage => ⟨A.execution⟩) AuthoredStages.Stage.comparison Y))) :
    let equiv := AuthoredStages.Stage.comparison
    let U := IndexedOperational.OperationalColimits.theory (ModalCompilation.system (T := fun A : Stage => ⟨A.execution⟩) equiv X)
    let V := IndexedOperational.OperationalColimits.theory (ModalCompilation.system (T := fun A : Stage => ⟨A.execution⟩) equiv Y)
    let act := ModalCompilation.action (T := fun A : Stage => ⟨A.execution⟩) equiv m
    let Q := act.toOperational.equationMap.pullback P
    let u := IndexedOperational.OperationalColimits.inject (ModalCompilation.system (T := fun A : Stage => ⟨A.execution⟩) equiv X) i x
    let v := IndexedOperational.OperationalColimits.inject (ModalCompilation.system (T := fun A : Stage => ⟨A.execution⟩) equiv Y) j (f.mapTerm x)
    (semanticDiamond U Q u ↔ semanticDiamond V P v) ∧
    (semanticReach U Q u ↔ semanticReach V P v) ∧
    (allNext Q u ↔ allNext P v) ∧
    (mustReach Q u ↔ mustReach P v) ∧
    (semanticBox U Q u ↔ semanticBox V P v) := by
  dsimp only
  have hBase := ModalCompilation.modal_at (T := fun A : Stage => ⟨A.execution⟩)
    AuthoredStages.Stage.comparison rep x P
  have hAt : (ModalCompilation.action (T := fun A : Stage => ⟨A.execution⟩)
      AuthoredStages.Stage.comparison m).mapTerm
      (IndexedOperational.OperationalColimits.inject
        (ModalCompilation.system (T := fun A : Stage => ⟨A.execution⟩)
          AuthoredStages.Stage.comparison X) i x) =
      IndexedOperational.OperationalColimits.inject
        (ModalCompilation.system (T := fun A : Stage => ⟨A.execution⟩)
          AuthoredStages.Stage.comparison Y) j (f.mapTerm x) :=
    ModalCompilation.action_at (T := fun A : Stage => ⟨A.execution⟩)
      AuthoredStages.Stage.comparison rep x
  refine ⟨hBase.1, ?_, hBase.2.2.1, hBase.2.2.2, hBase.2.1⟩
  rw [← hAt]
  exact (ModalCompilation.action (T := fun A : Stage => ⟨A.execution⟩)
    AuthoredStages.Stage.comparison m).toCoveredTranslation.semanticReach_iff P _

/-! ## Part 3: Strict Counterexamples for Non-Transferring Modalities (Choice-Free) -/

namespace Counterexamples

open CompilationMorphisms.Controls (TwoStepState SrcOneStep TgtTwoStep pathSrc pathTgt doublingPathMap)

/-- **Counterexample 1 (`PathPreserving` fails `semanticDiamond` forward AND `allNext` backward):**
Along `doublingPathMap : PathTranslation pathSrc pathTgt` (`a ~> b` mapped to `a ~> m ~> b`):
1. Existential reachability `semanticReach` (`◇*`) transfers (`a` reaches `b` in both).
2. One-step `semanticDiamond` (`◇₁`) FAILS forward: `a` reaches `b` in 1 step in `pathSrc`,
   yet NOT in 1 step in `pathTgt` (where the only 1-step successor of `a` is `m ≠ b`).
3. Universal next `allNext` (`□₁`) FAILS backward: every 1-step successor of `a` in `pathTgt`
   equals `m`, yet NOT in `pathSrc` (where `a ~> b` and `b ≠ m`). -/
theorem pathPreserving_fails_diamond_and_allNext :
    let P_b : EquationPredicate pathTgt := ⟨fun s => s = .b, fun {_ _} h => by subst h; rfl⟩
    let Q_b : EquationPredicate pathSrc := ⟨fun s => doublingPathMap.mapTerm s = .b, fun {_ _} h => by subst h; rfl⟩
    let P_m : EquationPredicate pathTgt := ⟨fun s => s = .m, fun {_ _} h => by subst h; rfl⟩
    let Q_m : EquationPredicate pathSrc := ⟨fun s => doublingPathMap.mapTerm s = .m, fun {_ _} h => by subst h; rfl⟩
    (semanticReach pathSrc Q_b .a ∧ semanticReach pathTgt P_b (doublingPathMap.mapTerm .a)) ∧
    (semanticDiamond pathSrc Q_b .a ∧ ¬ semanticDiamond pathTgt P_b (doublingPathMap.mapTerm .a)) ∧
    (allNext P_m (doublingPathMap.mapTerm .a) ∧ ¬ allNext Q_m .a) := by
  refine ⟨⟨⟨.b, .step .jump (.refl _), rfl⟩, ⟨.b, .step .first (.step .second (.refl _)), rfl⟩⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (gsltDiamond_spec pathSrc _ .a).mpr ⟨.b, .jump, rfl⟩
  · intro h
    obtain ⟨y, hy, hEq⟩ := (gsltDiamond_spec pathTgt _ .a).mp h
    cases hy
    cases hEq
  · intro y hy
    cases hy
    rfl
  · intro h
    have hm : TwoStepState.b = TwoStepState.m := h .b .jump
    cases hm

/-! ### Counterexample 2: `StepPreserving` fails forward `allNext`, forward `mustReach`, and backward `semanticDiamond`/`semanticReach` -/

inductive BranchState where
  | a | ok | bad
  deriving DecidableEq

inductive BranchSrcStep : BranchState → BranchState → Prop where
  | good : BranchSrcStep .a .ok

inductive BranchTgtStep : BranchState → BranchState → Prop where
  | good : BranchTgtStep .a .ok
  | fail : BranchTgtStep .a .bad

def branchSrc : GSLT.{0} := equalityGSLT BranchState BranchSrcStep
def branchTgt : GSLT.{0} := equalityGSLT BranchState BranchTgtStep

/-- Valid `OperationalTranslation` (step-preserving embedding): every source step `a ~> ok` maps
to `a ~> ok`, while target adds an extra failing branch `a ~> bad`. -/
def branchingStepMap : OperationalTranslation branchSrc branchTgt where
  mapTerm := id
  mapEquiv h := h
  mapStep h := by cases h; exact .good

private theorem branchSrc_ne_bad {u v : BranchState}
    (path : branchSrc.MultiStep u v) : u ≠ .bad → v ≠ .bad :=
  GSLT.MultiStep.rec (S := branchSrc)
    (motive := fun u v _ => u ≠ .bad → v ≠ .bad)
    (fun _ hu => hu)
    (fun step _ ih _ => by cases step; exact ih (fun h => by cases h))
    path

/-- **Counterexample 2 (`StepPreserving` fails forward `allNext`, forward `mustReach`, and
converse `semanticDiamond`/`semanticReach`):**
1. `allNext` (`□₁`) and `mustReach` (`□*`) hold at `a` in `branchSrc` for `P_ok := (· = .ok)`,
   yet BOTH FAIL at `a` in `branchTgt` (because `a ~> bad` deadlocks at `bad ≠ ok`).
2. `semanticDiamond` (`◇₁`) and `semanticReach` (`◇*`) hold at `a` in `branchTgt` for
   `P_bad := (· = .bad)`, yet BOTH FAIL at `a` in `branchSrc` (no reflection).
3. `branchingStepMap` cannot be upgraded to a `StepCover`. -/
theorem stepPreserving_fails_allNext_must_and_converse_diamond :
    let P_ok : EquationPredicate branchTgt := ⟨fun s => s = .ok, fun {_ _} h => by subst h; rfl⟩
    let Q_ok := branchingStepMap.equationMap.pullback P_ok
    let P_bad : EquationPredicate branchTgt := ⟨fun s => s = .bad, fun {_ _} h => by subst h; rfl⟩
    let Q_bad := branchingStepMap.equationMap.pullback P_bad
    (allNext Q_ok .a ∧ ¬ allNext P_ok (branchingStepMap.mapTerm .a)) ∧
    (mustReach Q_ok .a ∧ ¬ mustReach P_ok (branchingStepMap.mapTerm .a)) ∧
    (semanticDiamond branchTgt P_bad (branchingStepMap.mapTerm .a) ∧ ¬ semanticDiamond branchSrc Q_bad .a) ∧
    (semanticReach branchTgt P_bad (branchingStepMap.mapTerm .a) ∧ ¬ semanticReach branchSrc Q_bad .a) ∧
    ¬ Nonempty (StepCover branchSrc branchTgt branchingStepMap.mapTerm) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro y hy; cases hy; rfl
  · intro h; exact absurd (h .bad .fail) (fun e => by cases e)
  · exact .progress ⟨.ok, .good⟩ (fun y hy => by cases hy; exact .hit rfl)
  · intro h
    cases h with
    | hit hEq => cases hEq
    | progress _ next =>
        have hBad := next .bad .fail
        cases hBad with
        | hit hEq => cases hEq
        | progress en _ => obtain ⟨z, hz⟩ := en; cases hz
  · exact (gsltDiamond_spec branchTgt _ .a).mpr ⟨.bad, .fail, rfl⟩
  · intro h
    obtain ⟨y, hy, hEq⟩ := (gsltDiamond_spec branchSrc _ .a).mp h
    cases hy; cases hEq
  · exact ⟨.bad, .step .fail (.refl _), rfl⟩
  · rintro ⟨y, path, hEq⟩
    exact branchSrc_ne_bad path (fun h => by cases h) hEq
  · rintro ⟨cov⟩
    obtain ⟨z, hz, hEq⟩ := cov.liftStep (sourceTerm := .a) (targetTerm := .bad) .fail
    cases hz
    cases hEq

/-! ### Counterexample 3: `Covered` fails forward `semanticBox` (`■₁`) without `LiftsPredecessors` -/

inductive PredState where
  | b | c
  deriving DecidableEq

inductive PredTgtStep : PredState → PredState → Prop where
  | enter : PredTgtStep .b .c

def isolatedSrc : GSLT.{0} := equalityGSLT Unit (fun _ _ => False)
def incomingTgt : GSLT.{0} := equalityGSLT PredState PredTgtStep

/-- Valid `CoveredTranslation`: sends the isolated terminal state `()` to the terminal state `.c`
of `b ~> c`. Outgoing steps are covered vacuously, while target has an incoming step `b ~> c`. -/
def terminalCovered : CoveredTranslation isolatedSrc incomingTgt where
  mapTerm _ := .c
  mapEquiv _ := rfl
  cover :=
    { mapStep := fun h => False.elim h
      liftStep := fun h => by cases h }

/-- **Counterexample 3 (`Covered` fails forward `semanticBox` (`■₁`)):**
Along `terminalCovered : CoveredTranslation isolatedSrc incomingTgt`:
1. All four forward modalities (`semanticDiamond`, `semanticReach`, `allNext`, `mustReach`)
   commute bidirectionally (`↔`).
2. For `P_c := (· = .c)`, `semanticBox isolatedSrc (pull P_c) ()` holds vacuously, YET
   `¬ semanticBox incomingTgt P_c (terminalCovered.mapTerm ())` (because `b ~> c` has `b ≠ c`).
3. Equivalently, `¬ LiftsPredecessors terminalCovered.toOperational`. -/
theorem covered_fails_forward_semanticBox :
    let P_c : EquationPredicate incomingTgt := ⟨fun s => s = .c, fun {_ _} h => by subst h; rfl⟩
    let Q_c := terminalCovered.toOperational.equationMap.pullback P_c
    ((semanticDiamond isolatedSrc Q_c () ↔ semanticDiamond incomingTgt P_c (terminalCovered.mapTerm ())) ∧
     (semanticReach isolatedSrc Q_c () ↔ semanticReach incomingTgt P_c (terminalCovered.mapTerm ())) ∧
     (allNext Q_c () ↔ allNext P_c (terminalCovered.mapTerm ())) ∧
     (mustReach Q_c () ↔ mustReach P_c (terminalCovered.mapTerm ()))) ∧
    (semanticBox isolatedSrc Q_c () ∧ ¬ semanticBox incomingTgt P_c (terminalCovered.mapTerm ())) ∧
    ¬ LiftsPredecessors terminalCovered.toOperational := by
  refine ⟨⟨terminalCovered.semanticDiamond_iff _ (), terminalCovered.semanticReach_iff _ (),
      terminalCovered.allNext_iff _ (), terminalCovered.mustReach_iff _ ()⟩,
    ⟨?_, ?_⟩, ?_⟩
  · exact (gsltBox_spec isolatedSrc _ ()).mpr (fun _ h => False.elim h)
  · intro h
    have hEq : PredState.b = PredState.c := (gsltBox_spec incomingTgt _ .c).mp h .b .enter
    cases hEq
  · intro hLift
    obtain ⟨_, hStep, _⟩ := hLift () .b .enter
    exact False.elim hStep

end Counterexamples

#print axioms Stage.compile_modal_observations_iff
#print axioms Stage.compile_hennessyMilner_and_test_iff
#print axioms PathPreserving.modal_observations_transfer
#print axioms ind_path_observations
#print axioms StepPreserving.modal_observations_transfer
#print axioms StepPreserving.modal_observations_compile_commute
#print axioms ind_step_observations
#print axioms Covered.modal_observations_complete
#print axioms ind_covered_observations
#print axioms ModalCovered.compile_square
#print axioms ModalCovered.all_five_modal_observations_iff
#print axioms ind_modal_observations
#print axioms Counterexamples.pathPreserving_fails_diamond_and_allNext
#print axioms Counterexamples.stepPreserving_fails_allNext_must_and_converse_diamond
#print axioms Counterexamples.covered_fails_forward_semanticBox

end Mettapedia.GSLT.Compilation.Correctness.ModalObservationTransport
