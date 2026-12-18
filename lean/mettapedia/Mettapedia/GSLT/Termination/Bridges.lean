module

public import Mettapedia.GSLT.Termination.Deferred
public import Mettapedia.GSLT.Termination.Hostings
public import Mettapedia.GSLT.Core.OperationalNormalizationControls
public import Mettapedia.GSLT.Compilation.Correctness.FilteredNormalForms
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus.Encodings.Criteria

/-!
# Connections to existing results

* **Divergence reflection in Gorla's sense.** Property 4 of Gorla, *Towards a unified approach to
  encodability and separation results for process calculi* (Information and Computation 208(9),
  2010), is `Encodings.DivergenceReflecting`. A system is a calculus in that sense once a success
  observation is chosen (`toCalculus`). A translation whose image is related to its input reflects
  divergence as soon as strong normalization is preserved (`divergenceReflecting_of_preserved`),
  in particular when silence stops at strongly normalizing sources
  (`divergenceReflecting_of_silence`) and for every termination exact relation
  (`TerminationExact.divergenceReflecting`).
* **A loop erased by zero-length implementations** is the existing clock with empty blocks
  (`OperationalNormalizationControls.zeroBlockTicks`): the target terminates and the source
  neither terminates nor may terminate (`zeroBlockTicks_erases_loop`), and the empty blocks are
  not a measured implementation for any measure (`zeroBlockTicks_not_measured`). This strengthens
  `positive_blocks_unavailable` from nonempty blocks to Leroy's star simulation.
* **Earlier statements as corollaries.** `OperationalCorrespondence.normalization_reflected` and
  the potential arguments of weak correspondences (`acc_of_acc`, `infinite_run_reflected`) follow
  from the general transfer theorems (`normalization_reflected_of_measured`,
  `acc_of_acc_of_ranked`, `infinite_run_reflected_of_exact`). Every weak correspondence also
  reads back the given infinite target run (`weak_infinite_run_read_back`), with hosted source
  self-loops allowed.
* **Normal forms of growing languages** are the states normal at arbitrarily late stages
  (`Growing.isNormalForm_iff_later`, from `RedexSupport.normal_iff`); the extension control fails
  this from stage one on (`Controls.Extension.realized_not_normal`). Both stay here rather than
  beside `Growing` and `Controls`, so that those modules do not depend on the compiler's normal
  form theory.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Termination

open _root_.CategoryTheory
open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.GSLT.IndexedOperational.OperationalColimits
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus.Encodings
  (Calculus DivergenceReflecting)

universe u v uW

/-! ## Divergence reflection in Gorla's sense -/

/-- A system as a calculus in Gorla's sense, with a chosen success observation and its equations
as the behavioural equivalence. -/
def toCalculus (S : GSLT.{u}) (success : S.Term → Prop) : Calculus.{u} :=
  ⟨S.Term, S.Step, success, S.Equiv⟩

theorem toCalculus_diverges_iff (S : GSLT.{u}) (success : S.Term → Prop) (x : S.Term) :
    (toCalculus S success).Diverges x ↔ Diverges S x :=
  Iff.rfl

/-- **Divergence reflection** for a translation whose image is related to its input, when strong
normalization is preserved. -/
theorem divergenceReflecting_of_preserved {A : GSLT.{u}} {B : GSLT.{v}}
    {related : A.Term → B.Term → Prop}
    (preserved : ∀ {a t}, related a t → StronglyNormalizing A a → StronglyNormalizing B t)
    (map : A.Term → B.Term) (image : ∀ a, related a (map a))
    (successA : A.Term → Prop) (successB : B.Term → Prop) :
    DivergenceReflecting (L := toCalculus A successA) (M := toCalculus B successB) map := by
  intro a diverges
  by_contra quiet
  have normalizing : StronglyNormalizing A a := (stronglyNormalizing_iff_not_diverges a).mpr quiet
  exact (stronglyNormalizing_iff_not_diverges (map a)).mp (preserved (image a) normalizing) diverges

/-- **Divergence reflection when silence stops** at strongly normalizing sources. -/
theorem divergenceReflecting_of_silence {A : GSLT.{u}} {B : GSLT.{v}} (R : OperationalReadback A B)
    (silence : ∀ {a t}, R.related a t → StronglyNormalizing A a →
      Acc (fun next state => Silent R a state next) t)
    (map : A.Term → B.Term) (image : ∀ a, R.related a (map a))
    (successA : A.Term → Prop) (successB : B.Term → Prop) :
    DivergenceReflecting (L := toCalculus A successA) (M := toCalculus B successB) map :=
  divergenceReflecting_of_preserved
    (fun here normalizing => stronglyNormalizing_preserved_of_silence R silence here normalizing)
    map image successA successB

/-- **A termination exact relation reflects divergence** along any translation into it. -/
theorem TerminationExact.divergenceReflecting {A : GSLT.{u}} {B : GSLT.{v}}
    {related : A.Term → B.Term → Prop} (exact : TerminationExact related)
    (map : A.Term → B.Term) (image : ∀ a, related a (map a))
    (successA : A.Term → Prop) (successB : B.Term → Prop) :
    DivergenceReflecting (L := toCalculus A successA) (M := toCalculus B successB) map :=
  divergenceReflecting_of_preserved (fun here normalizing => (exact.strong here).mp normalizing)
    map image successA successB

/-! ## A loop erased by zero-length implementations -/

open Mettapedia.GSLT.IndexedOperational.OperationalNormalizationControls
  (zeroBlockTicks target target_accessible clock_not_accessible)

theorem tick_diverges : Diverges GSLT.tickSystem () :=
  ⟨fun _ => (), rfl, fun _ => trivial⟩

/-- **A source loop erased by zero-length target implementations**: the target terminates; the
source neither terminates nor may terminate. -/
theorem zeroBlockTicks_erases_loop :
    zeroBlockTicks.related () () ∧ StronglyNormalizing target () ∧ WeaklyNormalizing target () ∧
      Diverges GSLT.tickSystem () ∧ ¬ WeaklyNormalizing GSLT.tickSystem () := by
  have normal : target.IsNormalForm () := fun ⟨_, impossible⟩ => impossible
  refine ⟨rfl, target_accessible, weaklyNormalizing_of_isNormalForm normal, tick_diverges, ?_⟩
  rintro ⟨n, _, stopped⟩
  exact stopped ⟨(), trivial⟩

/-- **The clock with empty blocks is not a measured implementation**, for any measure in any
well-founded preorder. -/
theorem zeroBlockTicks_not_measured {W : Type uW} [Preorder W] [WellFoundedLT W]
    (measure : GSLT.tickSystem.Term → W) :
    ¬ MeasuredImplementation zeroBlockTicks.related measure := by
  intro measured
  exact clock_not_accessible
    (stronglyNormalizing_reflected measured (rfl : zeroBlockTicks.related () ()) target_accessible)

/-! ## Earlier statements as corollaries -/

/-- `OperationalCorrespondence.normalization_reflected`, from measured implementation. -/
theorem normalization_reflected_of_measured {A : GSLT.{u}} {B : GSLT.{v}}
    (C : OperationalCorrespondence A B)
    (positiveForward : ∀ {origin after : A.Term} {current : B.Term},
      C.related origin current → A.Step origin after →
        ∃ final, ∃ path : ExecutionPath B current final, 0 < path.length ∧ C.related after final)
    {origin : A.Term} {current : B.Term} (related : C.related origin current)
    (normalizing : Acc (fun next state => B.Step state next) current) :
    Acc (fun after before => A.Step before after) origin :=
  stronglyNormalizing_reflected
    (PositiveImplementation.measured ((positiveImplementation_iff_paths C).mpr positiveForward)
      (fun _ => (0 : ℕ))) related normalizing

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting
  (WeakCorrespondence)

/-- `WeakCorrespondence.acc_of_acc`, from the ranked readback of its potential. -/
theorem acc_of_acc_of_ranked {A : GSLT.{u}} {B : GSLT.{v}} (C : WeakCorrespondence A B)
    {a : A.Term} (accessible : Acc (fun after before => A.Step before after) a) {t : B.Term}
    (related : C.related a t) : Acc (fun next state => B.Step state next) t :=
  stronglyNormalizing_preserved_of_ranked C.toCorrespondence.toOperationalReadback
    (Hostings.WeakCorrespondenceExactness.rankedReadback C) related accessible

/-- `WeakCorrespondence.infinite_run_reflected`, from termination exactness. -/
theorem infinite_run_reflected_of_exact {A : GSLT.{u}} {B : GSLT.{v}} (C : WeakCorrespondence A B)
    {a : A.Term} {t : B.Term} (related : C.related a t) (run : ℕ → B.Term) (starts : run 0 = t)
    (steps : ∀ i, B.Step (run i) (run (i + 1))) :
    ∃ sourceRun : ℕ → A.Term, sourceRun 0 = a ∧ ∀ i, A.Step (sourceRun i) (sourceRun (i + 1)) :=
  ((Hostings.WeakCorrespondenceExactness.terminationExact C).diverges_iff related).mpr
    ⟨run, starts, steps⟩

/-- **Every weak correspondence reads back the given infinite target run**, visiting related
states at strictly increasing times; hosted source self-loops are allowed. -/
theorem weak_infinite_run_read_back {A : GSLT.{u}} {B : GSLT.{v}} (C : WeakCorrespondence A B)
    {a : A.Term} (run : ℕ → B.Term) (start : C.related a (run 0))
    (steps : ∀ i, B.Step (run i) (run (i + 1))) :
    ∃ (sourceRun : ℕ → A.Term) (times : ℕ → ℕ), StrictMono times ∧ sourceRun 0 = a ∧
      (∀ i, A.Step (sourceRun i) (sourceRun (i + 1))) ∧
      ∀ i, C.related (sourceRun i) (run (times i)) :=
  infinite_run_read_back_of_ranked C.toCorrespondence.toOperationalReadback
    (Hostings.WeakCorrespondenceExactness.rankedReadback C) run start steps

/-! ## Normal forms of growing languages -/

open Mettapedia.GSLT.Compilation.Correctness.RedexSupport (normal_iff)

/-- **A class of a growing language is normal exactly when it is normal at arbitrarily late
stages.** -/
theorem Growing.isNormalForm_iff_later {X : Type} (G : Growing X) (x : X) :
    (theory G.diagram).IsNormalForm (G.cls x) ↔
      ∀ j, ∃ k, j ≤ k ∧ (G.diagram.obj k).theory.IsNormalForm x := by
  refine (normal_iff G.diagram (i := 0) x).trans ⟨fun later j => ?_, fun later j _ => ?_⟩
  · obtain ⟨k, g, normal⟩ := later j (homOfLE (Nat.zero_le j))
    exact ⟨k, leOfHom g, normal⟩
  · obtain ⟨k, le, normal⟩ := later j
    exact ⟨k, homOfLE le, normal⟩

/-- **The extension control fails it from stage one on**: no later stage is normal. -/
theorem Controls.Extension.realized_not_normal :
    ¬ (theory Controls.Extension.growing.diagram).IsNormalForm (Controls.Extension.growing.cls ()) := by
  intro normal
  obtain ⟨k, le, stageNormal⟩ :=
    (Growing.isNormalForm_iff_later Controls.Extension.growing ()).mp normal 1
  exact stageNormal ⟨(), lt_of_lt_of_le Nat.zero_lt_one le⟩

#print axioms divergenceReflecting_of_preserved
#print axioms divergenceReflecting_of_silence
#print axioms TerminationExact.divergenceReflecting
#print axioms zeroBlockTicks_erases_loop
#print axioms zeroBlockTicks_not_measured
#print axioms normalization_reflected_of_measured
#print axioms acc_of_acc_of_ranked
#print axioms infinite_run_reflected_of_exact
#print axioms weak_infinite_run_read_back
#print axioms Growing.isNormalForm_iff_later
#print axioms Controls.Extension.realized_not_normal

end Mettapedia.GSLT.Termination
