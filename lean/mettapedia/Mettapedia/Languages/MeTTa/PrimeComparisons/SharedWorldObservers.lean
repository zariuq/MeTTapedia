module

public import Mettapedia.GSLT.Dynamics.SearchStrategySubstitution
public import Mettapedia.Logic.Metaphysics.UltrainfiniteSequencing
public import Mettapedia.Languages.MeTTa.PrimeComparisons.ObserverRealizability

/-!
# A shared-input criterion for the existing observer language

The tests use only possible replies attainable on countable samples
covering each finite report prefix. No total program is assumed at the
start. The conclusion concerns the four-operation numerical observer
interface, not arbitrary languages, or mutable inputs during a dialogue.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.SharedWorldObservers

open Mettapedia.Logic.Metaphysics.Ultrainfinite JointObservation
open Mettapedia.TypeTheory.Calculi.SingleBaseSTLC.IntrinsicSTT Observer
open ObserverPrograms
open Mettapedia.GSLT.Dynamics ObservableSearch SearchStrategySubstitution

variable {X : Type} (m : X → Tape) (f : X → ℕ)

/-- Every individually reliable second observation must still be
reproducible at the same sample point as the first. -/
def shares :=
  ∀ g : X → Bool, reliableOn m g → reliableOn m (fun x => (f x,g x))

theorem operational [TopologicalSpace X] [CompactSpace X] (hm : Continuous m) :
    shares m f ↔ ∃ p : Client, ∀ x n, Answers p (m x) n ↔ f x = n := by
  rw [shares,realizable hm]
  constructor
  · rintro ⟨d,h⟩
    exact ⟨reify d,fun x n => by rw [synthesis,h]⟩
  rintro ⟨p,h⟩
  refine ⟨compile p,fun x => ?_⟩
  rw [run_compile]
  exact (answers_iff p (m x) (f x)).mp ((h x _).mpr rfl)

/-- The same criterion using derivations replayed against the actual
world, instead of asking the occurrence machine to run. -/
theorem judgment [TopologicalSpace X] [CompactSpace X] (hm : Continuous m) :
    shares m f ↔ ∃ p : Client, ∀ x n,
      (x,n) ∈ ObserverRealizability.replay m (ObserverRealizability.record p) ↔ f x = n := by
  rw [operational m f hm]
  exact exists_congr fun p => forall_congr' fun x => forall_congr' fun n =>
    iff_congr (ObserverRealizability.routes m p x n).1.symm Iff.rfl

/-- With one light at an arbitrary finite time, every prefix-complete
sample is already exhaustive. Reliable pairing then costs nothing, but
there need not be a uniform finite program. -/
def light (w i : ℕ) := decide (i = w)

theorem noncompact :
    shares light id ∧ ¬ ∃ p : Client, ∀ x n, Answers p (light x) n ↔ x = n := by
  constructor
  · intro _ _ D _ rich n x
    obtain ⟨y,mem,h⟩ := rich (x+1) x
    have e : y = x := by
      simpa [light,eq_comm] using depth_eq_depth_iff.mp h x (Nat.lt_succ_self _)
    subst y
    exact ⟨x,mem,rfl,rfl⟩
  rintro ⟨p,h⟩
  apply Reports.one_light.2.2.2
  exact ⟨compile p,fun x => (run_compile p (light x)).trans
    ((answers_iff p (light x) x).mp ((h x x).mpr rfl))⟩

/-- Two worlds with identical public reports cannot be separated by a
universally shareable question, even without compactness. -/
theorem hidden {x y : X} (agree : m x = m y) (different : f x ≠ f y) :
    ¬ shares m f := fun good => different (same_report (pair_report_iff.mp good) agree)

theorem probe_shares (i : ℕ) :
    shares (id : Tape → Tape) (fun x => (x i).toNat) := by
  apply (operational _ _ continuous_id).mpr
  refine ⟨probe (numeral i),?_⟩
  intro x n
  rw [answers_iff,meaning,← run_compile,compile_probe]
  cases h : x i <;> simp [DecisionTree.run,h]

/-- Requiring compatibility only with the partners already in the
language is weaker than compatibility with all reliable reports. -/
noncomputable def exceptional (x : Tape) := (accepts false x).toNat

theorem finite_partners (p : Client) :
    reliable (fun x => (exceptional x,meaning p x)) := by
  intro D few dense
  have one := individual false D few dense
  have both := Sequencing.finite_second (F := fun _ => ℕ) one (fun _ => compile p)
  have project := Sequencing.post both (fun w => (w.1.toNat,w.2))
  simpa only [Sequencing.ask,run_compile,exceptional,meaning] using project

theorem no_client :
    ¬ ∃ p : Client, ∀ x n, Answers p x n ↔ exceptional x = n := by
  rintro ⟨p,h⟩
  apply no_tree
  refine ⟨ObserverRealizability.asks p,?_⟩
  funext x
  rw [Bool.eq_iff_iff,ObserverRealizability.asks_iff,h,exceptional]
  cases accepts false x <;> decide

theorem all_partners_fail : ¬ shares id exceptional :=
  fun good => no_client ((operational id _ continuous_id).mp good)

/-- A second characterization, referring neither to a partner nor to
quasicontinuity: when two schedules of one producer preserve all positive
finite tests of its report prefixes, they preserve the answer tests of f. -/
theorem scheduler_iff [TopologicalSpace X] [CompactSpace X] (hm : Continuous m) :
    replaceable m f ↔ ∃ p : Client, ∀ x n, Answers p (m x) n ↔ f x = n :=
  pairing.trans (operational m f hm)

/-- Typed programs respect the substitution also on noncompact input
spaces. Compactness is needed for the converse. -/
theorem respects (p : Client) : replaceable m (meaning p ∘ m) := by
  apply criterion.mpr
  apply preserves_iff.mpr
  intro x
  refine ⟨(compile p).reach,fun y eq => ?_⟩
  have e := (compile p).run_eq_of_agree (f := m y) (g := m x) (depth_eq_depth_iff.mp eq)
  rwa [run_compile,run_compile] at e

theorem search_without_term :
    replaceable light id ∧ ¬ ∃ p : Client, ∀ x n, Answers p (light x) n ↔ x = n :=
  ⟨pairing.mpr noncompact.1,noncompact.2⟩

theorem not_interchangeable : ¬ replaceable id exceptional :=
  fun h => all_partners_fail (pairing.mp h)

end Mettapedia.Languages.MeTTa.PrimeComparisons.SharedWorldObservers
