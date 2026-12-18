module

public import Mettapedia.GSLT.Termination.RunReadback
public import Mathlib.SetTheory.Ordinal.Rank

/-!
# Silent steps: target steps that no source step explains

`Administrative` counts every target step between two states related to the same source state,
including a step that implements a source step from that state to itself. The identity
compilation of a looping system then has an infinite administrative run although it is
termination exact (`SilenceControls.identity_exact`,
`SilenceControls.identity_loop_administration_diverges`).

The readback classification is finer. A **silent step** is a target step between two states
related to the same source state that is not the image of any source step from it (`Silent`).
Every target step from a related state is the image of a source step or silent
(`step_classified`).

* **Strong normalization is preserved exactly when silence stops** at states related to strongly
  normalizing sources (`stronglyNormalizing_preserved_iff_silence`). Required over all related
  pairs with a strongly normalizing source, this condition is equivalent to the administrative one
  of `stronglyNormalizing_preserved_iff` (`silence_iff_administration`). At a single such pair the
  two differ (`SilenceControls.pointwise_difference`). Required over all related pairs, silence is
  weaker than administration (`TerminatingAdministration.silence`) and holds for the identity. The
  scope cannot be dropped: a correspondence can be termination exact while its silence runs
  forever at a source that never stops
  (`SilenceControls.drift_exact_without_terminating_silence`).
* **Equivalently, an ordinal ranked readback exists at strongly normalizing sources**
  (`stronglyNormalizing_preserved_iff_ranked`). A ranked readback in any well-founded preorder stops
  silence on its scope (`silence_of_rankedOn`); where silence stops, the ordinal rank of silence is
  a ranked readback (`silenceRank_rankedOn`). Without a scope, silence stops everywhere exactly
  when an ordinal ranked readback exists (`terminatingSilence_iff_ranked`).
* **Results at source normal forms** need silence to stop only there
  (`terminal_reached_of_silence`, `evaluation_preserved_of_silence`).
* **With nonempty blocks, exactness is preservation of strong normalization**
  (`terminationExact_iff_stronglyNormalizing_preserved`), hence termination of silence at strongly
  normalizing sources (`terminationExact_iff_silence`).
* **The given infinite target run is read back** when silence stops (`infinite_run_read_back_of_silence`),
  in particular under a ranked readback (`infinite_run_read_back_of_ranked`). The readback takes a
  source step whenever one explains the target step, and stays otherwise.
* **Measured implementation suffices for reflection** (Leroy's star simulation): a source state
  related to a target normal form reaches a source normal form related to it
  (`evaluation_at_normal_of_measured`), so nonempty blocks can be replaced by a measure throughout
  (`evaluation_reflected_of_measured`, `terminationExact_of_measured`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Termination

open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational
open Relation (ReflTransGen TransGen)

universe uA uB uV uW

variable {A : GSLT.{uA}} {B : GSLT.{uB}}

/-! ## Silent steps -/

section Classification

variable (R : OperationalReadback A B)

/-- **A silent step** for a source state: a target step between two states related to it that is
not the image of any source step from it. -/
def Silent (a : A.Term) (t t' : B.Term) : Prop :=
  R.related a t ∧ B.Step t t' ∧ R.related a t' ∧ ¬ ∃ b, A.Step a b ∧ R.related b t'

/-- Silence stops at every related state. -/
def TerminatingSilence : Prop :=
  ∀ {a t}, R.related a t → Acc (fun next state => Silent R a state next) t

variable {R}

theorem Silent.administrative {a : A.Term} {t t' : B.Term} (silent : Silent R a t t') :
    Administrative R a t t' :=
  ⟨silent.1, silent.2.1, silent.2.2.1⟩

theorem TerminatingAdministration.silence (terminating : TerminatingAdministration R) :
    TerminatingSilence R :=
  fun here => Subrelation.accessible (fun silent => silent.administrative) (terminating here)

/-- **Every target step from a related state is the image of a source step or silent.** -/
theorem step_classified {a : A.Term} {t t' : B.Term} (here : R.related a t) (step : B.Step t t') :
    (∃ b, A.Step a b ∧ R.related b t') ∨ Silent R a t t' := by
  by_cases visible : ∃ b, A.Step a b ∧ R.related b t'
  · exact .inl visible
  · rcases R.readStep here step with same | moved
    · exact .inr ⟨here, step, same, visible⟩
    · exact absurd moved visible

end Classification

/-! ## Strong normalization -/

section Strong

variable (R : OperationalReadback A B)

/-- **No added divergence when silence stops** at states related to strongly normalizing sources. -/
theorem stronglyNormalizing_preserved_of_silence
    (silence : ∀ {a t}, R.related a t → StronglyNormalizing A a →
      Acc (fun next state => Silent R a state next) t)
    {a : A.Term} {t : B.Term} (here : R.related a t) (normalizing : StronglyNormalizing A a) :
    StronglyNormalizing B t := by
  induction normalizing generalizing t with
  | intro a accessible outer =>
      have inner : ∀ t, Acc (fun next state => Silent R a state next) t → R.related a t →
          StronglyNormalizing B t := by
        intro t silenceAt
        induction silenceAt with
        | intro t _ innerIH =>
            intro related
            refine Acc.intro t fun t' step => ?_
            rcases step_classified related step with ⟨b, sourceStep, there⟩ | silent
            · exact outer b sourceStep there
            · exact innerIH t' silent silent.2.2.1
      exact inner t (silence here (Acc.intro a accessible)) here

/-- **Strong normalization is preserved exactly when silence stops** at states related to
strongly normalizing sources. -/
theorem stronglyNormalizing_preserved_iff_silence :
    (∀ {a t}, R.related a t → StronglyNormalizing A a → StronglyNormalizing B t) ↔
      ∀ {a t}, R.related a t → StronglyNormalizing A a →
        Acc (fun next state => Silent R a state next) t :=
  ⟨fun preserved {_ _} here normalizing =>
      Subrelation.accessible (fun silent => silent.2.1) (preserved here normalizing),
    fun silence {_ _} here normalizing =>
      stronglyNormalizing_preserved_of_silence R silence here normalizing⟩

/-- **Over all related pairs with a strongly normalizing source, silence stops exactly when
administration stops**: both say that strong normalization is preserved. -/
theorem silence_iff_administration :
    (∀ {a t}, R.related a t → StronglyNormalizing A a →
        Acc (fun next state => Silent R a state next) t) ↔
      ∀ {a t}, R.related a t → StronglyNormalizing A a →
        Acc (fun next state => Administrative R a state next) t :=
  (stronglyNormalizing_preserved_iff_silence R).symm.trans (stronglyNormalizing_preserved_iff R)

end Strong

/-! ## Results at source normal forms -/

/-- **A target state related to a source normal form reaches a related target normal form** when
silence stops there: every step from it is silent, since the source state has no step. -/
theorem terminal_reached_of_silence (R : OperationalReadback A B) {n : A.Term}
    (normal : A.IsNormalForm n) {t : B.Term} (here : R.related n t)
    (silence : Acc (fun next state => Silent R n state next) t) :
    ∃ final, B.MultiStep t final ∧ B.IsNormalForm final ∧ R.related n final := by
  induction silence with
  | intro t _ ih =>
      by_cases stopped : B.IsNormalForm t
      · exact ⟨t, .refl t, stopped, here⟩
      · obtain ⟨t', step⟩ := not_not.mp stopped
        rcases step_classified here step with ⟨b, sourceStep, _⟩ | silent
        · exact absurd ⟨b, sourceStep⟩ normal
        · obtain ⟨final, path, finished, result⟩ := ih t' silent silent.2.2.1
          exact ⟨final, .step step path, finished, result⟩

/-- **Finite evaluation is preserved with its result** when silence stops at states related to
source normal forms. -/
theorem evaluation_preserved_of_silence (C : OperationalCorrespondence A B)
    (silence : ∀ {n t}, C.related n t → A.IsNormalForm n →
      Acc (fun next state => Silent C.toOperationalReadback n state next) t)
    {a n : A.Term} {t : B.Term} (related : C.related a t) (path : A.MultiStep a n)
    (normal : A.IsNormalForm n) :
    ∃ final, B.MultiStep t final ∧ B.IsNormalForm final ∧ C.related n final := by
  obtain ⟨t', targetPath, there⟩ := C.liftMultiStep related path
  obtain ⟨final, rest, finished, result⟩ :=
    terminal_reached_of_silence C.toOperationalReadback normal there (silence there normal)
  exact ⟨final, multiStepAppend targetPath rest, finished, result⟩

/-! ## Ranks on a scope -/

section Ranks

/-- **A ranked readback on a scope**: required only at source states in the scope. Every target
step from a related state either stays related to the same source state and lowers the rank, or is
the image of a source step. -/
def RankedReadbackOn (scope : A.Term → Prop) (R : OperationalReadback A B) {W : Type uW}
    [Preorder W] (rank : A.Term → B.Term → W) : Prop :=
  ∀ {a : A.Term} {t t' : B.Term}, scope a → R.related a t → B.Step t t' →
    (R.related a t' ∧ rank a t' < rank a t) ∨ ∃ b, A.Step a b ∧ R.related b t'

variable {R : OperationalReadback A B} {W : Type uW} [Preorder W]

theorem RankedReadback.on {rank : A.Term → B.Term → W} (ranked : RankedReadback R rank)
    (scope : A.Term → Prop) : RankedReadbackOn scope R rank :=
  fun _ => ranked

/-- **A ranked readback stops silence on its scope.** -/
theorem silence_of_rankedOn [WellFoundedLT W] {scope : A.Term → Prop} {rank : A.Term → B.Term → W}
    (ranked : RankedReadbackOn scope R rank) {a : A.Term} {t : B.Term} (inScope : scope a)
    (here : R.related a t) : Acc (fun next state => Silent R a state next) t := by
  have key : ∀ w : W, ∀ t, rank a t = w → R.related a t →
      Acc (fun next state => Silent R a state next) t := by
    intro w
    induction w using WellFoundedLT.induction with
    | ind w ih =>
        intro t atRank related
        refine Acc.intro t fun t' silent => ?_
        rcases ranked inScope related silent.2.1 with ⟨same, lower⟩ | visible
        · exact ih _ (atRank ▸ lower) t' rfl same
        · exact absurd visible silent.2.2.2
  exact key _ t rfl here

theorem RankedReadback.terminatingSilence [WellFoundedLT W] {rank : A.Term → B.Term → W}
    (ranked : RankedReadback R rank) : TerminatingSilence R :=
  fun here => silence_of_rankedOn (ranked.on fun _ => True) trivial here

open Classical in
/-- The ordinal rank of silence, on a scope where silence stops. -/
noncomputable def silenceRank (R : OperationalReadback A B) (scope : A.Term → Prop)
    (silence : ∀ {a t}, scope a → R.related a t → Acc (fun next state => Silent R a state next) t)
    (a : A.Term) (t : B.Term) : Ordinal.{uB} :=
  if h : scope a ∧ R.related a t then (silence h.1 h.2).rank else 0

/-- **Where silence stops, its ordinal rank is a ranked readback.** -/
theorem silenceRank_rankedOn (R : OperationalReadback A B) (scope : A.Term → Prop)
    (silence : ∀ {a t}, scope a → R.related a t → Acc (fun next state => Silent R a state next) t) :
    RankedReadbackOn scope R (silenceRank R scope silence) := by
  intro a t t' inScope here step
  rcases step_classified here step with visible | silent
  · exact .inr visible
  · refine .inl ⟨silent.2.2.1, ?_⟩
    unfold silenceRank
    rw [dite_eq_left ⟨inScope, silent.2.2.1⟩, dite_eq_left ⟨inScope, here⟩]
    exact Acc.rank_lt_of_rel (silence inScope here) silent

/-- **Strong normalization is preserved exactly when an ordinal ranked readback exists at
strongly normalizing sources.** -/
theorem stronglyNormalizing_preserved_iff_ranked (R : OperationalReadback A B) :
    (∀ {a t}, R.related a t → StronglyNormalizing A a → StronglyNormalizing B t) ↔
      ∃ rank : A.Term → B.Term → Ordinal.{uB},
        RankedReadbackOn (StronglyNormalizing A) R rank := by
  constructor
  · intro preserved
    have silence : ∀ {a : A.Term} {t : B.Term}, R.related a t → StronglyNormalizing A a →
        Acc (fun next state => Silent R a state next) t :=
      (stronglyNormalizing_preserved_iff_silence R).mp preserved
    exact ⟨_, silenceRank_rankedOn R (StronglyNormalizing A) fun inScope here => silence here inScope⟩
  · rintro ⟨rank, ranked⟩
    exact (stronglyNormalizing_preserved_iff_silence R).mpr fun here normalizing =>
      silence_of_rankedOn ranked normalizing here

/-- **Silence stops everywhere exactly when an ordinal ranked readback exists.** -/
theorem terminatingSilence_iff_ranked (R : OperationalReadback A B) :
    TerminatingSilence R ↔ ∃ rank : A.Term → B.Term → Ordinal.{uB}, RankedReadback R rank := by
  constructor
  · intro silence
    refine ⟨silenceRank R ⊤ fun _ here => silence here, fun here step => ?_⟩
    exact silenceRank_rankedOn R ⊤ (fun _ here => silence here) trivial here step
  · rintro ⟨rank, ranked⟩
    exact ranked.terminatingSilence

end Ranks

/-! ## Exactness with nonempty blocks -/

/-- **With nonempty blocks, termination exactness is preservation of strong normalization.**
Both notions are reflected by the blocks. Weak normalization is preserved because a target state
related to a source normal form is then strongly normalizing, so it reaches a normal form. -/
theorem terminationExact_iff_stronglyNormalizing_preserved (C : OperationalCorrespondence A B)
    (positive : PositiveImplementation C.related) :
    TerminationExact C.related ↔
      ∀ {a t}, C.related a t → StronglyNormalizing A a → StronglyNormalizing B t := by
  constructor
  · intro exact a t related normalizing
    exact (exact.strong related).mp normalizing
  · intro preserved
    refine ⟨fun {a t} related => ⟨?_, ?_⟩, fun {a t} related => ⟨preserved related, ?_⟩⟩
    · rintro ⟨n, path, normal⟩
      obtain ⟨t', targetPath, there⟩ := C.liftMultiStep related path
      obtain ⟨final, rest, finished⟩ := weaklyNormalizing_of_stronglyNormalizing
        (preserved there (stronglyNormalizing_of_isNormalForm normal))
      exact ⟨final, multiStepAppend targetPath rest, finished⟩
    · rintro ⟨final, path, finished⟩
      obtain ⟨n, sourcePath, normal, _⟩ := evaluation_reflected C positive related path finished
      exact ⟨n, sourcePath, normal⟩
    · exact stronglyNormalizing_reflected
        (PositiveImplementation.measured positive (fun _ => (0 : ℕ))) related

/-- **With nonempty blocks, termination exactness is termination of silence at strongly normalizing
sources.** -/
theorem terminationExact_iff_silence (C : OperationalCorrespondence A B)
    (positive : PositiveImplementation C.related) :
    TerminationExact C.related ↔
      ∀ {a t}, C.related a t → StronglyNormalizing A a →
        Acc (fun next state => Silent C.toOperationalReadback a state next) t :=
  (terminationExact_iff_stronglyNormalizing_preserved C positive).trans
    (stronglyNormalizing_preserved_iff_silence C.toOperationalReadback)

/-! ## Reading back the given run -/

/-- **The given infinite target run is read back to an infinite source run** when silence stops.
The source run visits states related to the target run at strictly increasing times. -/
theorem infinite_run_read_back_of_silence (R : OperationalReadback A B)
    (silence : TerminatingSilence R) {a : A.Term}
    (targetRun : ℕ → B.Term) (start : R.related a (targetRun 0))
    (steps : ∀ n, B.Step (targetRun n) (targetRun (n + 1))) :
    ∃ (sourceRun : ℕ → A.Term) (times : ℕ → ℕ), StrictMono times ∧ sourceRun 0 = a ∧
      (∀ i, A.Step (sourceRun i) (sourceRun (i + 1))) ∧
      ∀ i, R.related (sourceRun i) (targetRun (times i)) := by
  classical
  let Explained : ℕ → A.Term → Prop := fun n s => ∃ b, A.Step s b ∧ R.related b (targetRun (n + 1))
  let next : ℕ → A.Term → A.Term := fun n s =>
    if h : Explained n s then Classical.choose h else s
  let current : ℕ → A.Term := fun n => Nat.rec a (fun k s => next k s) n
  have current_succ (n : ℕ) : current (n + 1) = next n (current n) := rfl
  have related_current : ∀ n, R.related (current n) (targetRun n) := by
    intro n
    induction n with
    | zero => exact start
    | succ n ih =>
        rw [current_succ]
        by_cases explained : Explained n (current n)
        · simp only [next, explained, dite_true]
          exact (Classical.choose_spec explained).2
        · simp only [next, explained, dite_false]
          rcases step_classified ih (steps n) with visible | silent
          · exact absurd visible explained
          · exact silent.2.2.1
  have stay (n : ℕ) (still : ¬ Explained n (current n)) : current (n + 1) = current n := by
    rw [current_succ]
    simp only [next, still, dite_false]
  have move (n : ℕ) (explained : Explained n (current n)) :
      A.Step (current n) (current (n + 1)) := by
    rw [current_succ]
    simp only [next, explained, dite_true]
    exact (Classical.choose_spec explained).1
  have flat : ∀ m k, (∀ n, m ≤ n → n < m + k → ¬ Explained n (current n)) →
      current (m + k) = current m := by
    intro m k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
        intro still
        rw [← Nat.add_assoc, stay (m + k) (still (m + k) (by omega) (by omega))]
        exact ih fun n low high => still n low (by omega)
  have eventually : ∀ m, ∃ n, m ≤ n ∧ Explained n (current n) := by
    intro m
    by_contra never
    push Not at never
    have constant : ∀ k, current (m + k) = current m :=
      fun k => flat m k fun n low _ => never n low
    have chain : ∀ k, Silent R (current m) (targetRun (m + k)) (targetRun (m + k + 1)) := by
      intro k
      have unexplained := never (m + k) (Nat.le_add_right m k)
      rw [constant k] at unexplained
      have before := related_current (m + k)
      rw [constant k] at before
      rcases step_classified before (steps (m + k)) with visible | silent
      · exact absurd visible unexplained
      · exact silent
    exact (not_acc_iff_exists_descending_chain.mpr
      ⟨fun k => targetRun (m + k), congrArg targetRun (Nat.add_zero m), fun k => chain k⟩)
      (silence (related_current m))
  let first : ℕ → ℕ := fun m => Nat.find (eventually m)
  have first_spec (m : ℕ) : m ≤ first m ∧ Explained (first m) (current (first m)) :=
    Nat.find_spec (eventually m)
  have first_min (m n : ℕ) (low : m ≤ n) (explained : Explained n (current n)) : first m ≤ n :=
    Nat.find_min' (eventually m) ⟨low, explained⟩
  have before_first (m : ℕ) : current (first m) = current m := by
    have spread := flat m (first m - m) fun n low high explained => by
      have := first_min m n low explained
      omega
    rwa [Nat.add_sub_cancel' (first_spec m).1] at spread
  let times : ℕ → ℕ := fun i => Nat.rec (first 0) (fun _ t => first (t + 1)) i
  have times_succ (i : ℕ) : times (i + 1) = first (times i + 1) := rfl
  have mono : StrictMono times := strictMono_nat_of_lt_succ fun i => by
    rw [times_succ]
    have := (first_spec (times i + 1)).1
    omega
  refine ⟨fun i => current (times i), times, mono, ?_, fun i => ?_, fun i => related_current _⟩
  · exact before_first 0
  · show A.Step (current (times i)) (current (times (i + 1)))
    rw [times_succ, before_first (times i + 1)]
    have explained : Explained (times i) (current (times i)) := by
      cases i with
      | zero => exact (first_spec 0).2
      | succ i => exact (first_spec (times i + 1)).2
    exact move (times i) explained

/-- **Under a ranked readback the given infinite target run is read back.** -/
theorem infinite_run_read_back_of_ranked (R : OperationalReadback A B) {W : Type uW} [Preorder W]
    [WellFoundedLT W] {rank : A.Term → B.Term → W} (ranked : RankedReadback R rank) {a : A.Term}
    (targetRun : ℕ → B.Term) (start : R.related a (targetRun 0))
    (steps : ∀ n, B.Step (targetRun n) (targetRun (n + 1))) :
    ∃ (sourceRun : ℕ → A.Term) (times : ℕ → ℕ), StrictMono times ∧ sourceRun 0 = a ∧
      (∀ i, A.Step (sourceRun i) (sourceRun (i + 1))) ∧
      ∀ i, R.related (sourceRun i) (targetRun (times i)) :=
  infinite_run_read_back_of_silence R ranked.terminatingSilence targetRun start steps

/-! ## Measured implementation suffices for reflection -/

section Measured

variable {related : A.Term → B.Term → Prop} {V : Type uV} [Preorder V] [WellFoundedLT V]
  {measure : A.Term → V}

/-- **A source state related to a target normal form reaches a related source normal form** under
measured implementation: its steps can only be implemented by empty, measure-lowering blocks. -/
theorem evaluation_at_normal_of_measured (measured : MeasuredImplementation related measure)
    {a : A.Term} {t : B.Term} (here : related a t) (normal : B.IsNormalForm t) :
    ∃ n, A.MultiStep a n ∧ A.IsNormalForm n ∧ related n t := by
  have key : ∀ v : V, ∀ a, measure a = v → related a t →
      ∃ n, A.MultiStep a n ∧ A.IsNormalForm n ∧ related n t := by
    intro v
    induction v using WellFoundedLT.induction with
    | ind v ih =>
        intro a atMeasure here
        by_cases stopped : A.IsNormalForm a
        · exact ⟨a, .refl a, stopped, here⟩
        · obtain ⟨b, step⟩ := not_not.mp stopped
          rcases measured here step with ⟨final, path, _⟩ | ⟨lower, final, path, there⟩
          · obtain ⟨middle, first, _⟩ := Relation.TransGen.head'_iff.mp path
            exact absurd ⟨middle, first⟩ normal
          · rcases Relation.reflTransGen_iff_eq_or_transGen.mp path with same | nonempty
            · subst same
              obtain ⟨n, rest, finished, result⟩ := ih (measure b) (atMeasure ▸ lower) b rfl there
              exact ⟨n, .step step rest, finished, result⟩
            · obtain ⟨middle, first, _⟩ := Relation.TransGen.head'_iff.mp nonempty
              exact absurd ⟨middle, first⟩ normal
  exact key _ a rfl here

/-- **Finite evaluation is reflected with its result under measured implementation.** -/
theorem evaluation_reflected_of_measured (C : OperationalCorrespondence A B)
    (measured : MeasuredImplementation C.related measure) {a : A.Term} {t final : B.Term}
    (here : C.related a t) (path : B.MultiStep t final) (normal : B.IsNormalForm final) :
    ∃ n, A.MultiStep a n ∧ A.IsNormalForm n ∧ C.related n final := by
  obtain ⟨a', sourcePath, there⟩ := C.toOperationalReadback.reflectMultiStep here path
  obtain ⟨n, rest, finished, result⟩ := evaluation_at_normal_of_measured measured there normal
  exact ⟨n, multiStepAppend sourcePath rest, finished, result⟩

/-- **Measured implementation and a ranked readback give termination exactness.** -/
theorem terminationExact_of_measured (C : OperationalCorrespondence A B)
    (measured : MeasuredImplementation C.related measure)
    {W : Type uW} [Preorder W] [WellFoundedLT W] {rank : A.Term → B.Term → W}
    (ranked : RankedReadback C.toOperationalReadback rank) : TerminationExact C.related where
  weak := by
    intro a t related
    constructor
    · rintro ⟨n, path, normal⟩
      obtain ⟨final, targetPath, finished, _⟩ :=
        evaluation_preserved_of_ranked C ranked related path normal
      exact ⟨final, targetPath, finished⟩
    · rintro ⟨final, path, finished⟩
      obtain ⟨n, sourcePath, normal, _⟩ :=
        evaluation_reflected_of_measured C measured related path finished
      exact ⟨n, sourcePath, normal⟩
  strong := by
    intro a t related
    exact ⟨stronglyNormalizing_preserved_of_ranked C.toOperationalReadback ranked related,
      stronglyNormalizing_reflected measured related⟩

end Measured

/-! ## The identity on a loop -/

namespace SilenceControls

open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)

/-- The identity correspondence of a system. -/
def identity (S : GSLT.{uA}) : OperationalCorrespondence S S where
  related := Eq
  readStep := by
    intro a t t' here step
    subst here
    exact .inr ⟨t', step, rfl⟩
  forward := by
    intro a b t here step
    subst here
    exact ⟨b, (executionPath_nonempty_iff_multiStep _ _ _).mpr (.step step (.refl _)), rfl⟩

theorem identity_positive (S : GSLT.{uA}) : PositiveImplementation (identity S).related := by
  intro a b t here step
  change a = t at here
  subst here
  exact ⟨b, .single step, rfl⟩

theorem identity_ranked (S : GSLT.{uA}) :
    RankedReadback (identity S).toOperationalReadback (fun _ _ => (0 : ℕ)) := by
  intro a t t' here step
  change a = t at here
  subst here
  exact .inr ⟨t', step, rfl⟩

/-- The identity is termination exact. -/
theorem identity_exact (S : GSLT.{uA}) : TerminationExact (identity S).related :=
  terminationExact_of_ranked (identity S) (identity_positive S) (identity_ranked S)

/-- The identity has no silent step, so silence stops. -/
theorem identity_silence (S : GSLT.{uA}) : TerminatingSilence (identity S).toOperationalReadback := by
  intro a t _
  refine Acc.intro t fun t' silent => ?_
  obtain ⟨here, step, _, unexplained⟩ := silent
  change a = t at here
  subst here
  exact absurd ⟨t', step, rfl⟩ unexplained

/-- One state that steps to itself. -/
abbrev loop : GSLT := equalityGSLT Unit (fun _ _ => True)

/-- **The administrative steps of the identity on a loop run forever.** -/
theorem identity_loop_administration_diverges :
    ¬ TerminatingAdministration (identity loop).toOperationalReadback := by
  intro terminating
  exact (not_acc_iff_exists_descending_chain.mpr
    ⟨fun _ => (), rfl, fun _ => ⟨rfl, trivial, rfl⟩⟩) (terminating (a := ()) (t := ()) rfl)

/-! ### Silence and administration differ at a single pair -/

/-- `false` steps to `true`, which is normal. -/
abbrev exiting : GSLT := equalityGSLT Bool (fun x y => x = false ∧ y = true)

/-- One state standing for both source states; its loop implements nothing and stays put. -/
def standing : OperationalCorrespondence exiting loop where
  related _ _ := True
  readStep := fun _ _ => .inl trivial
  forward := fun {_ _ t} _ _ =>
    ⟨t, (executionPath_nonempty_iff_multiStep _ _ _).mpr (.refl _), trivial⟩

/-- **At the strongly normalizing state `false`, silence stops while administration does not**:
the loop is administrative, and it is not silent because `false` steps to `true`, which the loop
also stands for. -/
theorem pointwise_difference :
    StronglyNormalizing exiting false ∧
      Acc (fun next state => Silent standing.toOperationalReadback false state next) () ∧
      ¬ Acc (fun next state => Administrative standing.toOperationalReadback false state next) () := by
  refine ⟨?_, ?_, ?_⟩
  · refine Acc.intro false fun b step => ?_
    obtain ⟨-, rfl⟩ := (step : false = false ∧ b = true)
    exact Acc.intro true fun c impossible => Bool.noConfusion
      (show true = false from (impossible : true = false ∧ c = true).1)
  · exact Acc.intro () fun _ silent => absurd ⟨true, ⟨rfl, rfl⟩, trivial⟩ silent.2.2.2
  · exact not_acc_iff_exists_descending_chain.mpr
      ⟨fun _ => (), rfl, fun _ => ⟨trivial, trivial, trivial⟩⟩

/-! ### Silence at a source that does not stop either -/

/-- `false` steps to `true`, and `true` to itself. -/
abbrev escaping : GSLT := equalityGSLT Bool (fun _ y => y = true)

/-- A chain `some 0 → some 1 → ⋯`, an exit from every link to `none`, and a loop at `none`. -/
abbrev drifting : GSLT :=
  equalityGSLT (Option ℕ) (fun x y => (∃ i, x = some i ∧ y = some (i + 1)) ∨ y = none)

/-- The chain stands for `false`, the exit for `true`. -/
def drift : OperationalCorrespondence escaping drifting where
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
      (.step (show drifting.Step t none from .inr rfl) (.refl _)), .inr ⟨rfl, rfl⟩⟩

theorem drift_positive : PositiveImplementation drift.related := by
  intro a b t _ step
  have arrived : b = true := step
  subst arrived
  exact ⟨none, .single (show drifting.Step t none from .inr rfl), .inr ⟨rfl, rfl⟩⟩

theorem escaping_not_stronglyNormalizing (b : Bool) : ¬ StronglyNormalizing escaping b := by
  have stuck : ¬ StronglyNormalizing escaping true := not_acc_iff_exists_descending_chain.mpr
    ⟨fun _ => true, rfl, fun _ => (rfl : true = true)⟩
  exact fun normalizing => stuck (normalizing.inv (show escaping.Step b true from rfl))

/-- **Silence that never stops at a source that never stops either does not affect exactness.**
The correspondence is termination exact while its silence runs forever, so the scope of
`stronglyNormalizing_preserved_iff_silence` cannot be dropped. -/
theorem drift_exact_without_terminating_silence :
    TerminationExact drift.related ∧ ¬ TerminatingSilence drift.toOperationalReadback := by
  refine ⟨(terminationExact_iff_stronglyNormalizing_preserved drift drift_positive).mpr
    fun {a _} _ normalizing => absurd normalizing (escaping_not_stronglyNormalizing a),
    fun silence => ?_⟩
  have link (n : ℕ) : Silent drift.toOperationalReadback false (some n) (some (n + 1)) := by
    refine ⟨.inl ⟨rfl, Option.some_ne_none n⟩, .inl ⟨n, rfl, rfl⟩,
      .inl ⟨rfl, Option.some_ne_none (n + 1)⟩, ?_⟩
    rintro ⟨b, arrived, there⟩
    have isTrue : b = true := arrived
    subst isTrue
    rcases there with ⟨impossible, _⟩ | ⟨_, impossible⟩
    · exact Bool.noConfusion impossible
    · exact Option.some_ne_none (n + 1) impossible
  exact (not_acc_iff_exists_descending_chain.mpr ⟨fun n => some n, rfl, fun n => link n⟩)
    (silence (a := false) (t := some 0) (.inl ⟨rfl, Option.some_ne_none 0⟩))

end SilenceControls

#print axioms step_classified
#print axioms stronglyNormalizing_preserved_iff_silence
#print axioms terminal_reached_of_silence
#print axioms evaluation_preserved_of_silence
#print axioms silence_of_rankedOn
#print axioms silenceRank_rankedOn
#print axioms stronglyNormalizing_preserved_iff_ranked
#print axioms terminatingSilence_iff_ranked
#print axioms terminationExact_iff_stronglyNormalizing_preserved
#print axioms terminationExact_iff_silence
#print axioms infinite_run_read_back_of_silence
#print axioms infinite_run_read_back_of_ranked
#print axioms evaluation_at_normal_of_measured
#print axioms evaluation_reflected_of_measured
#print axioms terminationExact_of_measured
#print axioms SilenceControls.identity_exact
#print axioms SilenceControls.identity_silence
#print axioms SilenceControls.identity_loop_administration_diverges
#print axioms SilenceControls.drift_exact_without_terminating_silence
#print axioms SilenceControls.pointwise_difference
#print axioms silence_iff_administration

end Mettapedia.GSLT.Termination
