module

public import Mettapedia.GSLT.Core.OperationalNormalization
public import Mettapedia.GSLT.Core.NonemptyObservations
public import Mettapedia.GSLT.Meredith.GSLT

/-!
# Termination through operational correspondences

Three properties of a state of a system are kept apart:

* **weak normalization** (may-termination): some finite run reaches a state with no step;
* **strong normalization** (must-termination): no infinite run starts there;
* **divergence**: an infinite run starts there. Classically it is the negation of strong
  normalization (`stronglyNormalizing_iff_not_diverges`).

An `OperationalCorrespondence` reads every target step back as no source step or one, and
implements every source step by a finite target path. That transports finite reachability. Each
termination property needs one further local condition. Each condition below is either exactly
what the property needs or is shown to suffice:

* **Strong normalization is preserved exactly when administration stops.** An administrative step
  is a target step between two states related to the same source state. Strong normalization is
  preserved at every related pair exactly when no administrative run from a state related to a
  strongly normalizing source state is infinite (`stronglyNormalizing_preserved_iff`). Required at
  all related pairs with a strongly normalizing source, this is equivalent to termination of the
  silent steps, those that no source step explains (`Silence.lean`). At a single pair the two
  conditions can differ, and so can they when required at all related pairs: an administrative
  step may also implement a source step, and the identity on a source loop has unending
  administration while it is termination exact. A rank that falls on silent steps, with values in
  any preorder whose strict order is well-founded, suffices (`RankedReadback`,
  `stronglyNormalizing_preserved_of_ranked`); natural numbers are one such preorder. Divergence is
  then reflected (`diverges_reflected`).
* **Weak normalization is preserved exactly when the target can finish at source normal forms**
  (`weaklyNormalizing_preserved_iff`). Terminating administration, or a rank, supplies this
  together with a related final state (`evaluation_preserved`, `evaluation_preserved_of_ranked`).
* **Weak normalization is reflected exactly when source states related to target normal forms
  may terminate** (`weaklyNormalizing_reflected_iff`). Implementation by nonempty blocks makes
  every such source state normal (`isNormalForm_of_positive`), with the result retained
  (`evaluation_reflected`).
* **Strong normalization is reflected, and divergence preserved,** when each source step is
  implemented by a nonempty target path, or by any path while a well-founded measure of the source
  falls (`MeasuredImplementation`: the star simulation of Leroy, *A formally verified compiler
  back-end*, J. Automated Reasoning 43(4), 2009, §3.7, Definition 12 with Theorem 4; Definition
  3.5 and Theorem 3.6 in arXiv:0902.2137). With nonempty blocks every infinite source run is
  realized by one infinite target run that visits related states in order
  (`infinite_run_realized`).

`terminationExact_of_ranked` collects these: weak and strong normalization are preserved and
reflected at every related pair. `evaluation_preserved` and `terminationExact_of_administration`
assume terminating administration; at a terminal source state that hypothesis is termination of
the target there, so they are corollaries relative to target termination. The ranked versions and
the silence criteria of `Silence.lean` are the results.

Termination here is a property of the source system and of the target's committed steps. It is
not the termination of a search that explores all runs, and no runner budget enters it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Termination

open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational
open Relation (ReflTransGen TransGen)

universe uA uB uW

/-! ## Three termination properties -/

section Notions

variable (S : GSLT.{uA})

/-- **Weak normalization** (may-termination): some finite run reaches a state with no step. -/
def WeaklyNormalizing (x : S.Term) : Prop :=
  ∃ n, S.MultiStep x n ∧ S.IsNormalForm n

/-- **Strong normalization** (must-termination): no infinite run starts at `x`. -/
def StronglyNormalizing (x : S.Term) : Prop :=
  Acc (fun next state => S.Step state next) x

/-- **Divergence**: an infinite run starts at `x`. -/
def Diverges (x : S.Term) : Prop :=
  ∃ run : ℕ → S.Term, run 0 = x ∧ ∀ i, S.Step (run i) (run (i + 1))

end Notions

section Basic

variable {S : GSLT.{uA}}

theorem stronglyNormalizing_iff_not_diverges (x : S.Term) :
    StronglyNormalizing S x ↔ ¬ Diverges S x := by
  constructor
  · rintro normalizing ⟨run, start, steps⟩
    exact (not_acc_iff_exists_descending_chain.mpr ⟨run, start, steps⟩) normalizing
  · intro noRun
    by_contra stuck
    exact noRun (not_acc_iff_exists_descending_chain.mp stuck)

theorem weaklyNormalizing_of_isNormalForm {x : S.Term} (normal : S.IsNormalForm x) :
    WeaklyNormalizing S x :=
  ⟨x, .refl x, normal⟩

theorem stronglyNormalizing_of_isNormalForm {x : S.Term} (normal : S.IsNormalForm x) :
    StronglyNormalizing S x :=
  Acc.intro x fun next step => False.elim (normal ⟨next, step⟩)

theorem weaklyNormalizing_of_multiStep {x y : S.Term} (path : S.MultiStep x y)
    (normalizing : WeaklyNormalizing S y) : WeaklyNormalizing S x := by
  obtain ⟨n, rest, normal⟩ := normalizing
  exact ⟨n, multiStepAppend path rest, normal⟩

theorem stronglyNormalizing_of_multiStep {x y : S.Term} (path : S.MultiStep x y)
    (normalizing : StronglyNormalizing S x) : StronglyNormalizing S y := by
  induction path with
  | refl => exact normalizing
  | step first _ ih => exact ih (normalizing.inv first)

theorem weaklyNormalizing_of_stronglyNormalizing {x : S.Term}
    (normalizing : StronglyNormalizing S x) : WeaklyNormalizing S x := by
  induction normalizing with
  | intro x _ ih =>
      by_cases normal : S.IsNormalForm x
      · exact weaklyNormalizing_of_isNormalForm normal
      · obtain ⟨y, step⟩ := not_not.mp normal
        exact weaklyNormalizing_of_multiStep (.step step (.refl y)) (ih y step)

/-- `Meredith.multiStep_iff_reflTransGen`, read from right to left. -/
theorem multiStep_of_reflTransGen {x y : S.Term} (path : ReflTransGen S.Step x y) :
    S.MultiStep x y :=
  (Meredith.multiStep_iff_reflTransGen S x y).mpr path

/-- `Meredith.multiStep_iff_reflTransGen`, read from left to right. -/
theorem reflTransGen_of_multiStep {x y : S.Term} (path : S.MultiStep x y) :
    ReflTransGen S.Step x y :=
  (Meredith.multiStep_iff_reflTransGen S x y).mp path

theorem multiStep_of_transGen {x y : S.Term} (path : TransGen S.Step x y) :
    S.MultiStep x y :=
  multiStep_of_reflTransGen path.to_reflTransGen

end Basic

/-! ## Administration and strong normalization -/

section Readback

variable {A : GSLT.{uA}} {B : GSLT.{uB}}

/-- **An administrative step** for a source state: a target step between two states related to
it. A step that is also read back as a source step is administrative when both endpoints are
related to the same source state, so the implementation of a source self-loop is administrative.
The steps that no source step explains are the silent steps of `Silence.lean`. -/
def Administrative (R : OperationalReadback A B) (a : A.Term) (t t' : B.Term) : Prop :=
  R.related a t ∧ B.Step t t' ∧ R.related a t'

/-- Administration stops at every related state: no infinite run of administrative steps. -/
def TerminatingAdministration (R : OperationalReadback A B) : Prop :=
  ∀ {a t}, R.related a t → Acc (fun next state => Administrative R a state next) t

/-- **No added divergence.** If administration stops at states related to strongly normalizing
source states, the target is strongly normalizing there. The outer induction follows source steps,
the inner one administrative steps. -/
theorem stronglyNormalizing_preserved (R : OperationalReadback A B)
    (administration : ∀ {a t}, R.related a t → StronglyNormalizing A a →
      Acc (fun next state => Administrative R a state next) t)
    {a : A.Term} {t : B.Term} (related : R.related a t) (normalizing : StronglyNormalizing A a) :
    StronglyNormalizing B t := by
  induction normalizing generalizing t with
  | intro a accessible outer =>
      have inner : ∀ t, Acc (fun next state => Administrative R a state next) t →
          R.related a t → StronglyNormalizing B t := by
        intro t administrative
        induction administrative with
        | intro t _ innerIH =>
            intro here
            refine Acc.intro t fun t' step => ?_
            rcases R.readStep here step with same | ⟨b, sourceStep, there⟩
            · exact innerIH t' ⟨here, step, same⟩ same
            · exact outer b sourceStep there
      exact inner t (administration related (Acc.intro a accessible)) related

/-- Administration is part of the target's own execution. -/
theorem administration_of_stronglyNormalizing (R : OperationalReadback A B) (a : A.Term)
    {t : B.Term} (normalizing : StronglyNormalizing B t) :
    Acc (fun next state => Administrative R a state next) t :=
  Subrelation.accessible (fun administrative => administrative.2.1) normalizing

/-- **Strong normalization is preserved exactly when administration stops** at states related to
strongly normalizing source states. The condition is about administration alone. -/
theorem stronglyNormalizing_preserved_iff (R : OperationalReadback A B) :
    (∀ {a t}, R.related a t → StronglyNormalizing A a → StronglyNormalizing B t) ↔
      ∀ {a t}, R.related a t → StronglyNormalizing A a →
        Acc (fun next state => Administrative R a state next) t :=
  ⟨fun preserved {_ _} related normalizing =>
      administration_of_stronglyNormalizing R _ (preserved related normalizing),
    fun administration {_ _} related normalizing =>
      stronglyNormalizing_preserved R administration related normalizing⟩

/-- **Divergence is reflected** when administration stops: an infinite target run from a related
state gives an infinite source run. -/
theorem diverges_reflected (R : OperationalReadback A B)
    (administration : ∀ {a t}, R.related a t → StronglyNormalizing A a →
      Acc (fun next state => Administrative R a state next) t)
    {a : A.Term} {t : B.Term} (related : R.related a t) (diverges : Diverges B t) :
    Diverges A a := by
  by_contra noRun
  exact (stronglyNormalizing_iff_not_diverges t).mp
    (stronglyNormalizing_preserved R administration related
      ((stronglyNormalizing_iff_not_diverges a).mpr noRun)) diverges

/-! ## Ranks with values in a well-founded preorder -/

/-- **A ranked readback**: every target step from a related state stays related to the same
source state and lowers the rank, or is read back as a source step. The rank takes values in
any preorder; its strict order must be well-founded where it is used. -/
def RankedReadback (R : OperationalReadback A B) {W : Type uW} [Preorder W]
    (rank : A.Term → B.Term → W) : Prop :=
  ∀ {a : A.Term} {t t' : B.Term}, R.related a t → B.Step t t' →
    (R.related a t' ∧ rank a t' < rank a t) ∨ ∃ b, A.Step a b ∧ R.related b t'

/-- **No added divergence from a well-founded rank.** This extends the natural-number potential
of `WeakCorrespondence.acc_of_acc` to any well-founded preorder. -/
theorem stronglyNormalizing_preserved_of_ranked (R : OperationalReadback A B)
    {W : Type uW} [Preorder W] [WellFoundedLT W] {rank : A.Term → B.Term → W}
    (ranked : RankedReadback R rank) {a : A.Term} {t : B.Term} (related : R.related a t)
    (normalizing : StronglyNormalizing A a) : StronglyNormalizing B t := by
  induction normalizing generalizing t with
  | intro a _ outer =>
      have inner : ∀ w : W, ∀ t, rank a t = w → R.related a t → StronglyNormalizing B t := by
        intro w
        induction w using WellFoundedLT.induction with
        | ind w innerIH =>
            intro t atRank here
            refine Acc.intro t fun t' step => ?_
            rcases ranked here step with ⟨same, lower⟩ | ⟨b, sourceStep, there⟩
            · exact innerIH (rank a t') (atRank ▸ lower) t' rfl same
            · exact outer b sourceStep there
      exact inner _ t rfl related

/-- A target state related to a source normal form reaches, by administrative steps, a target
normal form related to the same source state. -/
theorem terminal_reached_of_ranked (R : OperationalReadback A B)
    {W : Type uW} [Preorder W] [WellFoundedLT W] {rank : A.Term → B.Term → W}
    (ranked : RankedReadback R rank) {n : A.Term} (normal : A.IsNormalForm n) {t : B.Term}
    (related : R.related n t) :
    ∃ final, B.MultiStep t final ∧ B.IsNormalForm final ∧ R.related n final := by
  have key : ∀ w : W, ∀ t, rank n t = w → R.related n t →
      ∃ final, B.MultiStep t final ∧ B.IsNormalForm final ∧ R.related n final := by
    intro w
    induction w using WellFoundedLT.induction with
    | ind w ih =>
        intro t atRank here
        by_cases stopped : B.IsNormalForm t
        · exact ⟨t, .refl t, stopped, here⟩
        · obtain ⟨t', step⟩ := not_not.mp stopped
          rcases ranked here step with ⟨same, lower⟩ | ⟨b, sourceStep, _⟩
          · obtain ⟨final, path, finished, there⟩ := ih (rank n t') (atRank ▸ lower) t' rfl same
            exact ⟨final, .step step path, finished, there⟩
          · exact False.elim (normal ⟨b, sourceStep⟩)
  exact key _ t rfl related

/-- With terminating administration in place of a rank. -/
theorem terminal_reached_of_administration (R : OperationalReadback A B) {n : A.Term}
    (normal : A.IsNormalForm n) {t : B.Term} (related : R.related n t)
    (administration : Acc (fun next state => Administrative R n state next) t) :
    ∃ final, B.MultiStep t final ∧ B.IsNormalForm final ∧ R.related n final := by
  induction administration with
  | intro t _ ih =>
      by_cases stopped : B.IsNormalForm t
      · exact ⟨t, .refl t, stopped, related⟩
      · obtain ⟨t', step⟩ := not_not.mp stopped
        rcases R.readStep related step with same | ⟨b, sourceStep, _⟩
        · obtain ⟨final, path, finished, there⟩ := ih t' ⟨related, step, same⟩ same
          exact ⟨final, .step step path, finished, there⟩
        · exact False.elim (normal ⟨b, sourceStep⟩)

/-! ## Weak normalization -/

/-- **Weak normalization is reflected exactly when** every source state related to a target
normal form may terminate. -/
theorem weaklyNormalizing_reflected_iff (R : OperationalReadback A B) :
    (∀ {a t}, R.related a t → WeaklyNormalizing B t → WeaklyNormalizing A a) ↔
      ∀ {a t}, R.related a t → B.IsNormalForm t → WeaklyNormalizing A a := by
  constructor
  · intro reflected a t related normal
    exact reflected related (weaklyNormalizing_of_isNormalForm normal)
  · rintro atNormal a t related ⟨final, path, normal⟩
    obtain ⟨a', sourcePath, there⟩ := R.reflectMultiStep related path
    exact weaklyNormalizing_of_multiStep sourcePath (atNormal there normal)

end Readback

section Correspondence

variable {A : GSLT.{uA}} {B : GSLT.{uB}}

/-- **Weak normalization is preserved exactly when** every target state related to a source
normal form may terminate. Only the forward half of the correspondence is used. -/
theorem weaklyNormalizing_preserved_iff (C : OperationalCorrespondence A B) :
    (∀ {a t}, C.related a t → WeaklyNormalizing A a → WeaklyNormalizing B t) ↔
      ∀ {n t}, C.related n t → A.IsNormalForm n → WeaklyNormalizing B t := by
  constructor
  · intro preserved n t related normal
    exact preserved related (weaklyNormalizing_of_isNormalForm normal)
  · rintro atNormal a t related ⟨n, path, normal⟩
    obtain ⟨t', targetPath, there⟩ := C.liftMultiStep related path
    exact weaklyNormalizing_of_multiStep targetPath (atNormal there normal)

/-- **Finite evaluation is preserved with its result**: a source run to a normal form is
realized by a target run to a normal form related to the same source result. This is a corollary
relative to target termination: the hypothesis asks administration, hence every target run, to
stop at states related to source normal forms. `evaluation_preserved_of_ranked` and
`evaluation_preserved_of_silence` are the results. -/
theorem evaluation_preserved (C : OperationalCorrespondence A B)
    (administration : ∀ {n t}, C.related n t → A.IsNormalForm n →
      Acc (fun next state => Administrative C.toOperationalReadback n state next) t)
    {a n : A.Term} {t : B.Term} (related : C.related a t) (path : A.MultiStep a n)
    (normal : A.IsNormalForm n) :
    ∃ final, B.MultiStep t final ∧ B.IsNormalForm final ∧ C.related n final := by
  obtain ⟨t', targetPath, there⟩ := C.liftMultiStep related path
  obtain ⟨final, rest, finished, result⟩ := terminal_reached_of_administration
    C.toOperationalReadback normal there (administration there normal)
  exact ⟨final, multiStepAppend targetPath rest, finished, result⟩

theorem evaluation_preserved_of_ranked (C : OperationalCorrespondence A B)
    {W : Type uW} [Preorder W] [WellFoundedLT W] {rank : A.Term → B.Term → W}
    (ranked : RankedReadback C.toOperationalReadback rank)
    {a n : A.Term} {t : B.Term} (related : C.related a t) (path : A.MultiStep a n)
    (normal : A.IsNormalForm n) :
    ∃ final, B.MultiStep t final ∧ B.IsNormalForm final ∧ C.related n final := by
  obtain ⟨t', targetPath, there⟩ := C.liftMultiStep related path
  obtain ⟨final, rest, finished, result⟩ :=
    terminal_reached_of_ranked C.toOperationalReadback ranked normal there
  exact ⟨final, multiStepAppend targetPath rest, finished, result⟩

end Correspondence

/-! ## Implementation blocks -/

section Blocks

variable {A : GSLT.{uA}} {B : GSLT.{uB}}

/-- **Implementation by nonempty blocks**: every source step from a related state is realized by
a target path of at least one step, ending at a state related to the source successor. -/
def PositiveImplementation (related : A.Term → B.Term → Prop) : Prop :=
  ∀ {a b : A.Term} {t : B.Term}, related a t → A.Step a b →
    ∃ final, TransGen B.Step t final ∧ related b final

/-- **Implementation with a well-founded source measure** (the star simulation of Leroy, J.
Automated Reasoning 43(4), 2009, §3.7, Definition 12; Definition 3.5 in arXiv:0902.2137): a source
step is realized by a nonempty target path, or by a possibly empty one while the measure of the
source falls. A loop cannot then be implemented by empty paths forever. -/
def MeasuredImplementation (related : A.Term → B.Term → Prop) {W : Type uW} [Preorder W]
    (measure : A.Term → W) : Prop :=
  ∀ {a b : A.Term} {t : B.Term}, related a t → A.Step a b →
    (∃ final, TransGen B.Step t final ∧ related b final) ∨
      (measure b < measure a ∧ ∃ final, ReflTransGen B.Step t final ∧ related b final)

theorem PositiveImplementation.measured {related : A.Term → B.Term → Prop}
    (positive : PositiveImplementation related) {W : Type uW} [Preorder W]
    (measure : A.Term → W) : MeasuredImplementation related measure :=
  fun here step => .inl (positive here step)

/-- The nonempty blocks of `OperationalCorrespondence.normalization_reflected` are the same
condition. -/
theorem positiveImplementation_iff_paths (C : OperationalCorrespondence A B) :
    PositiveImplementation C.related ↔
      ∀ {origin after : A.Term} {current : B.Term},
        C.related origin current → A.Step origin after →
          ∃ final, ∃ path : ExecutionPath B current final, 0 < path.length ∧ C.related after final := by
  constructor
  · intro positive origin after current here step
    obtain ⟨final, path, there⟩ := positive here step
    obtain ⟨middle, first, rest⟩ := Relation.TransGen.head'_iff.mp path
    obtain ⟨tail⟩ := (executionPath_nonempty_iff_multiStep B middle final).mpr
      (multiStep_of_reflTransGen rest)
    exact ⟨final, .cons ⟨first⟩ tail, Nat.succ_pos _, there⟩
  · intro paths a b t here step
    obtain ⟨final, path, positive, there⟩ := paths here step
    refine ⟨final, ?_, there⟩
    cases path with
    | refl => exact absurd positive (Nat.lt_irrefl 0)
    | cons first rest =>
        exact Relation.TransGen.head' first.down
          (reflTransGen_of_multiStep (executionPathToMultiStep rest))

/-- **Strong normalization is reflected** by measured implementation. -/
theorem stronglyNormalizing_reflected {related : A.Term → B.Term → Prop}
    {W : Type uW} [Preorder W] [WellFoundedLT W] {measure : A.Term → W}
    (measured : MeasuredImplementation related measure) {a : A.Term} {t : B.Term}
    (here : related a t) (normalizing : StronglyNormalizing B t) : StronglyNormalizing A a := by
  have target : Acc (TransGen (fun next state => B.Step state next)) t := normalizing.transGen
  clear normalizing
  induction target generalizing a with
  | intro t _ outer =>
      have inner : ∀ w : W, ∀ a, measure a = w → related a t → StronglyNormalizing A a := by
        intro w
        induction w using WellFoundedLT.induction with
        | ind w innerIH =>
            intro a atMeasure here
            refine Acc.intro a fun b step => ?_
            rcases measured here step with ⟨final, path, there⟩ | ⟨lower, final, path, there⟩
            · exact outer final (Relation.transGen_swap.mpr path) there
            · rcases Relation.reflTransGen_iff_eq_or_transGen.mp path with same | nonempty
              · subst same
                exact innerIH (measure b) (atMeasure ▸ lower) b rfl there
              · exact outer final (Relation.transGen_swap.mpr nonempty) there
      exact inner _ a rfl here

/-- **Divergence is preserved** by measured implementation. -/
theorem diverges_preserved {related : A.Term → B.Term → Prop}
    {W : Type uW} [Preorder W] [WellFoundedLT W] {measure : A.Term → W}
    (measured : MeasuredImplementation related measure) {a : A.Term} {t : B.Term}
    (here : related a t) (diverges : Diverges A a) : Diverges B t := by
  by_contra noRun
  exact (stronglyNormalizing_iff_not_diverges a).mp
    (stronglyNormalizing_reflected measured here ((stronglyNormalizing_iff_not_diverges t).mpr noRun))
    diverges

/-- **A genuine infinite execution is realized as one infinite target execution** when blocks are
nonempty: the target run visits states related to the successive source states, in order, at
strictly increasing times. -/
theorem infinite_run_realized {related : A.Term → B.Term → Prop}
    (positive : PositiveImplementation related) {t : B.Term}
    (run : ℕ → A.Term) (start : related (run 0) t) (steps : ∀ i, A.Step (run i) (run (i + 1))) :
    ∃ (targetRun : ℕ → B.Term) (times : ℕ → ℕ), StrictMono times ∧ times 0 = 0 ∧
      targetRun 0 = t ∧ (∀ i, related (run i) (targetRun (times i))) ∧
        ∀ k, B.Step (targetRun k) (targetRun (k + 1)) := by
  have advance (i : ℕ) (s : {s : B.Term // related (run i) s}) :
      ∃ s' : {s' : B.Term // related (run (i + 1)) s'}, TransGen B.Step s.1 s'.1 := by
    obtain ⟨final, path, there⟩ := positive s.2 (steps i)
    exact ⟨⟨final, there⟩, path⟩
  choose next moves using advance
  let visits : ∀ i, {s : B.Term // related (run i) s} := fun i =>
    Nat.rec (motive := fun i => {s : B.Term // related (run i) s}) ⟨t, start⟩ next i
  obtain ⟨targetRun, times, mono, zero, kept, edges⟩ :=
    NonemptyObservations.refine_stream (fun i => (visits i).1) (fun i => moves i (visits i))
  refine ⟨targetRun, times, mono, zero, ?_, fun i => ?_, edges⟩
  · rw [← zero, kept 0]
    rfl
  · rw [kept i]
    exact (visits i).2

/-- A target normal form is related only to source normal forms when blocks are nonempty. -/
theorem isNormalForm_of_positive {related : A.Term → B.Term → Prop}
    (positive : PositiveImplementation related) {a : A.Term} {t : B.Term} (here : related a t)
    (normal : B.IsNormalForm t) : A.IsNormalForm a := by
  rintro ⟨b, step⟩
  obtain ⟨final, path, _⟩ := positive here step
  obtain ⟨middle, first, _⟩ := Relation.TransGen.head'_iff.mp path
  exact normal ⟨middle, first⟩

/-- **Finite evaluation is reflected with its result**: a target run to a normal form reads back
to a source run to a normal form related to the same target result. -/
theorem evaluation_reflected (C : OperationalCorrespondence A B)
    (positive : PositiveImplementation C.related) {a : A.Term} {t final : B.Term}
    (related : C.related a t) (path : B.MultiStep t final) (normal : B.IsNormalForm final) :
    ∃ n, A.MultiStep a n ∧ A.IsNormalForm n ∧ C.related n final := by
  obtain ⟨n, sourcePath, there⟩ := C.toOperationalReadback.reflectMultiStep related path
  exact ⟨n, sourcePath, isNormalForm_of_positive positive there normal, there⟩

end Blocks

/-! ## Exactness -/

section Exactness

variable {A : GSLT.{uA}} {B : GSLT.{uB}}

/-- **Termination exactness** at a relation: weak and strong normalization agree at every related
pair. Divergence then agrees as well (`TerminationExact.diverges_iff`). -/
structure TerminationExact (related : A.Term → B.Term → Prop) : Prop where
  weak : ∀ {a t}, related a t → (WeaklyNormalizing A a ↔ WeaklyNormalizing B t)
  strong : ∀ {a t}, related a t → (StronglyNormalizing A a ↔ StronglyNormalizing B t)

theorem TerminationExact.diverges_iff {related : A.Term → B.Term → Prop}
    (exact : TerminationExact related) {a : A.Term} {t : B.Term} (here : related a t) :
    Diverges A a ↔ Diverges B t := by
  rw [← not_iff_not, ← stronglyNormalizing_iff_not_diverges, ← stronglyNormalizing_iff_not_diverges]
  exact exact.strong here

/-- **A correspondence with nonempty blocks and a well-founded rank is termination exact.** -/
theorem terminationExact_of_ranked (C : OperationalCorrespondence A B)
    (positive : PositiveImplementation C.related)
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
      obtain ⟨n, sourcePath, normal, _⟩ := evaluation_reflected C positive related path finished
      exact ⟨n, sourcePath, normal⟩
  strong := by
    intro a t related
    exact ⟨stronglyNormalizing_preserved_of_ranked C.toOperationalReadback ranked related,
      stronglyNormalizing_reflected (positive.measured (fun _ => (0 : ℕ))) related⟩

/-- The same with terminating administration in place of a rank: a corollary relative to target
termination. Terminating administration at every related state fails for the identity on a source
loop, which is termination exact; `terminationExact_of_ranked` and
`terminationExact_iff_silence` are the results. -/
theorem terminationExact_of_administration (C : OperationalCorrespondence A B)
    (positive : PositiveImplementation C.related)
    (administration : TerminatingAdministration C.toOperationalReadback) :
    TerminationExact C.related where
  weak := by
    intro a t related
    constructor
    · rintro ⟨n, path, normal⟩
      obtain ⟨final, targetPath, finished, _⟩ :=
        evaluation_preserved C (fun there _ => administration there) related path normal
      exact ⟨final, targetPath, finished⟩
    · rintro ⟨final, path, finished⟩
      obtain ⟨n, sourcePath, normal, _⟩ := evaluation_reflected C positive related path finished
      exact ⟨n, sourcePath, normal⟩
  strong := by
    intro a t related
    exact ⟨stronglyNormalizing_preserved C.toOperationalReadback
        (fun there _ => administration there) related,
      stronglyNormalizing_reflected (positive.measured (fun _ => (0 : ℕ))) related⟩

end Exactness

#print axioms stronglyNormalizing_preserved_iff
#print axioms diverges_reflected
#print axioms stronglyNormalizing_preserved_of_ranked
#print axioms terminal_reached_of_ranked
#print axioms weaklyNormalizing_reflected_iff
#print axioms weaklyNormalizing_preserved_iff
#print axioms evaluation_preserved
#print axioms evaluation_reflected
#print axioms positiveImplementation_iff_paths
#print axioms stronglyNormalizing_reflected
#print axioms diverges_preserved
#print axioms infinite_run_realized
#print axioms terminationExact_of_ranked
#print axioms terminationExact_of_administration

end Mettapedia.GSLT.Termination
