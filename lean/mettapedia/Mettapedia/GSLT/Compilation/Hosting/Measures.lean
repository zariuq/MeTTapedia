module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.Independence
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NullsOnTheStep.ParallelClosed.Calculi
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting
public import Mettapedia.GSLT.Core.OperationalReadback

/-!
# Measures on a hosting

A **hosting** of a source system on a target step relates source states to target states so that the two
correspond operationally (`IndexedOperational.OperationalCorrespondence`). The target is a step of the interface
(`Interface.Step`): the step of a program at one frame (`RuleSyntax.step`), the first-order step
(`AnnotatedRuns.firstOrder`), or any other instance. Every transition relation is the admitted relation of an instance
of the interface with no occurrence at all (`RuleSyntax.ofLTS_admitted_iff`), and the uniform compiler hosts every
presentation that passes its checks with the whole object term as the label of one occurrence
(`CompiledGSLT.compile_correct`). So the existence of a hosting says nothing about how much of the source's
structure the target step carries. The measures here say that. Each is a definition over a target step given as a
parameter, and reads only the hosting relation `related`.

* **Uniformity** is the existing `NullsOnTheStep.ParallelClosed.UniformTranslation`: homomorphic on parallel
  composition up to the target's equivalence. Its relational form is `ParallelIsUnion`: the union of two states that
  represent `s` and `s'` represents their composition.
* **Equations absorbed** (`AbsorbsEquations`): equal source states are represented by the same target states, so an
  equation step of the source costs no firing.
* **Residue** (`HoldsResidue`): a proper part of a target state represents the same source state, so the rest of
  the state carries nothing of it.
* **The footprint of a firing** (`footprint`): the occurrences it takes or reads, the `uses` of its commit. A firing
  admitted at a state has its footprint in the state (`footprint_subset`). (`RuleSyntax.Scope.Footprint` is the
  terms a firing mentions, with all the state mentions; it measures shared unknowns, not rows.)
* **Interchange.** The existing `Interface.Transport.Independent` asks, in a transport: both firings admitted, each
  admitted after the other, the two results in one class. The part of it that needs no transport is `AdmittedAfter`:
  after the first, an admitted firing has the selection of the second (`admittedAfter_of_independent`). A firing whose
  footprint holds an occurrence another takes is not admitted after it (`not_admittedAfter_of_taken`), so two firings
  that take one occurrence are independent in no transport (`not_independent_of_common_take`). A hosting **completes
  two source steps in either order** at a state (`CompletesInEitherOrder`) when two firings there complete them and
  each is admitted after the other; it **preserves their interchange** in a transport (`PreservesInterchange`) when
  the two firings are independent there, which is more (`completesInEitherOrder_of_preservesInterchange`). Where
  every firing that completes either step takes one fixed occurrence, neither holds
  (`not_completesInEitherOrder_of_common_take`, `not_preservesInterchange_of_common_take`).
* **Firings per source step** (`CostsAtLeast`): every execution of the target from a state that reaches a state
  representing the end of the step has at least `n` steps.
* **Rows left behind**: the store after an admitted firing has the made identities more and the taken ones fewer
  (`card_present_result`).
* **Strictness** (`Strict`), for a hosting that is a `RuleSyntax.Representation.Hosting.WeakCorrespondence`: its
  potential is zero at every related pair. Then no target step from a related state is silent (`Strict.observed`),
  and every source step is one target step (`Strict.forward_one`). The identity of a system is strict
  (`identityWeak_strict`); a correspondence that spends a silent step before its observed step is not
  (`StrictControls.strict_controls`).

The demand run of the uniform compiler is measured in `DemandRunCollapse`, the native placement of the reflective
calculus in `NativePlacementControl`.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting

open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface (Frames Step Transport)
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits (Commit Enabled fire mem_fire
  disjoint_taken_fire)

universe uO uT uH uOcc uS uF uI uSrc uTgt

/-! ## Parallel composition and equations -/

section Relations

variable {S : Type uSrc} {C : Type uTgt}

/-- **Parallel composition is store union**, for a hosting relation: the union of two composable states that
represent `s` and `s'` represents the composition of `s` and `s'`. -/
def ParallelIsUnion (related : S → C → Prop) (par : S → S → S) (union : C → C → C)
    (composable : C → C → Prop) : Prop :=
  ∀ ⦃s s' : S⦄ ⦃c c' : C⦄, related s c → related s' c' → composable c c' → related (par s s') (union c c')

/-- **A hosting absorbs the equations of its source** when a state that represents a source state represents every
source state equal to it: an equation step costs no firing. -/
def AbsorbsEquations (related : S → C → Prop) (equal : S → S → Prop) : Prop :=
  ∀ ⦃s t : S⦄ ⦃c : C⦄, equal s t → related s c → related t c

/-- A hosting that reads at most one source state from each target state absorbs only the equations between a
source state and itself, at the states it represents. -/
theorem eq_of_absorbs {related : S → C → Prop} {equal : S → S → Prop}
    (functional : ∀ ⦃s t : S⦄ ⦃c : C⦄, related s c → related t c → s = t)
    (absorbs : AbsorbsEquations related equal) {s t : S} {c : C} (equation : equal s t) (represented : related s c) :
    s = t :=
  functional represented (absorbs equation represented)

/-- **Controls.** Over the natural numbers read modulo two, the relation "`c` has the parity of `s`" absorbs
equality of parities, and the relation "`c` is `s`" does not: `0` and `2` are equal modulo two, and `0` is not
`2`. -/
theorem absorbsEquations_controls :
    AbsorbsEquations (fun s c : ℕ => c % 2 = s % 2) (fun s t => s % 2 = t % 2) ∧
      ¬ AbsorbsEquations (fun s c : ℕ => c = s) (fun s t => s % 2 = t % 2) :=
  ⟨fun _ _ _ equation represented => represented.trans equation,
    fun absorbs => absurd (absorbs (s := 0) (t := 2) (c := 0) rfl rfl) (by decide)⟩

/-- **Controls.** Over lists read as their lengths, the length of an append is the sum, so "`c` has length `s`" makes
addition the append; "`c` has length `s` and is no longer than one" does not: two lists of length one append to a
list of length two. -/
theorem parallelIsUnion_controls :
    ParallelIsUnion (fun (s : ℕ) (c : List Unit) => c.length = s) (· + ·) (· ++ ·) (fun _ _ => True) ∧
      ¬ ParallelIsUnion (fun (s : ℕ) (c : List Unit) => c.length = s ∧ c.length ≤ 1) (· + ·) (· ++ ·)
        (fun _ _ => True) := by
  refine ⟨fun s s' c c' first second _ => by simp [first, second], fun union => ?_⟩
  have both := union (s := 1) (s' := 1) (c := [()]) (c' := [()]) ⟨rfl, le_rfl⟩ ⟨rfl, le_rfl⟩ trivial
  exact absurd both.2 (by decide)

/-- **A target state holds residue for a source state**, under a hosting relation and a notion of proper part of a
target state: a proper part of it represents the same source state. -/
def HoldsResidue (related : S → C → Prop) (part : C → C → Prop) (s : S) (c : C) : Prop :=
  ∃ c' : C, part c' c ∧ related s c'

/-- **Controls.** Over lists read as their lengths, with the shorter lists as proper parts: under "`c` has at least
`s` elements" the list of two holds residue for `1`, and under "`c` has length `s`" no list that represents a number
holds residue for it. -/
theorem holdsResidue_controls :
    HoldsResidue (fun (s : ℕ) (c : List Unit) => s ≤ c.length) (fun c' c => c'.length < c.length) 1 [(), ()] ∧
      ∀ (s : ℕ) (c : List Unit), c.length = s →
        ¬ HoldsResidue (fun (s : ℕ) (c : List Unit) => c.length = s) (fun c' c => c'.length < c.length) s c :=
  ⟨⟨[()], Nat.lt_succ_self 1, le_rfl⟩, fun _ _ represented ⟨_, shorter, same⟩ =>
    absurd (same.trans represented.symm) (Nat.ne_of_lt shorter)⟩

end Relations

/-! ## Footprints and interchange -/

section Steps

variable {Obj : Type uO} {Tm : Obj → Type uT} {Hom : Obj → Obj → Type uH} {X : Frames Tm Hom}
  {O : Type uOcc} [DecidableEq O] {State : Type uS} {Firing : State → Type uF} (P : Step X O State Firing)

/-- **The footprint of a firing**: the occurrences it takes or reads. -/
def footprint {s : State} (f : Firing s) : Finset O := ((P.selection f).commit (T := Unit)).uses

theorem mem_footprint {s : State} {f : Firing s} {o : O} :
    o ∈ footprint P f ↔ o ∈ (P.selection f).taken ∨ o ∈ (P.selection f).read := by
  simp [footprint, Selection.commit]

/-- The footprint of an admitted firing is in the state. -/
theorem footprint_subset {s : State} {f : Firing s} (admitted : P.Admits f) : footprint P f ⊆ P.present s := by
  have enabled := (P.prepares admitted).2.1
  intro o member
  rcases Commit.mem_uses.mp member with taken | kept
  · exact enabled.taken_subset taken
  · exact enabled.kept_subset kept

/-- What a firing takes is absent from its result. -/
theorem taken_not_mem_result {s : State} {f : Firing s} (admitted : P.Admits f) {o : O}
    (taken : o ∈ (P.selection f).taken) : o ∉ P.present (P.result f admitted) := by
  rw [P.present_result f admitted]
  exact fun inside => Finset.disjoint_left.mp (disjoint_taken_fire (P.prepares admitted).2.1)
    (by simpa [Selection.commit] using taken) inside

/-- **A second firing is admitted after a first**, keeping its selection: the first is admitted, and at its result
an admitted firing has the selection of the second. It asks for no transport. -/
def AdmittedAfter {s : State} (f g : Firing s) : Prop :=
  ∃ (first : P.Admits f) (after : Firing (P.result f first)), P.selection after = P.selection g ∧ P.Admits after

/-- **A firing whose footprint holds an occurrence another takes is not admitted after it**: the occurrence is
gone. -/
theorem not_admittedAfter_of_taken {s : State} {f g : Firing s} {o : O} (taken : o ∈ (P.selection f).taken)
    (used : o ∈ footprint P g) : ¬ AdmittedAfter P f g := by
  rintro ⟨first, after, same, admitted⟩
  have member : o ∈ footprint P after := by
    rw [mem_footprint, same]
    exact (mem_footprint P).mp used
  exact taken_not_mem_result P first taken (footprint_subset P admitted member)

/-- **Independent firings are admitted after each other**, in every transport: a residual keeps its selection. -/
theorem admittedAfter_of_independent (T : Transport.{uO, uT, uH, uOcc, uS, uF, uI} P) {s : State} {f g : Firing s}
    (independent : T.Independent s f g) : AdmittedAfter P f g ∧ AdmittedAfter P g f := by
  obtain ⟨first, second, afterFirst, afterSecond, -⟩ := independent
  exact ⟨⟨first, T.residual f first g, T.selection_residual f first g, afterFirst⟩,
    ⟨second, T.residual g second f, T.selection_residual g second f, afterSecond⟩⟩

/-- **Two firings that take one occurrence are independent in no transport.** -/
theorem not_independent_of_common_take (T : Transport.{uO, uT, uH, uOcc, uS, uF, uI} P) {s : State}
    {f g : Firing s} {o : O} (inFirst : o ∈ (P.selection f).taken) (inSecond : o ∈ (P.selection g).taken) :
    ¬ T.Independent s f g := fun independent =>
  not_admittedAfter_of_taken P inFirst ((mem_footprint P).mpr (.inl inSecond))
    (admittedAfter_of_independent P T independent).1

/-- **A hosting completes two source steps in either order at a state** when two firings there complete them,
their results representing the ends of the two steps, and each is admitted after the other. -/
def CompletesInEitherOrder {S : Type uSrc} (related : S → State → Prop) (first second : S) (c : State) : Prop :=
  ∃ f g : Firing c, AdmittedAfter P f g ∧ AdmittedAfter P g f ∧
    (∃ admitted, related first (P.result f admitted)) ∧ ∃ admitted, related second (P.result g admitted)

/-- **A hosting preserves the interchange of two source steps at a state**, in a transport, when two independent
firings there complete them: their results represent the ends of the two steps. -/
def PreservesInterchange {S : Type uSrc} (related : S → State → Prop)
    (T : Transport.{uO, uT, uH, uOcc, uS, uF, uI} P) (first second : S) (c : State) : Prop :=
  ∃ f g : Firing c, T.Independent c f g ∧ (∃ admitted, related first (P.result f admitted)) ∧
    ∃ admitted, related second (P.result g admitted)

/-- A hosting that preserves the interchange of two steps in a transport completes them in either order. -/
theorem completesInEitherOrder_of_preservesInterchange {S : Type uSrc} (related : S → State → Prop)
    (T : Transport.{uO, uT, uH, uOcc, uS, uF, uI} P) {first second : S} {c : State}
    (preserves : PreservesInterchange P related T first second c) :
    CompletesInEitherOrder P related first second c := by
  obtain ⟨f, g, independent, endF, endG⟩ := preserves
  obtain ⟨afterF, afterG⟩ := admittedAfter_of_independent P T independent
  exact ⟨f, g, afterF, afterG, endF, endG⟩

/-- **Where every firing that completes either step takes one fixed occurrence, the two steps are completed in
no order.** -/
theorem not_completesInEitherOrder_of_common_take {S : Type uSrc} (related : S → State → Prop)
    {first second : S} {c : State} {o : O}
    (takesFirst : ∀ (f : Firing c) (admitted : P.Admits f), related first (P.result f admitted) →
      o ∈ (P.selection f).taken)
    (takesSecond : ∀ (g : Firing c) (admitted : P.Admits g), related second (P.result g admitted) →
      o ∈ (P.selection g).taken) :
    ¬ CompletesInEitherOrder P related first second c := by
  rintro ⟨f, g, afterF, -, ⟨admittedF, endF⟩, ⟨admittedG, endG⟩⟩
  exact not_admittedAfter_of_taken P (takesFirst f admittedF endF)
    ((mem_footprint P).mpr (.inl (takesSecond g admittedG endG))) afterF

/-- **Where every firing that completes either step takes one fixed occurrence, no interchange is preserved**, in
any transport. -/
theorem not_preservesInterchange_of_common_take {S : Type uSrc} (related : S → State → Prop)
    (T : Transport.{uO, uT, uH, uOcc, uS, uF, uI} P) {first second : S} {c : State} {o : O}
    (takesFirst : ∀ (f : Firing c) (admitted : P.Admits f), related first (P.result f admitted) →
      o ∈ (P.selection f).taken)
    (takesSecond : ∀ (g : Firing c) (admitted : P.Admits g), related second (P.result g admitted) →
      o ∈ (P.selection g).taken) :
    ¬ PreservesInterchange P related T first second c := fun preserves =>
  not_completesInEitherOrder_of_common_take P related takesFirst takesSecond
    (completesInEitherOrder_of_preservesInterchange P related T preserves)

/-- **Rows left behind by a firing**: the store after an admitted firing with distinct selections has the made
identities more and the taken ones fewer. -/
theorem card_present_result {s : State} {f : Firing s} (admitted : P.Admits f)
    (takenDistinct : (P.selection f).taken.Nodup) (madeDistinct : (P.selection f).made.Nodup) :
    (P.present (P.result f admitted)).card + (P.selection f).taken.length =
      (P.present s).card + (P.selection f).made.length := by
  have enabled := (P.prepares admitted).2.1
  have takenCard : ((P.selection f).commit (T := Unit)).taken.card = (P.selection f).taken.length := by
    simpa [Selection.commit] using List.toFinset_card_of_nodup takenDistinct
  have madeCard : ((P.selection f).commit (T := Unit)).made.card = (P.selection f).made.length := by
    simpa [Selection.commit] using List.toFinset_card_of_nodup madeDistinct
  have apart : Disjoint (P.present s \ ((P.selection f).commit (T := Unit)).taken)
      ((P.selection f).commit (T := Unit)).made :=
    Finset.disjoint_left.mpr fun o inRest made =>
      Finset.disjoint_left.mp enabled.fresh made (Finset.mem_sdiff.mp inRest).1
  rw [P.present_result f admitted, fire, Finset.card_union_of_disjoint apart,
    Finset.card_sdiff_of_subset enabled.taken_subset, takenCard, madeCard]
  have bound : (P.selection f).taken.length ≤ (P.present s).card := by
    rw [← takenCard]
    exact Finset.card_le_card enabled.taken_subset
  omega

end Steps

/-! ## Firings per source step -/

section Costs

variable {source : GSLT.{uSrc}} {target : GSLT.{uTgt}}

/-- **A source state costs at least `n` firings from a target state**: every execution of the target from the state
that reaches a state representing it has at least `n` steps. -/
def CostsAtLeast (related : source.Term → target.Term → Prop) (after : source.Term) (current : target.Term)
    (n : ℕ) : Prop :=
  ∀ (final : target.Term) (path : ExecutionPath target current final), related after final → n ≤ path.length

theorem CostsAtLeast.mono {related : source.Term → target.Term → Prop} {after : source.Term}
    {current : target.Term} {n m : ℕ} (costs : CostsAtLeast related after current n) (le : m ≤ n) :
    CostsAtLeast related after current m :=
  fun final path represented => le.trans (costs final path represented)

/-- Every source state costs at least no firing, and a state already represented costs no more. -/
theorem costsAtLeast_zero (related : source.Term → target.Term → Prop) (after : source.Term)
    (current : target.Term) : CostsAtLeast related after current 0 :=
  fun _ _ _ => Nat.zero_le _

theorem not_costsAtLeast_one_of_related {related : source.Term → target.Term → Prop} {after : source.Term}
    {current : target.Term} (represented : related after current) : ¬ CostsAtLeast related after current 1 :=
  fun costs => Nat.not_succ_le_zero 0 (costs current (.refl current) represented)

end Costs

/-! ## Strictness of a weak correspondence -/

section Strictness

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting
  (WeakCorrespondence SilentStep)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)

variable {source : GSLT.{uSrc}} {target : GSLT.{uTgt}}

/-- **A strict weak correspondence**: its potential is zero at every related pair. -/
def Strict (C : WeakCorrespondence source target) : Prop :=
  ∀ ⦃a : source.Term⦄ ⦃t : target.Term⦄, C.related a t → C.potential a t = 0

/-- **Under a strict correspondence every target step from a related state is observed**: it is a source step, and
it lands on a state that shows the new source state. -/
theorem Strict.observed {C : WeakCorrespondence source target} (strict : Strict C) {a : source.Term}
    {t t' : target.Term} (related : C.related a t) (stepped : target.Step t t') :
    ∃ b, source.Step a b ∧ C.related b t' ∧ C.shows b t' := by
  rcases C.readStep related stepped with ⟨-, lower⟩ | observed
  · rw [strict related] at lower
    exact absurd lower (Nat.not_lt_zero _)
  · exact observed

/-- **Under a strict correspondence every source step is one target step**, to a state that shows its end. -/
theorem Strict.forward_one {C : WeakCorrespondence source target} (strict : Strict C) {a b : source.Term}
    {t : target.Term} (related : C.related a t) (stepped : source.Step a b) :
    ∃ t', target.Step t t' ∧ C.related b t' ∧ C.shows b t' := by
  obtain ⟨t₁, t₂, silent, step, related₂, shown₂⟩ := C.forward related stepped
  rcases silent.cases_head with same | ⟨_, first, -⟩
  · subst same
    exact ⟨t₂, step, related₂, shown₂⟩
  · have lower := first.2.2
    rw [strict related] at lower
    exact absurd lower (Nat.not_lt_zero _)

/-- A correspondence with one observed target step per source step in both directions. -/
abbrev strictOfObservedSteps (related shows : source.Term → target.Term → Prop)
    (unique : ∀ {a b t}, shows a t → shows b t → a = b)
    (reflect : ∀ {a t t'}, related a t → target.Step t t' →
      ∃ b, source.Step a b ∧ related b t' ∧ shows b t')
    (realize : ∀ {a b t}, related a t → source.Step a b →
      ∃ t', target.Step t t' ∧ related b t' ∧ shows b t') :
    WeakCorrespondence source target where
  related := related
  shows := shows
  shows_unique {_ _ _} first second := unique first second
  potential _ _ := 0
  readStep connected step := .inr (reflect connected step)
  forward {_ _ t} connected step := by
    obtain ⟨t', stepped, represented, shown⟩ := realize connected step
    exact ⟨t, t', .refl, stepped, represented, shown⟩

/-- When the relation is also the functional observation, endpoint evidence is shared. -/
abbrev strictOfMatchingSteps (related : source.Term → target.Term → Prop)
    (unique : ∀ {a b t}, related a t → related b t → a = b)
    (reflect : ∀ {a t t'}, related a t → target.Step t t' → ∃ b, source.Step a b ∧ related b t')
    (realize : ∀ {a b t}, related a t → source.Step a b → ∃ t', target.Step t t' ∧ related b t') :
    WeakCorrespondence source target :=
  strictOfObservedSteps related related (fun {_ _ _} first second => unique first second)
    (fun {_ _ _} connected step => by
      obtain ⟨b, stepped, shown⟩ := reflect connected step
      exact ⟨b, stepped, shown, shown⟩)
    (fun {_ _ _} connected step => by
      obtain ⟨t', stepped, shown⟩ := realize connected step
      exact ⟨t', stepped, shown, shown⟩)

/-- An injective state encoding gives a strict hosting when it preserves and reflects steps at images. -/
abbrev strictOfEmbedding (encode : source.Term → target.Term) (injective : Function.Injective encode)
    (reflect : ∀ {a t'}, target.Step (encode a) t' → ∃ b, source.Step a b ∧ t' = encode b)
    (realize : ∀ {a b}, source.Step a b → target.Step (encode a) (encode b)) :
    WeakCorrespondence source target :=
  strictOfMatchingSteps (fun a t => t = encode a)
    (fun {_ _ _} first second => injective (first.symm.trans second))
    (by rintro a t t' rfl stepped; exact reflect stepped)
    (by rintro a b t rfl stepped; exact ⟨encode b, realize stepped, rfl⟩)

/-- **The identity of a system, as a weak correspondence**: every step is observed as itself. -/
def identityWeak (S : GSLT.{uSrc}) : WeakCorrespondence S S :=
  strictOfMatchingSteps Eq (fun {_ _ _} first second => first.trans second.symm)
    (by rintro a t t' rfl stepped; exact ⟨t', stepped, rfl⟩)
    (by rintro a b t rfl stepped; exact ⟨b, stepped, rfl⟩)

theorem identityWeak_strict (S : GSLT.{uSrc}) : Strict (identityWeak S) := fun _ _ _ => rfl

namespace StrictControls

/-- The source of the control: `false` steps to `true`. -/
def Turns (a b : Bool) : Prop := a = false ∧ b = true

/-- The target of the control: `0` steps to `1`, and `1` to `2`. -/
def Counts (n m : ℕ) : Prop := n < 2 ∧ m = n + 1

/-- `false` is held at `0` and at `1`, `true` at `2`. -/
def Held (a : Bool) (n : ℕ) : Prop := (a = false ∧ n < 2) ∨ (a = true ∧ n = 2)

/-- `2` shows `true`. -/
def Shown (a : Bool) (n : ℕ) : Prop := a = true ∧ n = 2

/-- The silent steps left before the step of `false` is observed. -/
def left (a : Bool) (n : ℕ) : ℕ := if a = false then 1 - n else 0

theorem twoSteps_readStep {a : Bool} {n m : ℕ} (held : Held a n) (stepped : Counts n m) :
    (Held a m ∧ left a m < left a n) ∨ ∃ b, Turns a b ∧ Held b m ∧ Shown b m := by
  obtain ⟨below, rfl⟩ := stepped
  rcases held with ⟨rfl, -⟩ | ⟨rfl, rfl⟩
  · interval_cases n
    · exact Or.inl ⟨Or.inl ⟨rfl, by decide⟩, by decide⟩
    · exact Or.inr ⟨true, ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, rfl, rfl⟩
  · exact absurd below (by decide)

theorem twoSteps_forward {a b : Bool} {n : ℕ} (held : Held a n) (stepped : Turns a b) :
    ∃ n₁ n₂ : ℕ, Relation.ReflTransGen (SilentStep (equalityGSLT ℕ Counts) Held left a) n n₁ ∧
      Counts n₁ n₂ ∧ Held b n₂ ∧ Shown b n₂ := by
  obtain ⟨rfl, rfl⟩ := stepped
  rcases held with ⟨-, below⟩ | ⟨wrong, -⟩
  · interval_cases n
    · exact ⟨1, 2, .single ⟨(show Counts 0 1 from ⟨by decide, rfl⟩), Or.inl ⟨rfl, by decide⟩, by decide⟩,
        ⟨by decide, rfl⟩, Or.inr ⟨rfl, rfl⟩, rfl, rfl⟩
    · exact ⟨1, 2, .refl, ⟨by decide, rfl⟩, Or.inr ⟨rfl, rfl⟩, rfl, rfl⟩
  · exact absurd wrong (by decide)

/-- **A weak correspondence with a silent step**: `false` is held at `0` and at `1`, `true` at `2`. The step from
`0` to `1` is silent, the step from `1` to `2` is observed. -/
def twoSteps : WeakCorrespondence (equalityGSLT Bool Turns) (equalityGSLT ℕ Counts) where
  related := Held
  shows := Shown
  shows_unique := fun first second => first.1.trans second.1.symm
  potential := left
  readStep := twoSteps_readStep
  forward := twoSteps_forward

/-- **Controls.** The identity of a system is strict; the correspondence with a silent step is not: it holds
`false` at `0` with potential one. -/
theorem strict_controls : Strict (identityWeak (equalityGSLT Bool Turns)) ∧ ¬ Strict twoSteps := by
  refine ⟨identityWeak_strict _, fun strict => ?_⟩
  have zero : left false 0 = 0 :=
    strict (a := false) (t := (0 : ℕ)) (show Held false 0 from Or.inl ⟨rfl, by decide⟩)
  exact absurd zero (by decide)

end StrictControls

end Strictness

#print axioms eq_of_absorbs
#print axioms absorbsEquations_controls
#print axioms parallelIsUnion_controls
#print axioms holdsResidue_controls
#print axioms footprint_subset
#print axioms not_admittedAfter_of_taken
#print axioms admittedAfter_of_independent
#print axioms not_independent_of_common_take
#print axioms completesInEitherOrder_of_preservesInterchange
#print axioms not_completesInEitherOrder_of_common_take
#print axioms not_preservesInterchange_of_common_take
#print axioms card_present_result
#print axioms not_costsAtLeast_one_of_related
#print axioms Strict.observed
#print axioms Strict.forward_one
#print axioms identityWeak_strict
#print axioms StrictControls.strict_controls

end Mettapedia.GSLT.Compilation.Hosting
