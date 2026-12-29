module

public import Mettapedia.GSLT.Core.GSLTConstructions
public import Mettapedia.GSLT.Core.StructuralIsomorphism
public import Mettapedia.GSLT.Core.SpendLiftInterchange
public import Mettapedia.GSLT.Causality.TraceCostValuation
public import Mettapedia.GSLT.Causality.ResourceProduct
public import Mathlib.Algebra.Order.Monoid.WithTop
public import Mathlib.Order.WellFounded

/-!
# Layers over a language, and how to take them off

Steps can cost something, need a right, or draw on a budget. The language itself does not change by that: a layer only
says for each occurrence of a step what the step does with a resource (`Layer`). In the language with the layer
(`Layer.language`) a term stands beside what is at hand, and a step can be made if the resource allows it.

## What holds for every layer

* **It adds no step** (`Layer.erase_step`). The runs of the language with the layer are exactly the runs of the language
  that the resource allows (`Layer.exists_run_iff`).
* **A step whose resource is there can be made** (`Layer.step_of_uses`). A layer that forbids only for want of its
  resource (`Layer.OnlyForWant`) lets each step pass if there is enough (`Layer.step_with_enough`), and with an endless
  resource nothing is forbidden (`Layer.endless_step_iff`). A guard that looks at the term forbids for another reason
  (`Controls.forbids_for_another_reason`).
* **Layers over different resources commute** (`Layer.onTopComm`), and one on top of the other is the one layer over the
  pair (`Layer.onTopIso`).
* **The order of steps that do not touch each other is no matter**, if it is none where two of them follow each other
  (`Layer.usesAlong_of_traceEq`).

## Costs, rights and bills

* `purse`: each step takes its price out of a purse. What a run has paid is the sum of the prices of its steps
  (`purse_usesAlong`), in every order of steps that do not touch each other (`purse_of_traceEq`). For each finite run
  there is a finite purse that is enough (`purse_enough`).
* `right`: a step needs something, and leaves it there.
* `bill`: nothing is refused, and the prices are added up. This is the lift `GSLT.spendLift` (`bill_step_iff`).

**Two layers on the same resource** need not commute. Two costs out of one purse do (`purse_inTurn_comm`). But if one of
them needs that a coin is there and the other one takes it, it matters which is asked first (`Controls.shared_purse`).

**A price belongs to an occurrence**, not to the two ends of a step. Where two rewrites make the same step, two layers
that look only at its ends take the time of the one rewrite and the money of the other
(`Controls.prices_belong_to_occurrences`). And a price that looks at the term can make the order matter
(`Controls.price_by_term`).

## Priorities

A priority can be taken off as well: every run of the choice is a run of the language, and it is stuck only where the
language is (`foremost_run`, `foremost_sameNormalForms`). To take the first ready alternative in the written order is
the best known case (`firstWritten_refines`). But a priority forbids steps for which nothing is wanting, and it does not
commute with a purse: who chooses among what can be paid can go on where somebody who pays for what was chosen is stuck
(`Controls.choose_and_pay`).

## Special cases in the library

| | adds no step | forbids only for want | two layers | what a run pays |
|---|---|---|---|---|
| `GSLT.spendLift`: a bill for any language | `spendLift_erase_step` | forbids nothing (`spendLift_lift_step`) | `spendLift_interchange_step_iff`, with prices of the two ends | `spendLift_multiStep_factors` |
| `GSLT.restrict`: a guard for any language | `restrict_simulation` | | with a bill: `spendLift_restrict_comm` | |
| `ResourceInteraction.funded`: rewrites on bags, paid out of a bag of tokens; it is a purse (`funded_step_iff`) | `funded_fire` | `funded_enables_iff` | `layered_fires_iff` | `funded_run_conserved` |
| `ResourceInteraction.locatedPermitted`: rights, and ordered purses at places | `locatedPermitted_original_path` | `locatedPermitted_admission_iff` | | `locatedPermitted_exact_key_ledger` |
| `TraceCostValuation`: prices of the rewrites of any language | | | | `siteCostValuation_descends` |
| `LayeredDefinition.layered`: a purse written into a language definition; up to its equations it is a layer (`modulo_iff`) | `step_layered_iff` | | `step_twice_iff` | `New.counted_iff` |
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Causality.ResourceLayers

open Mettapedia.GSLT
open Mettapedia.GSLT.Core.InteractionEvent
open Mettapedia.GSLT.Causality.OccurrenceHistory
open Mettapedia.GSLT.Causality.EventConcurrency

universe uTerm uSite uEvent uResource uOther uPrice uTile uRes uRewrite uTok

variable {S : GSLT.{uTerm}} {P : InteractionPresentation.{uSite, uEvent} S}

/-! ## A layer, and the language with it -/

/-- **A layer over a language.** For each occurrence of a step it says what the step does with a resource: with `r` at
hand it can be made, and leaves `r'`. -/
structure Layer (P : InteractionPresentation.{uSite, uEvent} S) (Resource : Type uResource) where
  uses : ∀ {site : P.Site} {s t : S.Term}, P.Event site s t → Resource → Resource → Prop

namespace Layer

variable {Resource : Type uResource} {Other : Type uOther}

/-- **The language with the layer.** Its terms stand beside what is at hand, and its steps are the occurrences that the
resource allows. -/
def language (L : Layer P Resource) : GSLT where
  Term := S.Term × Resource
  equations := S.spendSetoid Resource
  rewrites := fun x y => ∃ (s t : S.Term) (site : P.Site) (e : P.Event site s t),
    S.Equiv x.1 s ∧ S.Equiv t y.1 ∧ L.uses e x.2 y.2
  rewrites_resp_left := by
    rintro x x' y ⟨same, equal⟩ ⟨s, t, site, e, starts, ends, uses⟩
    exact ⟨y, ⟨s, t, site, e, S.equations.iseqv.trans (S.equations.iseqv.symm same) starts, ends, equal ▸ uses⟩,
      S.equations.iseqv.refl _, rfl⟩
  rewrites_resp_right := by
    rintro x y y' ⟨s, t, site, e, starts, ends, uses⟩ ⟨same, equal⟩
    exact ⟨s, t, site, e, starts, S.equations.iseqv.trans ends same, equal ▸ uses⟩

/-- Its occurrences are those of the language, each with what it does to the resource. -/
def steps (L : Layer P Resource) : InteractionPresentation.{uSite, uEvent} L.language where
  Site := P.Site
  Event := fun site x y => {e : P.Event site x.1 y.1 // L.uses e x.2 y.2}
  sound := fun {site x y} e => ⟨x.1, y.1, site, e.1, S.equations.iseqv.refl _, S.equations.iseqv.refl _, e.2⟩

instance (L : Layer P Resource) [decide : DecidableEq P.Site] : DecidableEq L.steps.Site := decide

variable (L : Layer P Resource)

/-- **A layer adds no step.** Without what is at hand each step of the layered language is a step of the language. -/
theorem erase_step {x y : S.Term × Resource} (step : L.language.Step x y) : S.Step x.1 y.1 := by
  obtain ⟨s, t, site, e, starts, ends, _⟩ := step
  obtain ⟨u, next, same⟩ := S.rewrites_resp_left (S.equations.iseqv.symm starts) (P.sound e)
  exact S.rewrites_resp_right next (S.equations.iseqv.trans (S.equations.iseqv.symm same) ends)

/-- **A step whose resource is there can be made.** -/
theorem step_of_uses {site : P.Site} {s t : S.Term} (e : P.Event site s t) {r r' : Resource} (there : L.uses e r r') :
    L.language.Step (s, r) (t, r') :=
  ⟨s, t, site, e, S.equations.iseqv.refl _, S.equations.iseqv.refl _, there⟩

/-- **A layer that forbids only for want of its resource**: each step can be made with enough, and also with more. -/
def OnlyForWant [LE Resource] : Prop :=
  ∀ {site : P.Site} {s t : S.Term} (e : P.Event site s t), ∃ enough, ∀ r, enough ≤ r → ∃ r', L.uses e r r'

/-- With enough at hand each step of the language can be made. -/
theorem step_with_enough [LE Resource] (want : L.OnlyForWant) (complete : P.Complete) {s t : S.Term}
    (step : S.Step s t) :
    ∃ enough, ∀ r, enough ≤ r → ∃ r', L.language.Step (s, r) (t, r') := by
  obtain ⟨⟨_, e⟩⟩ := complete step
  obtain ⟨enough, pays⟩ := want e
  exact ⟨enough, fun r more => (pays r more).imp fun _ uses => L.step_of_uses e uses⟩

/-- **At `r` the resource never ends**: each step can be made, and leaves it as it is. -/
def Endless (r : Resource) : Prop :=
  ∀ {site : P.Site} {s t : S.Term} (e : P.Event site s t) (r' : Resource), L.uses e r r' ↔ r' = r

/-- **With an endless resource a layer forbids nothing.** The steps are those of the language, and it stays endless. -/
theorem endless_step_iff {r : Resource} (endless : L.Endless r) (complete : P.Complete) {s : S.Term}
    {y : S.Term × Resource} : L.language.Step (s, r) y ↔ S.Step s y.1 ∧ y.2 = r := by
  constructor
  · intro step
    refine ⟨L.erase_step step, ?_⟩
    obtain ⟨_, _, _, e, _, _, uses⟩ := step
    exact (endless e _).mp uses
  · rintro ⟨step, stays⟩
    obtain ⟨⟨site, e⟩⟩ := complete step
    exact ⟨s, y.1, site, e, S.equations.iseqv.refl _, S.equations.iseqv.refl _, (endless e _).mpr stays⟩

/-! ## Two layers -/

/-- The layer `K` over the language that has the layer `L` already. -/
def onTop (K : Layer P Other) (L : Layer P Resource) : Layer L.steps Other := ⟨fun e => K.uses e.1⟩

variable (K : Layer P Other)

/-- **Both layers at once**, each with its own resource. -/
def pair : Layer P (Resource × Other) := ⟨fun e x y => L.uses e x.1 y.1 ∧ K.uses e x.2 y.2⟩

/-- **To put one layer over another is to have the one layer of both.** -/
def onTopIso : GSLT.StructuralIsomorphism (K.onTop L).language (L.pair K).language where
  termEquiv := Equiv.prodAssoc S.Term Resource Other
  equiv_iff x y := by
    constructor
    · rintro ⟨same, equal⟩
      obtain ⟨first, second⟩ := Prod.ext_iff.mp equal
      exact ⟨⟨same, first⟩, second⟩
    · rintro ⟨⟨same, equal⟩, equal'⟩
      exact ⟨same, Prod.ext equal equal'⟩
  step_iff x y := by
    constructor
    · rintro ⟨s, t, site, e, starts, ends, uses, uses'⟩
      exact ⟨(s, x.1.2), (t, y.1.2), site, ⟨e, uses⟩, ⟨starts, rfl⟩, ⟨ends, rfl⟩, uses'⟩
    · rintro ⟨⟨s, r⟩, ⟨t, r'⟩, site, ⟨e, uses⟩, ⟨starts, equal⟩, ⟨ends, equal'⟩, uses'⟩
      refine ⟨s, t, site, e, starts, ends, ?_, uses'⟩
      change L.uses e x.1.2 y.1.2
      rw [show x.1.2 = r from equal, show y.1.2 = r' from equal'.symm]
      exact uses

/-- The two resources can be written in the other order. -/
def pairSwap : GSLT.StructuralIsomorphism (L.pair K).language (K.pair L).language where
  termEquiv := Equiv.prodCongr (Equiv.refl S.Term) (Equiv.prodComm Resource Other)
  equiv_iff x y := by
    constructor <;>
    · rintro ⟨same, equal⟩
      obtain ⟨first, second⟩ := Prod.ext_iff.mp equal
      exact ⟨same, Prod.ext second first⟩
  step_iff x y := by
    constructor
    · rintro ⟨s, t, site, e, starts, ends, uses, uses'⟩
      exact ⟨s, t, site, e, starts, ends, uses', uses⟩
    · rintro ⟨s, t, site, e, starts, ends, uses, uses'⟩
      exact ⟨s, t, site, e, starts, ends, uses', uses⟩

/-- **Two layers over different resources commute.** -/
def onTopComm : GSLT.StructuralIsomorphism (K.onTop L).language (L.onTop K).language :=
  ((L.onTopIso K).trans (L.pairSwap K)).trans (K.onTopIso L).symm

/-- Two layers over the same resource: each step first does what `L` says, and then what `K` says. -/
def inTurn (L K : Layer P Resource) : Layer P Resource := ⟨fun e r r' => ∃ m, L.uses e r m ∧ K.uses e m r'⟩

/-! ## Runs -/

/-- What a run does with the resource, step after step. -/
def usesAlong (L : Layer P Resource) : {s t : S.Term} → OccurrencePath P s t → Resource → Resource → Prop
  | _, _, .refl _, r, r' => r' = r
  | _, _, .cons o rest, r, r' => ∃ m, L.uses o.evidence r m ∧ usesAlong L rest m r'

/-- Taking the layer off a run: the same occurrences in the same order, without what is at hand. -/
def eraseRun (L : Layer P Resource) : {x y : S.Term × Resource} →
    OccurrencePath (theory := L.language) L.steps x y → OccurrencePath P x.1 y.1
  | _, _, .refl x => .refl x.1
  | _, _, .cons o rest => .cons ⟨o.site, o.evidence.1⟩ (eraseRun L rest)

theorem usesAlong_eraseRun (L : Layer P Resource) : {x y : S.Term × Resource} →
    (q : OccurrencePath (theory := L.language) L.steps x y) → L.usesAlong (L.eraseRun q) x.2 y.2
  | _, _, .refl _ => rfl
  | _, _, .cons o rest => ⟨_, o.evidence.2, usesAlong_eraseRun L rest⟩

/-- **The runs of the layered language are the runs of the language that the resource allows.** -/
theorem exists_run_iff {s t : S.Term} (p : OccurrencePath P s t) (r r' : Resource) :
    (∃ q : OccurrencePath (theory := L.language) L.steps (s, r) (t, r'), L.eraseRun q = p) ↔ L.usesAlong p r r' := by
  constructor
  · rintro ⟨q, rfl⟩
    exact L.usesAlong_eraseRun q
  · intro uses
    induction p generalizing r with
    | refl s =>
      obtain rfl : r' = r := uses
      exact ⟨.refl _, rfl⟩
    | @cons s m t o rest ih =>
      obtain ⟨between, first, later⟩ := uses
      obtain ⟨q, erased⟩ := ih between later
      refine ⟨.cons (theory := L.language) (P := L.steps) (source := (s, r)) (middle := (m, between))
        ⟨o.site, ⟨o.evidence, first⟩⟩ q, ?_⟩
      change OccurrencePath.cons ⟨o.site, o.evidence⟩ (L.eraseRun q) = _
      rw [erased]

theorem usesAlong_append {s m t : S.Term} (p : OccurrencePath P s m) (q : OccurrencePath P m t) (r r' : Resource) :
    L.usesAlong (p.append q) r r' ↔ ∃ between, L.usesAlong p r between ∧ L.usesAlong q between r' := by
  induction p generalizing r with
  | refl s =>
    constructor
    · exact fun uses => ⟨r, rfl, uses⟩
    · rintro ⟨_, rfl, uses⟩
      exact uses
  | cons o rest ih =>
    constructor
    · rintro ⟨n, first, uses⟩
      obtain ⟨between, before, after⟩ := (ih q n).mp uses
      exact ⟨between, ⟨n, first, before⟩, after⟩
    · rintro ⟨between, ⟨n, first, before⟩, after⟩
      exact ⟨n, first, (ih q n).mpr ⟨between, before, after⟩⟩

/-- **A layer does not see the order of steps that do not touch each other**, if it does not see it where two of them
follow each other. The squares of `T` are the pairs of such steps. -/
theorem usesAlong_of_traceEq (T : TileSystem.{uSite, uEvent, uTile} P)
    (square : ∀ {s : S.Term} (tile : T.Tile s) (r r' : Resource),
      L.usesAlong (T.route tile) r r' ↔ L.usesAlong (T.swapped tile) r r')
    {s t : S.Term} {p q : OccurrencePath P s t} (same : TraceEq T p q) (r r' : Resource) :
    L.usesAlong p r r' ↔ L.usesAlong q r r' := by
  induction same generalizing r r' with
  | refl _ => rfl
  | symm _ ih => exact (ih r r').symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ r r').trans (ih₂ r r')
  | tile tile => exact square tile r r'
  | cong_left pre _ ih => simp only [usesAlong_append, ih]
  | cong_right post _ ih => simp only [usesAlong_append, ih]

end Layer

/-! ## Costs, rights and bills -/

section Purse

variable {M : Type uPrice} [AddCommMonoid M]

/-- **A purse**: each step takes its price out of it. `⊤` is a purse that never gets empty. -/
def purse (price : OccurrenceValuation P M) : Layer P (WithTop M) :=
  ⟨fun {site _ _} e r r' => r = ↑(price.grade ⟨site, e⟩) + r'⟩

theorem purse_endless (price : OccurrenceValuation P M) : (purse price).Endless ⊤ := by
  intro site s t e r'
  change ⊤ = ↑(price.grade ⟨site, e⟩) + r' ↔ r' = ⊤
  rw [eq_comm, WithTop.add_eq_top]
  exact or_iff_right (WithTop.coe_ne_top)

/-- A purse forbids only for want of money. -/
theorem purse_onlyForWant [PartialOrder M] [IsOrderedAddMonoid M] [CanonicallyOrderedAdd M]
    (price : OccurrenceValuation P M) :
    (purse price).OnlyForWant := by
  intro site s t e
  exact ⟨↑(price.grade ⟨site, e⟩), fun r enough => le_iff_exists_add.mp enough⟩

/-- **What a run has paid is the sum of the prices of its steps.** -/
theorem purse_usesAlong (price : OccurrenceValuation P M) {s t : S.Term} (p : OccurrencePath P s t)
    (r r' : WithTop M) : (purse price).usesAlong p r r' ↔ r = ↑(price.onPath p) + r' := by
  induction p generalizing r with
  | refl s =>
    change r' = r ↔ r = ↑(0 : M) + r'
    rw [WithTop.coe_zero, zero_add, eq_comm]
  | cons o rest ih =>
    change (∃ m, r = ↑(price.grade o) + m ∧ (purse price).usesAlong rest m r') ↔
      r = ↑(price.grade o + price.onPath rest) + r'
    simp only [ih, exists_eq_right, WithTop.coe_add, add_assoc]

/-- **Each finite run can be paid out of a finite purse.** What it needs is the sum of its prices, and then nothing is
left. -/
theorem purse_enough (price : OccurrenceValuation P M) {s t : S.Term} (p : OccurrencePath P s t) :
    (purse price).usesAlong p ↑(price.onPath p) 0 :=
  (purse_usesAlong price p _ _).mpr (add_zero _).symm

/-- **The order of steps that do not touch each other is no matter**, if each of them has the same price in both
orders. Then both orders have paid the same, and the one can be paid exactly when the other can. -/
theorem purse_of_traceEq (price : OccurrenceValuation P M) {T : TileSystem.{uSite, uEvent, uTile} P}
    (descends : EventConcurrency.Descends T price) {s t : S.Term} {p q : OccurrencePath P s t} (same : TraceEq T p q)
    (r r' : WithTop M) :
    (purse price).usesAlong p r r' ↔ (purse price).usesAlong q r r' := by
  rw [purse_usesAlong, purse_usesAlong, descends p q same]

/-- Two prices together. -/
def bothPrices (first second : OccurrenceValuation P M) : OccurrenceValuation P M :=
  ⟨fun o => first.grade o + second.grade o⟩

/-- **To pay twice out of one purse is to pay the sum.** -/
theorem purse_inTurn (first second : OccurrenceValuation P M) {site : P.Site} {s t : S.Term} (e : P.Event site s t)
    (r r' : WithTop M) :
    ((purse first).inTurn (purse second)).uses e r r' ↔ (purse (bothPrices first second)).uses e r r' := by
  change (∃ m, r = ↑(first.grade ⟨site, e⟩) + m ∧ m = ↑(second.grade ⟨site, e⟩) + r') ↔
    r = ↑(first.grade ⟨site, e⟩ + second.grade ⟨site, e⟩) + r'
  simp only [exists_eq_right, WithTop.coe_add, add_assoc]

/-- **So two costs commute even if they share a purse.** -/
theorem purse_inTurn_comm (first second : OccurrenceValuation P M) {site : P.Site} {s t : S.Term}
    (e : P.Event site s t) (r r' : WithTop M) :
    ((purse first).inTurn (purse second)).uses e r r' ↔ ((purse second).inTurn (purse first)).uses e r r' := by
  rw [purse_inTurn, purse_inTurn]
  change r = ↑(first.grade ⟨site, e⟩ + second.grade ⟨site, e⟩) + r' ↔
    r = ↑(second.grade ⟨site, e⟩ + first.grade ⟨site, e⟩) + r'
  rw [add_comm (first.grade ⟨site, e⟩)]

end Purse

/-- **A right**: a step can only be made if what it needs is there, and it leaves it there. -/
def right {Resource : Type uResource} [LE Resource] (needed : ∀ {s t : S.Term}, Occurrence P s t → Resource) :
    Layer P Resource :=
  ⟨fun {site _ _} e r r' => needed ⟨site, e⟩ ≤ r ∧ r' = r⟩

theorem right_endless {Resource : Type uResource} [LE Resource] [OrderTop Resource]
    (needed : ∀ {s t : S.Term}, Occurrence P s t → Resource) : (right (P := P) needed).Endless ⊤ := by
  intro site s t e r'
  exact and_iff_right le_top

/-- A right forbids only for want of what is needed. -/
theorem right_onlyForWant {Resource : Type uResource} [LE Resource]
    (needed : ∀ {s t : S.Term}, Occurrence P s t → Resource) :
    (right (P := P) needed).OnlyForWant :=
  fun {site _ _} e => ⟨needed ⟨site, e⟩, fun r there => ⟨r, there, rfl⟩⟩

section Bill

variable {V : Type uPrice}

/-- The price of an occurrence as a grade of the step that it makes, up to the equations of the language. -/
def gradeOf (price : ∀ {s t : S.Term}, Occurrence P s t → V) : GSLT.StepSpend S V where
  graded x y v := ∃ (s t : S.Term) (o : Occurrence P s t), S.Equiv x s ∧ S.Equiv t y ∧ price o = v
  sound := by
    rintro x y v ⟨s, t, o, starts, ends, _⟩
    obtain ⟨u, next, same⟩ := S.rewrites_resp_left (S.equations.iseqv.symm starts) o.step
    exact S.rewrites_resp_right next (S.equations.iseqv.trans (S.equations.iseqv.symm same) ends)
  resp_left := by
    rintro x x' y v same ⟨s, t, o, starts, ends, priced⟩
    exact ⟨y, ⟨s, t, o, S.equations.iseqv.trans (S.equations.iseqv.symm same) starts, ends, priced⟩,
      S.equations.iseqv.refl _⟩
  resp_right := by
    rintro x y y' v ⟨s, t, o, starts, ends, priced⟩ same
    exact ⟨s, t, o, starts, S.equations.iseqv.trans ends same, priced⟩

/-- **A bill**: each step adds its price, and nothing is refused. -/
def bill [Mul V] (price : ∀ {s t : S.Term}, Occurrence P s t → V) : Layer P V :=
  ⟨fun {site _ _} e r r' => r' = r * price ⟨site, e⟩⟩

/-- This is the lift of a language by a grade of its steps (`GSLT.spendLift`). -/
theorem bill_step_iff [Monoid V] (price : ∀ {s t : S.Term}, Occurrence P s t → V) {x y : S.Term × V} :
    (bill (P := P) price).language.Step x y ↔ (S.spendLift (gradeOf (P := P) price)).Step x y := by
  constructor
  · rintro ⟨s, t, site, e, starts, ends, added⟩
    exact ⟨_, ⟨s, t, ⟨site, e⟩, starts, ends, rfl⟩, added⟩
  · rintro ⟨v, ⟨s, t, ⟨site, e⟩, starts, ends, rfl⟩, added⟩
    exact ⟨s, t, site, e, starts, ends, added⟩

end Bill

section Bags

open Mettapedia.GSLT.Causality.ResourceInteraction

variable {R : Type uRes} {T : Type uTok} [DecidableEq R] [DecidableEq T] (B : System.{uRes, uRewrite} R)
  (price : ∀ {site : B.Site}, B.Instance site → Multiset T)

/-- The tokens that a firing of a resource system pays. -/
def firingPrice : OccurrenceValuation B.presentation (Multiset T) := ⟨fun o => price o.evidence.val⟩

/-- **A resource system that is paid out of a bag of tokens** (`ResourceInteraction.funded`) is the system with a
purse. -/
theorem funded_step_iff (atoms atoms' : Multiset R) (tokens tokens' : Multiset T) :
    (funded B @price).theory.Step (marking atoms tokens) (marking atoms' tokens') ↔
      (purse (firingPrice B @price)).language.Step (atoms, WithTop.some tokens) (atoms', WithTop.some tokens') := by
  constructor
  · rintro ⟨site, i, enabled, result⟩
    obtain ⟨there, enough⟩ := (funded_enables_iff B @price atoms tokens i).mp enabled
    obtain ⟨rfl, rfl⟩ := marking_injective (result.trans (funded_fire B @price atoms tokens i))
    refine Layer.step_of_uses (P := B.presentation) _ (site := site) ⟨i, there, rfl⟩ ?_
    change WithTop.some tokens = WithTop.some (price i + (tokens - price i))
    rw [add_tsub_cancel_of_le enough]
  · rintro ⟨_, _, site, ⟨i, there, fired⟩, starts, ends, paid⟩
    obtain rfl : atoms = _ := starts
    obtain rfl : _ = atoms' := ends
    have exactly : tokens = price i + tokens' := WithTop.coe_injective paid
    refine ⟨site, i, (funded_enables_iff B @price atoms tokens i).mpr
      ⟨there, exactly ▸ Multiset.le_add_right _ _⟩, ?_⟩
    refine Eq.trans ?_ (funded_fire B @price atoms tokens i).symm
    rw [exactly, add_tsub_cancel_left]
    exact congrArg (marking · tokens') fired

end Bags

/-! ## The most urgent step first -/

section Foremost

variable {γ : Type uOther} {ρ : Type uPrice} [LinearOrder ρ] (choice : ∀ {s t : S.Term}, Occurrence P s t → γ)
  (rank : ∀ {s t : S.Term}, Occurrence P s t → ρ)

/-- **In each choice only the most urgent steps.** `choice` says to which choice an occurrence belongs, and `rank` how
urgent it is there. Of all occurrences of a choice that start at a term, up to the equations, only those of the least
rank are kept. Different choices do not look at each other. -/
def foremost : GSLT.StepFilter S where
  keep x y := ∃ (s t : S.Term) (o : Occurrence P s t), S.Equiv x s ∧ S.Equiv t y ∧
    ∀ {s' t' : S.Term} (other : Occurrence P s' t'), S.Equiv x s' → choice other = choice o → rank o ≤ rank other
  keep_sound := by
    rintro x y ⟨s, t, o, starts, ends, _⟩
    exact (gradeOf (P := P) rank).sound ⟨s, t, o, starts, ends, rfl⟩
  resp_left := by
    rintro x x' y same ⟨s, t, o, starts, ends, least⟩
    exact ⟨y, ⟨s, t, o, S.equations.iseqv.trans (S.equations.iseqv.symm same) starts, ends,
      fun other here => least other (S.equations.iseqv.trans same here)⟩, S.equations.iseqv.refl _⟩
  resp_right := by
    rintro x y y' ⟨s, t, o, starts, ends, least⟩ same
    exact ⟨s, t, o, starts, S.equations.iseqv.trans ends same, least⟩

/-- **Every run of it is a run of the language.** -/
theorem foremost_run {x y : S.Term} (run : (S.restrict (foremost (P := P) choice rank)).MultiStep x y) :
    S.MultiStep x y :=
  (foremost (P := P) choice rank).path run

/-- **It is stuck only where the language is.** -/
theorem foremost_sameNormalForms [WellFoundedLT ρ] (complete : P.Complete) :
    (foremost (P := P) choice rank).SameNormalForms := by
  rw [GSLT.StepFilter.sameNormalForms_iff]
  rintro x ⟨y, step⟩
  obtain ⟨⟨site, e⟩⟩ := complete step
  let ready : Set ρ := {v | ∃ (s t : S.Term) (o : Occurrence P s t),
    S.Equiv x s ∧ choice o = choice ⟨site, e⟩ ∧ rank o = v}
  have some_ready : ready.Nonempty := ⟨_, x, y, ⟨site, e⟩, S.equations.iseqv.refl _, rfl, rfl⟩
  obtain ⟨s, t, o, starts, same, least⟩ := WellFounded.min_mem wellFounded_lt ready some_ready
  exact ⟨t, s, t, o, starts, S.equations.iseqv.refl _, fun other here together => least.trans_le
    (not_lt.mp (WellFounded.not_lt_min wellFounded_lt ready ⟨_, _, other, here, together.trans same, rfl⟩))⟩

/-- **The first ready alternative in the written order.** -/
def firstWritten [DecidableEq P.Site] (written : List P.Site) : GSLT.StepFilter S :=
  foremost (P := P) (fun _ => ()) fun o => written.idxOf o.site

/-- **To take the first ready alternative is one way to choose**: every run is a run of the free choice, and it is stuck
only where the free choice is. -/
theorem firstWritten_refines [DecidableEq P.Site] (written : List P.Site) (complete : P.Complete) :
    (∀ {x y : S.Term}, (S.restrict (firstWritten (P := P) written)).MultiStep x y → S.MultiStep x y) ∧
      ∀ x, (S.restrict (firstWritten (P := P) written)).IsNormalForm x ↔ S.IsNormalForm x :=
  ⟨fun run => foremost_run _ _ run, foremost_sameNormalForms _ _ complete⟩

/-- The occurrences that are kept. -/
def foremostSteps : InteractionPresentation.{uSite, uEvent} (S.restrict (foremost (P := P) choice rank)) where
  Site := P.Site
  Event site s t := {e : P.Event site s t // ∀ {s' t' : S.Term} (other : Occurrence P s' t'), S.Equiv s s' →
    choice other = choice ⟨site, e⟩ → rank ⟨site, e⟩ ≤ rank other}
  sound := fun {site s t} e => ⟨s, t, ⟨site, e.1⟩, S.equations.iseqv.refl _, S.equations.iseqv.refl _, e.2⟩

end Foremost

/-! ## Examples -/

namespace Controls

open Mettapedia.GSLT.Causality.TraceCostValuation

/-- So many coins are at hand. -/
abbrev coins (n : ℕ) : WithTop ℕ := WithTop.some n

/-- Nobody can pay more than there is. -/
theorem too_dear {n price : ℕ} (less : n < price) (r : WithTop ℕ) : coins n ≠ coins price + r := by
  intro paid
  have enough : coins price ≤ coins n := by
    rw [paid]
    exact le_self_add
  exact absurd (WithTop.coe_le_coe.mp enough) (not_le.mpr less)

/-- Counting: the one rewrite adds one. -/
abbrev counting : GSLT where
  Term := ℕ
  equations := ⟨Eq, eq_equivalence⟩
  rewrites := fun n m => m = n + 1
  rewrites_resp_left := by
    rintro n n' m same step
    exact ⟨m, (show n = n' from same) ▸ step, rfl⟩
  rewrites_resp_right := by
    rintro n m m' step same
    exact (show m = m' from same) ▸ step

/-- The occurrences of its rewrite. -/
abbrev count : InteractionPresentation counting where
  Site := Unit
  Event := fun _ n m => PLift (m = n + 1)
  sound := fun e => e.down

theorem count_complete : count.Complete := fun step => ⟨⟨(), ⟨step⟩⟩⟩

/-- Each step costs one. -/
def one : OccurrenceValuation count ℕ := ⟨fun _ => 1⟩

/-- Two coins pay for two steps. With a purse that never gets empty all steps can be made. -/
theorem two_steps :
    (purse one).language.Step (0, coins 2) (1, coins 1) ∧ (purse one).language.Step (1, coins 1) (2, coins 0) ∧
      (∀ y, ¬ (purse one).language.Step (2, coins 0) y) ∧ ∀ n : ℕ, (purse one).language.Step (n, ⊤) (n + 1, ⊤) := by
  refine ⟨(purse one).step_of_uses (site := ()) ⟨rfl⟩ rfl, (purse one).step_of_uses (site := ()) ⟨rfl⟩ rfl, ?_,
    fun n => ((purse one).endless_step_iff (purse_endless one) count_complete).mpr ⟨rfl, rfl⟩⟩
  rintro ⟨n, r⟩ ⟨s, t, _, e, _, _, paid⟩
  exact too_dear Nat.zero_lt_one r paid

/-- **A layer that adds a step is none.** To fill the purse up while the number stays is no step of any layer. -/
theorem refill_is_no_layer : ¬ ∃ L : Layer count (WithTop ℕ), L.language.Step (0, coins 0) (0, coins 1) := by
  rintro ⟨L, step⟩
  have added : (0 : ℕ) = 0 + 1 := L.erase_step step
  omega

/-- It lets only even numbers go on, whatever is at hand. -/
def onlyEven : Layer count (WithTop ℕ) := ⟨fun {_ n _} _ r r' => Even n ∧ r' = r⟩

/-- **To forbid for another reason.** Counting goes on from `1`, and here it does not, however much there is. -/
theorem forbids_for_another_reason :
    counting.Step 1 2 ∧ (∀ r y, ¬ onlyEven.language.Step (1, r) y) ∧ ¬ onlyEven.OnlyForWant := by
  have stuck : ∀ r y, ¬ onlyEven.language.Step (1, r) y := by
    rintro r y ⟨s, t, _, e, starts, _, even, _⟩
    obtain rfl : (1 : ℕ) = s := starts
    exact absurd even (by decide)
  refine ⟨rfl, stuck, fun want => ?_⟩
  obtain ⟨enough, pays⟩ := onlyEven.step_with_enough want count_complete (s := 1) (t := 2) rfl
  obtain ⟨r, step⟩ := pays enough le_rfl
  exact stuck enough (2, r) step

/-- A step needs that a coin is there, and leaves it. -/
def ticket : Layer count (WithTop ℕ) := right fun _ => coins 1

/-- **Two layers that share a resource.** The one needs that a coin is there, and the other one takes it. If there is
only one coin, everything depends on which of the two is asked first. Each with its own coin, both let the step pass. -/
theorem shared_purse :
    (ticket.inTurn (purse one)).language.Step (0, coins 1) (1, coins 0) ∧
      (∀ y, ¬ ((purse one).inTurn ticket).language.Step (0, coins 1) y) ∧
      ((purse one).pair ticket).language.Step (0, (coins 1, coins 1)) (1, (coins 0, coins 1)) := by
  refine ⟨Layer.step_of_uses (P := count) _ (site := ()) ⟨rfl⟩ ⟨coins 1, ⟨le_rfl, rfl⟩, rfl⟩, ?_,
    Layer.step_of_uses (P := count) _ (site := ()) ⟨rfl⟩ ⟨rfl, le_rfl, rfl⟩⟩
  rintro y ⟨s, t, _, e, _, _, m, taken, needed, _⟩
  obtain ⟨more, rfl⟩ := le_iff_exists_add.mp needed
  refine too_dear (n := 1) (price := 2) (by omega) more (taken.trans ?_)
  change coins 1 + (coins 1 + more) = coins (1 + 1) + more
  rw [← add_assoc]
  rfl

/-- **A price that looks at the term.** The two steps of the square do not touch each other, but one of them makes the
other one dear. The one order costs two and the other six, and two coins pay for the first only. -/
theorem price_by_term :
    (purse gridStateCost).usesAlong gridTile.path (coins 2) (coins 0) ∧
      ∀ r, ¬ (purse gridStateCost).usesAlong gridTile.pathSwap' (coins 2) r := by
  have first : gridStateCost.onPath gridTile.path = 2 := by decide
  have second : gridStateCost.onPath gridTile.pathSwap' = 6 := by decide
  simp only [purse_usesAlong, first, second]
  exact ⟨rfl, too_dear (n := 2) (price := 6) (by omega)⟩

/-- One step, and two rewrites that make it. -/
abbrev oneStep : GSLT where
  Term := Bool
  equations := ⟨Eq, eq_equivalence⟩
  rewrites := fun s t => s = false ∧ t = true
  rewrites_resp_left := by
    rintro s s' t same step
    exact ⟨t, (show s = s' from same) ▸ step, rfl⟩
  rewrites_resp_right := by
    rintro s t t' step same
    exact (show t = t' from same) ▸ step

/-- The two rewrites are `true` and `false`. -/
abbrev twoRewrites : InteractionPresentation oneStep where
  Site := Bool
  Event := fun _ s t => PLift (s = false ∧ t = true)
  sound := fun e => e.down

/-- The rewrite `true` is quick and dear, and the other one slow and cheap. -/
def time : OccurrenceValuation twoRewrites ℕ := ⟨fun o => if o.site then 1 else 5⟩

@[inherit_doc time]
def money : OccurrenceValuation twoRewrites ℕ := ⟨fun o => if o.site then 5 else 1⟩

/-- **Prices belong to the occurrence, not to the step.** With one unit of each at hand neither rewrite can be paid. If
each layer looked only at the two ends of the step, the one would take the time of the first rewrite and the other the
money of the second. -/
theorem prices_belong_to_occurrences :
    (∀ y, ¬ ((purse time).pair (purse money)).language.Step (false, (coins 1, coins 1)) y) ∧
      ((gradeOf (P := twoRewrites) time.grade).prod (gradeOf (P := twoRewrites) money.grade)).graded false true
        (1, 1) := by
  constructor
  · rintro y ⟨s, t, site, e, _, _, first, second⟩
    cases site
    · exact too_dear (n := 1) (price := 5) (by omega) _ first
    · exact too_dear (n := 1) (price := 5) (by omega) _ second
  · exact ⟨⟨false, true, ⟨true, ⟨rfl, rfl⟩⟩, rfl, rfl, rfl⟩, ⟨false, true, ⟨false, ⟨rfl, rfl⟩⟩, rfl, rfl, rfl⟩⟩

/-- A choice between two alternatives. -/
abbrev fork : GSLT where
  Term := Option Bool
  equations := ⟨Eq, eq_equivalence⟩
  rewrites := fun s t => s = none ∧ t ≠ none
  rewrites_resp_left := by
    rintro s s' t same step
    exact ⟨t, (show s = s' from same) ▸ step, rfl⟩
  rewrites_resp_right := by
    rintro s t t' step same
    exact (show t = t' from same) ▸ step

/-- The alternatives are `true` and `false`. -/
abbrev alternatives : InteractionPresentation fork where
  Site := Bool
  Event := fun site s t => PLift (s = none ∧ t = some site)
  sound := fun e => ⟨e.down.1, by rw [e.down.2]; exact Option.some_ne_none _⟩

/-- The alternative `true` costs two, and the other one costs one. -/
def fee (site : Bool) : ℕ := if site then 2 else 1

/-- The fee, for whoever chooses among what can be paid. -/
def feeFirst : Layer alternatives (WithTop ℕ) := purse ⟨fun o => fee o.site⟩

/-- The choice of the first alternative in the written order. -/
def chosen : InteractionPresentation (fork.restrict (firstWritten (P := alternatives) [true, false])) :=
  foremostSteps (P := alternatives) (fun _ => ()) fun o => [true, false].idxOf o.site

/-- The fee for what was chosen. -/
def feeAfter : Layer chosen (WithTop ℕ) := purse ⟨fun o => fee o.site⟩

/-- **To choose among what can be paid, or to pay for what was chosen.** The dear alternative is written first, and one
coin is there. Who chooses among what can be paid takes the cheap one. Who chooses first has to pay for the dear one,
and is stuck. So a priority and a purse do not commute. -/
theorem choose_and_pay :
    (feeFirst.language.restrict (firstWritten (P := feeFirst.steps) [true, false])).Step (none, coins 1)
        (some false, coins 0) ∧
      ∀ y, ¬ feeAfter.language.Step (none, coins 1) y := by
  constructor
  · refine ⟨(none, coins 1), (some false, coins 0), ⟨false, ⟨⟨rfl, rfl⟩, rfl⟩⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_⟩
    rintro ⟨s, r⟩ ⟨t, r'⟩ ⟨site, e, paid⟩ ⟨_, equal⟩ _
    cases site
    · exact le_rfl
    · obtain rfl : coins 1 = r := equal
      exact absurd paid (too_dear (n := 1) (price := 2) (by omega) r')
  · rintro ⟨y, r⟩ ⟨s, t, site, ⟨e, least⟩, starts, _, paid⟩
    obtain rfl : (none : Option Bool) = s := starts
    cases site
    · have before : [true, false].idxOf false ≤ [true, false].idxOf true :=
        least (s' := none) (t' := some true) ⟨true, ⟨rfl, rfl⟩⟩ rfl rfl
      exact absurd before (by decide)
    · exact too_dear (n := 1) (price := 2) (by omega) r paid

end Controls

end Mettapedia.GSLT.Causality.ResourceLayers
