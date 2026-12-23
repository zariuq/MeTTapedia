module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Tactic
public import Mettapedia.Logic.EvidenceKinds.Verdicts
public import Mettapedia.GSLT.Dynamics.ResumptionCategory
public import Mettapedia.GSLT.Coordination.CoalitionLogic.BranchingWitnesses

/-!
# Order-Independent Metered Verdicts over `ResumptionCategory`

This module builds metered and order-independent verdict readouts over the
existing Kleisli handler infrastructure in
`Mettapedia.GSLT.Dynamics.ResumptionCategory` (in particular, the existing
change-of-base law `ResumptionCategory.handle_changeOfBase` and unfolding law
`WeightedResumption.interpret_unfold_add`) and the existing verdict algebra in
`Mettapedia.Logic.EvidenceKinds.Verdict` (`established | refuted | unknown`,
`both`, `either`, `negate`, `Reads`, `Refines`).

## Design and Separation of Concerns
- **Existing verdict algebra reused:** budget exhaustion and unfinished step
  fuel yield `Mettapedia.Logic.EvidenceKinds.Verdict.unknown` (matching
  `EvidenceKinds/Verdicts.lean`, `EvidenceKinds/Knowledge.lean`, and
  `GSLT/Timing/TimeoutUnknown.lean`), rather than overloading Gabbay's
  `ThreeVal.b` (crashed/Byzantine truth value).
- **Order-independent handler alignment (`PermAligned`):** `ResumptionCategory.handle`
  preserves branch order in occurrence-sensitive lists, and
  `ResumptionCategory.handle_changeOfBase` already gives change-of-base for any
  monoid homomorphism. Here we lift `List.Perm` through
  `WeightedResumption.sequence` and `ResumptionCategory.handle` so two handlers
  into arbitrary monoids `V₁` and `V₂` whose projections into a common monoid
  `W` list the same alternatives in *different orders* still produce
  `List.Perm`-equivalent projected outputs (`handle_perm_of_permAligned`) and
  identical disjunctive/conjunctive `Verdict` readouts
  (`projected_verdictAny_eq_of_permAligned`,
  `projected_verdictAll_eq_of_permAligned`).
- **Quotient keys and reuse economics** live separately in
  `QuotientKeyEconomics.lean`.

## Main Components
1. `CostLog Event`, `SharedEventLog Event`, and `eventProj : CostLog Event →* SharedEventLog Event`.
2. Commutativity, associativity, De Morgan duality, soundness (`Verdict.Reads`),
   and permutation invariance (`verdictAny_perm`, `verdictAll_perm`) for
   `verdictAny` and `verdictAll` over `Mettapedia.Logic.EvidenceKinds.Verdict`.
3. `leafVerdict`, `meteredLeafVerdict`, `meteredVerdictAny`, `meteredVerdictAll`
   with soundness (`meteredLeafVerdict_reads`, `meteredVerdictAny_reads`,
   `meteredVerdictAll_reads`), cost-budget refinement (`Verdict.Refines`), and
   unconditional step-fuel refinement (`meteredVerdictAny_fuel_refines`,
   `meteredVerdictAll_fuel_refines`) via `WeightedResumption.interpret_unfold_add`.
4. `PermAligned`, `handle_perm_of_permAligned`,
   `projected_verdictAny_eq_of_permAligned`,
   `projected_verdictAll_eq_of_permAligned`, and `mem_projected_iff_of_permAligned`.
5. Faithful arrival-logging soundness on `BranchingWitnesses.dynamicCollector`
   (`dynamicCollector_handle_logs_certificate_votes` and
   `permAligned_transfers_certificate_votes`).
6. Positive and negative controls (`MeteredControls`): reordered handlers that
   are not list-equal yet satisfy `PermAligned` and yield equal verdicts,
   budget starvation (`Verdict.unknown`, never `Verdict.refuted`) vs partial
   quorum sharpening and step-fuel sharpening, an unaligned handler control,
   and a lossy sender-erasing projection control.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.CoalitionLogic.HistorySharingBridge

open Mettapedia.Logic.EvidenceKinds
open Mettapedia.GSLT.Dynamics
open Mettapedia.GSLT.Coordination.CoalitionLogic.BranchingWitnesses

universe u

/-! ## Event Logs with Additive Cost -/

/-- Ordered event log paired with additive execution cost. -/
structure CostLog (Event : Type u) where
  events : List Event
  cost : ℕ
  deriving DecidableEq, Repr

namespace CostLog

@[ext] theorem ext {Event : Type u} {a b : CostLog Event}
    (he : a.events = b.events) (hc : a.cost = b.cost) : a = b := by
  cases a; cases b; cases he; cases hc; rfl

instance (Event : Type u) : Monoid (CostLog Event) where
  one := ⟨[], 0⟩
  mul a b := ⟨a.events ++ b.events, a.cost + b.cost⟩
  mul_assoc a b c := by
    apply ext
    · exact List.append_assoc a.events b.events c.events
    · exact Nat.add_assoc a.cost b.cost c.cost
  one_mul a := by
    apply ext
    · exact List.nil_append a.events
    · exact Nat.zero_add a.cost
  mul_one a := by
    apply ext
    · exact List.append_nil a.events
    · exact Nat.add_zero a.cost

@[simp] theorem one_events {Event : Type u} : (1 : CostLog Event).events = [] := rfl
@[simp] theorem one_cost {Event : Type u} : (1 : CostLog Event).cost = 0 := rfl
@[simp] theorem mul_events {Event : Type u} (a b : CostLog Event) :
    (a * b).events = a.events ++ b.events := rfl
@[simp] theorem mul_cost {Event : Type u} (a b : CostLog Event) :
    (a * b).cost = a.cost + b.cost := rfl

end CostLog

/-- Shared ordered event log forgetting auxiliary cost or metadata. -/
structure SharedEventLog (Event : Type u) where
  events : List Event
  deriving DecidableEq, Repr

namespace SharedEventLog

@[ext] theorem ext {Event : Type u} {a b : SharedEventLog Event}
    (he : a.events = b.events) : a = b := by
  cases a; cases b; cases he; rfl

instance (Event : Type u) : Monoid (SharedEventLog Event) where
  one := ⟨[]⟩
  mul a b := ⟨a.events ++ b.events⟩
  mul_assoc a b c := ext (List.append_assoc a.events b.events c.events)
  one_mul a := ext (List.nil_append a.events)
  mul_one a := ext (List.append_nil a.events)

@[simp] theorem one_events {Event : Type u} : (1 : SharedEventLog Event).events = [] := rfl
@[simp] theorem mul_events {Event : Type u} (a b : SharedEventLog Event) :
    (a * b).events = a.events ++ b.events := rfl

end SharedEventLog

/-- Monoid projection forgetting execution cost from `CostLog Event`. -/
def eventProj (Event : Type u) : CostLog Event →* SharedEventLog Event where
  toFun a := ⟨a.events⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-! ## Algebraic Laws and Order-Independence over `EvidenceKinds.Verdict` -/

theorem verdict_either_comm (x y : Verdict) :
    Verdict.either x y = Verdict.either y x := by
  cases x <;> cases y <;> rfl

theorem verdict_either_assoc (x y z : Verdict) :
    Verdict.either (Verdict.either x y) z = Verdict.either x (Verdict.either y z) := by
  cases x <;> cases y <;> cases z <;> rfl

@[simp] theorem verdict_either_refuted_left (x : Verdict) :
    Verdict.either .refuted x = x := by
  cases x <;> rfl

@[simp] theorem verdict_either_refuted_right (x : Verdict) :
    Verdict.either x .refuted = x := by
  cases x <;> rfl

theorem verdict_both_comm (x y : Verdict) :
    Verdict.both x y = Verdict.both y x := by
  cases x <;> cases y <;> rfl

theorem verdict_both_assoc (x y z : Verdict) :
    Verdict.both (Verdict.both x y) z = Verdict.both x (Verdict.both y z) := by
  cases x <;> cases y <;> cases z <;> rfl

@[simp] theorem verdict_both_established_left (x : Verdict) :
    Verdict.both .established x = x := by
  cases x <;> rfl

@[simp] theorem verdict_both_established_right (x : Verdict) :
    Verdict.both x .established = x := by
  cases x <;> rfl

theorem verdict_negate_either (x y : Verdict) :
    Verdict.negate (Verdict.either x y) = Verdict.both (Verdict.negate x) (Verdict.negate y) := by
  cases x <;> cases y <;> rfl

theorem verdict_negate_both (x y : Verdict) :
    Verdict.negate (Verdict.both x y) = Verdict.either (Verdict.negate x) (Verdict.negate y) := by
  cases x <;> cases y <;> rfl

@[simp] theorem verdict_negate_negate (x : Verdict) :
    Verdict.negate (Verdict.negate x) = x := by
  cases x <;> rfl

theorem verdict_refines_unknown_left (x : Verdict) : Verdict.Refines .unknown x :=
  Or.inl rfl

theorem verdict_either_refines_mono {a₁ a₂ b₁ b₂ : Verdict}
    (ha : Verdict.Refines a₁ a₂) (hb : Verdict.Refines b₁ b₂) :
    Verdict.Refines (Verdict.either a₁ b₁) (Verdict.either a₂ b₂) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · cases a₂ <;> cases b₂ <;> simp [Verdict.either, Verdict.Refines]
  · cases a₂ <;> cases b₁ <;> simp [Verdict.either, Verdict.Refines]
  · cases a₁ <;> cases b₂ <;> simp [Verdict.either, Verdict.Refines]
  · exact Verdict.Refines.refl _

theorem verdict_both_refines_mono {a₁ a₂ b₁ b₂ : Verdict}
    (ha : Verdict.Refines a₁ a₂) (hb : Verdict.Refines b₁ b₂) :
    Verdict.Refines (Verdict.both a₁ b₁) (Verdict.both a₂ b₂) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · cases a₂ <;> cases b₂ <;> simp [Verdict.both, Verdict.Refines]
  · cases a₂ <;> cases b₁ <;> simp [Verdict.both, Verdict.Refines]
  · cases a₁ <;> cases b₂ <;> simp [Verdict.both, Verdict.Refines]
  · exact Verdict.Refines.refl _

theorem verdict_negate_refines_mono {a b : Verdict} (h : Verdict.Refines a b) :
    Verdict.Refines (Verdict.negate a) (Verdict.negate b) := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Verdict.Refines.refl _

/-- Disjunctive strong Kleene fold over a list of `EvidenceKinds.Verdict`s. -/
def verdictAny (xs : List Verdict) : Verdict :=
  xs.foldr Verdict.either .refuted

/-- Conjunctive strong Kleene fold over a list of `EvidenceKinds.Verdict`s. -/
def verdictAll (xs : List Verdict) : Verdict :=
  xs.foldr Verdict.both .established

@[simp] theorem verdictAny_nil : verdictAny [] = .refuted := rfl
@[simp] theorem verdictAny_cons (x : Verdict) (xs : List Verdict) :
    verdictAny (x :: xs) = Verdict.either x (verdictAny xs) := rfl

@[simp] theorem verdictAll_nil : verdictAll [] = .established := rfl
@[simp] theorem verdictAll_cons (x : Verdict) (xs : List Verdict) :
    verdictAll (x :: xs) = Verdict.both x (verdictAll xs) := rfl

theorem verdictAny_append (xs ys : List Verdict) :
    verdictAny (xs ++ ys) = Verdict.either (verdictAny xs) (verdictAny ys) := by
  induction xs with
  | nil => simp
  | cons x rest ih => simp [ih, verdict_either_assoc]

theorem verdictAll_append (xs ys : List Verdict) :
    verdictAll (xs ++ ys) = Verdict.both (verdictAll xs) (verdictAll ys) := by
  induction xs with
  | nil => simp
  | cons x rest ih => simp [ih, verdict_both_assoc]

/-- Order-independence of `verdictAny`: permuting a list of verdicts leaves its
disjunctive fold unchanged. -/
theorem verdictAny_perm {xs ys : List Verdict} (h : xs.Perm ys) :
    verdictAny xs = verdictAny ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l =>
    simp only [verdictAny_cons]
    rw [← verdict_either_assoc, verdict_either_comm y x, verdict_either_assoc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Order-independence of `verdictAll`: permuting a list of verdicts leaves its
conjunctive fold unchanged. -/
theorem verdictAll_perm {xs ys : List Verdict} (h : xs.Perm ys) :
    verdictAll xs = verdictAll ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l =>
    simp only [verdictAll_cons]
    rw [← verdict_both_assoc, verdict_both_comm y x, verdict_both_assoc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem negate_verdictAny (xs : List Verdict) :
    Verdict.negate (verdictAny xs) = verdictAll (xs.map Verdict.negate) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [verdict_negate_either, ih]

theorem negate_verdictAll (xs : List Verdict) :
    Verdict.negate (verdictAll xs) = verdictAny (xs.map Verdict.negate) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [verdict_negate_both, ih]

/-- Soundness of `verdictAny` via `Verdict.either_reads`: if every element's
verdict reads its claim `P x`, then `verdictAny (xs.map v)` reads `∃ x ∈ xs, P x`. -/
theorem verdictAny_reads {α : Type u} (v : α → Verdict) (P : α → Prop)
    (xs : List α) (h : ∀ x ∈ xs, (v x).Reads (P x)) :
    (verdictAny (xs.map v)).Reads (∃ x ∈ xs, P x) := by
  induction xs with
  | nil =>
    simp [Verdict.Reads]
  | cons head tail ih =>
    have hHead : (v head).Reads (P head) := h head List.mem_cons_self
    have hTail : (verdictAny (tail.map v)).Reads (∃ x ∈ tail, P x) :=
      ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hComb := Verdict.either_reads hHead hTail
    have hEq : (P head ∨ ∃ x ∈ tail, P x) ↔ (∃ x ∈ head :: tail, P x) := by
      constructor
      · rintro (hp | ⟨x, hx, hpx⟩)
        · exact ⟨head, List.mem_cons_self, hp⟩
        · exact ⟨x, List.mem_cons_of_mem _ hx, hpx⟩
      · rintro ⟨x, hx, hpx⟩
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact Or.inl hpx
        · exact Or.inr ⟨x, hxt, hpx⟩
    change (Verdict.either (v head) (verdictAny (tail.map v))).Reads (∃ x ∈ head :: tail, P x)
    rw [← propext hEq]
    exact hComb

/-- Soundness of `verdictAll` via `Verdict.both_reads`: if every element's
verdict reads its claim `P x`, then `verdictAll (xs.map v)` reads `∀ x ∈ xs, P x`. -/
theorem verdictAll_reads {α : Type u} (v : α → Verdict) (P : α → Prop)
    (xs : List α) (h : ∀ x ∈ xs, (v x).Reads (P x)) :
    (verdictAll (xs.map v)).Reads (∀ x ∈ xs, P x) := by
  induction xs with
  | nil =>
    simp [Verdict.Reads]
  | cons head tail ih =>
    have hHead : (v head).Reads (P head) := h head List.mem_cons_self
    have hTail : (verdictAll (tail.map v)).Reads (∀ x ∈ tail, P x) :=
      ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hComb := Verdict.both_reads hHead hTail
    have hEq : (P head ∧ ∀ x ∈ tail, P x) ↔ (∀ x ∈ head :: tail, P x) := by
      constructor
      · rintro ⟨hp, hall⟩ x hx
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact hp
        · exact hall x hxt
      · intro hall
        exact ⟨hall head List.mem_cons_self, fun x hx => hall x (List.mem_cons_of_mem _ hx)⟩
    change (Verdict.both (v head) (verdictAll (tail.map v))).Reads (∀ x ∈ head :: tail, P x)
    rw [← propext hEq]
    exact hComb

/-! ## Metered Collector Verdicts, Soundness, and Budget / Step-Fuel Refinement -/

/-- Unbudgeted claim for an unfolded resumption leaf: the leaf terminated with
an answer satisfying `pred`. -/
def TerminatedSatisfies {Answer State W : Type u} (pred : Answer → Bool)
    (entry : (Answer ⊕ State) × W) : Prop :=
  ∃ ans, entry.1 = .inl ans ∧ pred ans = true

/-- Unmetered verdict readout for an unfolded resumption leaf over any
coefficient monoid `W`: suspended `.inr` leaves yield `.unknown`. -/
def leafVerdict {Answer State W : Type u} (pred : Answer → Bool)
    (entry : (Answer ⊕ State) × W) : Verdict :=
  match entry.1 with
  | .inr _ => .unknown
  | .inl ans => if pred ans then .established else .refuted

theorem leafVerdict_reads {Answer State W : Type u} (pred : Answer → Bool)
    (entry : (Answer ⊕ State) × W) :
    (leafVerdict pred entry).Reads (TerminatedSatisfies pred entry) := by
  rcases entry with ⟨leaf, w⟩
  cases leaf with
  | inr st => trivial
  | inl ans =>
    cases hp : pred ans with
    | true =>
      simp only [leafVerdict, hp, ↓reduceIte, Verdict.Reads, TerminatedSatisfies]
      exact ⟨ans, rfl, hp⟩
    | false =>
      simp only [leafVerdict, hp, Bool.false_eq_true, ↓reduceIte, Verdict.Reads, TerminatedSatisfies]
      rintro ⟨a, hEq, hpa⟩
      cases hEq
      simp [hp] at hpa

/-- Metered verdict readout for an unfolded resumption leaf with `CostLog Event`:
both suspended `.inr` leaves and over-budget `.inl` leaves yield
`Verdict.unknown` (never a refutation). -/
def meteredLeafVerdict {Answer State Event : Type u} (budget : ℕ) (pred : Answer → Bool)
    (entry : (Answer ⊕ State) × CostLog Event) : Verdict :=
  match entry.1 with
  | .inr _ => .unknown
  | .inl ans =>
      if entry.2.cost ≤ budget then
        if pred ans then .established else .refuted
      else
        .unknown

/-- Disjunctive metered verdict over all branches of a `CostLog` execution. -/
def meteredVerdictAny {Answer State Event : Type u} (budget : ℕ) (pred : Answer → Bool)
    (entries : WeightedResumption.Contributions (Answer ⊕ State) (CostLog Event)) : Verdict :=
  verdictAny (entries.map (meteredLeafVerdict budget pred))

/-- Conjunctive metered verdict over all branches of a `CostLog` execution. -/
def meteredVerdictAll {Answer State Event : Type u} (budget : ℕ) (pred : Answer → Bool)
    (entries : WeightedResumption.Contributions (Answer ⊕ State) (CostLog Event)) : Verdict :=
  verdictAll (entries.map (meteredLeafVerdict budget pred))

@[simp] theorem meteredVerdictAny_nil {Answer State Event : Type u}
    (budget : ℕ) (pred : Answer → Bool) :
    meteredVerdictAny (State := State) (Event := Event) budget pred [] = .refuted := rfl

@[simp] theorem meteredVerdictAny_cons {Answer State Event : Type u}
    (budget : ℕ) (pred : Answer → Bool)
    (head : (Answer ⊕ State) × CostLog Event)
    (tail : WeightedResumption.Contributions (Answer ⊕ State) (CostLog Event)) :
    meteredVerdictAny budget pred (head :: tail) =
      Verdict.either (meteredLeafVerdict budget pred head) (meteredVerdictAny budget pred tail) := rfl

@[simp] theorem meteredVerdictAll_nil {Answer State Event : Type u}
    (budget : ℕ) (pred : Answer → Bool) :
    meteredVerdictAll (State := State) (Event := Event) budget pred [] = .established := rfl

@[simp] theorem meteredVerdictAll_cons {Answer State Event : Type u}
    (budget : ℕ) (pred : Answer → Bool)
    (head : (Answer ⊕ State) × CostLog Event)
    (tail : WeightedResumption.Contributions (Answer ⊕ State) (CostLog Event)) :
    meteredVerdictAll budget pred (head :: tail) =
      Verdict.both (meteredLeafVerdict budget pred head) (meteredVerdictAll budget pred tail) := rfl

theorem meteredVerdictAny_append {Answer State Event : Type u}
    (budget : ℕ) (pred : Answer → Bool)
    (xs ys : WeightedResumption.Contributions (Answer ⊕ State) (CostLog Event)) :
    meteredVerdictAny budget pred (xs ++ ys) =
      Verdict.either (meteredVerdictAny budget pred xs) (meteredVerdictAny budget pred ys) := by
  simp [meteredVerdictAny, List.map_append, verdictAny_append]

theorem meteredVerdictAll_append {Answer State Event : Type u}
    (budget : ℕ) (pred : Answer → Bool)
    (xs ys : WeightedResumption.Contributions (Answer ⊕ State) (CostLog Event)) :
    meteredVerdictAll budget pred (xs ++ ys) =
      Verdict.both (meteredVerdictAll budget pred xs) (meteredVerdictAll budget pred ys) := by
  simp [meteredVerdictAll, List.map_append, verdictAll_append]

theorem meteredVerdictAny_perm {Answer State Event : Type u}
    (budget : ℕ) (pred : Answer → Bool)
    {xs ys : WeightedResumption.Contributions (Answer ⊕ State) (CostLog Event)}
    (h : xs.Perm ys) :
    meteredVerdictAny budget pred xs = meteredVerdictAny budget pred ys :=
  verdictAny_perm (h.map _)

theorem meteredVerdictAll_perm {Answer State Event : Type u}
    (budget : ℕ) (pred : Answer → Bool)
    {xs ys : WeightedResumption.Contributions (Answer ⊕ State) (CostLog Event)}
    (h : xs.Perm ys) :
    meteredVerdictAll budget pred xs = meteredVerdictAll budget pred ys :=
  verdictAll_perm (h.map _)

/-- Soundness of `meteredLeafVerdict`: reads `TerminatedSatisfies pred entry`
at every budget (over-budget and suspended leaves yield `.unknown`). -/
theorem meteredLeafVerdict_reads {Answer State Event : Type u}
    (budget : ℕ) (pred : Answer → Bool)
    (entry : (Answer ⊕ State) × CostLog Event) :
    (meteredLeafVerdict budget pred entry).Reads (TerminatedSatisfies pred entry) := by
  rcases entry with ⟨leaf, log⟩
  cases leaf with
  | inr st => trivial
  | inl ans =>
    unfold meteredLeafVerdict
    dsimp only
    by_cases hcost : log.cost ≤ budget
    · simp only [hcost, ↓reduceIte]
      cases hp : pred ans with
      | true =>
        simp only [Verdict.Reads, TerminatedSatisfies]
        exact ⟨ans, rfl, hp⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Verdict.Reads, TerminatedSatisfies]
        rintro ⟨a, hEq, hpa⟩
        cases hEq
        simp [hp] at hpa
    · simp [hcost, Verdict.Reads]

/-- Soundness of `meteredVerdictAny` at every budget. -/
theorem meteredVerdictAny_reads {Answer State Event : Type u}
    (budget : ℕ) (pred : Answer → Bool)
    (entries : WeightedResumption.Contributions (Answer ⊕ State) (CostLog Event)) :
    (meteredVerdictAny budget pred entries).Reads
      (∃ e ∈ entries, TerminatedSatisfies pred e) :=
  verdictAny_reads (meteredLeafVerdict budget pred) (TerminatedSatisfies pred) entries
    (fun e _ => meteredLeafVerdict_reads budget pred e)

/-- Soundness of `meteredVerdictAll` at every budget. -/
theorem meteredVerdictAll_reads {Answer State Event : Type u}
    (budget : ℕ) (pred : Answer → Bool)
    (entries : WeightedResumption.Contributions (Answer ⊕ State) (CostLog Event)) :
    (meteredVerdictAll budget pred entries).Reads
      (∀ e ∈ entries, TerminatedSatisfies pred e) :=
  verdictAll_reads (meteredLeafVerdict budget pred) (TerminatedSatisfies pred) entries
    (fun e _ => meteredLeafVerdict_reads budget pred e)

/-- Every metered leaf verdict refines to the unmetered `leafVerdict` after
forgetting cost via `eventProj`. -/
theorem meteredLeafVerdict_refines_leafVerdict {Answer State Event : Type u}
    (budget : ℕ) (pred : Answer → Bool)
    (entry : (Answer ⊕ State) × CostLog Event) :
    Verdict.Refines (meteredLeafVerdict budget pred entry)
      (leafVerdict pred (entry.1, eventProj Event entry.2)) := by
  rcases entry with ⟨leaf, log⟩
  cases leaf with
  | inr st => exact Verdict.Refines.refl _
  | inl ans =>
    unfold meteredLeafVerdict leafVerdict
    dsimp only
    by_cases hcost : log.cost ≤ budget
    · simp only [hcost, ↓reduceIte]
      exact Verdict.Refines.refl _
    · simp [hcost, Verdict.Refines]

theorem negate_meteredLeafVerdict {Answer State Event : Type u}
    (budget : ℕ) (pred : Answer → Bool)
    (entry : (Answer ⊕ State) × CostLog Event) :
    Verdict.negate (meteredLeafVerdict budget pred entry) =
      meteredLeafVerdict budget (fun a => !(pred a)) entry := by
  rcases entry with ⟨leaf, log⟩
  cases leaf with
  | inr st => rfl
  | inl ans =>
    unfold meteredLeafVerdict
    dsimp only
    by_cases hcost : log.cost ≤ budget
    · simp only [hcost, ↓reduceIte]
      by_cases hp : pred ans = true <;> simp [hp, Verdict.negate]
    · simp [hcost, Verdict.negate]

/-- De Morgan duality between `meteredVerdictAny` and `meteredVerdictAll`. -/
theorem negate_meteredVerdictAny {Answer State Event : Type u}
    (budget : ℕ) (pred : Answer → Bool)
    (entries : WeightedResumption.Contributions (Answer ⊕ State) (CostLog Event)) :
    Verdict.negate (meteredVerdictAny budget pred entries) =
      meteredVerdictAll budget (fun a => !(pred a)) entries := by
  simp only [meteredVerdictAny, meteredVerdictAll, negate_verdictAny, List.map_map]
  congr 1
  apply List.map_congr_left
  intro entry _
  exact negate_meteredLeafVerdict budget pred entry

theorem negate_meteredVerdictAll {Answer State Event : Type u}
    (budget : ℕ) (pred : Answer → Bool)
    (entries : WeightedResumption.Contributions (Answer ⊕ State) (CostLog Event)) :
    Verdict.negate (meteredVerdictAll budget pred entries) =
      meteredVerdictAny budget (fun a => !(pred a)) entries := by
  simp only [meteredVerdictAny, meteredVerdictAll, negate_verdictAll, List.map_map]
  congr 1
  apply List.map_congr_left
  intro entry _
  exact negate_meteredLeafVerdict budget pred entry

/-- Increasing cost budget refines `meteredLeafVerdict` in `Verdict.Refines`. -/
theorem meteredLeafVerdict_budget_refines {Answer State Event : Type u}
    {b₁ b₂ : ℕ} (hle : b₁ ≤ b₂) (pred : Answer → Bool)
    (entry : (Answer ⊕ State) × CostLog Event) :
    Verdict.Refines (meteredLeafVerdict b₁ pred entry) (meteredLeafVerdict b₂ pred entry) := by
  rcases entry with ⟨leaf, log⟩
  cases leaf with
  | inr _ => exact Verdict.Refines.refl _
  | inl ans =>
    unfold meteredLeafVerdict
    dsimp only
    by_cases h₁ : log.cost ≤ b₁
    · have h₂ : log.cost ≤ b₂ := le_trans h₁ hle
      simp [h₁, h₂, Verdict.Refines]
    · simp [h₁, Verdict.Refines]

/-- No budget change ever flips an `.established` metered verdict to `.refuted`. -/
theorem meteredLeafVerdict_never_flips {Answer State Event : Type u}
    (b₁ b₂ : ℕ) (pred : Answer → Bool)
    (entry : (Answer ⊕ State) × CostLog Event)
    (hEst : meteredLeafVerdict b₁ pred entry = .established) :
    meteredLeafVerdict b₂ pred entry ≠ .refuted := by
  rcases entry with ⟨leaf, log⟩
  cases leaf with
  | inr _ => simp [meteredLeafVerdict] at hEst
  | inl ans =>
    unfold meteredLeafVerdict at hEst ⊢
    dsimp only at hEst ⊢
    by_cases h₁ : log.cost ≤ b₁
    · simp only [h₁, ↓reduceIte] at hEst
      cases hp : pred ans with
      | false => simp [hp] at hEst
      | true =>
        by_cases h₂ : log.cost ≤ b₂ <;> simp [h₂]
    · simp [h₁] at hEst

/-- Cost-budget refinement of `meteredVerdictAny` in `Verdict.Refines`. -/
theorem meteredVerdictAny_budget_refines {Answer State Event : Type u}
    {b₁ b₂ : ℕ} (hle : b₁ ≤ b₂) (pred : Answer → Bool)
    (entries : WeightedResumption.Contributions (Answer ⊕ State) (CostLog Event)) :
    Verdict.Refines (meteredVerdictAny b₁ pred entries) (meteredVerdictAny b₂ pred entries) := by
  induction entries with
  | nil => exact Verdict.Refines.refl _
  | cons head tail ih =>
    exact verdict_either_refines_mono (meteredLeafVerdict_budget_refines hle pred head) ih

/-- Cost-budget refinement of `meteredVerdictAll` in `Verdict.Refines`. -/
theorem meteredVerdictAll_budget_refines {Answer State Event : Type u}
    {b₁ b₂ : ℕ} (hle : b₁ ≤ b₂) (pred : Answer → Bool)
    (entries : WeightedResumption.Contributions (Answer ⊕ State) (CostLog Event)) :
    Verdict.Refines (meteredVerdictAll b₁ pred entries) (meteredVerdictAll b₂ pred entries) := by
  induction entries with
  | nil => exact Verdict.Refines.refl _
  | cons head tail ih =>
    exact verdict_both_refines_mono (meteredLeafVerdict_budget_refines hle pred head) ih

private theorem meteredVerdictAny_sequence_resume_refines
    {Operation : Type u} {Response : Operation → Type u}
    {Answer State Event : Type u}
    (resp : (op : Operation) → WeightedResumption.Contributions (Response op) (CostLog Event))
    (observe : State → ResumptionAlgebra.View Operation Response Answer State)
    (second budget : ℕ) (pred : Answer → Bool)
    (entries : WeightedResumption.Contributions (Answer ⊕ State) (CostLog Event)) :
    Verdict.Refines
      (meteredVerdictAny budget pred entries)
      (meteredVerdictAny budget pred
        (WeightedResumption.sequence entries
          (fun leaf => WeightedResumption.interpret resp
            (ResumptionAlgebra.resume observe second leaf)))) := by
  induction entries with
  | nil => exact Verdict.Refines.refl _
  | cons head tail ih =>
    rcases head with ⟨leaf, log⟩
    rw [WeightedResumption.sequence_cons, meteredVerdictAny_append, meteredVerdictAny_cons]
    refine verdict_either_refines_mono ?_ ih
    cases leaf with
    | inl ans =>
      simp only [ResumptionAlgebra.resume, WeightedResumption.interpret_pure, List.map_cons,
        List.map_nil, mul_one, meteredVerdictAny_cons, meteredVerdictAny_nil,
        verdict_either_refuted_right]
      exact Verdict.Refines.refl _
    | inr st =>
      exact verdict_refines_unknown_left _

/-- Unconditional step-fuel refinement of `meteredVerdictAny` in `Verdict.Refines`:
expanding fuel from `first` to `first + second` via
`WeightedResumption.interpret_unfold_add` preserves every terminated leaf and
only refines suspended `.inr` (`.unknown`) leaves, including when a resumed
operation has zero responses (`[]`). -/
theorem meteredVerdictAny_fuel_refines
    {Operation : Type u} {Response : Operation → Type u}
    {Answer State Event : Type u}
    (resp : (op : Operation) → WeightedResumption.Contributions (Response op) (CostLog Event))
    (observe : State → ResumptionAlgebra.View Operation Response Answer State)
    (first second budget : ℕ) (pred : Answer → Bool) (state : State) :
    Verdict.Refines
      (meteredVerdictAny budget pred
        (ResumptionCategory.handle resp (ResumptionAlgebra.unfold observe first state)).run)
      (meteredVerdictAny budget pred
        (ResumptionCategory.handle resp
          (ResumptionAlgebra.unfold observe (first + second) state)).run) := by
  change Verdict.Refines
    (meteredVerdictAny budget pred
      (WeightedResumption.interpret resp (ResumptionAlgebra.unfold observe first state)))
    (meteredVerdictAny budget pred
      (WeightedResumption.interpret resp
        (ResumptionAlgebra.unfold observe (first + second) state)))
  rw [WeightedResumption.interpret_unfold_add]
  exact meteredVerdictAny_sequence_resume_refines resp observe second budget pred _

/-- Unconditional step-fuel refinement of `meteredVerdictAll` in `Verdict.Refines`,
obtained from `meteredVerdictAny_fuel_refines` by De Morgan duality. -/
theorem meteredVerdictAll_fuel_refines
    {Operation : Type u} {Response : Operation → Type u}
    {Answer State Event : Type u}
    (resp : (op : Operation) → WeightedResumption.Contributions (Response op) (CostLog Event))
    (observe : State → ResumptionAlgebra.View Operation Response Answer State)
    (first second budget : ℕ) (pred : Answer → Bool) (state : State) :
    Verdict.Refines
      (meteredVerdictAll budget pred
        (ResumptionCategory.handle resp (ResumptionAlgebra.unfold observe first state)).run)
      (meteredVerdictAll budget pred
        (ResumptionCategory.handle resp
          (ResumptionAlgebra.unfold observe (first + second) state)).run) := by
  have hAny := meteredVerdictAny_fuel_refines resp observe first second budget
    (fun a => !(pred a)) state
  have hNeg := verdict_negate_refines_mono hAny
  rw [negate_meteredVerdictAny, negate_meteredVerdictAny] at hNeg
  have hPred : (fun a => !(!pred a)) = pred := by funext a; simp
  simpa [hPred] using hNeg

/-! ## Order-Independent Multi-Handler Alignment (`PermAligned`) -/

section PermAlignment

theorem sequence_perm_left {Answer Other W : Type u} [Mul W]
    {xs ys : WeightedResumption.Contributions Answer W}
    (f : Answer → WeightedResumption.Contributions Other W)
    (hxy : xs.Perm ys) :
    (WeightedResumption.sequence xs f).Perm (WeightedResumption.sequence ys f) := by
  induction hxy with
  | nil => exact List.Perm.nil
  | cons x _ ih =>
    rw [WeightedResumption.sequence_cons, WeightedResumption.sequence_cons]
    exact List.Perm.append_left _ ih
  | swap x y l =>
    rw [WeightedResumption.sequence_cons, WeightedResumption.sequence_cons,
      WeightedResumption.sequence_cons, WeightedResumption.sequence_cons,
      ← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem sequence_perm_right {Answer Other W : Type u} [Mul W]
    (xs : WeightedResumption.Contributions Answer W)
    {f g : Answer → WeightedResumption.Contributions Other W}
    (hfg : ∀ a, (f a).Perm (g a)) :
    (WeightedResumption.sequence xs f).Perm (WeightedResumption.sequence xs g) := by
  induction xs with
  | nil => exact List.Perm.nil
  | cons head tail ih =>
    rw [WeightedResumption.sequence_cons, WeightedResumption.sequence_cons]
    exact ((hfg head.1).map _).append ih

/-- Permutation congruence for `WeightedResumption.sequence`. -/
theorem sequence_perm {Answer Other W : Type u} [Mul W]
    {xs ys : WeightedResumption.Contributions Answer W}
    {f g : Answer → WeightedResumption.Contributions Other W}
    (hxy : xs.Perm ys) (hfg : ∀ a, (f a).Perm (g a)) :
    (WeightedResumption.sequence xs f).Perm (WeightedResumption.sequence ys g) :=
  (sequence_perm_left f hxy).trans (sequence_perm_right ys hfg)

/-- Permutation congruence for `WeightedResumption.interpret`. -/
theorem interpret_perm {Operation : Type u} {Response : Operation → Type u}
    {W Answer : Type u} [Monoid W]
    {resp₁ resp₂ : (op : Operation) → WeightedResumption.Contributions (Response op) W}
    (hPerm : ∀ op, (resp₁ op).Perm (resp₂ op))
    (c : ResumptionAlgebra.Computation Operation Response Answer) :
    (WeightedResumption.interpret resp₁ c).Perm (WeightedResumption.interpret resp₂ c) := by
  induction c with
  | mk shape next ih =>
    cases shape with
    | inl ans =>
      exact List.Perm.refl [(ans, (1 : W))]
    | inr op =>
      change (WeightedResumption.sequence (resp₁ op) (fun r => WeightedResumption.interpret resp₁ (next r))).Perm
        (WeightedResumption.sequence (resp₂ op) (fun r => WeightedResumption.interpret resp₂ (next r)))
      exact sequence_perm (hPerm op) ih

/-- Two response catalogues into arbitrary monoids `V₁` and `V₂` are
permutation-aligned along monoid homomorphisms `hom₁ : V₁ →* W` and
`hom₂ : V₂ →* W` when, for every operation, their projected response lists are
permutations of one another (allowing different branch orderings). -/
def PermAligned {Operation : Type u} {Response : Operation → Type u}
    {V₁ V₂ W : Type u} [Monoid V₁] [Monoid V₂] [Monoid W]
    (hom₁ : V₁ →* W) (hom₂ : V₂ →* W)
    (resp₁ : (op : Operation) → WeightedResumption.Contributions (Response op) V₁)
    (resp₂ : (op : Operation) → WeightedResumption.Contributions (Response op) V₂) : Prop :=
  ∀ op,
    (WeightedResumption.mapCoefficients hom₁ (resp₁ op)).Perm
      (WeightedResumption.mapCoefficients hom₂ (resp₂ op))

/-- Order-independent change-of-base theorem over `ResumptionCategory.handle`:
reusing the existing `ResumptionCategory.handle_changeOfBase`, any two
`PermAligned` handlers produce `List.Perm`-equivalent projected outputs on
every computation `c`. -/
theorem handle_perm_of_permAligned
    {Operation : Type u} {Response : Operation → Type u}
    {V₁ V₂ W Answer : Type u} [Monoid V₁] [Monoid V₂] [Monoid W]
    (hom₁ : V₁ →* W) (hom₂ : V₂ →* W)
    (resp₁ : (op : Operation) → WeightedResumption.Contributions (Response op) V₁)
    (resp₂ : (op : Operation) → WeightedResumption.Contributions (Response op) V₂)
    (hAlign : PermAligned hom₁ hom₂ resp₁ resp₂)
    (c : ResumptionAlgebra.Computation Operation Response Answer) :
    (WeightedResumption.mapCoefficients hom₁ (ResumptionCategory.handle resp₁ c).run).Perm
      (WeightedResumption.mapCoefficients hom₂ (ResumptionCategory.handle resp₂ c).run) := by
  rw [ResumptionCategory.handle_changeOfBase, ResumptionCategory.handle_changeOfBase]
  exact interpret_perm hAlign c

/-- Any two `PermAligned` handlers yield the exact same disjunctive `verdictAny`
on every computation and every projected verdict readout `v : Answer × W → Verdict`. -/
theorem projected_verdictAny_eq_of_permAligned
    {Operation : Type u} {Response : Operation → Type u}
    {V₁ V₂ W Answer : Type u} [Monoid V₁] [Monoid V₂] [Monoid W]
    (hom₁ : V₁ →* W) (hom₂ : V₂ →* W)
    (resp₁ : (op : Operation) → WeightedResumption.Contributions (Response op) V₁)
    (resp₂ : (op : Operation) → WeightedResumption.Contributions (Response op) V₂)
    (hAlign : PermAligned hom₁ hom₂ resp₁ resp₂)
    (v : Answer × W → Verdict)
    (c : ResumptionAlgebra.Computation Operation Response Answer) :
    verdictAny ((WeightedResumption.mapCoefficients hom₁
        (ResumptionCategory.handle resp₁ c).run).map v) =
      verdictAny ((WeightedResumption.mapCoefficients hom₂
        (ResumptionCategory.handle resp₂ c).run).map v) :=
  verdictAny_perm ((handle_perm_of_permAligned hom₁ hom₂ resp₁ resp₂ hAlign c).map v)

/-- Any two `PermAligned` handlers yield the exact same conjunctive `verdictAll`
on every computation and every projected verdict readout `v : Answer × W → Verdict`. -/
theorem projected_verdictAll_eq_of_permAligned
    {Operation : Type u} {Response : Operation → Type u}
    {V₁ V₂ W Answer : Type u} [Monoid V₁] [Monoid V₂] [Monoid W]
    (hom₁ : V₁ →* W) (hom₂ : V₂ →* W)
    (resp₁ : (op : Operation) → WeightedResumption.Contributions (Response op) V₁)
    (resp₂ : (op : Operation) → WeightedResumption.Contributions (Response op) V₂)
    (hAlign : PermAligned hom₁ hom₂ resp₁ resp₂)
    (v : Answer × W → Verdict)
    (c : ResumptionAlgebra.Computation Operation Response Answer) :
    verdictAll ((WeightedResumption.mapCoefficients hom₁
        (ResumptionCategory.handle resp₁ c).run).map v) =
      verdictAll ((WeightedResumption.mapCoefficients hom₂
        (ResumptionCategory.handle resp₂ c).run).map v) :=
  verdictAll_perm ((handle_perm_of_permAligned hom₁ hom₂ resp₁ resp₂ hAlign c).map v)

/-- Order-independent membership transfer: under `PermAligned`, every projected
branch `(ans, w)` occurring under `resp₁` occurs under `resp₂` as well, without
requiring positional list alignment. -/
theorem mem_projected_iff_of_permAligned
    {Operation : Type u} {Response : Operation → Type u}
    {V₁ V₂ W Answer : Type u} [Monoid V₁] [Monoid V₂] [Monoid W]
    (hom₁ : V₁ →* W) (hom₂ : V₂ →* W)
    (resp₁ : (op : Operation) → WeightedResumption.Contributions (Response op) V₁)
    (resp₂ : (op : Operation) → WeightedResumption.Contributions (Response op) V₂)
    (hAlign : PermAligned hom₁ hom₂ resp₁ resp₂)
    (c : ResumptionAlgebra.Computation Operation Response Answer)
    (ans : Answer) (w : W) :
    (∃ m₁, (ans, m₁) ∈ (ResumptionCategory.handle resp₁ c).run ∧ hom₁ m₁ = w) ↔
      (∃ m₂, (ans, m₂) ∈ (ResumptionCategory.handle resp₂ c).run ∧ hom₂ m₂ = w) := by
  have hMem := (handle_perm_of_permAligned hom₁ hom₂ resp₁ resp₂ hAlign c).mem_iff (a := (ans, w))
  simp only [WeightedResumption.mapCoefficients, List.mem_map, Prod.mk.injEq] at hMem
  constructor
  · rintro ⟨m₁, hm₁, rfl⟩
    rcases hMem.mp ⟨(ans, m₁), hm₁, rfl, rfl⟩ with ⟨⟨a₂, m₂⟩, hm₂, rfl, hw⟩
    exact ⟨m₂, hm₂, hw⟩
  · rintro ⟨m₂, hm₂, rfl⟩
    rcases hMem.mpr ⟨(ans, m₂), hm₂, rfl, rfl⟩ with ⟨⟨a₁, m₁⟩, hm₁, rfl, hw⟩
    exact ⟨m₁, hm₁, hw⟩

end PermAlignment

/-! ## Faithful Arrival-Logging Soundness for `BranchingWitnesses.dynamicCollector` -/

/-- A monoid-valued response handler for `CollectOp` faithfully logs arrivals
along `toShared : M →* SharedEventLog (V × Val)` when every delivered arrival
`Option.some e` appears in `(toShared m).events`. -/
def FaithfulArrivalLog {V Val M : Type u} [Monoid M]
    (toShared : M →* SharedEventLog (V × Val))
    (resp : (op : CollectOp.{u}) →
      WeightedResumption.Contributions (CollectResp V Val op) M) : Prop :=
  ∀ op e m, (Option.some e, m) ∈ resp op → e ∈ (toShared m).events

private theorem mem_sequence_iff {Answer Other M : Type u} [Mul M]
    {answers : WeightedResumption.Contributions Answer M}
    {next : Answer → WeightedResumption.Contributions Other M}
    {b : Other} {m : M} :
    (b, m) ∈ WeightedResumption.sequence answers next ↔
      ∃ a m₁ m₂, (a, m₁) ∈ answers ∧ (b, m₂) ∈ next a ∧ m = m₁ * m₂ := by
  unfold WeightedResumption.sequence
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨⟨a, m₁⟩, h₁, ⟨b', m₂⟩, h₂, hEq⟩
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    exact ⟨a, m₁, m₂, h₁, h₂, rfl⟩
  · rintro ⟨a, m₁, m₂, h₁, h₂, rfl⟩
    exact ⟨(a, m₁), h₁, (b, m₂), h₂, rfl⟩

private theorem handle_closed_not_mem_some {V Val M : Type u} [DecidableEq V] [DecidableEq Val]
    [Monoid M] {T : ArbitrarySemitopology V} (oracle : QuorumOracle V T)
    (resp : (op : CollectOp.{u}) → WeightedResumption.Contributions (CollectResp V Val op) M)
    (fuel : ℕ) (cert : Certificate Val T) (m : M) :
    (.inl (Option.some cert), m) ∉
      (ResumptionCategory.handle resp (dynamicCollector oracle fuel .closed)).run := by
  cases fuel <;> simp [ResumptionCategory.handle, dynamicCollector,
    ResumptionAlgebra.unfold, collectorObserve]

private theorem handle_decided_mem_some {V Val M : Type u} [DecidableEq V] [DecidableEq Val]
    [Monoid M] {T : ArbitrarySemitopology V} (oracle : QuorumOracle V T)
    (resp : (op : CollectOp.{u}) → WeightedResumption.Contributions (CollectResp V Val op) M)
    (fuel : ℕ) (c cert : Certificate Val T) (m : M)
    (hmem : (.inl (Option.some cert), m) ∈
      (ResumptionCategory.handle resp (dynamicCollector oracle fuel (.decided c))).run) :
    c = cert := by
  cases fuel with
  | zero =>
    simp [ResumptionCategory.handle, dynamicCollector, ResumptionAlgebra.unfold] at hmem
  | succ fuel' =>
    simp [ResumptionCategory.handle, dynamicCollector, ResumptionAlgebra.unfold,
      collectorObserve] at hmem
    exact hmem.1.symm

theorem dynamicCollector_handle_logs_certificate_aux
    {V Val M : Type u} [DecidableEq V] [DecidableEq Val] [Monoid M]
    {T : ArbitrarySemitopology V} (oracle : QuorumOracle V T)
    {toShared : M →* SharedEventLog (V × Val)}
    {resp : (op : CollectOp.{u}) → WeightedResumption.Contributions (CollectResp V Val op) M}
    (hFaith : FaithfulArrivalLog toShared resp) :
    ∀ (fuel : ℕ) (votes : List (Val × Finset V)) {cert : Certificate Val T} {m : M},
      (.inl (Option.some cert), m) ∈
        (ResumptionCategory.handle resp (dynamicCollector oracle fuel (.awaiting votes))).run →
      ∀ v ∈ cert.quorum, v ∈ lookupVotes votes cert.value ∨ (v, cert.value) ∈ (toShared m).events := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ hmem
    simp [ResumptionCategory.handle, dynamicCollector, ResumptionAlgebra.unfold] at hmem
  | succ fuel' ih =>
    intro votes cert m hmem
    change (.inl (Option.some cert), m) ∈
      WeightedResumption.sequence (resp CollectOp.nextArrival)
        (fun r => (ResumptionCategory.handle resp
          (dynamicCollector oracle fuel'
            (match r with
            | none => .closed
            | Option.some (v, val) => stepVote oracle votes v val))).run) at hmem
    rcases mem_sequence_iff.mp hmem with ⟨r, m₁, m₂, h₁, h₂, rfl⟩
    cases r with
    | none =>
      exact (handle_closed_not_mem_some oracle resp fuel' cert m₂ h₂).elim
    | some e =>
      rcases e with ⟨v₀, val₀⟩
      have heLog : (v₀, val₀) ∈ (toShared m₁).events :=
        hFaith CollectOp.nextArrival (v₀, val₀) m₁ h₁
      have hMulEv : (toShared (m₁ * m₂)).events =
          (toShared m₁).events ++ (toShared m₂).events := by
        rw [toShared.map_mul]; rfl
      dsimp only at h₂
      cases hstep : stepVote oracle votes v₀ val₀ with
      | closed =>
        rw [hstep] at h₂
        exact (handle_closed_not_mem_some oracle resp fuel' cert m₂ h₂).elim
      | decided c =>
        rw [hstep] at h₂
        have hc : c = cert := handle_decided_mem_some oracle resp fuel' c cert m₂ h₂
        subst hc
        rcases stepVote_decided_spec oracle votes v₀ val₀ hstep with ⟨hval, hsub, _, _⟩
        intro u huQ
        rw [hval]
        rcases (mem_addVote_fst_iff v₀ val₀ votes u).mp (hsub huQ) with rfl | hlu
        · rw [hMulEv]
          exact Or.inr (List.mem_append_left _ heLog)
        · exact Or.inl hlu
      | awaiting votes' =>
        have hEqVotes : votes' = (addVote v₀ val₀ votes).2 := by
          unfold stepVote at hstep
          dsimp only at hstep
          split at hstep
          · cases hstep; rfl
          · cases hstep
        rw [hstep] at h₂
        intro u huQ
        rcases ih votes' h₂ u huQ with huVotes' | huM₂
        · rw [hEqVotes, mem_lookupVotes_addVote_iff] at huVotes'
          rcases huVotes' with ⟨hvalEq, huEq⟩ | hlu
          · subst hvalEq; subst huEq
            rw [hMulEv]
            exact Or.inr (List.mem_append_left _ heLog)
          · exact Or.inl hlu
        · rw [hMulEv]
          exact Or.inr (List.mem_append_right _ huM₂)

/-- General faithful-logging soundness theorem for `BranchingWitnesses.dynamicCollector`:
under any faithfully logging handler `resp` into any monoid `M`, every
certificate leaf emitted by `ResumptionCategory.handle resp (dynamicCollector ...)`
has every vote `(v, cert.value)` (`v ∈ cert.quorum`) recorded in `(toShared m).events`. -/
theorem dynamicCollector_handle_logs_certificate_votes
    {V Val M : Type u} [DecidableEq V] [DecidableEq Val] [Monoid M]
    {T : ArbitrarySemitopology V} (oracle : QuorumOracle V T)
    {toShared : M →* SharedEventLog (V × Val)}
    {resp : (op : CollectOp.{u}) → WeightedResumption.Contributions (CollectResp V Val op) M}
    (hFaith : FaithfulArrivalLog toShared resp)
    {fuel : ℕ} {cert : Certificate Val T} {m : M}
    (hmem : (.inl (Option.some cert), m) ∈
      (ResumptionCategory.handle resp (dynamicCollector oracle fuel (.awaiting []))).run) :
    ∀ v ∈ cert.quorum, (v, cert.value) ∈ (toShared m).events := by
  intro v hv
  rcases dynamicCollector_handle_logs_certificate_aux oracle hFaith fuel [] hmem v hv with
    hnil | hlog
  · simp [lookupVotes] at hnil
  · exact hlog

/-- Order-independent certificate transfer: if `resp₁` faithfully logs arrivals
along `toShared₁` and is `PermAligned` with `resp₂` along `toShared₂`, then
every certificate emitted on a branch of `resp₁` is also emitted on a matching
branch of `resp₂` with the same projected event log containing every quorum
member's vote. -/
theorem permAligned_transfers_certificate_votes
    {V Val M₁ M₂ : Type u} [DecidableEq V] [DecidableEq Val] [Monoid M₁] [Monoid M₂]
    {T : ArbitrarySemitopology V} (oracle : QuorumOracle V T)
    {toShared₁ : M₁ →* SharedEventLog (V × Val)}
    {toShared₂ : M₂ →* SharedEventLog (V × Val)}
    {resp₁ : (op : CollectOp.{u}) → WeightedResumption.Contributions (CollectResp V Val op) M₁}
    {resp₂ : (op : CollectOp.{u}) → WeightedResumption.Contributions (CollectResp V Val op) M₂}
    (hFaith₁ : FaithfulArrivalLog toShared₁ resp₁)
    (hAlign : PermAligned toShared₁ toShared₂ resp₁ resp₂)
    {fuel : ℕ} {cert : Certificate Val T} {m₁ : M₁}
    (hmem₁ : (.inl (Option.some cert), m₁) ∈
      (ResumptionCategory.handle resp₁ (dynamicCollector oracle fuel (.awaiting []))).run) :
    ∃ m₂,
      (.inl (Option.some cert), m₂) ∈
        (ResumptionCategory.handle resp₂ (dynamicCollector oracle fuel (.awaiting []))).run ∧
      toShared₂ m₂ = toShared₁ m₁ ∧
      ∀ v ∈ cert.quorum, (v, cert.value) ∈ (toShared₂ m₂).events := by
  have hVotes₁ := dynamicCollector_handle_logs_certificate_votes oracle hFaith₁ hmem₁
  have hEx := (mem_projected_iff_of_permAligned toShared₁ toShared₂ resp₁ resp₂ hAlign
    (dynamicCollector oracle fuel (.awaiting [])) (.inl (Option.some cert)) (toShared₁ m₁)).mp
    ⟨m₁, hmem₁, rfl⟩
  rcases hEx with ⟨m₂, hm₂, hEq⟩
  refine ⟨m₂, hm₂, hEq, ?_⟩
  rw [hEq]
  exact hVotes₁

/-! ## Positive and Negative Controls on `BranchingWitnesses.dynamicCollector` -/

namespace MeteredControls

/-- Forward-ordered metered handler on `Fin 3 × Bool`: node `0` costs 1,
node `1` costs 1, node `2` costs 3. -/
def respForward : (op : CollectOp) →
    WeightedResumption.Contributions (CollectResp (Fin 3) Bool op) (CostLog (Fin 3 × Bool))
  | .nextArrival =>
      [ (Option.some (0, true), ⟨[(0, true)], 1⟩)
      , (Option.some (1, true), ⟨[(1, true)], 1⟩)
      , (Option.some (2, true), ⟨[(2, true)], 3⟩) ]

/-- Reversed-ordered metered handler listing the same three alternatives in the
opposite order (`2`, then `1`, then `0`). -/
def respReversed : (op : CollectOp) →
    WeightedResumption.Contributions (CollectResp (Fin 3) Bool op) (CostLog (Fin 3 × Bool))
  | .nextArrival =>
      [ (Option.some (2, true), ⟨[(2, true)], 3⟩)
      , (Option.some (1, true), ⟨[(1, true)], 1⟩)
      , (Option.some (0, true), ⟨[(0, true)], 1⟩) ]

/-- Reversed-ordered unmetered handler directly into `SharedEventLog (Fin 3 × Bool)`. -/
def respSharedReversed : (op : CollectOp) →
    WeightedResumption.Contributions (CollectResp (Fin 3) Bool op)
      (SharedEventLog (Fin 3 × Bool))
  | .nextArrival =>
      [ (Option.some (2, true), ⟨[(2, true)]⟩)
      , (Option.some (1, true), ⟨[(1, true)]⟩)
      , (Option.some (0, true), ⟨[(0, true)]⟩) ]

theorem respForward_faithful :
    FaithfulArrivalLog (eventProj (Fin 3 × Bool)) respForward := by
  intro op e m hmem
  cases op
  simp only [respForward, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
    Option.some.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [eventProj]

theorem respForward_permAligned_respReversed :
    PermAligned (MonoidHom.id (CostLog (Fin 3 × Bool))) (MonoidHom.id (CostLog (Fin 3 × Bool)))
      respForward respReversed := by
  intro op
  cases op
  change [ (Option.some ((0 : Fin 3), true), (⟨[(0, true)], 1⟩ : CostLog (Fin 3 × Bool)))
         , (Option.some (1, true), ⟨[(1, true)], 1⟩)
         , (Option.some (2, true), ⟨[(2, true)], 3⟩) ].Perm
         [ (Option.some (2, true), ⟨[(2, true)], 3⟩)
         , (Option.some (1, true), ⟨[(1, true)], 1⟩)
         , (Option.some (0, true), ⟨[(0, true)], 1⟩) ]
  exact (List.Perm.swap _ _ _).trans
    ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _))

theorem respForward_permAligned_respSharedReversed :
    PermAligned (eventProj (Fin 3 × Bool)) (MonoidHom.id (SharedEventLog (Fin 3 × Bool)))
      respForward respSharedReversed := by
  intro op
  cases op
  change [ (Option.some ((0 : Fin 3), true), (⟨[(0, true)]⟩ : SharedEventLog (Fin 3 × Bool)))
         , (Option.some (1, true), ⟨[(1, true)]⟩)
         , (Option.some (2, true), ⟨[(2, true)]⟩) ].Perm
         [ (Option.some (2, true), ⟨[(2, true)]⟩)
         , (Option.some (1, true), ⟨[(1, true)]⟩)
         , (Option.some (0, true), ⟨[(0, true)]⟩) ]
  exact (List.Perm.swap _ _ _).trans
    ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _))

/-- Order-independence control: `respForward` and `respReversed` (as well as
`respSharedReversed` in `SharedEventLog`) are NOT list-equal even after
projection, yet satisfy `PermAligned` and therefore produce the exact same
`meteredVerdictAny`, `meteredVerdictAll`, and projected `leafVerdict` readouts
on `dynamicCollector twoOfThreeOracle 3 (.awaiting [])` at every budget. -/
theorem permAligned_reordered_handlers_agree (budget : ℕ) :
    let c := dynamicCollector (V := Fin 3) (Val := Bool) twoOfThreeOracle 3 (.awaiting [])
    respForward CollectOp.nextArrival ≠ respReversed CollectOp.nextArrival ∧
      WeightedResumption.mapCoefficients (eventProj (Fin 3 × Bool))
          (respForward CollectOp.nextArrival) ≠
        WeightedResumption.mapCoefficients (MonoidHom.id (SharedEventLog (Fin 3 × Bool)))
          (respSharedReversed CollectOp.nextArrival) ∧
      meteredVerdictAny budget Option.isSome (ResumptionCategory.handle respForward c).run =
        meteredVerdictAny budget Option.isSome (ResumptionCategory.handle respReversed c).run ∧
      meteredVerdictAll budget Option.isSome (ResumptionCategory.handle respForward c).run =
        meteredVerdictAll budget Option.isSome (ResumptionCategory.handle respReversed c).run ∧
      verdictAny ((WeightedResumption.mapCoefficients (eventProj (Fin 3 × Bool))
          (ResumptionCategory.handle respForward c).run).map (leafVerdict Option.isSome)) =
        verdictAny ((WeightedResumption.mapCoefficients
            (MonoidHom.id (SharedEventLog (Fin 3 × Bool)))
            (ResumptionCategory.handle respSharedReversed c).run).map
          (leafVerdict Option.isSome)) := by
  intro c
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · have hPerm := handle_perm_of_permAligned
      (MonoidHom.id _) (MonoidHom.id _) respForward respReversed
      respForward_permAligned_respReversed c
    have hId : ∀ xs : WeightedResumption.Contributions
        (Option (Certificate Bool twoOfThreeSemitopology) ⊕
          CollectorState Bool twoOfThreeSemitopology) (CostLog (Fin 3 × Bool)),
        WeightedResumption.mapCoefficients (MonoidHom.id _) xs = xs := by
      intro xs
      unfold WeightedResumption.mapCoefficients
      simp
    rw [hId, hId] at hPerm
    exact meteredVerdictAny_perm budget Option.isSome hPerm
  · have hPerm := handle_perm_of_permAligned
      (MonoidHom.id _) (MonoidHom.id _) respForward respReversed
      respForward_permAligned_respReversed c
    have hId : ∀ xs : WeightedResumption.Contributions
        (Option (Certificate Bool twoOfThreeSemitopology) ⊕
          CollectorState Bool twoOfThreeSemitopology) (CostLog (Fin 3 × Bool)),
        WeightedResumption.mapCoefficients (MonoidHom.id _) xs = xs := by
      intro xs
      unfold WeightedResumption.mapCoefficients
      simp
    rw [hId, hId] at hPerm
    exact meteredVerdictAll_perm budget Option.isSome hPerm
  · exact projected_verdictAny_eq_of_permAligned
      (eventProj (Fin 3 × Bool)) (MonoidHom.id (SharedEventLog (Fin 3 × Bool)))
      respForward respSharedReversed respForward_permAligned_respSharedReversed
      (leafVerdict Option.isSome) c

/-- Unified metered collector control on `BranchingWitnesses.dynamicCollector`:
1. **Step-fuel sharpening (`Verdict.Refines`):** at `fuel = 1` (`budget = 2`),
   all branches are suspended so `meteredVerdictAny = .unknown`; adding `+ 2`
   fuel sharpens to `.established`.
2. **Budget starvation vs partial-quorum sharpening:** at `fuel = 3`,
   `budget = 1` yields `.unknown` (never `.refuted`, matching `Verdict.Reads`
   since a terminating certificate branch exists); at `budget = 2`, the cost-2
   `{0, 1}` branch sharpens to `.established` while the cost-4 `{0, 2}` branch
   remains `.unknown`, and sharpens to `.established` at `budget = 4`.
3. **Order-independent certificate transfer:** via
   `permAligned_transfers_certificate_votes`, both `{0, 1}` and `{0, 2}`
   certificates transfer from `respForward` to `respSharedReversed` with every
   quorum vote recorded in the shared event log. -/
theorem metered_collector_budget_and_fuel_controls :
    let c₁ := dynamicCollector (V := Fin 3) (Val := Bool) twoOfThreeOracle 1 (.awaiting [])
    let c₃ := dynamicCollector (V := Fin 3) (Val := Bool) twoOfThreeOracle (1 + 2) (.awaiting [])
    let out₁ := (ResumptionCategory.handle respForward c₁).run
    let out₃ := (ResumptionCategory.handle respForward c₃).run
    let outShared₃ := (ResumptionCategory.handle respSharedReversed c₃).run
    meteredVerdictAny 2 Option.isSome out₁ = Verdict.unknown ∧
      meteredVerdictAny 1 Option.isSome out₃ = Verdict.unknown ∧
      meteredVerdictAny 1 Option.isSome out₃ ≠ Verdict.refuted ∧
      meteredVerdictAny 2 Option.isSome out₃ = Verdict.established ∧
      Verdict.Refines (meteredVerdictAny 2 Option.isSome out₁)
        (meteredVerdictAny 2 Option.isSome out₃) ∧
      Verdict.Refines (meteredVerdictAny 1 Option.isSome out₃)
        (meteredVerdictAny 2 Option.isSome out₃) ∧
      (∃ cert01 cert02 : Certificate Bool twoOfThreeSemitopology,
        ∃ log01 log02 : CostLog (Fin 3 × Bool),
        ∃ s01 s02 : SharedEventLog (Fin 3 × Bool),
          (.inl (Option.some cert01), log01) ∈ out₃ ∧
          (.inl (Option.some cert02), log02) ∈ out₃ ∧
          (.inl (Option.some cert01), s01) ∈ outShared₃ ∧
          (.inl (Option.some cert02), s02) ∈ outShared₃ ∧
          cert01.quorum = {0, 1} ∧ cert02.quorum = {0, 2} ∧
          meteredLeafVerdict (State := CollectorState Bool twoOfThreeSemitopology) 2 Option.isSome
            (.inl (Option.some cert01), log01) = .established ∧
          meteredLeafVerdict (State := CollectorState Bool twoOfThreeSemitopology) 2 Option.isSome
            (.inl (Option.some cert02), log02) = .unknown ∧
          meteredLeafVerdict (State := CollectorState Bool twoOfThreeSemitopology) 4 Option.isSome
            (.inl (Option.some cert02), log02) = .established ∧
          (∀ v ∈ cert01.quorum, (v, cert01.value) ∈ s01.events) ∧
          (∀ v ∈ cert02.quorum, (v, cert02.value) ∈ s02.events)) := by
  intro c₁ c₃ out₁ out₃ outShared₃
  have hFuel1 : meteredVerdictAny 2 Option.isSome out₁ = Verdict.unknown := by decide
  have hBud1 : meteredVerdictAny 1 Option.isSome out₃ = Verdict.unknown := by decide
  have hBud2 : meteredVerdictAny 2 Option.isSome out₃ = Verdict.established := by decide
  have hFuelRef : Verdict.Refines (meteredVerdictAny 2 Option.isSome out₁)
      (meteredVerdictAny 2 Option.isSome out₃) :=
    meteredVerdictAny_fuel_refines respForward (collectorObserve twoOfThreeOracle) 1 2 2
      Option.isSome (.awaiting [])
  have hBudRef : Verdict.Refines (meteredVerdictAny 1 Option.isSome out₃)
      (meteredVerdictAny 2 Option.isSome out₃) :=
    meteredVerdictAny_budget_refines (by decide) Option.isSome out₃
  -- Entry 3 is `(0, true)` then `(1, true)` (cost 2, quorum `{0, 1}`);
  -- entry 4 is `(0, true)` then `(2, true)` (cost 4, quorum `{0, 2}`).
  have hLen3 : 3 < out₃.length := by decide
  have hLen4 : 4 < out₃.length := by decide
  let e01 := out₃[3]'hLen3
  let e02 := out₃[4]'hLen4
  have hQ01Check : outcomeQuorum e01.1 = Option.some {0, 1} := by
    change outcomeQuorum
      ((ResumptionCategory.handle respForward
        (dynamicCollector (V := Fin 3) (Val := Bool) twoOfThreeOracle (1 + 2) (.awaiting []))).run[3]'(by decide)).1 =
      Option.some {0, 1}
    decide
  have hQ02Check : outcomeQuorum e02.1 = Option.some {0, 2} := by
    change outcomeQuorum
      ((ResumptionCategory.handle respForward
        (dynamicCollector (V := Fin 3) (Val := Bool) twoOfThreeOracle (1 + 2) (.awaiting []))).run[4]'(by decide)).1 =
      Option.some {0, 2}
    decide
  cases h01 : e01.1 with
  | inr _ => simp [h01, outcomeQuorum] at hQ01Check
  | inl opt01 =>
    cases opt01 with
    | none => simp [h01, outcomeQuorum] at hQ01Check
    | some cert01 =>
      cases h02 : e02.1 with
      | inr _ => simp [h02, outcomeQuorum] at hQ02Check
      | inl opt02 =>
        cases opt02 with
        | none => simp [h02, outcomeQuorum] at hQ02Check
        | some cert02 =>
          have hQuorum01 : cert01.quorum = {0, 1} := by
            simp [h01, outcomeQuorum] at hQ01Check; exact hQ01Check
          have hQuorum02 : cert02.quorum = {0, 2} := by
            simp [h02, outcomeQuorum] at hQ02Check; exact hQ02Check
          have hMem01 : (.inl (Option.some cert01), e01.2) ∈ out₃ := by
            have hm : e01 ∈ out₃ := List.getElem_mem hLen3
            rw [← h01]; exact hm
          have hMem02 : (.inl (Option.some cert02), e02.2) ∈ out₃ := by
            have hm : e02 ∈ out₃ := List.getElem_mem hLen4
            rw [← h02]; exact hm
          rcases permAligned_transfers_certificate_votes twoOfThreeOracle respForward_faithful
              respForward_permAligned_respSharedReversed hMem01 with ⟨s01, hs01Mem, _, hs01Votes⟩
          rcases permAligned_transfers_certificate_votes twoOfThreeOracle respForward_faithful
              respForward_permAligned_respSharedReversed hMem02 with ⟨s02, hs02Mem, _, hs02Votes⟩
          have hCost01 : e01.2.cost = 2 := rfl
          have hCost02 : e02.2.cost = 4 := rfl
          refine ⟨hFuel1, hBud1, by rw [hBud1]; decide, hBud2, hFuelRef, hBudRef,
            cert01, cert02, e01.2, e02.2, s01, s02, hMem01, hMem02, hs01Mem, hs02Mem,
            hQuorum01, hQuorum02, ?_, ?_, ?_, hs01Votes, hs02Votes⟩
          · simp [meteredLeafVerdict, hCost01]
          · simp [meteredLeafVerdict, hCost02]
          · simp [meteredLeafVerdict, hCost02]

/-- Single-validator handler that delivers only validator `0` followed by EOF. -/
def respOnlyZero : (op : CollectOp) →
    WeightedResumption.Contributions (CollectResp (Fin 3) Bool op) (CostLog (Fin 3 × Bool))
  | .nextArrival =>
      [ (Option.some (0, true), ⟨[(0, true)], 1⟩)
      , (none, ⟨[], 0⟩) ]

/-- EOF-only handler that terminates immediately with no votes. -/
def respOnlyEOF : (op : CollectOp) →
    WeightedResumption.Contributions (CollectResp (Fin 3) Bool op) (CostLog (Fin 3 × Bool))
  | .nextArrival => [ (none, ⟨[], 0⟩) ]

/-- Negative control: changing the response multiset (rather than permuting it)
breaks `PermAligned` and yields distinct `meteredVerdictAny` outcomes
(`.established` under `respForward`, `.unknown` under `respOnlyZero`, and
`.refuted` under `respOnlyEOF` at `fuel = 3, budget = 4`). -/
theorem nonPermAligned_handlers_disagree :
    let c := dynamicCollector (V := Fin 3) (Val := Bool) twoOfThreeOracle 3 (.awaiting [])
    ¬ PermAligned (MonoidHom.id _) (MonoidHom.id _) respForward respOnlyZero ∧
      ¬ PermAligned (MonoidHom.id _) (MonoidHom.id _) respForward respOnlyEOF ∧
      meteredVerdictAny 4 Option.isSome (ResumptionCategory.handle respForward c).run =
        Verdict.established ∧
      meteredVerdictAny 4 Option.isSome (ResumptionCategory.handle respOnlyZero c).run =
        Verdict.unknown ∧
      meteredVerdictAny 4 Option.isSome (ResumptionCategory.handle respOnlyEOF c).run =
        Verdict.refuted := by
  intro c
  refine ⟨?_, ?_, by decide, by decide, by decide⟩
  · intro hAlign
    have hLen := (hAlign CollectOp.nextArrival).length_eq
    simp [WeightedResumption.mapCoefficients, respForward, respOnlyZero] at hLen
  · intro hAlign
    have hLen := (hAlign CollectOp.nextArrival).length_eq
    simp [WeightedResumption.mapCoefficients, respForward, respOnlyEOF] at hLen

/-- Lossy projection that erases validator identities and retains only vote values. -/
def lossyValueProj : SharedEventLog (Fin 3 × Bool) →* SharedEventLog Bool where
  toFun l := ⟨l.events.map Prod.snd⟩
  map_one' := rfl
  map_mul' _ _ := SharedEventLog.ext List.map_append

/-- Negative control: erasing validator identities conflates a single-sender
duplicate log `[(0, true), (0, true)]` with a genuine 2-of-3 quorum log
`[(0, true), (1, true)]`. -/
theorem lossy_projection_breaks_quorum_evidence :
    let dupLog : CostLog (Fin 3 × Bool) := ⟨[(0, true), (0, true)], 2⟩
    let quorumLog : CostLog (Fin 3 × Bool) := ⟨[(0, true), (1, true)], 2⟩
    lossyValueProj (eventProj (Fin 3 × Bool) dupLog) =
        lossyValueProj (eventProj (Fin 3 × Bool) quorumLog) ∧
      (∃ Q : Finset (Fin 3), 2 ≤ Q.card ∧ ∀ v ∈ Q, (v, true) ∈ quorumLog.events) ∧
      ¬ (∃ Q : Finset (Fin 3), 2 ≤ Q.card ∧ ∀ v ∈ Q, (v, true) ∈ dupLog.events) := by
  refine ⟨rfl, ⟨{0, 1}, by decide, ?_⟩, ?_⟩
  · intro v hv
    fin_cases v <;> simp at hv ⊢
  · rintro ⟨Q, hcard, hall⟩
    have hsub : Q ⊆ ({0} : Finset (Fin 3)) := by
      intro v hv
      have hmem := hall v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, and_true, or_self] at hmem
      simp [hmem]
    have hle : Q.card ≤ 1 := by
      simpa using Finset.card_le_card hsub
    omega

end MeteredControls

end Mettapedia.GSLT.Coordination.CoalitionLogic.HistorySharingBridge
