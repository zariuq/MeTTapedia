module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Bulk

/-!
# Local-unknown region match and projection as an adaptive program

A region projection queries a snapshot in two stages:

1. One `Access.Op.region pred` request retrieves the finite set `xs : Finset O`
   of matching occurrence identities.
2. Given any deterministic `Nodup` presentation `order : Bulk.Listing O` of `xs`,
   one `Access.Op.slot o` request per `o ∈ order.elements xs` retrieves its live
   payload and runs a local multi-solution matcher and projector
   `project : T → List Result` into an outer-frame answer type `Result`.

From this single `Adaptive.Program (Access.Op T O Q Local)` we obtain:

* Both an ordered answer list `projectedList` and an order-independent answer bag
  `projectedBag`, preserving full multiplicity across distinct occurrence
  identities and across multiple local solutions of a single occurrence.
* Exact derivations of emptiness (`regionIsEmpty`), count (`regionCount`),
  uniqueness (`regionIsUnique`, `regionUniqueValue`), absence (`regionAbsent`),
  and collection (`regionCollect`), all with the exact same observation log.
* Explicit binder-scoped non-escape (`no_local_names_escape`,
  `no_local_names_escape_outer`, `frame_projection_no_escape`): local unknowns
  introduced for pattern matching cannot escape into any authorized answer,
  proved over higher-order syntax with native named binders (`ScopeExpr`) and
  abstract substitution frames (`Interface.Frames` via `X.act_comp`), unified
  by the `scopeFrames` instance (`closedInOuter_scopeFrames_iff`).
* Exact replay stability via `Access.retained` (`regionProjection_stable_iff`):
  a prepared projection stays authorized at a later cut if and only if
  `region pred` and the slots `o ∈ before.region pred` agree, so disjoint edits
  and unrelated knowledge changes have no effect.
* Positive and separating negative controls: bag order-invariance versus list
  order-sensitivity on reordered IDs, multiplicity preservation with multiple
  solutions per occurrence, missing-ID / entering-ID region-drift rejection,
  in-region payload-drift rejection, binder-preserving capture-avoiding
  projection, and unbound-local scope-leak detection.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.RegionProjection

open Mettapedia.GSLT.Dynamics.ResumptionAlgebra
open Adaptive (History admits ask done thenDo entry asks)
open Bulk (Listing Query)

universe uOp uRes uB uObj

/-! ## 1. Core adaptive program and exact authorization -/

section Core

variable {T O Q : Type} {Result : Type uRes} {Local : Type → Type → Type uOp}
  [DecidableEq O]

/-- Projected answers contributed by a single occurrence slot in `view`. -/
def rowResults (view : Access.Readout T O Q) (project : T → List Result) (o : O) : List Result :=
  match view.slot o with
  | some t => project t
  | none => []

/-- Ordered concatenation of projected answers along a `Nodup` listing of `view.region pred`. -/
def projectedList (order : Listing O) (pred : T → Bool) (project : T → List Result)
    (view : Access.Readout T O Q) : List Result :=
  (order.elements (view.region pred)).flatMap (rowResults view project)

/-- Answer bag obtained from `projectedList` by forgetting traversal order. -/
def projectedBag (order : Listing O) (pred : T → Bool) (project : T → List Result)
    (view : Access.Readout T O Q) : Multiset Result :=
  (projectedList order pred project view : Multiset Result)

/-- Adaptive program that reads each listed occurrence via `Access.Op.slot` and concatenates
all locally projected answers in traversal order. -/
def projectSlots (project : T → List Result) : List O → Query T O Q Local (List Result)
  | [] => done []
  | o :: rest =>
      ask .slot o fun v =>
        thenDo (projectSlots project rest) fun tail =>
          done ((match v with | some t => project t | none => []) ++ tail)

/-- Adaptive program that issues one `Access.Op.region pred` query followed by per-slot
`Access.Op.slot` lookups for each matching occurrence ID in `order.elements xs`. -/
def regionProjectionList (order : Listing O) (pred : T → Bool)
    (project : T → List Result) : Query T O Q Local (List Result) :=
  ask .region pred fun xs =>
    projectSlots project (order.elements xs)

/-- Adaptive program returning both the ordered projected list and the projected answer bag. -/
def regionProjection (order : Listing O) (pred : T → Bool)
    (project : T → List Result) : Query T O Q Local (List Result × Multiset Result) :=
  thenDo (regionProjectionList order pred project) fun rs =>
    done (rs, (rs : Multiset Result))

/-- Adaptive program returning the projected answer bag. -/
def regionProjectionBag (order : Listing O) (pred : T → Bool)
    (project : T → List Result) : Query T O Q Local (Multiset Result) :=
  thenDo (regionProjectionList order pred project) fun rs =>
    done (rs : Multiset Result)

/-- Canonical slot-lookup transcript for a list of occurrence IDs. -/
def slotLog (view : Access.Readout T O Q) (os : List O) : History (Access.Op T O Q Local) :=
  os.map fun o => entry .slot o (view.slot o)

/-- Canonical transcript for a region projection: one `region pred` probe followed by one
`slot o` probe for each `o ∈ order.elements (view.region pred)`. -/
def projectionLog (order : Listing O) (pred : T → Bool) (view : Access.Readout T O Q) :
    History (Access.Op T O Q Local) :=
  entry .region pred (view.region pred) :: slotLog view (order.elements (view.region pred))

variable (service : Meaning Local) (view : Access.Readout T O Q)

omit [DecidableEq O] in
theorem projectSlots_authorized_iff (project : T → List Result) (os : List O)
    (log : History (Access.Op T O Q Local)) (out : List Result) :
    Authorized (admits (Access.meaning service view)) (projectSlots project os) log out ↔
      log = slotLog view os ∧ out = os.flatMap (rowResults view project) := by
  induction os generalizing log out with
  | nil =>
      constructor
      · intro h
        obtain ⟨rfl, rfl⟩ := (records_pure _ _ _).mp h.1
        exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨.done _, fun _ hm => nomatch hm⟩
  | cons o rest ih =>
      rw [projectSlots, asks]
      constructor
      · rintro ⟨v, ts, hv, rfl, hbind⟩
        change view.slot o = v at hv
        subst v
        obtain ⟨tail, us, vs, hrest, hdone, rfl⟩ := (authorized_bind ..).mp hbind
        obtain ⟨rfl, rfl⟩ := (ih us tail).mp hrest
        obtain ⟨rfl, rfl⟩ := (records_pure _ _ _).mp hdone.1
        simp [slotLog, rowResults]
      · rintro ⟨rfl, rfl⟩
        refine ⟨view.slot o, slotLog view rest, rfl, rfl, ?_⟩
        refine (authorized_bind ..).mpr
          ⟨rest.flatMap (rowResults view project), slotLog view rest, [], ?_, ?_, ?_⟩
        · exact (ih _ _).mpr ⟨rfl, rfl⟩
        · exact ⟨.done _, fun _ hm => nomatch hm⟩
        · simp

theorem regionProjectionList_authorized_iff (order : Listing O) (pred : T → Bool)
    (project : T → List Result) (log : History (Access.Op T O Q Local)) (out : List Result) :
    Authorized (admits (Access.meaning service view))
      (regionProjectionList order pred project) log out ↔
      log = projectionLog order pred view ∧ out = projectedList order pred project view := by
  rw [regionProjectionList, asks]
  constructor
  · rintro ⟨xs, ts, hxs, rfl, hslots⟩
    change view.region pred = xs at hxs
    subst xs
    obtain ⟨rfl, rfl⟩ := (projectSlots_authorized_iff service view project _ ts out).mp hslots
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨view.region pred, slotLog view (order.elements (view.region pred)), rfl, rfl, ?_⟩
    exact (projectSlots_authorized_iff service view project _ _ _).mpr ⟨rfl, rfl⟩

/-- Any post-processing of `regionProjectionList` by `done (f rs)` preserves the exact same
observation log and adds zero probes. -/
theorem postprocess_authorized_iff {B : Type uB} (order : Listing O) (pred : T → Bool)
    (project : T → List Result) (f : List Result → B)
    (log : History (Access.Op T O Q Local)) (out : B) :
    Authorized (admits (Access.meaning service view))
      (thenDo (regionProjectionList order pred project) fun rs => done (f rs)) log out ↔
      log = projectionLog order pred view ∧ out = f (projectedList order pred project view) := by
  constructor
  · intro h
    obtain ⟨rs, us, vs, hproj, hdone, rfl⟩ := (authorized_bind ..).mp h
    obtain ⟨rfl, rfl⟩ := (regionProjectionList_authorized_iff service view order pred project us rs).mp hproj
    obtain ⟨rfl, rfl⟩ := (records_pure _ _ _).mp hdone.1
    simp
  · rintro ⟨rfl, rfl⟩
    refine (authorized_bind ..).mpr
      ⟨projectedList order pred project view, projectionLog order pred view, [], ?_, ?_, ?_⟩
    · exact (regionProjectionList_authorized_iff service view order pred project _ _).mpr ⟨rfl, rfl⟩
    · exact ⟨.done _, fun _ hm => nomatch hm⟩
    · simp

theorem regionProjection_authorized_iff (order : Listing O) (pred : T → Bool)
    (project : T → List Result) (log : History (Access.Op T O Q Local))
    (out : List Result × Multiset Result) :
    Authorized (admits (Access.meaning service view))
      (regionProjection order pred project) log out ↔
      log = projectionLog order pred view ∧
      out = (projectedList order pred project view, projectedBag order pred project view) :=
  postprocess_authorized_iff service view order pred project (fun rs => (rs, (rs : Multiset Result)))
    log out

theorem regionProjection_authorized (order : Listing O) (pred : T → Bool)
    (project : T → List Result) :
    Authorized (admits (Access.meaning service view))
      (regionProjection order pred project)
      (projectionLog order pred view)
      (projectedList order pred project view, projectedBag order pred project view) :=
  (regionProjection_authorized_iff service view order pred project _ _).mpr ⟨rfl, rfl⟩

theorem regionProjectionBag_authorized_iff (order : Listing O) (pred : T → Bool)
    (project : T → List Result) (log : History (Access.Op T O Q Local)) (out : Multiset Result) :
    Authorized (admits (Access.meaning service view))
      (regionProjectionBag order pred project) log out ↔
      log = projectionLog order pred view ∧ out = projectedBag order pred project view :=
  postprocess_authorized_iff service view order pred project (fun rs => (rs : Multiset Result))
    log out

theorem regionProjection_returns_iff (order : Listing O) (pred : T → Bool)
    (project : T → List Result) (out : List Result × Multiset Result) :
    Adaptive.Returns (Access.meaning service view) (regionProjection order pred project) out ↔
      out = (projectedList order pred project view, projectedBag order pred project view) := by
  constructor
  · rintro ⟨log, h⟩
    exact ((regionProjection_authorized_iff service view order pred project log out).mp h).2
  · rintro rfl
    exact ⟨projectionLog order pred view,
      regionProjection_authorized service view order pred project⟩

end Core

/-! ## 2. Multiplicity preservation, multi-solution per occurrence, and order invariance -/

section Multiplicity

variable {T O Q : Type} {Result : Type uRes} [DecidableEq O]

theorem listing_coe_eq_val (order : Listing O) (xs : Finset O) :
    ((order.elements xs : List O) : Multiset O) = xs.val := by
  refine (Multiset.Nodup.ext (Multiset.coe_nodup.mpr (order.once xs)) xs.nodup).mpr ?_
  intro o
  rw [Multiset.mem_coe, ← List.mem_toFinset, order.faithful xs]
  rfl

private theorem coe_flatMap_eq_bind {α : Type*} {β : Type*} (l : List α) (f : α → List β) :
    ((l.flatMap f : List β) : Multiset β) = (l : Multiset α).bind (fun a => (f a : Multiset β)) := by
  induction l with
  | nil => simp
  | cons a rest _ => simp [List.flatMap_cons]

/-- Exact multiset identity for `projectedBag`, completely independent of `order`. -/
theorem projectedBag_eq_sum (order : Listing O) (pred : T → Bool) (project : T → List Result)
    (view : Access.Readout T O Q) :
    projectedBag order pred project view =
      (view.region pred).val.bind (fun o =>
        match view.slot o with
        | some t => (project t : Multiset Result)
        | none => 0) := by
  unfold projectedBag projectedList
  rw [coe_flatMap_eq_bind, listing_coe_eq_val order (view.region pred)]
  refine congrArg (Multiset.bind (view.region pred).val) ?_
  funext o
  cases h : view.slot o <;> simp [rowResults, h]

/-- Two different `Nodup` presentations of the same region always yield the exact same bag. -/
theorem projectedBag_order_invariant (order₁ order₂ : Listing O) (pred : T → Bool)
    (project : T → List Result) (view : Access.Readout T O Q) :
    projectedBag order₁ pred project view = projectedBag order₂ pred project view := by
  rw [projectedBag_eq_sum order₁, projectedBag_eq_sum order₂]

/-- The ordered lists produced by two presentations of the same region are permutations. -/
theorem projectedList_order_perm (order₁ order₂ : Listing O) (pred : T → Bool)
    (project : T → List Result) (view : Access.Readout T O Q) :
    (projectedList order₁ pred project view).Perm (projectedList order₂ pred project view) := by
  rw [← Multiset.coe_eq_coe]
  exact projectedBag_order_invariant order₁ order₂ pred project view

/-- Authorized runs under two different orderings always agree on their projected bag. -/
theorem projectedBag_order_invariant_authorized {Local : Type → Type → Type uOp}
    (service : Meaning Local) (view : Access.Readout T O Q)
    (order₁ order₂ : Listing O) (pred : T → Bool) (project : T → List Result)
    {log₁ log₂ : History (Access.Op T O Q Local)}
    {out₁ out₂ : List Result × Multiset Result}
    (h₁ : Authorized (admits (Access.meaning service view))
      (regionProjection order₁ pred project) log₁ out₁)
    (h₂ : Authorized (admits (Access.meaning service view))
      (regionProjection order₂ pred project) log₂ out₂) :
    out₁.2 = out₂.2 ∧ out₁.1.Perm out₂.1 := by
  have e₁ := ((regionProjection_authorized_iff service view order₁ pred project log₁ out₁).mp h₁).2
  have e₂ := ((regionProjection_authorized_iff service view order₂ pred project log₂ out₂).mp h₂).2
  rw [e₁, e₂]
  exact ⟨projectedBag_order_invariant order₁ order₂ pred project view,
    projectedList_order_perm order₁ order₂ pred project view⟩

theorem mem_projectedBag_iff (order : Listing O) (pred : T → Bool) (project : T → List Result)
    (view : Access.Readout T O Q) (r : Result) :
    r ∈ projectedBag order pred project view ↔
      ∃ o ∈ view.region pred, ∃ t, view.slot o = some t ∧ r ∈ project t := by
  rw [projectedBag_eq_sum, Multiset.mem_bind]
  constructor
  · rintro ⟨o, ho, hr⟩
    cases hs : view.slot o with
    | none => simp [hs] at hr
    | some t =>
        simp [hs] at hr
        exact ⟨o, ho, t, hs, hr⟩
  · rintro ⟨o, ho, t, hs, hr⟩
    exact ⟨o, ho, by simp [hs, hr]⟩

theorem mem_projectedList_iff (order : Listing O) (pred : T → Bool) (project : T → List Result)
    (view : Access.Readout T O Q) (r : Result) :
    r ∈ projectedList order pred project view ↔
      ∃ o ∈ view.region pred, ∃ t, view.slot o = some t ∧ r ∈ project t := by
  rw [← Multiset.mem_coe]
  exact mem_projectedBag_iff order pred project view r

/-- Exact per-answer multiplicity in `projectedBag` is the sum of multiplicities over all
occurrence IDs in `view.region pred`. -/
theorem count_projectedBag [DecidableEq Result] (order : Listing O) (pred : T → Bool)
    (project : T → List Result) (view : Access.Readout T O Q) (r : Result) :
    (projectedBag order pred project view).count r =
      ∑ o ∈ view.region pred,
        match view.slot o with
        | some t => (project t).count r
        | none => 0 := by
  rw [projectedBag_eq_sum, Multiset.count_bind, Finset.sum_eq_multiset_sum]
  refine congrArg Multiset.sum (Multiset.map_congr rfl ?_)
  intro o _
  cases view.slot o <;> simp

/-- Distinct occurrence IDs projecting identically preserve multiplicity: the bag count of `r`
is at least the sum of their individual counts. -/
theorem count_projectedBag_pair_le [DecidableEq Result] (order : Listing O) (pred : T → Bool)
    (project : T → List Result) (view : Access.Readout T O Q)
    {o₁ o₂ : O} {t₁ t₂ : T} (h₁ : o₁ ∈ view.region pred) (h₂ : o₂ ∈ view.region pred)
    (hne : o₁ ≠ o₂) (hs₁ : view.slot o₁ = some t₁) (hs₂ : view.slot o₂ = some t₂) (r : Result) :
    (project t₁).count r + (project t₂).count r ≤ (projectedBag order pred project view).count r := by
  rw [count_projectedBag]
  let f : O → ℕ := fun o =>
    match view.slot o with
    | some t => (project t).count r
    | none => 0
  have hsub : ({o₁, o₂} : Finset O) ⊆ view.region pred := by
    intro o ho
    simp only [Finset.mem_insert, Finset.mem_singleton] at ho
    rcases ho with rfl | rfl <;> assumption
  calc (project t₁).count r + (project t₂).count r
      = ∑ o ∈ ({o₁, o₂} : Finset O), f o := by
          rw [Finset.sum_pair hne]
          simp [f, hs₁, hs₂]
    _ ≤ ∑ o ∈ view.region pred, f o :=
          Finset.sum_le_sum_of_subset hsub

/-- Distinct occurrence IDs that both produce `r` yield multiplicity at least `2` in the bag. -/
theorem projectedBag_distinct_occurrences_ge_two [DecidableEq Result] (order : Listing O)
    (pred : T → Bool) (project : T → List Result) (view : Access.Readout T O Q)
    {o₁ o₂ : O} {t₁ t₂ : T} (h₁ : o₁ ∈ view.region pred) (h₂ : o₂ ∈ view.region pred)
    (hne : o₁ ≠ o₂) (hs₁ : view.slot o₁ = some t₁) (hs₂ : view.slot o₂ = some t₂)
    {r : Result} (hr₁ : r ∈ project t₁) (hr₂ : r ∈ project t₂) :
    2 ≤ (projectedBag order pred project view).count r := by
  have hc₁ : 1 ≤ (project t₁).count r := List.count_pos_iff.mpr hr₁
  have hc₂ : 1 ≤ (project t₂).count r := List.count_pos_iff.mpr hr₂
  have hle := count_projectedBag_pair_le order pred project view h₁ h₂ hne hs₁ hs₂ r
  omega

/-- Every local solution produced by a single matching occurrence is retained with full
multiplicity in `projectedBag`. -/
theorem projectedBag_single_occurrence_le (order : Listing O) (pred : T → Bool)
    (project : T → List Result) (view : Access.Readout T O Q)
    {o : O} {t : T} (ho : o ∈ view.region pred) (hs : view.slot o = some t) :
    (project t : Multiset Result) ≤ projectedBag order pred project view := by
  rw [projectedBag_eq_sum]
  obtain ⟨rest, hrest⟩ := Multiset.exists_cons_of_mem ho
  rw [hrest, Multiset.cons_bind, hs]
  exact Multiset.le_add_right _ _

theorem count_projectedBag_single_occurrence_le [DecidableEq Result] (order : Listing O)
    (pred : T → Bool) (project : T → List Result) (view : Access.Readout T O Q)
    {o : O} {t : T} (ho : o ∈ view.region pred) (hs : view.slot o = some t) (r : Result) :
    (project t).count r ≤ (projectedBag order pred project view).count r := by
  have hle := Multiset.le_iff_count.mp (projectedBag_single_occurrence_le order pred project view ho hs) r
  simpa using hle

theorem card_projectedBag_single_occurrence_le (order : Listing O) (pred : T → Bool)
    (project : T → List Result) (view : Access.Readout T O Q)
    {o : O} {t : T} (ho : o ∈ view.region pred) (hs : view.slot o = some t) :
    (project t).length ≤ (projectedBag order pred project view).card := by
  have hle := Multiset.card_le_card (projectedBag_single_occurrence_le order pred project view ho hs)
  simpa using hle

theorem projectedBag_singleton_region (order : Listing O) (pred : T → Bool)
    (project : T → List Result) (view : Access.Readout T O Q)
    {o : O} {t : T} (hreg : view.region pred = {o}) (hs : view.slot o = some t) :
    projectedBag order pred project view = (project t : Multiset Result) ∧
    projectedList order pred project view = project t := by
  have hbag : projectedBag order pred project view = (project t : Multiset Result) := by
    rw [projectedBag_eq_sum, hreg]
    simp [hs]
  have hord : order.elements (view.region pred) = [o] := by
    rw [hreg]
    have hval := listing_coe_eq_val order ({o} : Finset O)
    exact Multiset.coe_eq_singleton.mp (by simpa using hval)
  have hlist : projectedList order pred project view = project t := by
    simp [projectedList, hord, rowResults, hs]
  exact ⟨hbag, hlist⟩

end Multiplicity

/-! ## 3. Empty, count, uniqueness, absence, and collect from the same program -/

section DerivedQueries

variable {T O Q : Type} {Result : Type uRes} {Local : Type → Type → Type uOp}
  [DecidableEq O]

/-- Exact emptiness characterization for `projectedBag`. -/
theorem projectedBag_eq_zero_iff (order : Listing O) (pred : T → Bool)
    (project : T → List Result) (view : Access.Readout T O Q) :
    projectedBag order pred project view = 0 ↔
      ∀ o ∈ view.region pred, ∀ t, view.slot o = some t → project t = [] := by
  rw [Multiset.eq_zero_iff_forall_notMem]
  constructor
  · intro h o ho t hs
    exact List.eq_nil_iff_forall_not_mem.mpr fun r hr =>
      h r ((mem_projectedBag_iff order pred project view r).mpr ⟨o, ho, t, hs, hr⟩)
  · intro h r hr
    obtain ⟨o, ho, t, hs, hrt⟩ := (mem_projectedBag_iff order pred project view r).mp hr
    rw [h o ho t hs] at hrt
    exact List.not_mem_nil hrt

theorem projectedList_eq_nil_iff (order : Listing O) (pred : T → Bool)
    (project : T → List Result) (view : Access.Readout T O Q) :
    projectedList order pred project view = [] ↔
      ∀ o ∈ view.region pred, ∀ t, view.slot o = some t → project t = [] := by
  rw [← Multiset.coe_eq_zero]
  exact projectedBag_eq_zero_iff order pred project view

/-- Exact total count of projected answers as a sum over `view.region pred`. -/
theorem projectedBag_card_eq_sum (order : Listing O) (pred : T → Bool)
    (project : T → List Result) (view : Access.Readout T O Q) :
    (projectedBag order pred project view).card =
      ∑ o ∈ view.region pred,
        match view.slot o with
        | some t => (project t).length
        | none => 0 := by
  rw [projectedBag_eq_sum, Multiset.card_bind, Finset.sum_eq_multiset_sum]
  refine congrArg Multiset.sum (Multiset.map_congr rfl ?_)
  intro o _
  cases h : view.slot o with
  | none => simp [h]
  | some t => simp [h]

theorem projectedList_length_eq_card (order : Listing O) (pred : T → Bool)
    (project : T → List Result) (view : Access.Readout T O Q) :
    (projectedList order pred project view).length =
      (projectedBag order pred project view).card := by
  simp [projectedBag]

private theorem finset_sum_eq_one_iff {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ) :
    (∑ a ∈ s, f a) = 1 ↔ ∃ a ∈ s, f a = 1 ∧ ∀ b ∈ s, b ≠ a → f b = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
      rw [Finset.sum_insert hxs]
      constructor
      · intro h
        have hcases : (f x = 1 ∧ ∑ a ∈ s, f a = 0) ∨ (f x = 0 ∧ ∑ a ∈ s, f a = 1) := by omega
        rcases hcases with ⟨hx, hs⟩ | ⟨hx, hs⟩
        · refine ⟨x, Finset.mem_insert_self x s, hx, ?_⟩
          intro b hb hne
          have hbs : b ∈ s := (Finset.mem_insert.mp hb).resolve_left hne
          exact (Finset.sum_eq_zero_iff.mp hs) b hbs
        · obtain ⟨a, has, ha, hrest⟩ := ih.mp hs
          refine ⟨a, Finset.mem_insert_of_mem has, ha, ?_⟩
          intro b hb hne
          rcases Finset.mem_insert.mp hb with rfl | hbs
          · exact hx
          · exact hrest b hbs hne
      · rintro ⟨a, ha, hfa, hrest⟩
        rcases Finset.mem_insert.mp ha with rfl | has
        · have hs : ∑ b ∈ s, f b = 0 :=
            Finset.sum_eq_zero fun b hb =>
              hrest b (Finset.mem_insert_of_mem hb) (fun h => hxs (h ▸ hb))
          omega
        · have hx : f x = 0 := hrest x (Finset.mem_insert_self x s) (fun h => hxs (h ▸ has))
          have hs : ∑ b ∈ s, f b = 1 :=
            ih.mpr ⟨a, has, hfa, fun b hb hne => hrest b (Finset.mem_insert_of_mem hb) hne⟩
          omega

/-- Exact uniqueness characterization: `projectedBag.card = 1` if and only if some `o ∈ xs`
produces a singleton `[r]` and every other `o' ∈ xs` produces `[]`. -/
theorem projectedBag_card_eq_one_iff (order : Listing O) (pred : T → Bool)
    (project : T → List Result) (view : Access.Readout T O Q) :
    (projectedBag order pred project view).card = 1 ↔
      ∃ o ∈ view.region pred,
        (∃ t r, view.slot o = some t ∧ project t = [r]) ∧
        ∀ o' ∈ view.region pred, o' ≠ o → ∀ t, view.slot o' = some t → project t = [] := by
  rw [projectedBag_card_eq_sum]
  let f : O → ℕ := fun o =>
    match view.slot o with
    | some t => (project t).length
    | none => 0
  change (∑ o ∈ view.region pred, f o) = 1 ↔ _
  rw [finset_sum_eq_one_iff]
  constructor
  · rintro ⟨o, ho, hfo, hrest⟩
    have hsing : ∃ t r, view.slot o = some t ∧ project t = [r] := by
      cases hs : view.slot o with
      | none => simp [f, hs] at hfo
      | some t =>
          simp only [f, hs] at hfo
          obtain ⟨r, hr⟩ := List.length_eq_one_iff.mp hfo
          exact ⟨t, r, rfl, hr⟩
    refine ⟨o, ho, hsing, ?_⟩
    intro o' ho' hne t hs'
    have hzero := hrest o' ho' hne
    simp only [f, hs', List.length_eq_zero_iff] at hzero
    exact hzero
  · rintro ⟨o, ho, ⟨t, r, hs, hp⟩, hrest⟩
    refine ⟨o, ho, ?_, ?_⟩
    · simp [f, hs, hp]
    · intro o' ho' hne
      cases hs' : view.slot o' with
      | none => simp [f, hs']
      | some t' => simp [f, hs', hrest o' ho' hne t' hs']

/-- Equivalent `∃!` uniqueness characterization showing explicitly that each occurrence must
also produce at most one local solution (`(project t).length ≤ 1`). -/
theorem projectedBag_card_eq_one_iff_existsUnique (order : Listing O) (pred : T → Bool)
    (project : T → List Result) (view : Access.Readout T O Q) :
    (projectedBag order pred project view).card = 1 ↔
      (∃! o, o ∈ view.region pred ∧ ∃ t r, view.slot o = some t ∧ project t = [r]) ∧
      ∀ o ∈ view.region pred, ∀ t, view.slot o = some t → (project t).length ≤ 1 := by
  rw [projectedBag_card_eq_one_iff]
  constructor
  · rintro ⟨o, ho, hsing, hrest⟩
    refine ⟨⟨o, ⟨ho, hsing⟩, ?_⟩, ?_⟩
    · rintro o' ⟨ho', t', r', hs', hp'⟩
      by_contra hne
      have hnil := hrest o' ho' hne t' hs'
      rw [hp'] at hnil
      exact List.cons_ne_nil _ _ hnil
    · intro o' ho' t' hs'
      by_cases heq : o' = o
      · subst heq
        obtain ⟨t, r, hs, hp⟩ := hsing
        rw [hs] at hs'
        cases Option.some.inj hs'
        simp [hp]
      · simp [hrest o' ho' heq t' hs']
  · rintro ⟨⟨o, ⟨ho, hsing⟩, huniq⟩, hle⟩
    refine ⟨o, ho, hsing, ?_⟩
    intro o' ho' hne t' hs'
    have hbound := hle o' ho' t' hs'
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hbound with h0 | h1
    · exact List.length_eq_zero_iff.mp h0
    · obtain ⟨r', hr'⟩ := List.length_eq_one_iff.mp h1
      have heq : o' = o := huniq o' ⟨ho', t', r', hs', hr'⟩
      exact (hne heq).elim

/-- Exact characterization of obtaining a single unique projected answer `r`. -/
theorem projectedBag_eq_singleton_iff (order : Listing O) (pred : T → Bool)
    (project : T → List Result) (view : Access.Readout T O Q) (r : Result) :
    projectedBag order pred project view = {r} ↔
      ∃ o ∈ view.region pred,
        (∃ t, view.slot o = some t ∧ project t = [r]) ∧
        ∀ o' ∈ view.region pred, o' ≠ o → ∀ t, view.slot o' = some t → project t = [] := by
  constructor
  · intro h
    have hcard : (projectedBag order pred project view).card = 1 := by rw [h]; simp
    obtain ⟨o, ho, ⟨t, r', hs, hp⟩, hrest⟩ := (projectedBag_card_eq_one_iff order pred project view).mp hcard
    have hmem : r' ∈ projectedBag order pred project view :=
      (mem_projectedBag_iff order pred project view r').mpr ⟨o, ho, t, hs, by simp [hp]⟩
    rw [h, Multiset.mem_singleton] at hmem
    subst hmem
    exact ⟨o, ho, ⟨t, hs, hp⟩, hrest⟩
  · rintro ⟨o, ho, ⟨t, hs, hp⟩, hrest⟩
    have hcard : (projectedBag order pred project view).card = 1 :=
      (projectedBag_card_eq_one_iff order pred project view).mpr ⟨o, ho, ⟨t, r, hs, hp⟩, hrest⟩
    obtain ⟨r', hr'⟩ := Multiset.card_eq_one.mp hcard
    have hmem : r ∈ projectedBag order pred project view :=
      (mem_projectedBag_iff order pred project view r).mpr ⟨o, ho, t, hs, by simp [hp]⟩
    rw [hr', Multiset.mem_singleton] at hmem
    rw [hr', hmem]

theorem projectedList_eq_singleton_iff (order : Listing O) (pred : T → Bool)
    (project : T → List Result) (view : Access.Readout T O Q) (r : Result) :
    projectedList order pred project view = [r] ↔
      projectedBag order pred project view = {r} := by
  simp [projectedBag]

/-- `collect` derived as the full `(orderedList, bag)` projection program. -/
def regionCollect (order : Listing O) (pred : T → Bool) (project : T → List Result) :
    Query T O Q Local (List Result × Multiset Result) :=
  regionProjection order pred project

/-- Emptiness test derived from `regionProjectionList` with zero extra probes. -/
def regionIsEmpty (order : Listing O) (pred : T → Bool) (project : T → List Result) :
    Query T O Q Local Bool :=
  thenDo (regionProjectionList order pred project) fun rs => done rs.isEmpty

/-- Answer-count query derived from `regionProjectionList` with zero extra probes. -/
def regionCount (order : Listing O) (pred : T → Bool) (project : T → List Result) :
    Query T O Q Local ℕ :=
  thenDo (regionProjectionList order pred project) fun rs => done rs.length

/-- Uniqueness predicate (`count == 1`) derived from `regionProjectionList`. -/
def regionIsUnique (order : Listing O) (pred : T → Bool) (project : T → List Result) :
    Query T O Q Local Bool :=
  thenDo (regionProjectionList order pred project) fun rs => done (rs.length == 1)

/-- Unique-answer extractor derived from `regionProjectionList`. -/
def regionUniqueValue (order : Listing O) (pred : T → Bool) (project : T → List Result) :
    Query T O Q Local (Option Result) :=
  thenDo (regionProjectionList order pred project) fun rs =>
    done (match rs with | [r] => some r | _ => none)

/-- Region-absence test as the `fun _ => [()]` instance of `regionIsEmpty`. -/
def regionAbsent (order : Listing O) (pred : T → Bool) : Query T O Q Local Bool :=
  regionIsEmpty (Result := Unit) order pred (fun _ => [()])

variable (service : Meaning Local) (view : Access.Readout T O Q)

theorem regionIsEmpty_authorized_iff (order : Listing O) (pred : T → Bool)
    (project : T → List Result) (log : History (Access.Op T O Q Local)) (b : Bool) :
    Authorized (admits (Access.meaning service view))
      (regionIsEmpty order pred project) log b ↔
      log = projectionLog order pred view ∧ b = (projectedList order pred project view).isEmpty :=
  postprocess_authorized_iff service view order pred project List.isEmpty log b

theorem regionIsEmpty_returns_true_iff (order : Listing O) (pred : T → Bool)
    (project : T → List Result) :
    Adaptive.Returns (Access.meaning service view) (regionIsEmpty order pred project) true ↔
      ∀ o ∈ view.region pred, ∀ t, view.slot o = some t → project t = [] := by
  constructor
  · rintro ⟨log, h⟩
    have hb := ((regionIsEmpty_authorized_iff service view order pred project log true).mp h).2
    have hnil : projectedList order pred project view = [] := by
      cases hl : projectedList order pred project view with
      | nil => rfl
      | cons _ _ => simp [hl] at hb
    exact (projectedList_eq_nil_iff order pred project view).mp hnil
  · intro h
    have hnil := (projectedList_eq_nil_iff order pred project view).mpr h
    refine ⟨projectionLog order pred view,
      (regionIsEmpty_authorized_iff service view order pred project _ true).mpr ⟨rfl, ?_⟩⟩
    simp [hnil]

theorem regionCount_authorized_iff (order : Listing O) (pred : T → Bool)
    (project : T → List Result) (log : History (Access.Op T O Q Local)) (n : ℕ) :
    Authorized (admits (Access.meaning service view))
      (regionCount order pred project) log n ↔
      log = projectionLog order pred view ∧ n = (projectedBag order pred project view).card := by
  simpa [regionCount, projectedList_length_eq_card] using
    postprocess_authorized_iff service view order pred project List.length log n

theorem regionCount_returns_iff (order : Listing O) (pred : T → Bool)
    (project : T → List Result) (n : ℕ) :
    Adaptive.Returns (Access.meaning service view) (regionCount order pred project) n ↔
      n = ∑ o ∈ view.region pred,
            match view.slot o with
            | some t => (project t).length
            | none => 0 := by
  rw [← projectedBag_card_eq_sum order pred project view]
  constructor
  · rintro ⟨log, h⟩
    exact ((regionCount_authorized_iff service view order pred project log n).mp h).2
  · rintro rfl
    exact ⟨projectionLog order pred view,
      (regionCount_authorized_iff service view order pred project _ _).mpr ⟨rfl, rfl⟩⟩

theorem regionIsUnique_authorized_iff (order : Listing O) (pred : T → Bool)
    (project : T → List Result) (log : History (Access.Op T O Q Local)) (b : Bool) :
    Authorized (admits (Access.meaning service view))
      (regionIsUnique order pred project) log b ↔
      log = projectionLog order pred view ∧
      b = ((projectedBag order pred project view).card == 1) := by
  simpa [regionIsUnique, projectedList_length_eq_card] using
    postprocess_authorized_iff service view order pred project (fun rs => rs.length == 1) log b

theorem regionIsUnique_returns_true_iff (order : Listing O) (pred : T → Bool)
    (project : T → List Result) :
    Adaptive.Returns (Access.meaning service view) (regionIsUnique order pred project) true ↔
      ∃ o ∈ view.region pred,
        (∃ t r, view.slot o = some t ∧ project t = [r]) ∧
        ∀ o' ∈ view.region pred, o' ≠ o → ∀ t, view.slot o' = some t → project t = [] := by
  rw [← projectedBag_card_eq_one_iff order pred project view]
  constructor
  · rintro ⟨log, h⟩
    have hb := ((regionIsUnique_authorized_iff service view order pred project log true).mp h).2
    exact beq_iff_eq.mp hb.symm
  · intro hcard
    refine ⟨projectionLog order pred view,
      (regionIsUnique_authorized_iff service view order pred project _ true).mpr ⟨rfl, ?_⟩⟩
    simp [hcard]

theorem regionUniqueValue_authorized_iff (order : Listing O) (pred : T → Bool)
    (project : T → List Result) (log : History (Access.Op T O Q Local)) (out : Option Result) :
    Authorized (admits (Access.meaning service view))
      (regionUniqueValue order pred project) log out ↔
      log = projectionLog order pred view ∧
      out = (match projectedList order pred project view with | [r] => some r | _ => none) := by
  unfold regionUniqueValue
  exact postprocess_authorized_iff service view order pred project
    (fun rs => match rs with | [r] => some r | _ => none) log out

theorem regionUniqueValue_returns_some_iff (order : Listing O) (pred : T → Bool)
    (project : T → List Result) (r : Result) :
    Adaptive.Returns (Access.meaning service view) (regionUniqueValue order pred project) (some r) ↔
      projectedBag order pred project view = {r} := by
  rw [← projectedList_eq_singleton_iff order pred project view r]
  constructor
  · rintro ⟨log, h⟩
    have hout := ((regionUniqueValue_authorized_iff service view order pred project log (some r)).mp h).2
    cases hl : projectedList order pred project view with
    | nil => simp [hl] at hout
    | cons a tail =>
        cases tail with
        | nil =>
            simp only [hl, Option.some.injEq] at hout
            rw [hout]
        | cons b rest => simp [hl] at hout
  · intro hl
    refine ⟨projectionLog order pred view,
      (regionUniqueValue_authorized_iff service view order pred project _ (some r)).mpr ⟨rfl, ?_⟩⟩
    simp [hl]

/-- When `view.region pred = ∅`, the transcript contains only the single `region pred` probe
(zero slot probes) and `regionAbsent` returns `true`. -/
theorem regionAbsent_of_region_empty (order : Listing O) (pred : T → Bool)
    (hempty : view.region pred = ∅) :
    projectionLog (Local := Local) order pred view = [entry .region pred ∅] ∧
    Authorized (admits (Access.meaning service view))
      (regionAbsent order pred) [entry .region pred ∅] true := by
  have hord : order.elements (view.region pred) = [] := by
    have hval := listing_coe_eq_val order (view.region pred)
    rw [hempty] at hval
    cases h : order.elements (view.region pred) with
    | nil => rfl
    | cons a _ =>
        rw [hempty] at h
        rw [h] at hval
        simp at hval
  have hlog : projectionLog (Local := Local) order pred view = [entry .region pred ∅] := by
    unfold projectionLog slotLog
    rw [hord, hempty]
    rfl
  refine ⟨hlog, ?_⟩
  rw [← hlog]
  refine (regionIsEmpty_authorized_iff service view order pred (fun _ => [()]) _ true).mpr
    ⟨rfl, ?_⟩
  simp [projectedList, hord]

/- On an actual snapshot `Access.atCut s`, every ID in `region pred` is live, so `regionAbsent`
returns `true` if and only if `region pred = ∅`, and `regionCollect` with `fun t => [t]` collects
the exact multiset of matching payloads with multiplicity. -/
section AtCut

variable {Obj : Type uObj} {Tm : Obj → Type} (s : Snapshot Tm O Q)

theorem projectedBag_atCut_eq_bind (order : Listing O) (pred : Tm s.frame → Bool)
    (project : Tm s.frame → List Result) :
    projectedBag order pred project (Access.atCut s) =
      ((Access.atCut s).region pred).val.bind (fun o => (project (s.label o) : Multiset Result)) := by
  rw [projectedBag_eq_sum]
  refine Multiset.bind_congr ?_
  intro o ho
  have hlive : o ∈ s.present := (Finset.mem_filter.mp ho).1
  simp [Access.atCut, hlive]

theorem regionAbsent_atCut_iff (service : Meaning Local) (order : Listing O)
    (pred : Tm s.frame → Bool) :
    Adaptive.Returns (Access.meaning service (Access.atCut s)) (regionAbsent order pred) true ↔
      (Access.atCut s).region pred = ∅ := by
  rw [regionAbsent, regionIsEmpty_returns_true_iff]
  constructor
  · intro h
    ext o
    simp only [Finset.notMem_empty, iff_false]
    intro ho
    have hlive : o ∈ s.present := (Finset.mem_filter.mp ho).1
    have hnil := h o ho (s.label o) (by simp [Access.atCut, hlive])
    exact List.cons_ne_nil _ _ hnil
  · intro hempty o ho
    rw [hempty] at ho
    exact (Finset.notMem_empty o ho).elim

theorem regionCollect_payloads_atCut (order : Listing O) (pred : Tm s.frame → Bool) :
    projectedBag order pred (fun t => [t]) (Access.atCut s) =
      ((Access.atCut s).region pred).val.map s.label := by
  rw [projectedBag_atCut_eq_bind]
  induction ((Access.atCut s).region pred).val using Multiset.induction_on with
  | empty => simp
  | cons a rest _ => simp

end AtCut

end DerivedQueries

/-! ## 4. Binder-scoped syntax and no-local-names-escape theorems -/

section NoLocalEscape

/-- Higher-order syntax with native named binders (`bind`), intrinsic well-scoped bound
variables (`bvar : Fin n`), curried application (`app`), constants (`const`), and free
variables (`fvar : V`). Keeping `V : Type` uniform places `ScopeExpr Sym B V n` in `Type 0`
while retaining capture-avoiding substitution under arbitrary binder nesting. -/
inductive ScopeExpr (Sym B V : Type) : ℕ → Type
  | bvar {n : ℕ} (i : Fin n) : ScopeExpr Sym B V n
  | fvar {n : ℕ} (v : V) : ScopeExpr Sym B V n
  | const {n : ℕ} (c : Sym) : ScopeExpr Sym B V n
  | app {n : ℕ} (fn arg : ScopeExpr Sym B V n) : ScopeExpr Sym B V n
  | bind {n : ℕ} (b : B) (body : ScopeExpr Sym B V (n + 1)) : ScopeExpr Sym B V n
  deriving DecidableEq, Repr

section ScopeOps

variable {Sym B : Type}

/-- Lift a bound-variable renaming under one binder. -/
def liftFin {m n : ℕ} (ρ : Fin m → Fin n) : Fin (m + 1) → Fin (n + 1) :=
  Fin.cases 0 (fun i => (ρ i).succ)

/-- Functorial renaming of bound variables preserving binder names and free variables. -/
def ScopeExpr.mapBVar {V : Type} {m n : ℕ} (ρ : Fin m → Fin n) :
    ScopeExpr Sym B V m → ScopeExpr Sym B V n
  | .bvar i => .bvar (ρ i)
  | .fvar v => .fvar v
  | .const c => .const c
  | .app fn arg => .app (fn.mapBVar ρ) (arg.mapBVar ρ)
  | .bind b body => .bind b (body.mapBVar (liftFin ρ))

/-- Functorial renaming of free variables preserving binder names and bound variables. -/
def ScopeExpr.mapVar {V W : Type} {n : ℕ} (f : V → W) :
    ScopeExpr Sym B V n → ScopeExpr Sym B W n
  | .bvar i => .bvar i
  | .fvar v => .fvar (f v)
  | .const c => .const c
  | .app fn arg => .app (fn.mapVar f) (arg.mapVar f)
  | .bind b body => .bind b (body.mapVar f)

/-- Capture-avoiding simultaneous substitution of free variables by binder-closed expressions,
preserving all binder names. -/
def ScopeExpr.subst {V W : Type} {n : ℕ} (σ : V → ScopeExpr Sym B W 0) :
    ScopeExpr Sym B V n → ScopeExpr Sym B W n
  | .bvar i => .bvar i
  | .fvar v => (σ v).mapBVar Fin.elim0
  | .const c => .const c
  | .app fn arg => .app (fn.subst σ) (arg.subst σ)
  | .bind b body => .bind b (body.subst σ)

/-- Whether an expression mentions any free variable satisfying `P` (including inside binder
bodies). Bound variables never satisfy `MentionsVar`. -/
def ScopeExpr.MentionsVar {V : Type} {n : ℕ} (P : V → Prop) : ScopeExpr Sym B V n → Prop
  | .bvar _ => False
  | .fvar v => P v
  | .const _ => False
  | .app fn arg => fn.MentionsVar P ∨ arg.MentionsVar P
  | .bind _ body => body.MentionsVar P

/-- Computable partial traversal over free variables, used to discharge an expression from an
extended local scope back into an outer scope. -/
def ScopeExpr.traverseOption {V W : Type} {n : ℕ} (f : V → Option W) :
    ScopeExpr Sym B V n → Option (ScopeExpr Sym B W n)
  | .bvar i => some (.bvar i)
  | .fvar v => (f v).map .fvar
  | .const c => some (.const c)
  | .app fn arg =>
      match fn.traverseOption f, arg.traverseOption f with
      | some fn', some arg' => some (.app fn' arg')
      | _, _ => none
  | .bind b body => (body.traverseOption f).map (.bind b)

theorem ScopeExpr.mentionsVar_mapBVar {V : Type} {m n : ℕ} (ρ : Fin m → Fin n)
    (P : V → Prop) (e : ScopeExpr Sym B V m) :
    (e.mapBVar ρ).MentionsVar P ↔ e.MentionsVar P := by
  induction e generalizing n with
  | bvar _ => exact Iff.rfl
  | fvar _ => exact Iff.rfl
  | const _ => exact Iff.rfl
  | app fn arg ih₁ ih₂ => exact or_congr (ih₁ ρ) (ih₂ ρ)
  | bind b body ih => exact ih (liftFin ρ)

theorem ScopeExpr.mentionsVar_mapVar {V W : Type} {n : ℕ} (f : V → W) (P : W → Prop)
    (e : ScopeExpr Sym B V n) :
    (e.mapVar f).MentionsVar P ↔ e.MentionsVar (fun v => P (f v)) := by
  induction e with
  | bvar _ => exact Iff.rfl
  | fvar _ => exact Iff.rfl
  | const _ => exact Iff.rfl
  | app fn arg ih₁ ih₂ => exact or_congr ih₁ ih₂
  | bind b body ih => exact ih

theorem ScopeExpr.mentionsVar_subst {V W : Type} {n : ℕ} (σ : V → ScopeExpr Sym B W 0)
    (P : W → Prop) (e : ScopeExpr Sym B V n) :
    (e.subst σ).MentionsVar P ↔ e.MentionsVar (fun v => (σ v).MentionsVar P) := by
  induction e with
  | bvar _ => exact Iff.rfl
  | fvar v => exact mentionsVar_mapBVar Fin.elim0 P (σ v)
  | const _ => exact Iff.rfl
  | app fn arg ih₁ ih₂ => exact or_congr ih₁ ih₂
  | bind b body ih => exact ih

theorem ScopeExpr.mentionsVar_iff_exists {V : Type} {n : ℕ} (P : V → Prop)
    (e : ScopeExpr Sym B V n) :
    e.MentionsVar P ↔ ∃ v, e.MentionsVar (· = v) ∧ P v := by
  induction e with
  | bvar _ => simp [MentionsVar]
  | fvar v =>
      constructor
      · intro h; exact ⟨v, rfl, h⟩
      · rintro ⟨w, rfl, h⟩; exact h
  | const _ => simp [MentionsVar]
  | app fn arg ih₁ ih₂ =>
      simp only [MentionsVar, ih₁, ih₂]
      constructor
      · rintro (⟨v, hv, hp⟩ | ⟨v, hv, hp⟩)
        · exact ⟨v, Or.inl hv, hp⟩
        · exact ⟨v, Or.inr hv, hp⟩
      · rintro ⟨v, hv | hv, hp⟩
        · exact Or.inl ⟨v, hv, hp⟩
        · exact Or.inr ⟨v, hv, hp⟩
  | bind _ body ih => exact ih

private theorem ScopeExpr.traverseOption_eq_some_iff {V W : Type} {n : ℕ}
    (f : V → Option W) (g : W → V)
    (hsec : ∀ w, f (g w) = some w) (hret : ∀ v w, f v = some w → g w = v)
    (e : ScopeExpr Sym B V n) (e₀ : ScopeExpr Sym B W n) :
    e.traverseOption f = some e₀ ↔ e₀.mapVar g = e := by
  induction e with
  | bvar i =>
      cases e₀ <;> simp [traverseOption, mapVar, eq_comm]
  | fvar v =>
      cases e₀ with
      | fvar w =>
          simp only [traverseOption, mapVar, Option.map_eq_some_iff, fvar.injEq]
          constructor
          · rintro ⟨w', hf, rfl⟩; exact hret v w' hf
          · rintro rfl; exact ⟨w, hsec w, rfl⟩
      | bvar _ => simp [traverseOption, mapVar]
      | const _ => simp [traverseOption, mapVar]
      | app _ _ => simp [traverseOption, mapVar]
      | bind _ _ => simp [traverseOption, mapVar]
  | const c =>
      cases e₀ <;> simp [traverseOption, mapVar, eq_comm]
  | app fn arg ih₁ ih₂ =>
      cases e₀ with
      | app fn₀ arg₀ =>
          simp only [traverseOption, mapVar, app.injEq]
          constructor
          · intro h
            cases h₁ : fn.traverseOption f with
            | none => simp [h₁] at h
            | some fn' =>
                cases h₂ : arg.traverseOption f with
                | none => simp [h₁, h₂] at h
                | some arg' =>
                    simp only [h₁, h₂, Option.some.injEq, app.injEq] at h
                    obtain ⟨rfl, rfl⟩ := h
                    exact ⟨(ih₁ fn').mp h₁, (ih₂ arg').mp h₂⟩
          · rintro ⟨h₁, h₂⟩
            rw [(ih₁ fn₀).mpr h₁, (ih₂ arg₀).mpr h₂]
      | bvar _ =>
          simp only [traverseOption, mapVar, reduceCtorEq, iff_false]
          cases fn.traverseOption f <;> cases arg.traverseOption f <;> simp
      | fvar _ =>
          simp only [traverseOption, mapVar, reduceCtorEq, iff_false]
          cases fn.traverseOption f <;> cases arg.traverseOption f <;> simp
      | const _ =>
          simp only [traverseOption, mapVar, reduceCtorEq, iff_false]
          cases fn.traverseOption f <;> cases arg.traverseOption f <;> simp
      | bind _ _ =>
          simp only [traverseOption, mapVar, reduceCtorEq, iff_false]
          cases fn.traverseOption f <;> cases arg.traverseOption f <;> simp
  | bind b body ih =>
      cases e₀ with
      | bind b₀ body₀ =>
          simp only [traverseOption, mapVar, Option.map_eq_some_iff, bind.injEq]
          constructor
          · rintro ⟨body', hbody, rfl, rfl⟩
            exact ⟨rfl, (ih body').mp hbody⟩
          · rintro ⟨rfl, hbody⟩
            exact ⟨body₀, (ih body₀).mpr hbody, rfl, rfl⟩
      | bvar _ => simp [traverseOption, mapVar]
      | fvar _ => simp [traverseOption, mapVar]
      | const _ => simp [traverseOption, mapVar]
      | app _ _ => simp [traverseOption, mapVar]

private theorem ScopeExpr.traverseOption_isSome_iff {V W : Type} {n : ℕ}
    (f : V → Option W) (e : ScopeExpr Sym B V n) :
    (e.traverseOption f).isSome ↔ ¬ e.MentionsVar (fun v => f v = none) := by
  induction e with
  | bvar _ => simp [traverseOption, MentionsVar]
  | fvar v => cases h : f v <;> simp [traverseOption, MentionsVar, h]
  | const _ => simp [traverseOption, MentionsVar]
  | app fn arg ih₁ ih₂ =>
      simp only [traverseOption, MentionsVar, not_or]
      rw [← ih₁, ← ih₂]
      cases fn.traverseOption f <;> cases arg.traverseOption f <;> simp
  | bind b body ih =>
      simp only [traverseOption, MentionsVar, Option.isSome_map]
      exact ih

/-- Embedding an outer-frame expression into the extended scope `Outer ⊕ LocalName`. -/
def embedOuter {Outer LocalName : Type} {n : ℕ} :
    ScopeExpr Sym B Outer n → ScopeExpr Sym B (Outer ⊕ LocalName) n :=
  ScopeExpr.mapVar Sum.inl

/-- Computable discharger returning `some e₀` exactly when `e` uses no local unknowns. -/
def dischargeOuter {Outer LocalName : Type} {n : ℕ} :
    ScopeExpr Sym B (Outer ⊕ LocalName) n → Option (ScopeExpr Sym B Outer n) :=
  ScopeExpr.traverseOption (Sum.elim some (fun _ => none))

/-- Local variable `x` occurs free in `e`. -/
def UsesLocal {Outer LocalName : Type} {n : ℕ} (x : LocalName)
    (e : ScopeExpr Sym B (Outer ⊕ LocalName) n) : Prop :=
  e.MentionsVar (· = Sum.inr x)

/-- `e` mentions no free local unknowns anywhere (including inside binder bodies). -/
def NoLocalNames {Outer LocalName : Type} {n : ℕ}
    (e : ScopeExpr Sym B (Outer ⊕ LocalName) n) : Prop :=
  ∀ x : LocalName, ¬ UsesLocal x e

theorem noLocalNames_fvar_outer {Outer LocalName : Type} {n : ℕ} (y : Outer) :
    NoLocalNames (Sym := Sym) (B := B) (LocalName := LocalName) (n := n) (.fvar (.inl y)) := by
  intro x h
  exact Sum.inl_ne_inr h

theorem noLocalNames_embedOuter {Outer LocalName : Type} {n : ℕ}
    (e₀ : ScopeExpr Sym B Outer n) :
    NoLocalNames (LocalName := LocalName) (embedOuter e₀) := by
  intro x h
  have h' := (ScopeExpr.mentionsVar_mapVar Sum.inl (· = Sum.inr x) e₀).mp h
  obtain ⟨y, _, hy⟩ := (ScopeExpr.mentionsVar_iff_exists _ e₀).mp h'
  exact Sum.inl_ne_inr hy

theorem dischargeOuter_eq_some_iff {Outer LocalName : Type} {n : ℕ}
    (e : ScopeExpr Sym B (Outer ⊕ LocalName) n) (e₀ : ScopeExpr Sym B Outer n) :
    dischargeOuter e = some e₀ ↔ embedOuter e₀ = e :=
  ScopeExpr.traverseOption_eq_some_iff
    (Sum.elim some (fun _ => none)) Sum.inl
    (fun _ => rfl)
    (fun v w hv => by cases v <;> simp_all)
    e e₀

/-- Exact constructive equivalence: an expression mentions no local unknowns if and only if
it is the outer-frame embedding of a pure `ScopeExpr Sym B Outer n`. -/
theorem noLocalNames_iff_exists_outer {Outer LocalName : Type} {n : ℕ}
    (e : ScopeExpr Sym B (Outer ⊕ LocalName) n) :
    NoLocalNames e ↔ ∃ e₀ : ScopeExpr Sym B Outer n, embedOuter e₀ = e := by
  constructor
  · intro hno
    have hnone : ¬ e.MentionsVar (fun v => Sum.elim some (fun _ => none) v = (none : Option Outer)) := by
      intro hmem
      obtain ⟨v, hv, hfv⟩ := (ScopeExpr.mentionsVar_iff_exists _ e).mp hmem
      cases v with
      | inl y => simp at hfv
      | inr x => exact hno x hv
    have hisSome : (dischargeOuter e).isSome :=
      (ScopeExpr.traverseOption_isSome_iff _ e).mpr hnone
    obtain ⟨e₀, he₀⟩ := Option.isSome_iff_exists.mp hisSome
    exact ⟨e₀, (dischargeOuter_eq_some_iff e e₀).mp he₀⟩
  · rintro ⟨e₀, rfl⟩
    exact noLocalNames_embedOuter e₀

/-- General substitution non-escape lemma: if every free variable mentioned by `e` is mapped
by `σ` to an expression with no local names, then `e.subst σ` has no local names. -/
theorem noLocalNames_subst {Outer LocalName : Type} {n : ℕ}
    (σ : Outer ⊕ LocalName → ScopeExpr Sym B (Outer ⊕ LocalName) 0)
    (e : ScopeExpr Sym B (Outer ⊕ LocalName) n)
    (hσ : ∀ v, e.MentionsVar (· = v) → NoLocalNames (σ v)) :
    NoLocalNames (e.subst σ) := by
  intro x huse
  have hmem := (ScopeExpr.mentionsVar_subst σ (· = Sum.inr x) e).mp huse
  obtain ⟨v, hv, hxv⟩ := (ScopeExpr.mentionsVar_iff_exists _ e).mp hmem
  exact hσ v hv x hxv

/-- Lift a local-unknown substitution to `Outer ⊕ LocalName`, leaving outer variables intact. -/
def extendOuter {Outer LocalName : Type}
    (θ : LocalName → ScopeExpr Sym B (Outer ⊕ LocalName) 0) :
    Outer ⊕ LocalName → ScopeExpr Sym B (Outer ⊕ LocalName) 0
  | .inl y => .fvar (.inl y)
  | .inr x => θ x

/-- A local pattern query with explicit bound local unknowns `boundVars`, an output template
`outExpr` whose free local unknowns all lie in `boundVars`, and a multi-solution matcher
`localMatch` that binds every local unknown in `boundVars` to outer-frame expressions. -/
structure ScopedPatternQuery (Sym B Outer LocalName : Type) where
  boundVars : List LocalName
  outExpr : ScopeExpr Sym B (Outer ⊕ LocalName) 0
  localMatch : ScopeExpr Sym B Outer 0 → List (LocalName → ScopeExpr Sym B (Outer ⊕ LocalName) 0)
  outExpr_scoped : ∀ x, UsesLocal x outExpr → x ∈ boundVars
  match_outer : ∀ t θ, θ ∈ localMatch t → ∀ x ∈ boundVars, NoLocalNames (θ x)

/-- Apply each local solution returned by `q.localMatch t` to the projection template `q.outExpr`. -/
def ScopedPatternQuery.project {Outer LocalName : Type}
    (q : ScopedPatternQuery Sym B Outer LocalName) (t : ScopeExpr Sym B Outer 0) :
    List (ScopeExpr Sym B (Outer ⊕ LocalName) 0) :=
  (q.localMatch t).map fun θ => q.outExpr.subst (extendOuter θ)

theorem ScopedPatternQuery.project_noLocalNames {Outer LocalName : Type}
    (q : ScopedPatternQuery Sym B Outer LocalName) (t : ScopeExpr Sym B Outer 0)
    {r : ScopeExpr Sym B (Outer ⊕ LocalName) 0} (hr : r ∈ q.project t) :
    NoLocalNames r := by
  obtain ⟨θ, hθ, rfl⟩ := List.mem_map.mp hr
  refine noLocalNames_subst (extendOuter θ) q.outExpr ?_
  intro v hv
  cases v with
  | inl y => exact noLocalNames_fvar_outer y
  | inr x => exact q.match_outer t θ hθ x (q.outExpr_scoped x hv)

/-- **No local names escape**: every answer in the authorized ordered list and projected bag
of `regionProjection order pred q.project` mentions no free local unknowns. -/
theorem no_local_names_escape {O Q Outer LocalName : Type}
    {LocalOp : Type → Type → Type uOp} [DecidableEq O]
    (service : Meaning LocalOp)
    (view : Access.Readout (ScopeExpr Sym B Outer 0) O Q)
    (order : Listing O) (pred : ScopeExpr Sym B Outer 0 → Bool)
    (q : ScopedPatternQuery Sym B Outer LocalName)
    {log : History (Access.Op (ScopeExpr Sym B Outer 0) O Q LocalOp)}
    {out : List (ScopeExpr Sym B (Outer ⊕ LocalName) 0) ×
           Multiset (ScopeExpr Sym B (Outer ⊕ LocalName) 0)}
    (h : Authorized (admits (Access.meaning service view))
      (regionProjection order pred q.project) log out) :
    (∀ r ∈ out.1, NoLocalNames r) ∧ (∀ r ∈ out.2, NoLocalNames r) := by
  have hout := ((regionProjection_authorized_iff service view order pred q.project log out).mp h).2
  rw [hout]
  constructor
  · intro r hr
    obtain ⟨o, _, t, _, hrt⟩ := (mem_projectedList_iff order pred q.project view r).mp hr
    exact q.project_noLocalNames t hrt
  · intro r hr
    obtain ⟨o, _, t, _, hrt⟩ := (mem_projectedBag_iff order pred q.project view r).mp hr
    exact q.project_noLocalNames t hrt

/-- **Outer-frame realization**: every answer authorized by `regionProjection order pred q.project`
genuinely discharges into a pure outer-frame expression `ScopeExpr Sym B Outer 0`. -/
theorem no_local_names_escape_outer {O Q Outer LocalName : Type}
    {LocalOp : Type → Type → Type uOp} [DecidableEq O]
    (service : Meaning LocalOp)
    (view : Access.Readout (ScopeExpr Sym B Outer 0) O Q)
    (order : Listing O) (pred : ScopeExpr Sym B Outer 0 → Bool)
    (q : ScopedPatternQuery Sym B Outer LocalName)
    {log : History (Access.Op (ScopeExpr Sym B Outer 0) O Q LocalOp)}
    {out : List (ScopeExpr Sym B (Outer ⊕ LocalName) 0) ×
           Multiset (ScopeExpr Sym B (Outer ⊕ LocalName) 0)}
    (h : Authorized (admits (Access.meaning service view))
      (regionProjection order pred q.project) log out) :
    (∀ r ∈ out.1, ∃ r₀ : ScopeExpr Sym B Outer 0, embedOuter r₀ = r) ∧
    (∀ r ∈ out.2, ∃ r₀ : ScopeExpr Sym B Outer 0, embedOuter r₀ = r) := by
  obtain ⟨h₁, h₂⟩ := no_local_names_escape service view order pred q h
  exact ⟨fun r hr => (noLocalNames_iff_exists_outer r).mp (h₁ r hr),
    fun r hr => (noLocalNames_iff_exists_outer r).mp (h₂ r hr)⟩

end ScopeOps

section AbstractFrameEscape

open Interface (Frames)

section FrameTheorems

variable {Obj : Type uObj} {Tm : Obj → Type} {Hom : Obj → Obj → Type}
  {O Q : Type} {LocalOp : Type → Type → Type uOp} [DecidableEq O]

/-- A term in a locally extended frame `localFrame` is closed in `outer` along weakening `w`
when it lies in the image of `X.act w`. -/
def ClosedInOuter (X : Frames Tm Hom) {outer localFrame : Obj} (w : Hom outer localFrame)
    (r : Tm localFrame) : Prop :=
  ∃ r₀ : Tm outer, X.act w r₀ = r

/-- Project a local-frame template `outExpr : Tm localFrame` into `outer` using each
discharging morphism `σ₀ : Hom localFrame outer` produced by `localSubst`. -/
def frameProjectOuter (X : Frames Tm Hom) {outer localFrame : Obj}
    (outExpr : Tm localFrame) (localSubst : Tm outer → List (Hom localFrame outer))
    (t : Tm outer) : List (Tm outer) :=
  (localSubst t).map fun σ₀ => X.act σ₀ outExpr

/-- Project a local-frame template `outExpr : Tm localFrame` back into `localFrame` along
each composed morphism `X.comp w σ₀ : Hom localFrame localFrame`. -/
def frameProject (X : Frames Tm Hom) {outer localFrame : Obj}
    (w : Hom outer localFrame) (outExpr : Tm localFrame)
    (localSubst : Tm outer → List (Hom localFrame outer)) (t : Tm outer) :
    List (Tm localFrame) :=
  (localSubst t).map fun σ₀ => X.act (X.comp w σ₀) outExpr

omit [DecidableEq O] in
/-- Every term emitted by `frameProject` factors through `X.act w` by functoriality
`X.act_comp`, with no external closedness assumption. -/
theorem frameProject_eq_map_act (X : Frames Tm Hom) {outer localFrame : Obj}
    (w : Hom outer localFrame) (outExpr : Tm localFrame)
    (localSubst : Tm outer → List (Hom localFrame outer)) (t : Tm outer) :
    frameProject X w outExpr localSubst t =
      (frameProjectOuter X outExpr localSubst t).map (X.act w) := by
  unfold frameProject frameProjectOuter
  rw [List.map_map]
  refine List.map_congr_left ?_
  intro σ₀ _
  exact X.act_comp w σ₀ outExpr

omit [DecidableEq O] in
theorem frameProject_closed (X : Frames Tm Hom) {outer localFrame : Obj}
    (w : Hom outer localFrame) (outExpr : Tm localFrame)
    (localSubst : Tm outer → List (Hom localFrame outer)) (t : Tm outer)
    {r : Tm localFrame} (hr : r ∈ frameProject X w outExpr localSubst t) :
    ClosedInOuter X w r := by
  obtain ⟨σ₀, _, rfl⟩ := List.mem_map.mp hr
  exact ⟨X.act σ₀ outExpr, (X.act_comp w σ₀ outExpr).symm⟩

/-- Abstract frame-level non-escape: for any local-frame template `outExpr : Tm localFrame`
and per-occurrence matcher `localSubst : Tm outer → List (Hom localFrame outer)`, every
authorized answer of `regionProjection order pred (frameProject X w outExpr localSubst)`
satisfies `ClosedInOuter X w` directly via `X.act_comp`, and the ordered output is the
image along `X.act w` of the pure outer-frame projection `frameProjectOuter`. -/
theorem frame_projection_no_escape (X : Frames Tm Hom) {outer localFrame : Obj}
    (w : Hom outer localFrame) (service : Meaning LocalOp)
    (view : Access.Readout (Tm outer) O Q)
    (order : Listing O) (pred : Tm outer → Bool)
    (outExpr : Tm localFrame)
    (localSubst : Tm outer → List (Hom localFrame outer))
    {log : History (Access.Op (Tm outer) O Q LocalOp)}
    {out : List (Tm localFrame) × Multiset (Tm localFrame)}
    (h : Authorized (admits (Access.meaning service view))
      (regionProjection order pred (frameProject X w outExpr localSubst)) log out) :
    (∀ r ∈ out.1, ClosedInOuter X w r) ∧
    (∀ r ∈ out.2, ClosedInOuter X w r) ∧
    out.1 = (projectedList order pred (frameProjectOuter X outExpr localSubst) view).map (X.act w) := by
  have hout := ((regionProjection_authorized_iff service view order pred
    (frameProject X w outExpr localSubst) log out).mp h).2
  rw [hout]
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨o, _, t, _, hrt⟩ :=
      (mem_projectedList_iff order pred (frameProject X w outExpr localSubst) view r).mp hr
    exact frameProject_closed X w outExpr localSubst t hrt
  · intro r hr
    obtain ⟨o, _, t, _, hrt⟩ :=
      (mem_projectedBag_iff order pred (frameProject X w outExpr localSubst) view r).mp hr
    exact frameProject_closed X w outExpr localSubst t hrt
  · unfold projectedList
    rw [List.map_flatMap]
    refine List.flatMap_congr ?_
    intro o _
    cases hs : view.slot o with
    | none => simp [rowResults, hs]
    | some t =>
        simp only [rowResults, hs]
        exact frameProject_eq_map_act X w outExpr localSubst t

end FrameTheorems

section ScopeFramesInstance

variable {Sym B : Type}

private theorem liftFin_comp {k m n : ℕ} (ρ₂ : Fin m → Fin n) (ρ₁ : Fin k → Fin m) :
    liftFin ρ₂ ∘ liftFin ρ₁ = liftFin (ρ₂ ∘ ρ₁) := by
  funext i
  refine Fin.cases rfl (fun j => rfl) i

private theorem ScopeExpr.mapBVar_comp {V : Type} {k m n : ℕ}
    (ρ₂ : Fin m → Fin n) (ρ₁ : Fin k → Fin m) (e : ScopeExpr Sym B V k) :
    (e.mapBVar ρ₁).mapBVar ρ₂ = e.mapBVar (ρ₂ ∘ ρ₁) := by
  induction e generalizing m n with
  | bvar _ => rfl
  | fvar _ => rfl
  | const _ => rfl
  | app fn arg ih₁ ih₂ => exact congrArg₂ ScopeExpr.app (ih₁ ρ₂ ρ₁) (ih₂ ρ₂ ρ₁)
  | bind b body ih =>
      simp only [mapBVar]
      rw [ih (liftFin ρ₂) (liftFin ρ₁), liftFin_comp]

theorem ScopeExpr.subst_fvar {V : Type} {n : ℕ} (e : ScopeExpr Sym B V n) :
    e.subst ScopeExpr.fvar = e := by
  induction e with
  | bvar _ => rfl
  | fvar _ => rfl
  | const _ => rfl
  | app fn arg ih₁ ih₂ => exact congrArg₂ ScopeExpr.app ih₁ ih₂
  | bind b body ih => exact congrArg (ScopeExpr.bind b) ih

private theorem ScopeExpr.subst_mapBVar {V W : Type} {m n : ℕ}
    (ρ : Fin m → Fin n) (τ : V → ScopeExpr Sym B W 0) (e : ScopeExpr Sym B V m) :
    (e.mapBVar ρ).subst τ = (e.subst τ).mapBVar ρ := by
  induction e generalizing n with
  | bvar _ => rfl
  | fvar v =>
      simp only [mapBVar, subst]
      rw [mapBVar_comp]
      have h0 : ρ ∘ Fin.elim0 = Fin.elim0 := by
        funext i; exact i.elim0
      rw [h0]
  | const _ => rfl
  | app fn arg ih₁ ih₂ => exact congrArg₂ ScopeExpr.app (ih₁ ρ) (ih₂ ρ)
  | bind b body ih => exact congrArg (ScopeExpr.bind b) (ih (liftFin ρ))

theorem ScopeExpr.subst_comp {U V W : Type} {n : ℕ}
    (τ : V → ScopeExpr Sym B W 0) (σ : U → ScopeExpr Sym B V 0) (e : ScopeExpr Sym B U n) :
    (e.subst σ).subst τ = e.subst (fun u => (σ u).subst τ) := by
  induction e with
  | bvar _ => rfl
  | fvar u => exact subst_mapBVar Fin.elim0 τ (σ u)
  | const _ => rfl
  | app fn arg ih₁ ih₂ => exact congrArg₂ ScopeExpr.app ih₁ ih₂
  | bind b body ih => exact congrArg (ScopeExpr.bind b) ih

theorem ScopeExpr.subst_mapVar_fvar {V W : Type} {n : ℕ}
    (f : V → W) (e : ScopeExpr Sym B V n) :
    e.subst (fun v => .fvar (f v)) = e.mapVar f := by
  induction e with
  | bvar _ => rfl
  | fvar _ => rfl
  | const _ => rfl
  | app fn arg ih₁ ih₂ => exact congrArg₂ ScopeExpr.app ih₁ ih₂
  | bind b body ih => exact congrArg (ScopeExpr.bind b) ih

/-- Concrete higher-order `Interface.Frames` instance for `ScopeExpr`: objects are free-variable
types `V : Type`, terms are binder-closed expressions `ScopeExpr Sym B V 0`, and morphisms
`V ⟶ W` are simultaneous capture-avoiding substitutions `V → ScopeExpr Sym B W 0`. -/
def scopeFrames (Sym B : Type) :
    Frames (fun V : Type => ScopeExpr Sym B V 0) (fun V W : Type => V → ScopeExpr Sym B W 0) where
  E := Eq
  equivalence _ := eq_equivalence
  act σ e := e.subst σ
  id _ := ScopeExpr.fvar
  comp τ σ := fun v => (σ v).subst τ
  act_id e := ScopeExpr.subst_fvar e
  act_comp τ σ e := (ScopeExpr.subst_comp τ σ e).symm
  preserves := fun f _ _ h => congrArg (ScopeExpr.subst f) h

/-- Canonical frame weakening from outer variables `Outer` into `Outer ⊕ LocalName`. -/
def scopeWeaken {Outer LocalName : Type} :
    Outer → ScopeExpr Sym B (Outer ⊕ LocalName) 0 :=
  fun y => .fvar (.inl y)

theorem scopeFrames_act_weaken {Outer LocalName : Type} (e : ScopeExpr Sym B Outer 0) :
    (scopeFrames Sym B).act (scopeWeaken (Sym := Sym) (B := B) (LocalName := LocalName)) e =
      embedOuter e :=
  ScopeExpr.subst_mapVar_fvar Sum.inl e

/-- Unification of the abstract `Frames` and syntactic `ScopeExpr` non-escape predicates:
`ClosedInOuter` along `scopeWeaken` in `scopeFrames` is exact equivalence with `NoLocalNames`. -/
theorem closedInOuter_scopeFrames_iff {Outer LocalName : Type}
    (r : ScopeExpr Sym B (Outer ⊕ LocalName) 0) :
    ClosedInOuter (scopeFrames Sym B) (scopeWeaken (Sym := Sym) (B := B)) r ↔ NoLocalNames r := by
  rw [noLocalNames_iff_exists_outer]
  unfold ClosedInOuter
  exact exists_congr fun r₀ => by rw [scopeFrames_act_weaken]

end ScopeFramesInstance

end AbstractFrameEscape

end NoLocalEscape

/-! ## 5. Stability under body-independent changes via `Access.retained` -/

section Stability

variable {T O Q : Type} {Result : Type uRes} {Local : Type → Type → Type uOp}
  [DecidableEq O]

omit [DecidableEq O] in
theorem reads_slotLog (view : Access.Readout T O Q) (os : List O) :
    Access.reads (slotLog (Local := Local) view os) = os.map Access.Probe.slot := by
  induction os with
  | nil => rfl
  | cons o rest ih =>
      change Access.Probe.slot o :: Access.reads (slotLog (Local := Local) view rest) =
        Access.Probe.slot o :: rest.map Access.Probe.slot
      rw [ih]

/-- The probe footprint of `projectionLog` contains only `Probe.region pred` and
`Probe.slot o` for `o ∈ order.elements (view.region pred)` — never `knowledge` and never
any slot outside `view.region pred`. -/
theorem reads_projectionLog (order : Listing O) (pred : T → Bool)
    (view : Access.Readout T O Q) :
    Access.reads (projectionLog (Local := Local) order pred view) =
      Access.Probe.region pred :: (order.elements (view.region pred)).map Access.Probe.slot := by
  change Access.Probe.region pred ::
    Access.reads (slotLog (Local := Local) view (order.elements (view.region pred))) = _
  rw [reads_slotLog]

/-- Exact characterization of `Access.Stable` for `projectionLog`, independent of `order`. -/
theorem stable_projectionLog_iff (before after : Access.Readout T O Q)
    (order : Listing O) (pred : T → Bool) :
    Access.Stable before after (projectionLog (Local := Local) order pred before) ↔
      before.region pred = after.region pred ∧
      ∀ o ∈ before.region pred, before.slot o = after.slot o := by
  unfold Access.Stable
  rw [reads_projectionLog]
  constructor
  · intro h
    refine ⟨h (.region pred) List.mem_cons_self, ?_⟩
    intro o ho
    have hmem : o ∈ order.elements (before.region pred) := by
      rw [← List.mem_toFinset, order.faithful]
      exact ho
    exact h (.slot o) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨o, hmem, rfl⟩))
  · rintro ⟨hreg, hslots⟩ p hp
    rcases List.mem_cons.mp hp with rfl | htail
    · exact hreg
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp htail
      have hmem : o ∈ before.region pred := by
        rw [← order.faithful (before.region pred)]
        exact List.mem_toFinset.mpr ho
      exact hslots o hmem

/-- **Exact replay stability via `Access.retained`**: a prepared `regionProjection` remains
authorized at `after` with its exact log and `(projectedList, projectedBag)` output if and
only if `before.region pred = after.region pred` and every slot in `before.region pred` agrees. -/
theorem regionProjection_stable_iff (service : Meaning Local)
    (before after : Access.Readout T O Q) (order : Listing O) (pred : T → Bool)
    (project : T → List Result) :
    Authorized (admits (Access.meaning service after))
      (regionProjection order pred project)
      (projectionLog order pred before)
      (projectedList order pred project before, projectedBag order pred project before) ↔
      before.region pred = after.region pred ∧
      ∀ o ∈ before.region pred, before.slot o = after.slot o := by
  rw [Access.retained service before after _ _ _
    (regionProjection_authorized service before order pred project),
    stable_projectionLog_iff]

/-- The same exact replay stability holds for `regionProjectionList` directly via `Access.retained`. -/
theorem regionProjectionList_stable_iff (service : Meaning Local)
    (before after : Access.Readout T O Q) (order : Listing O) (pred : T → Bool)
    (project : T → List Result) :
    Authorized (admits (Access.meaning service after))
      (regionProjectionList order pred project)
      (projectionLog order pred before)
      (projectedList order pred project before) ↔
      before.region pred = after.region pred ∧
      ∀ o ∈ before.region pred, before.slot o = after.slot o := by
  have hbefore :=
    (regionProjectionList_authorized_iff service before order pred project _ _).mpr ⟨rfl, rfl⟩
  rw [Access.retained service before after _ _ _ hbefore, stable_projectionLog_iff]

/-- Any post-processed query derived from `regionProjectionList` (`isEmpty`, `count`,
`isUnique`, `uniqueValue`, `absent`) has the exact same replay stability condition. -/
theorem postprocess_stable_iff {B : Type uB} (service : Meaning Local)
    (before after : Access.Readout T O Q) (order : Listing O) (pred : T → Bool)
    (project : T → List Result) (f : List Result → B) :
    Authorized (admits (Access.meaning service after))
      (thenDo (regionProjectionList order pred project) fun rs => done (f rs))
      (projectionLog order pred before)
      (f (projectedList order pred project before)) ↔
      before.region pred = after.region pred ∧
      ∀ o ∈ before.region pred, before.slot o = after.slot o := by
  have hbefore :=
    (postprocess_authorized_iff service before order pred project f _ _).mpr ⟨rfl, rfl⟩
  rw [Access.retained service before after _ _ _ hbefore, stable_projectionLog_iff]

/-- **Body-independent / disjoint edit invariance**: any edit that preserves `region pred`
and the slots of `o ∈ before.region pred` (regardless of edits to disjoint slots `o' ∉ xs`,
other region predicates, or `knowledge`) keeps `regionProjection` authorized with the exact
same transcript, `projectedList`, and `projectedBag`. -/
theorem regionProjection_unaffected_by_disjoint_edit (service : Meaning Local)
    (before after : Access.Readout T O Q) (order : Listing O) (pred : T → Bool)
    (project : T → List Result)
    (hreg : before.region pred = after.region pred)
    (hslots : ∀ o ∈ before.region pred, before.slot o = after.slot o) :
    Authorized (admits (Access.meaning service after))
      (regionProjection order pred project)
      (projectionLog order pred before)
      (projectedList order pred project before, projectedBag order pred project before) ∧
    projectedList order pred project after = projectedList order pred project before ∧
    projectedBag order pred project after = projectedBag order pred project before := by
  have hauth := (regionProjection_stable_iff service before after order pred project).mpr
    ⟨hreg, hslots⟩
  have hpair := ((regionProjection_authorized_iff service after order pred project _ _).mp hauth).2
  exact ⟨hauth, (Prod.mk.inj hpair).1.symm, (Prod.mk.inj hpair).2.symm⟩

/-- Snapshot-level disjoint-edit corollary: changing knowledge, editing slots outside
`region pred`, or inserting/deleting non-matching occurrences leaves `regionProjection` at
`Access.atCut` authorized with identical ordered list and bag outputs. -/
theorem regionProjection_atCut_unaffected_by_disjoint_edit {Obj : Type uObj} {Tm : Obj → Type}
    (service : Meaning Local) (s : Snapshot Tm O Q)
    (facts' : Access.Store (Tm s.frame) Q) (present' : Finset O) (label' : O → Tm s.frame)
    (order : Listing O) (pred : Tm s.frame → Bool) (project : Tm s.frame → List Result)
    (hmem : ∀ o, (o ∈ s.present ∧ pred (s.label o) = true) ↔
      (o ∈ present' ∧ pred (label' o) = true))
    (hlab : ∀ o ∈ s.present, pred (s.label o) = true → s.label o = label' o) :
    let s' : Snapshot Tm O Q := ⟨s.frame, facts', present', label'⟩
    Authorized (admits (Access.meaning service (Access.atCut s')))
      (regionProjection order pred project)
      (projectionLog order pred (Access.atCut s))
      (projectedList order pred project (Access.atCut s),
        projectedBag order pred project (Access.atCut s)) ∧
    projectedList order pred project (Access.atCut s') =
      projectedList order pred project (Access.atCut s) ∧
    projectedBag order pred project (Access.atCut s') =
      projectedBag order pred project (Access.atCut s) := by
  intro s'
  refine regionProjection_unaffected_by_disjoint_edit service (Access.atCut s) (Access.atCut s')
    order pred project ?_ ?_
  · ext o
    simpa [Access.atCut, s'] using hmem o
  · intro o ho
    obtain ⟨hlive, hpred⟩ := Finset.mem_filter.mp ho
    have hlive' : o ∈ present' := ((hmem o).mp ⟨hlive, hpred⟩).1
    simp [Access.atCut, s', hlive, hlive', hlab o hlive hpred]

end Stability

/-! ## 6. Positive controls and explicit separating counterexamples -/

section Controls

/-- Reverse any `Bulk.Listing O` to obtain an opposite valid `Nodup` presentation. -/
def reverseListing {O : Type} [DecidableEq O] (order : Listing O) : Listing O where
  elements s := (order.elements s).reverse
  faithful s := by
    ext i
    simp [order.faithful]
  once s := List.nodup_reverse.mpr (order.once s)

/-- Concrete outer-frame answer alphabet for positive and separating controls. -/
inductive Answer
  | a
  | b
  deriving DecidableEq, Repr

/-- Empty local operation family for self-contained controls. -/
inductive NoLocal : Type → Type → Type 0

def noLocalMeaning : Meaning NoLocal := fun op => nomatch op

/-- Construct a concrete `Access.Readout ℕ ℕ PUnit` from a finite set of live IDs, a payload
map, and an equation store. -/
def finReadout (present : Finset ℕ) (lab : ℕ → ℕ)
    (facts : Access.Store ℕ PUnit := []) : Access.Readout ℕ ℕ PUnit where
  slot o := if o ∈ present then some (lab o) else none
  region p := present.filter fun o => p (lab o) = true
  knowledge := facts

/-- Helper: ascending `Bulk.sorted` on `{0, 1}` is `[0, 1]`. -/
private theorem sorted_pair_01 : Bulk.sorted.elements ({0, 1} : Finset ℕ) = [0, 1] := by
  have hnodup : (Bulk.sorted.elements ({0, 1} : Finset ℕ)).Nodup := Bulk.sorted.once _
  have hfin : (Bulk.sorted.elements ({0, 1} : Finset ℕ)).toFinset = {0, 1} := Bulk.sorted.faithful _
  have hpair : (Bulk.sorted.elements ({0, 1} : Finset ℕ)).Pairwise (· ≤ ·) :=
    Finset.pairwise_sort ({0, 1} : Finset ℕ) (· ≤ ·)
  have hlen : (Bulk.sorted.elements ({0, 1} : Finset ℕ)).length = 2 := by
    have := List.toFinset_card_of_nodup hnodup
    rw [hfin] at this
    simpa using this.symm
  cases h : Bulk.sorted.elements ({0, 1} : Finset ℕ) with
  | nil => simp [h] at hlen
  | cons x rest =>
      cases rest with
      | nil => simp [h] at hlen
      | cons y tail =>
          cases tail with
          | cons z _ => simp [h] at hlen
          | nil =>
              rw [h] at hnodup hfin hpair
              have hx : x ∈ ({0, 1} : Finset ℕ) := by rw [← hfin]; simp
              have hy : y ∈ ({0, 1} : Finset ℕ) := by rw [← hfin]; simp
              have hne : x ≠ y := fun hxy => (List.nodup_cons.mp hnodup).1 (by simp [hxy])
              have hle : x ≤ y := (List.pairwise_cons.mp hpair).1 y List.mem_cons_self
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
              rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
              · exact (hne rfl).elim
              · rfl
              · omega
              · exact (hne rfl).elim

private theorem reverse_sorted_pair_01 :
    (reverseListing Bulk.sorted).elements ({0, 1} : Finset ℕ) = [1, 0] := by
  simp [reverseListing, sorted_pair_01]

private theorem sorted_singleton (n : ℕ) : Bulk.sorted.elements ({n} : Finset ℕ) = [n] := by
  have hval := listing_coe_eq_val Bulk.sorted ({n} : Finset ℕ)
  exact Multiset.coe_eq_singleton.mp (by simpa using hval)

/-! ### Control 1 (Positive): Multiplicity preservation + multi-solution per occurrence -/

/-- Three matching occurrences `{0, 1, 2}` plus one ignored occurrence `3`:
* slot `0` has payload `1` → `[Answer.a]`
* slot `1` has payload `1` → `[Answer.a]` (distinct occurrence ID projecting identically to `0`)
* slot `2` has payload `2` → `[Answer.a, Answer.b]` (single occurrence producing two local solutions)
* slot `3` has payload `0` (outside `pred`) -/
def multiPred (n : ℕ) : Bool := decide (0 < n)

def multiProject : ℕ → List Answer
  | 1 => [.a]
  | 2 => [.a, .b]
  | _ => []

def multiLab : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | _ => 0

def multiView : Access.Readout ℕ ℕ PUnit :=
  finReadout {0, 1, 2, 3} multiLab

theorem multiView_region : multiView.region multiPred = {0, 1, 2} := by
  decide

/-- Positive control: two distinct occurrences projecting identically (`0` and `1` both give `a`)
plus one occurrence producing two solutions (`2` gives `[a, b]`) yields bag count `3` for `a`,
`1` for `b`, total count `4`, `empty = false`, `unique = false`, and an authorized execution. -/
theorem control_multiplicity_and_multi_solution (order : Listing ℕ) :
    (projectedBag order multiPred multiProject multiView).count .a = 3 ∧
    (projectedBag order multiPred multiProject multiView).count .b = 1 ∧
    (projectedBag order multiPred multiProject multiView).card = 4 ∧
    projectedBag order multiPred multiProject multiView ≠ 0 ∧
    (projectedBag order multiPred multiProject multiView).card ≠ 1 ∧
    Authorized (admits (Access.meaning noLocalMeaning multiView))
      (regionProjection order multiPred multiProject)
      (projectionLog order multiPred multiView)
      (projectedList order multiPred multiProject multiView,
        projectedBag order multiPred multiProject multiView) := by
  have hca : (projectedBag order multiPred multiProject multiView).count .a = 3 := by
    rw [count_projectedBag, multiView_region]
    decide
  have hcb : (projectedBag order multiPred multiProject multiView).count .b = 1 := by
    rw [count_projectedBag, multiView_region]
    decide
  have hcard : (projectedBag order multiPred multiProject multiView).card = 4 := by
    rw [projectedBag_card_eq_sum, multiView_region]
    decide
  refine ⟨hca, hcb, hcard, ?_, ?_,
    regionProjection_authorized noLocalMeaning multiView order multiPred multiProject⟩
  · intro h0
    rw [h0] at hcard
    simp at hcard
  · omega

/-- Uniqueness subtlety control: when occurrence `0` yields a singleton `[a]` and occurrence `2`
yields two solutions `[a, b]`, there is a unique occurrence yielding a singleton, yet total
count is `3 ≠ 1`, confirming the necessity of the `other yields []` / `length ≤ 1` side condition. -/
def pairMultiView : Access.Readout ℕ ℕ PUnit :=
  finReadout {0, 2} multiLab

theorem control_unique_requires_no_multi_solution (order : Listing ℕ) :
    (∃! o, o ∈ pairMultiView.region multiPred ∧
      ∃ t r, pairMultiView.slot o = some t ∧ multiProject t = [r]) ∧
    (projectedBag order multiPred multiProject pairMultiView).card = 3 ∧
    (projectedBag order multiPred multiProject pairMultiView).card ≠ 1 := by
  have hreg : pairMultiView.region multiPred = {0, 2} := by decide
  have hcard : (projectedBag order multiPred multiProject pairMultiView).card = 3 := by
    rw [projectedBag_card_eq_sum, hreg]
    decide
  refine ⟨⟨0, ?_, ?_⟩, hcard, by omega⟩
  · refine ⟨by rw [hreg]; simp, 1, .a, ?_, rfl⟩
    decide
  · rintro o ⟨ho, t, r, hs, hp⟩
    rw [hreg] at ho
    simp only [Finset.mem_insert, Finset.mem_singleton] at ho
    rcases ho with rfl | rfl
    · rfl
    · have hs2 : pairMultiView.slot 2 = some 2 := by decide
      rw [hs2] at hs
      cases Option.some.inj hs
      simp [multiProject] at hp

/-! ### Control 2 (Separating Case 1): Reordered IDs — bag invariant, ordered list distinct -/

def sepProject : ℕ → List Answer
  | 1 => [.a]
  | 2 => [.b]
  | _ => []

def sepBeforeLab : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | _ => 0

def sepBefore : Access.Readout ℕ ℕ PUnit :=
  finReadout {0, 1} sepBeforeLab

theorem sepBefore_region : sepBefore.region multiPred = {0, 1} := by
  decide

/-- Separating Case 1: two valid orderings `[0, 1]` (`Bulk.sorted`) and `[1, 0]`
(`reverseListing Bulk.sorted`) of `{0, 1}` yield the exact same `projectedBag`, while their
`projectedList` outputs are provably distinct (`[a, b] ≠ [b, a]`). -/
theorem control_reordered_ids_bag_eq_list_ne :
    projectedBag Bulk.sorted multiPred sepProject sepBefore =
      projectedBag (reverseListing Bulk.sorted) multiPred sepProject sepBefore ∧
    projectedList Bulk.sorted multiPred sepProject sepBefore = [.a, .b] ∧
    projectedList (reverseListing Bulk.sorted) multiPred sepProject sepBefore = [.b, .a] ∧
    projectedList Bulk.sorted multiPred sepProject sepBefore ≠
      projectedList (reverseListing Bulk.sorted) multiPred sepProject sepBefore := by
  have hbag := projectedBag_order_invariant Bulk.sorted (reverseListing Bulk.sorted)
    multiPred sepProject sepBefore
  have hl₁ : projectedList Bulk.sorted multiPred sepProject sepBefore = [.a, .b] := by
    unfold projectedList
    rw [sepBefore_region, sorted_pair_01]
    decide
  have hl₂ : projectedList (reverseListing Bulk.sorted) multiPred sepProject sepBefore = [.b, .a] := by
    unfold projectedList
    rw [sepBefore_region, reverse_sorted_pair_01]
    decide
  refine ⟨hbag, hl₁, hl₂, ?_⟩
  rw [hl₁, hl₂]
  decide

/-! ### Control 3 (Separating Case 2): Missing ID / region drift, slot drift, and disjoint edit -/

/-- `sepAfterDrop` drops occurrence `1` from the region. -/
def sepAfterDrop : Access.Readout ℕ ℕ PUnit :=
  finReadout {0} sepBeforeLab

theorem sepAfterDrop_region : sepAfterDrop.region multiPred = {0} := by
  decide

/-- Separating Case 2a (Missing ID / Region drift): dropping occurrence `1` violates
`Access.Stable`, invalidates authorization at `sepAfterDrop` by `Access.retained`, and changes
both `projectedList` and `projectedBag`. -/
theorem control_missing_id_invalidates_and_changes :
    ¬ Access.Stable sepBefore sepAfterDrop
        (projectionLog (Local := NoLocal) Bulk.sorted multiPred sepBefore) ∧
    ¬ Authorized (admits (Access.meaning noLocalMeaning sepAfterDrop))
        (regionProjection Bulk.sorted multiPred sepProject)
        (projectionLog Bulk.sorted multiPred sepBefore)
        (projectedList Bulk.sorted multiPred sepProject sepBefore,
          projectedBag Bulk.sorted multiPred sepProject sepBefore) ∧
    projectedList Bulk.sorted multiPred sepProject sepAfterDrop ≠
      projectedList Bulk.sorted multiPred sepProject sepBefore ∧
    projectedBag Bulk.sorted multiPred sepProject sepAfterDrop ≠
      projectedBag Bulk.sorted multiPred sepProject sepBefore := by
  have hreg_ne : sepBefore.region multiPred ≠ sepAfterDrop.region multiPred := by
    rw [sepBefore_region, sepAfterDrop_region]
    decide
  have hnot_stable :
      ¬ Access.Stable sepBefore sepAfterDrop
        (projectionLog (Local := NoLocal) Bulk.sorted multiPred sepBefore) := by
    rw [stable_projectionLog_iff]
    exact fun h => hreg_ne h.1
  have hnot_auth :
      ¬ Authorized (admits (Access.meaning noLocalMeaning sepAfterDrop))
        (regionProjection Bulk.sorted multiPred sepProject)
        (projectionLog Bulk.sorted multiPred sepBefore)
        (projectedList Bulk.sorted multiPred sepProject sepBefore,
          projectedBag Bulk.sorted multiPred sepProject sepBefore) := by
    rw [regionProjection_stable_iff]
    exact fun h => hreg_ne h.1
  have hl_before : projectedList Bulk.sorted multiPred sepProject sepBefore = [.a, .b] := by
    unfold projectedList
    rw [sepBefore_region, sorted_pair_01]
    decide
  have hl_after : projectedList Bulk.sorted multiPred sepProject sepAfterDrop = [.a] := by
    unfold projectedList
    rw [sepAfterDrop_region, sorted_singleton]
    decide
  refine ⟨hnot_stable, hnot_auth, ?_, ?_⟩
  · rw [hl_after, hl_before]
    decide
  · intro hbag
    have hcard := congrArg Multiset.card hbag
    simp only [projectedBag, hl_after, hl_before] at hcard
    simp at hcard

/-- `sepAfterSlotDrift` keeps the exact same region `{0, 1}`, but mutates slot `1`'s payload
from `2` to `1`. -/
def sepDriftLab : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | _ => 0

def sepAfterSlotDrift : Access.Readout ℕ ℕ PUnit :=
  finReadout {0, 1} sepDriftLab

theorem sepAfterSlotDrift_region : sepAfterSlotDrift.region multiPred = {0, 1} := by
  decide

/-- Separating Case 2b (In-region payload drift): even when `region pred` is identical,
mutating slot `1` inside the region violates `Access.Stable`, invalidates authorization by
`Access.retained`, and changes both `projectedList` and `projectedBag`. -/
theorem control_slot_drift_invalidates :
    sepBefore.region multiPred = sepAfterSlotDrift.region multiPred ∧
    ¬ Access.Stable sepBefore sepAfterSlotDrift
        (projectionLog (Local := NoLocal) Bulk.sorted multiPred sepBefore) ∧
    ¬ Authorized (admits (Access.meaning noLocalMeaning sepAfterSlotDrift))
        (regionProjection Bulk.sorted multiPred sepProject)
        (projectionLog Bulk.sorted multiPred sepBefore)
        (projectedList Bulk.sorted multiPred sepProject sepBefore,
          projectedBag Bulk.sorted multiPred sepProject sepBefore) ∧
    projectedBag Bulk.sorted multiPred sepProject sepAfterSlotDrift ≠
      projectedBag Bulk.sorted multiPred sepProject sepBefore := by
  have hreg : sepBefore.region multiPred = sepAfterSlotDrift.region multiPred := by
    rw [sepBefore_region, sepAfterSlotDrift_region]
  have hslot1 : sepBefore.slot 1 ≠ sepAfterSlotDrift.slot 1 := by
    decide
  have h1mem : (1 : ℕ) ∈ sepBefore.region multiPred := by
    rw [sepBefore_region]; simp
  have hnot_stable :
      ¬ Access.Stable sepBefore sepAfterSlotDrift
        (projectionLog (Local := NoLocal) Bulk.sorted multiPred sepBefore) := by
    rw [stable_projectionLog_iff]
    exact fun h => hslot1 (h.2 1 h1mem)
  have hnot_auth :
      ¬ Authorized (admits (Access.meaning noLocalMeaning sepAfterSlotDrift))
        (regionProjection Bulk.sorted multiPred sepProject)
        (projectionLog Bulk.sorted multiPred sepBefore)
        (projectedList Bulk.sorted multiPred sepProject sepBefore,
          projectedBag Bulk.sorted multiPred sepProject sepBefore) := by
    rw [regionProjection_stable_iff]
    exact fun h => hslot1 (h.2 1 h1mem)
  refine ⟨hreg, hnot_stable, hnot_auth, ?_⟩
  intro hbag
  have h0 : (projectedBag Bulk.sorted multiPred sepProject sepAfterSlotDrift).count Answer.b = 0 := by
    rw [count_projectedBag, sepAfterSlotDrift_region]
    decide
  have h1 : (projectedBag Bulk.sorted multiPred sepProject sepBefore).count Answer.b = 1 := by
    rw [count_projectedBag, sepBefore_region]
    decide
  rw [hbag] at h0
  omega

/-- `sepAfterEnter` keeps slots `0` and `1` untouched, while a new matching occurrence `2`
enters `region multiPred`. -/
def sepEnterLab : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 1
  | _ => 0

def sepAfterEnter : Access.Readout ℕ ℕ PUnit :=
  finReadout {0, 1, 2} sepEnterLab

theorem sepAfterEnter_region : sepAfterEnter.region multiPred = {0, 1, 2} := by
  decide

/-- Separating Case 2c (Entering ID / Region growth): adding a new matching occurrence `2`
preserves all previously read slots `{0, 1}` yet changes `region pred`, violating
`Access.Stable`, invalidating authorization at `sepAfterEnter` via `Access.retained`, and
changing both `projectedList` and `projectedBag`. -/
theorem control_entering_id_invalidates :
    (∀ o ∈ sepBefore.region multiPred, sepBefore.slot o = sepAfterEnter.slot o) ∧
    ¬ Access.Stable sepBefore sepAfterEnter
        (projectionLog (Local := NoLocal) Bulk.sorted multiPred sepBefore) ∧
    ¬ Authorized (admits (Access.meaning noLocalMeaning sepAfterEnter))
        (regionProjection Bulk.sorted multiPred sepProject)
        (projectionLog Bulk.sorted multiPred sepBefore)
        (projectedList Bulk.sorted multiPred sepProject sepBefore,
          projectedBag Bulk.sorted multiPred sepProject sepBefore) ∧
    projectedBag Bulk.sorted multiPred sepProject sepAfterEnter ≠
      projectedBag Bulk.sorted multiPred sepProject sepBefore ∧
    projectedList Bulk.sorted multiPred sepProject sepAfterEnter ≠
      projectedList Bulk.sorted multiPred sepProject sepBefore := by
  have hslots : ∀ o ∈ sepBefore.region multiPred, sepBefore.slot o = sepAfterEnter.slot o := by
    intro o ho
    rw [sepBefore_region] at ho
    simp only [Finset.mem_insert, Finset.mem_singleton] at ho
    rcases ho with rfl | rfl <;> decide
  have hreg_ne : sepBefore.region multiPred ≠ sepAfterEnter.region multiPred := by
    rw [sepBefore_region, sepAfterEnter_region]
    decide
  have hnot_stable :
      ¬ Access.Stable sepBefore sepAfterEnter
        (projectionLog (Local := NoLocal) Bulk.sorted multiPred sepBefore) := by
    rw [stable_projectionLog_iff]
    exact fun h => hreg_ne h.1
  have hnot_auth :
      ¬ Authorized (admits (Access.meaning noLocalMeaning sepAfterEnter))
        (regionProjection Bulk.sorted multiPred sepProject)
        (projectionLog Bulk.sorted multiPred sepBefore)
        (projectedList Bulk.sorted multiPred sepProject sepBefore,
          projectedBag Bulk.sorted multiPred sepProject sepBefore) := by
    rw [regionProjection_stable_iff]
    exact fun h => hreg_ne h.1
  have hcard_before : (projectedBag Bulk.sorted multiPred sepProject sepBefore).card = 2 := by
    rw [projectedBag_card_eq_sum, sepBefore_region]
    decide
  have hcard_after : (projectedBag Bulk.sorted multiPred sepProject sepAfterEnter).card = 3 := by
    rw [projectedBag_card_eq_sum, sepAfterEnter_region]
    decide
  refine ⟨hslots, hnot_stable, hnot_auth, ?_, ?_⟩
  · intro hbag
    rw [hbag] at hcard_after
    omega
  · intro hlist
    have hlen := congrArg List.length hlist
    rw [projectedList_length_eq_card, projectedList_length_eq_card, hcard_after, hcard_before] at hlen
    omega

/-- `sepAfterDisjoint` mutates disjoint slot `99` and `knowledge` while preserving `region pred`
and live slots in `{0, 1}`. -/
def sepAfterDisjoint : Access.Readout ℕ ℕ PUnit :=
  finReadout {0, 1, 99} sepBeforeLab [((7, 8), PUnit.unit)]

/-- Positive contrast to Case 2: a disjoint slot + knowledge edit keeps `regionProjection`
authorized with the exact same transcript, ordered list, and bag. -/
theorem control_disjoint_edit_preserves_projection :
    Authorized (admits (Access.meaning noLocalMeaning sepAfterDisjoint))
      (regionProjection Bulk.sorted multiPred sepProject)
      (projectionLog Bulk.sorted multiPred sepBefore)
      (projectedList Bulk.sorted multiPred sepProject sepBefore,
        projectedBag Bulk.sorted multiPred sepProject sepBefore) ∧
    projectedList Bulk.sorted multiPred sepProject sepAfterDisjoint = [.a, .b] ∧
    projectedBag Bulk.sorted multiPred sepProject sepAfterDisjoint =
      projectedBag Bulk.sorted multiPred sepProject sepBefore := by
  have hreg : sepBefore.region multiPred = sepAfterDisjoint.region multiPred := by
    decide
  have hslots : ∀ o ∈ sepBefore.region multiPred, sepBefore.slot o = sepAfterDisjoint.slot o := by
    intro o ho
    rw [sepBefore_region] at ho
    simp only [Finset.mem_insert, Finset.mem_singleton] at ho
    rcases ho with rfl | rfl <;> decide
  obtain ⟨hauth, hlist, hbag⟩ := regionProjection_unaffected_by_disjoint_edit
    noLocalMeaning sepBefore sepAfterDisjoint Bulk.sorted multiPred sepProject hreg hslots
  have hlb : projectedList Bulk.sorted multiPred sepProject sepBefore = [.a, .b] := by
    unfold projectedList
    rw [sepBefore_region, sorted_pair_01]
    decide
  exact ⟨hauth, hlist.trans hlb, hbag⟩

/-! ### Control 4 (Positive & Negative): Scoped binder projection vs unbound-local leak -/

inductive PairSym
  | pair
  | tag (n : ℕ)
  deriving DecidableEq, Repr

inductive LocalVar
  | u
  | v
  | leaked
  deriving DecidableEq, Repr

abbrev OuterExpr := ScopeExpr PairSym String ℕ 0
abbrev ExtendedExpr := ScopeExpr PairSym String (ℕ ⊕ LocalVar) 0

/-- Symmetric pair matcher: given `((pair x) y)`, emits two local substitutions swapping `u` and `v`. -/
def pairLocalMatch : OuterExpr → List (LocalVar → ExtendedExpr)
  | .app (.app (.const .pair) x) y =>
      [ fun | .u => embedOuter x | .v => embedOuter y | .leaked => .fvar (.inr .leaked),
        fun | .u => embedOuter y | .v => embedOuter x | .leaked => .fvar (.inr .leaked) ]
  | _ => []

/-- Output template with a native binder `"z"` mentioning local unknown `u` and outer variable `0`. -/
def scopedOutExpr : ExtendedExpr :=
  .bind "z" (.app (.app (.fvar (.inr .u)) (.fvar (.inl 0))) (.bvar 0))

theorem scopedOutExpr_scoped : ∀ x, UsesLocal x scopedOutExpr → x ∈ [LocalVar.u, LocalVar.v] := by
  intro x h
  simp only [UsesLocal, scopedOutExpr, ScopeExpr.MentionsVar, or_false] at h
  rcases h with h1 | h2
  · cases Sum.inr.inj h1
    simp
  · exact (Sum.inl_ne_inr h2).elim

def scopedPairQuery : ScopedPatternQuery PairSym String ℕ LocalVar where
  boundVars := [.u, .v]
  outExpr := scopedOutExpr
  localMatch := pairLocalMatch
  outExpr_scoped := scopedOutExpr_scoped
  match_outer := by
    intro t θ hθ x hx
    cases t with
    | app fn y =>
        cases fn with
        | app hd x₀ =>
            cases hd with
            | const c =>
                cases c with
                | pair =>
                    simp only [pairLocalMatch, List.mem_cons, List.not_mem_nil, or_false] at hθ
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                    rcases hθ with rfl | rfl <;> rcases hx with rfl | rfl <;>
                      exact noLocalNames_embedOuter _
                | tag _ => simp [pairLocalMatch] at hθ
            | _ => simp [pairLocalMatch] at hθ
        | _ => simp [pairLocalMatch] at hθ
    | _ => simp [pairLocalMatch] at hθ

/-- Positive binder non-escape control: projecting `pair (bind "w" (app (fvar 1) (bvar 0))) (tag 2)`
directly exercises capture-avoiding `liftFin` on the matched inner binder `"w"` substituted under
outer binder `"z"`, emitting a length-2 `projectedList` of outer-frame expressions whose every
answer satisfies `NoLocalNames` and `dischargeOuter`. -/
theorem control_scoped_binder_projection_no_escape :
    let innerBound : OuterExpr := .bind "w" (.app (.fvar 1) (.bvar 0))
    let t : OuterExpr := .app (.app (.const .pair) innerBound) (.const (.tag 2))
    let view : Access.Readout OuterExpr ℕ PUnit :=
      { slot := fun o => if o = 0 then some t else none
        region := fun p => if p t then {0} else ∅
        knowledge := [] }
    let pred : OuterExpr → Bool := fun _ => true
    (scopedPairQuery.project t).length = 2 ∧
    (projectedList Bulk.sorted pred scopedPairQuery.project view).length = 2 ∧
    projectedList Bulk.sorted pred scopedPairQuery.project view =
      [ .bind "z" (.app (.app (.bind "w" (.app (.fvar (.inl 1)) (.bvar 0))) (.fvar (.inl 0))) (.bvar 0)),
        .bind "z" (.app (.app (.const (.tag 2)) (.fvar (.inl 0))) (.bvar 0)) ] ∧
    (∀ r ∈ projectedList Bulk.sorted pred scopedPairQuery.project view,
      NoLocalNames r ∧ (dischargeOuter r).isSome) := by
  intro innerBound t view pred
  have hreg : view.region pred = {0} := by
    simp [view, pred]
  have hlist : projectedList Bulk.sorted pred scopedPairQuery.project view =
      scopedPairQuery.project t := by
    unfold projectedList
    rw [hreg, sorted_singleton]
    simp [rowResults, view]
  have hexact : scopedPairQuery.project t =
      [ .bind "z" (.app (.app (.bind "w" (.app (.fvar (.inl 1)) (.bvar 0))) (.fvar (.inl 0))) (.bvar 0)),
        .bind "z" (.app (.app (.const (.tag 2)) (.fvar (.inl 0))) (.bvar 0)) ] := rfl
  refine ⟨rfl, by rw [hlist, hexact]; rfl, hlist.trans hexact, ?_⟩
  intro r hr
  have hauth := regionProjection_authorized noLocalMeaning view Bulk.sorted pred
    scopedPairQuery.project
  have hno := (no_local_names_escape noLocalMeaning view Bulk.sorted pred
    scopedPairQuery hauth).1 r hr
  obtain ⟨r₀, hr₀⟩ := (noLocalNames_iff_exists_outer r).mp hno
  refine ⟨hno, ?_⟩
  rw [(dischargeOuter_eq_some_iff r r₀).mpr hr₀]
  rfl

/-- Positive abstract `Frames` control instantiating `frame_projection_no_escape` directly on
`scopeFrames PairSym String` (via `X.act_comp`, zero closedness assumptions) with a matched
inner binder. -/
theorem control_frame_projection_scopeFrames :
    let X := scopeFrames PairSym String
    let w := scopeWeaken (Sym := PairSym) (B := String) (Outer := ℕ) (LocalName := LocalVar)
    let innerBound : OuterExpr := .bind "w" (.app (.fvar 1) (.bvar 0))
    let t : OuterExpr := .app (.app (.const .pair) innerBound) (.const (.tag 2))
    let localSubst : OuterExpr → List (ℕ ⊕ LocalVar → OuterExpr) := fun e =>
      match e with
      | .app (.app (.const .pair) x) y =>
          [ Sum.elim ScopeExpr.fvar (fun | .u => x | .v => y | .leaked => .const (.tag 0)),
            Sum.elim ScopeExpr.fvar (fun | .u => y | .v => x | .leaked => .const (.tag 0)) ]
      | _ => []
    let view : Access.Readout OuterExpr ℕ PUnit :=
      { slot := fun o => if o = 0 then some t else none
        region := fun p => if p t then {0} else ∅
        knowledge := [] }
    let pred : OuterExpr → Bool := fun _ => true
    let proj := frameProject X w scopedOutExpr localSubst
    (projectedList Bulk.sorted pred proj view).length = 2 ∧
    (∀ r ∈ projectedList Bulk.sorted pred proj view, ClosedInOuter X w r ∧ NoLocalNames r) ∧
    (∀ r ∈ projectedBag Bulk.sorted pred proj view, ClosedInOuter X w r ∧ NoLocalNames r) := by
  intro X w innerBound t localSubst view pred proj
  have hreg : view.region pred = {0} := by
    simp [view, pred]
  have hlist : projectedList Bulk.sorted pred proj view = proj t := by
    unfold projectedList
    rw [hreg, sorted_singleton]
    simp [rowResults, view]
  have hauth := regionProjection_authorized noLocalMeaning view Bulk.sorted pred proj
  obtain ⟨h₁, h₂, _⟩ := frame_projection_no_escape X w noLocalMeaning view Bulk.sorted pred
    scopedOutExpr localSubst hauth
  refine ⟨by rw [hlist]; rfl, ?_, ?_⟩
  · intro r hr
    have hc := h₁ r hr
    exact ⟨hc, (closedInOuter_scopeFrames_iff r).mp hc⟩
  · intro r hr
    have hc := h₂ r hr
    exact ⟨hc, (closedInOuter_scopeFrames_iff r).mp hc⟩

/-- Negative scope-leak control: an output template mentioning the unbound local unknown
`LocalVar.leaked` leaks it into the substituted result, violating `NoLocalNames` and failing
`dischargeOuter`. -/
theorem control_unbound_local_escapes :
    let badOut : ExtendedExpr :=
      .bind "z" (.app (.fvar (.inr .leaked)) (.bvar 0))
    let θ : LocalVar → ExtendedExpr := fun
      | .u => .const (.tag 1)
      | .v => .const (.tag 2)
      | .leaked => .fvar (.inr .leaked)
    let res := badOut.subst (extendOuter θ)
    UsesLocal LocalVar.leaked res ∧ ¬ NoLocalNames res ∧ dischargeOuter res = none := by
  intro badOut θ res
  have huse : UsesLocal LocalVar.leaked res := by
    simp [res, badOut, UsesLocal, ScopeExpr.subst, ScopeExpr.mapBVar,
      extendOuter, θ, ScopeExpr.MentionsVar]
  refine ⟨huse, fun hno => hno LocalVar.leaked huse, ?_⟩
  cases hd : dischargeOuter res with
  | none => rfl
  | some r₀ =>
      have hno : NoLocalNames res :=
        (noLocalNames_iff_exists_outer res).mpr ⟨r₀, (dischargeOuter_eq_some_iff res r₀).mp hd⟩
      exact (hno LocalVar.leaked huse).elim

end Controls

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.RegionProjection
