module

public import Mettapedia.Languages.MeTTa.ChoicePointReclamation
public import Mettapedia.Machines.ObservedUndoLog

/-!
# Collections between retries

`ChoicePointReclamation` states what one collection keeps in every run of retries after it
(`run_keeps_views`, `copy_keeps_views`); such a run has no collection in it.  A runtime that
collects while alternatives are live collects again between their retries, and saves new
alternatives between its collections.  This file states that collections in sequence compose.

**Runs.**  A configuration (`Config`) is a binding store with its log, the place of every
variable on the heap, and the live alternatives, newest first, each with what it held when it
was saved (`Held`): that record is there to state the theorem, and a step only carries it.  A step
(`Step`) continues the computation (`ChoicePointReclamation.Continues`), saves an alternative,
retries the newest one, discards some (a cut), collects, or substitutes the current bindings
into the saved roots and saves every alternative again.  A copy is a substitution and a
collection.

**The law.**  In every run from a computation without alternatives, whatever saves, retries,
cuts, collections and copies it makes, each retry keeps the view its alternative had when it was
saved (`retry_keeps_view`, `keepsViews_nil`): it resumes from the roots it saved, some
substitution passes further, and reads them as the store it was saved in does (`KeepsView`), so
it reads back what those roots read back, as many passes further (`KeepsView.readback`).  The
same holds in every run from a state with a stack of alternatives, for the views they have in it
(`keepsViews_of_stacked`).  What every step keeps (`Step.keepsViews`) is that each alternative
would keep its view if it were retried now and would reach only variables below its heap mark
(`Config.KeepsViews`).  A run of `ChoicePointReclamation.Retries` is such a run (`retries_run`).
The continuation's view is kept by each collection (`retention`).

**Log projection.** Observing the bindings reached separately at each mark lets a
collection drop the history of a key when every reader sees one value. The projected
stack is again a valid starting point for any run. For single-assignment histories
`Config.KeepsViews.minimum_history` gives a shortest keyed log for these observations.

**Values in place.**  A collection may also put the values of the variables without a record in
their places, in the readers' roots, in the current values and in the recorded ones, while the
other variables keep their records in the same terms.  Every reader then reads the tree it read
before, also an infinite one (`reads_after_collection`), and values for this exist exactly when
each variable that two readers see with different values keeps its record (`collection_iff`).

**The conditions.**  The computation changes the store without a record only at or above every
live heap mark: with the newest alternative's mark replaced by an older one's, its view can be
lost (`Controls.later_alternative_control`).  Binding with a trail test against the newest heap
mark meets the condition (`Config.KeepsViews.bind_step`).  A collection is judged against the
state it collects: what each retry reaches goes below the alternative's new heap mark, and the
new marks keep the order of the stack.  Sliding the survivors down does this
(`Config.KeepsViews.slide_step`), and so does copying what each retry reaches oldest first, with
each alternative marked at the end of what has been copied so far
(`Config.KeepsViews.oldest_first_step`).  The copier may find what a retry reaches by following
the current bindings from its saved roots when every record since its mark gives back no binding
(`reaches_of_unbinds`), or when the retry reaches no variable bound since its mark
(`agreeFrom_of_notSince`); after an overwrite the retry can reach more
(`Controls.overwrite_control`).

**Controls.**  `Controls.run_control` is a run that saves an alternative between two collections,
each of which reclaims a binding and moves a heap mark, and then retries both alternatives.
A view is compared from the roots the retry resumes from: substituting the old store into them
first would hide a lost binding (`Controls.keepsView_control`).  In `Controls.placed_control` two
readers hold one term with a variable that goes to its place and one that keeps its record, and
without this record one of them reads something else (`Controls.unplaced_control`).

These are laws of the abstract store.  Every variable has one place between two collections, also
one allocated later; places need not be distinct, so a heap cell may be used again.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.CollectionsBetweenRetries

open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Mettapedia.Languages.MeTTa.SubstitutionAlgebra (Var Subst vars subst)
open Mettapedia.Languages.MeTTa.FreshFrameOccursCheck
open Mettapedia.Machines.MarkedUndoLog hiding restore rollback
open Mettapedia.Machines.MarkedUndoLog.Logged (restore)
open Mettapedia.Machines.CellHeapPacking (rank below_mark_iff rank_mono)
open Mettapedia.Languages.MeTTa.ChoicePointReclamation

/-! ## Keeping a view through substitutions -/

/-- The roots `t`, read in the store `τ`, keep the view that the store `σ` gives of the roots
`ρ`: `t` is `ρ` after some substitution passes of `σ`, and `σ` and `τ` look alike from `t`. -/
def KeepsView (σ : Subst) (ρ : Atom) (τ : Subst) (t : Atom) : Prop :=
  ∃ k, t = (subst σ)^[k] ρ ∧ AgreeFrom t σ τ

section Views

variable {σ τ υ : Subst} {ρ t u : Atom}

theorem KeepsView.refl (σ : Subst) (ρ : Atom) : KeepsView σ ρ σ ρ := ⟨0, rfl, fun _ _ => rfl⟩

/-- A store that looks like `τ` from the roots keeps the view too. -/
theorem KeepsView.agree (keeps : KeepsView σ ρ τ t) (agree : AgreeFrom t τ υ) :
    KeepsView σ ρ υ t := by
  obtain ⟨k, roots, look⟩ := keeps
  exact ⟨k, roots, look.trans agree⟩

/-- Substituting the store into the roots keeps the view. -/
theorem KeepsView.substitute (keeps : KeepsView σ ρ τ t) (k : ℕ) :
    KeepsView σ ρ τ ((subst τ)^[k] t) := by
  obtain ⟨j, roots, look⟩ := keeps
  rw [← look.subst_iterate k]
  exact ⟨k + j, by rw [roots, Function.iterate_add_apply], fun y reach =>
    look y (reaches_of_reaches_iterate k reach)⟩

/-- Views compose: an alternative saved again when it is retried, as one with several clauses
is, keeps the view it had first. -/
theorem KeepsView.trans (first : KeepsView σ ρ τ t) (second : KeepsView τ t υ u) :
    KeepsView σ ρ υ u := by
  obtain ⟨k, rfl, look⟩ := second
  exact (first.substitute k).agree look

/-- **What is read back.**  Roots that keep a view read back, after any number of passes, what
the original roots read back some passes further. -/
theorem KeepsView.readback (keeps : KeepsView σ ρ τ t) :
    ∃ k, ∀ n, (subst τ)^[n] t = (subst σ)^[n + k] ρ := by
  obtain ⟨k, roots, look⟩ := keeps
  exact ⟨k, fun n => by rw [← look.subst_iterate, roots, Function.iterate_add_apply]⟩

end Views

/-! ## Runs with saves, retries and collections -/

/-- A live alternative with what it held when it was saved: the store, and its roots. -/
structure Held (Q : Type*) extends FrontierChoicePoint Q where
  store : Subst
  roots : Atom

/-- Everything a held alternative has but its heap mark. -/
def Held.unplaced {Q : Type*} (e : Held Q) : ChoicePoint × Subst × Atom :=
  (e.toChoicePoint, e.store, e.roots)

/-- A computation with live alternatives: the place of every variable on the heap, the binding
store with its log, and the alternatives, newest first. -/
structure Config (Q : Type*) where
  place : Var → Q
  state : Bindings
  live : List (Held Q)

section Runs

variable {Q : Type*} [LinearOrder Q]

/-- One step of a computation that collects while alternatives are live. -/
inductive Step : Config Q → Config Q → Prop
  /-- The computation continues (`Continues`): it undoes nothing below a live log mark, and
  changes the store without a record only at or above every live heap mark. -/
  | continues {place : Var → Q} {S S' : Bindings} {live : List (Held Q)} {top : Q} {base : ℕ} :
      (∀ e ∈ live, e.mark ≤ base ∧ e.frontier ≤ top) → Continues place top base S S' →
      Step ⟨place, S, live⟩ ⟨place, S', live⟩
  /-- An alternative is saved at the top of the log, its heap mark above everything its roots
  reach and no lower than the live heap marks. -/
  | save {place : Var → Q} {S : Bindings} {live : List (Held Q)} {ρ : Atom} {h : Q} :
      (∀ y, Reaches S.store ρ y → place y < h) → (∀ e ∈ live, e.frontier ≤ h) →
      Step ⟨place, S, live⟩ ⟨place, S, ⟨⟨⟨S.log.length, ρ⟩, h⟩, S.store, ρ⟩ :: live⟩
  /-- The newest alternative is retried: the store is rolled back to its log mark and the heap is
  reset to its heap mark, which leaves the store `τ` that the retry reads. -/
  | retry {place : Var → Q} {S : Bindings} {e : Held Q} {older : List (Held Q)} {τ : Subst} :
      FrontierReset place e.frontier (S.rollback restore e.mark).store τ →
      Step ⟨place, S, e :: older⟩ ⟨place, ⟨τ, (S.rollback restore e.mark).log⟩, older⟩
  /-- Alternatives are discarded. -/
  | cut {place : Var → Q} {S : Bindings} {live kept : List (Held Q)} : kept.Sublist live →
      Step ⟨place, S, live⟩ ⟨place, S, kept⟩
  /-- Everything outside a region that retains the state is reclaimed, and the variables and the
  heap marks get new places: what each retry reaches lies below its new heap mark, and the new
  heap marks are in the order of the stack. -/
  | collect {place place' : Var → Q} {S S' : Bindings} {live live' : List (Held Q)} {ρ : Atom}
      {R : Var → Prop} :
      Retains S ρ (live.map (·.toChoicePoint)) R → Reclaims R S S' →
      live'.map Held.unplaced = live.map Held.unplaced →
      (∀ e ∈ live', ∀ y, Reaches (S.rollback restore e.mark).store e.saved y →
        place' y < e.frontier) →
      Stacked (live'.map (·.toFrontierChoicePoint)) →
      Step ⟨place, S, live⟩ ⟨place', S', live'⟩
  /-- When no retry reaches a variable bound since its mark, the current bindings are substituted
  `k` times into the saved roots, the records above `M` are dropped, and every alternative is
  saved again at the top of the log. -/
  | substitute {place : Var → Q} {S : Bindings} {live : List (Held Q)} (k M : ℕ) :
      (∀ e ∈ live, ∀ y, Reaches (S.rollback restore e.mark).store e.saved y →
        ∀ r ∈ S.log.drop e.mark, r.1 ≠ y) →
      Step ⟨place, S, live⟩ ⟨place, ⟨S.store, S.log.take M⟩, live.map fun e =>
        ⟨⟨⟨(S.log.take M).length, (subst S.store)^[k] e.saved⟩, e.frontier⟩, e.store, e.roots⟩⟩

/-- Every live alternative would keep its view if it were retried now, and would reach only
variables below its heap mark; the alternatives form a stack. -/
structure Config.KeepsViews (c : Config Q) : Prop where
  marks : ∀ e ∈ c.live, e.mark ≤ c.state.log.length
  views : ∀ e ∈ c.live,
    KeepsView e.store e.roots (c.state.rollback restore e.mark).store e.saved
  placed : ∀ e ∈ c.live, ∀ y, Reaches (c.state.rollback restore e.mark).store e.saved y →
    c.place y < e.frontier
  stack : Stacked (c.live.map (·.toFrontierChoicePoint))

/-- A computation without alternatives has no view to lose. -/
theorem keepsViews_nil (place : Var → Q) (S : Bindings) : Config.KeepsViews ⟨place, S, []⟩ where
  marks _ mem := absurd mem List.not_mem_nil
  views _ mem := absurd mem List.not_mem_nil
  placed _ mem := absurd mem List.not_mem_nil
  stack := List.Pairwise.nil

/-- The alternatives of a state, each with the view it has in that state, keep their views when
they form a stack and each retry reaches only variables below its heap mark. -/
theorem keepsViews_of_stacked {L : Bindings} {live : List (FrontierChoicePoint Q)}
    (marks : ∀ a ∈ live, a.mark ≤ L.log.length) (stack : Stacked live) {place : Var → Q}
    (placed : ∀ a ∈ live, ∀ y, Reaches (L.rollback restore a.mark).store a.saved y →
      place y < a.frontier) :
    Config.KeepsViews ⟨place, L, live.map fun a =>
      ⟨a, (L.rollback restore a.mark).store, a.saved⟩⟩ where
  marks := List.forall_mem_map.mpr marks
  views := List.forall_mem_map.mpr fun _ _ => .refl _ _
  placed := List.forall_mem_map.mpr placed
  stack := by
    show Stacked (List.map _ (List.map _ live))
    rw [List.map_map]
    exact (List.map_id live).symm ▸ stack

/-- A step of the computation, rolled back to a mark it undoes nothing below, changes no binding
below `top`. -/
theorem rollback_continues {place : Var → Q} {top : Q} {base mark : ℕ} {S S' : Bindings}
    (step : Continues place top base S S') (under : mark ≤ base) (within : mark ≤ S.log.length) :
    mark ≤ S'.log.length ∧ FrontierReset place top (S.rollback restore mark).store
      (S'.rollback restore mark).store := by
  have back : Logged.Undoes restore (S.rollback restore mark) S :=
    ⟨S.log.drop mark, (List.take_append_drop mark S.log).symm, rfl⟩
  have size : (S.rollback restore mark).log.length = mark := by
    show (S.log.take mark).length = mark
    rw [List.length_take, Nat.min_eq_left within]
  cases step with
  | nested step =>
      have undoes : Logged.Undoes restore (S.rollback restore mark) S' := by
        cases step with
        | push next => exact Logged.Undoes.trans restore back next
        | rollback inner le =>
            exact Logged.undoes_rollback restore back (by rw [size]; exact under.trans le)
        | reset split newest above =>
            exact Logged.undoes_earlyReset Logged.restore_keyed.toLocalUndo
              Function.injective_id back split newest (by rw [size]; exact under.trans above)
      have same := Logged.rollback_restores restore undoes
      rw [size] at same
      obtain ⟨records, grown, -⟩ := undoes
      exact ⟨by rw [grown, List.length_append, size]; exact Nat.le_add_right _ _,
        fun _ _ => by rw [same]⟩
  | @above τ reset =>
      exact ⟨within, fun x low => Logged.rollback_congr_at Logged.restore_keyed
        (L := ⟨τ, S.log⟩) (L' := S) rfl mark (.inl (reset x low))⟩

/-- Alternatives keep their views in a store that looks the same to each of their retries. -/
theorem Config.KeepsViews.of_agree {place : Var → Q} {S S' : Bindings} {live kept : List (Held Q)}
    (keeps : Config.KeepsViews ⟨place, S, live⟩) (sub : kept.Sublist live)
    (agree : ∀ e ∈ kept, e.mark ≤ S'.log.length ∧ AgreeFrom e.saved
      (S.rollback restore e.mark).store (S'.rollback restore e.mark).store) :
    Config.KeepsViews ⟨place, S', kept⟩ where
  marks e mem := (agree e mem).1
  views e mem := (keeps.views e (sub.subset mem)).agree (agree e mem).2
  placed e mem y reach :=
    keeps.placed e (sub.subset mem) y ((agree e mem).2.reaches_iff.mpr reach)
  stack := List.Pairwise.sublist (sub.map _) keeps.stack

/-- **Every step keeps every view.** -/
theorem Step.keepsViews {c c' : Config Q} (step : Step c c') (keeps : c.KeepsViews) :
    c'.KeepsViews := by
  cases step with
  | continues bounds step =>
      refine keeps.of_agree (.refl _) fun e mem => ?_
      obtain ⟨within, same⟩ := rollback_continues step (bounds e mem).1 (keeps.marks e mem)
      exact ⟨within, fun y reach =>
        (same y ((keeps.placed e mem y reach).trans_le (bounds e mem).2)).symm⟩
  | @save place S live ρ h below over =>
      have noop : S.rollback restore S.log.length = S := Logged.rollback_length restore S
      exact {
        marks := List.forall_mem_cons.mpr ⟨le_rfl, keeps.marks⟩
        views := List.forall_mem_cons.mpr
          ⟨by show KeepsView S.store ρ (S.rollback restore S.log.length).store ρ
              rw [noop]; exact .refl _ _, keeps.views⟩
        placed := List.forall_mem_cons.mpr
          ⟨by show ∀ y, Reaches (S.rollback restore S.log.length).store ρ y → place y < h
              rw [noop]; exact below, keeps.placed⟩
        stack := List.pairwise_cons.mpr
          ⟨List.forall_mem_map.mpr fun e mem => ⟨keeps.marks e mem, over e mem⟩, keeps.stack⟩ }
  | @retry place S e older τ reset =>
      refine keeps.of_agree (List.sublist_cons_self e older) fun e' mem => ?_
      obtain ⟨mark, frontier⟩ :=
        (List.pairwise_cons.mp keeps.stack).1 _ (List.mem_map_of_mem mem)
      have within := keeps.marks e' (List.mem_cons_of_mem e mem)
      refine ⟨?_, fun y reach => ?_⟩
      · show e'.mark ≤ (S.log.take e.mark).length
        rw [List.length_take]
        exact Nat.le_min.mpr ⟨mark, within⟩
      · have low := (keeps.placed e' (List.mem_cons_of_mem e mem) y reach).trans_le frontier
        rw [← Logged.rollback_rollback restore S mark]
        exact Logged.rollback_congr_at Logged.restore_keyed (L := S.rollback restore e.mark)
          (L' := ⟨τ, (S.rollback restore e.mark).log⟩) rfl e'.mark (.inl (reset y low).symm)
  | cut sub =>
      exact keeps.of_agree sub fun e mem => ⟨keeps.marks e (sub.subset mem), fun _ _ => rfl⟩
  | @collect place place' S S' live live' ρ R hold reclaim same placed stack =>
      have kept : ∀ v ∈ live'.map Held.unplaced, v.1.mark ≤ S.log.length ∧
          KeepsView v.2.1 v.2.2 (S.rollback restore v.1.mark).store v.1.saved ∧
          AgreeFrom v.1.saved (S.rollback restore v.1.mark).store
            (S'.rollback restore v.1.mark).store := by
        rw [same]
        exact List.forall_mem_map.mpr fun e mem => ⟨keeps.marks e mem, keeps.views e mem,
          (retention hold reclaim).2 _ (List.mem_map_of_mem mem)⟩
      exact {
        marks := fun e mem => by
          rw [show S'.log = S.log from reclaim.log]
          exact (kept _ (List.mem_map_of_mem mem)).1
        views := fun e mem =>
          have ⟨_, view, agree⟩ := kept _ (List.mem_map_of_mem mem)
          view.agree agree
        placed := fun e mem y reach =>
          placed e mem y ((kept _ (List.mem_map_of_mem mem)).2.2.reaches_iff.mpr reach)
        stack := stack }
  | @substitute place S live k M notSince =>
      have noop : (⟨S.store, S.log.take M⟩ : Bindings).rollback restore (S.log.take M).length =
          ⟨S.store, S.log.take M⟩ := Logged.rollback_length restore _
      have agree : ∀ e ∈ live, AgreeFrom e.saved (S.rollback restore e.mark).store S.store :=
        fun e mem => agreeFrom_of_notSince (notSince e mem)
      exact {
        marks := List.forall_mem_map.mpr fun _ _ => le_rfl
        views := List.forall_mem_map.mpr fun e mem => by
          show KeepsView e.store e.roots ((⟨S.store, S.log.take M⟩ : Bindings).rollback restore
            (S.log.take M).length).store ((subst S.store)^[k] e.saved)
          rw [noop]
          exact ((keeps.views e mem).agree (agree e mem)).substitute k
        placed := List.forall_mem_map.mpr fun e mem y => by
          show Reaches ((⟨S.store, S.log.take M⟩ : Bindings).rollback restore
            (S.log.take M).length).store ((subst S.store)^[k] e.saved) y → place y < e.frontier
          rw [noop]
          exact fun reach => keeps.placed e mem y
            ((agree e mem).reaches_iff.mpr (reaches_of_reaches_iterate k reach))
        stack := by
          show Stacked (List.map _ (List.map _ live))
          rw [List.map_map]
          exact List.pairwise_map.mpr (List.Pairwise.imp (fun order => ⟨le_rfl, order.2⟩)
            (List.pairwise_map.mp keeps.stack)) }

/-- Every run keeps every view. -/
theorem keepsViews_of_run {c₀ c : Config Q} (start : c₀.KeepsViews)
    (run : Relation.ReflTransGen Step c₀ c) : c.KeepsViews := by
  induction run with
  | refl => exact start
  | tail _ step ih => exact step.keepsViews ih

/-- **Collections in sequence compose.**  In every run, with any saves, retries, cuts,
collections and copies, each retry keeps the view its alternative had when it was saved, whatever
the freed cells hold. -/
theorem retry_keeps_view {c₀ c : Config Q} (start : c₀.KeepsViews)
    (run : Relation.ReflTransGen Step c₀ c) {e : Held Q} {older : List (Held Q)}
    (newest : c.live = e :: older) {τ : Subst}
    (reset : FrontierReset c.place e.frontier (c.state.rollback restore e.mark).store τ) :
    KeepsView e.store e.roots τ e.saved := by
  have keeps := keepsViews_of_run start run
  have mem : e ∈ c.live := newest ▸ List.mem_cons_self
  exact (keeps.views e mem).agree fun y reach => (reset y (keeps.placed e mem y reach)).symm

/-- A run of `Retries`, from a state whose alternatives would keep their views, is a run of
steps that retries them all, and each of its retries keeps its view. -/
theorem retries_run {P : Type*} {place : Var → Q} {moveMark : P → Q} {S : Bindings}
    {alternatives : List (FrontierChoicePoint P)} {views : List Subst}
    (run : Retries place moveMark S alternatives views) : ∀ {live : List (Held Q)},
    live.map (·.toFrontierChoicePoint) =
      alternatives.map (fun a => ⟨a.toChoicePoint, moveMark a.frontier⟩) →
    Config.KeepsViews ⟨place, S, live⟩ →
    (∃ T, Relation.ReflTransGen Step ⟨place, S, live⟩ ⟨place, T, []⟩) ∧
      List.Forall₂ (fun e τ => KeepsView e.store e.roots τ e.saved) live views := by
  induction run with
  | nil S =>
      intro live same _
      cases live with
      | nil => exact ⟨⟨S, .refl⟩, .nil⟩
      | cons => cases same
  | @cons S S' a older τ views history reset _ ih =>
      intro live same keeps
      cases live with
      | nil => cases same
      | cons e live =>
          obtain ⟨here, same⟩ := List.cons.inj same
          have mark : e.mark = a.mark := congrArg (·.mark) here
          have frontier : e.frontier = moveMark a.frontier := congrArg (·.frontier) here
          rw [← frontier] at history reset
          rw [← mark] at reset ih
          have bounds : ∀ e' ∈ e :: live, e'.mark ≤ S.log.length ∧ e'.frontier ≤ e.frontier :=
            List.forall_mem_cons.mpr ⟨⟨keeps.marks e List.mem_cons_self, le_rfl⟩, fun e' mem =>
              ⟨keeps.marks e' (List.mem_cons_of_mem e mem),
                ((List.pairwise_cons.mp keeps.stack).1 _ (List.mem_map_of_mem mem)).2⟩⟩
          have before := history.lift (fun S => (⟨place, S, e :: live⟩ : Config Q))
            fun _ _ step => Step.continues bounds step
          have after := before.tail (.retry reset)
          obtain ⟨⟨T, rest⟩, kept⟩ := ih same (keepsViews_of_run keeps after)
          exact ⟨⟨T, after.trans rest⟩, .cons (retry_keeps_view keeps before rfl reset) kept⟩

/-! ## Steps a runtime takes -/

/-- **The trail test.**  Binding a variable, with a record exactly when its place is below `top`,
is a step when no live heap mark is above `top`, as none is above the newest alternative's. -/
theorem Config.KeepsViews.bind_step {place : Var → Q} {S : Bindings} {live : List (Held Q)}
    (keeps : Config.KeepsViews ⟨place, S, live⟩) {top : Q} (newest : ∀ e ∈ live, e.frontier ≤ top)
    (x : Var) (value : Option Atom) :
    Step ⟨place, S, live⟩ ⟨place, if place x < top then S.write x value
      else ⟨Function.update S.store x value, S.log⟩, live⟩ := by
  refine .continues (top := top) (base := S.log.length)
    (fun e mem => ⟨keeps.marks e mem, newest e mem⟩) ?_
  split
  · exact .nested (.push (Logged.write_undoes S x value))
  · next high => exact .above fun y low => Function.update_of_ne (by rintro rfl; exact high low) _ _

/-! ## Compressing the history seen by live readers -/

open Mettapedia.Machines.ObservedUndoLog

/-- At each log position, observe the variables reached in that view.
Two alternatives at one mark can have distinct roots. Include the
continuation itself at the end of the log. -/
def Config.reads (c : Config Q) (root : Atom) (mark : ℕ) (k : Var) : Prop :=
  (mark = c.state.log.length ∧ Reaches c.state.store root k) ∨
    ∃ e ∈ c.live, mark = e.mark ∧ Reaches (c.state.rollback restore mark).store e.saved k

/-- Rebase log marks without moving the heap or changing saved terms. -/
def Config.projectLog (c : Config Q) (keep : Var → Bool) (fixed : Subst) : Config Q :=
  ⟨c.place, project c.state keep fixed,
    c.live.map fun e =>
      ⟨⟨⟨offset c.state keep e.mark, e.saved⟩, e.frontier⟩, e.store, e.roots⟩⟩

/-- Preserving the observed entries suffices for every later run of
saves, collections and retries starting at the projected state. -/
theorem Config.KeepsViews.projectLog {c : Config Q} (h : c.KeepsViews)
    {root : Atom} {keep : Var → Bool} {fixed : Subst}
    (ok : Preserves c.state id (c.reads root)
      (project c.state keep fixed) (offset c.state keep)) :
    AgreeFrom root c.state.store (project c.state keep fixed).store ∧
      (c.projectLog keep fixed).KeepsViews := by
  have top : offset c.state keep c.state.log.length = (project c.state keep fixed).log.length := by
    simp [offset, project]
  have same (e : Held Q) (mem : e ∈ c.live) :
      AgreeFrom e.saved (c.state.rollback restore e.mark).store
        ((project c.state keep fixed).rollback restore (offset c.state keep e.mark)).store :=
    fun k reach => (ok e.mark k (.inr ⟨e, mem, rfl, reach⟩)).symm
  constructor
  · intro k reach
    have read := ok c.state.log.length k (.inl ⟨rfl, reach⟩)
    rw [id_eq, top, Logged.rollback_length, Logged.rollback_length] at read
    exact read.symm
  constructor
  · refine List.forall_mem_map.mpr fun e mem => ?_
    exact (offset_mono c.state keep (h.marks e mem)).trans_eq top
  · exact List.forall_mem_map.mpr fun e mem => (h.views e mem).agree (same e mem)
  · exact List.forall_mem_map.mpr fun e mem y reach =>
      h.placed e mem y ((same e mem).reaches_iff.mpr reach)
  · have ordered := h.stack
    simp only [Stacked, Config.projectLog, List.pairwise_map] at ordered ⊢
    exact ordered.imp fun le => ⟨offset_mono c.state keep le.1, le.2⟩

/-- For distinct trail keys the shortest keyed history preserves
the whole stack invariant, as well as current readback. -/
theorem Config.KeepsViews.minimum_history {c : Config Q} (h : c.KeepsViews) (root : Atom)
    (single : (c.state.log.map Sigma.fst).Nodup) :
    ∃ (keep : Var → Bool) (fixed : Subst),
      (∀ k, keep k = true ↔ Varies c.state id (c.reads root) k) ∧
      AgreeFrom root c.state.store (project c.state keep fixed).store ∧
      (c.projectLog keep fixed).KeepsViews ∧
      ∀ (T : Bindings) (marks : ℕ → ℕ), Preserves c.state id (c.reads root) T marks →
        (project c.state keep fixed).log.length ≤ T.log.length := by
  obtain ⟨keep, fixed, ok, exactKeys, lower⟩ := exists_minimum c.state id (c.reads root) single
  obtain ⟨now, later⟩ := h.projectLog ok
  exact ⟨keep, fixed, exactKeys, now, later, lower⟩

end Runs

/-! ## Some values in place, the other variables with their records

`Config.KeepsViews.projectLog` drops the records of variables that every reader sees with one
value, and leaves the readers' terms as they are.  `Step.substitute` puts the current bindings
into the readers' terms, when no reader reaches a variable bound since its mark.  A collector
that decides for each variable by itself, one put in place and the next kept with its record in
the same terms, is an instance of neither.  Here the values of the variables without a record go
to their places, any number of times, in the readers' roots, in the current values and in the
recorded ones, and every reader then reads the tree it read before (`reads_after_collection`).

A tree is given by what stands at each of its paths (`ReadsAt`), so that infinite trees, which
cyclic bindings make, are included. -/

/-- What a reader finds at one place of a tree. -/
inductive Label where
  | free (x : Var)
  | symbol (s : String)
  | grounded (g : GroundedValue)
  | expression (arity : ℕ)

/-- Read in the store `σ`, the term `t` has the label `l` at the path `p`; at most `n` bindings
are followed on the way. -/
inductive ReadsAt (σ : Subst) : ℕ → Atom → List ℕ → Label → Prop
  | free {n x} : σ x = none → ReadsAt σ n (.var x) [] (.free x)
  | symbol {n s} : ReadsAt σ n (.symbol s) [] (.symbol s)
  | grounded {n g} : ReadsAt σ n (.grounded g) [] (.grounded g)
  | expression {n es} : ReadsAt σ n (.expression es) [] (.expression es.length)
  | argument {n es i e p l} : es[i]? = some e → ReadsAt σ n e p l → ReadsAt σ n (.expression es) (i :: p) l
  | bound {n x u p l} : σ x = some u → ReadsAt σ n u p l → ReadsAt σ (n + 1) (.var x) p l

namespace ReadsAt

variable {σ τ : Subst} {n m : ℕ} {t : Atom} {p : List ℕ} {l l' : Label}

theorem more (h : ReadsAt σ n t p l) : ReadsAt σ (n + 1) t p l := by
  induction h with
  | free unbound => exact .free unbound
  | symbol => exact .symbol
  | grounded => exact .grounded
  | expression => exact .expression
  | argument there _ ih => exact .argument there ih
  | bound value _ ih => exact .bound value ih

/-- One label at a path: what is read in one store is read in no other way. -/
theorem unique (h : ReadsAt σ n t p l) : ∀ {m}, ReadsAt σ m t p l' → l = l' := by
  induction h with
  | free unbound =>
      intro m other
      cases other with
      | free => rfl
      | bound value => rw [unbound] at value; cases value
  | symbol => intro m other; cases other; rfl
  | grounded => intro m other; cases other; rfl
  | expression => intro m other; cases other; rfl
  | argument there _ ih =>
      intro m other
      cases other with
      | argument there' rest => rw [there] at there'; cases there'; exact ih rest
  | bound value _ ih =>
      intro m other
      cases other with
      | free unbound => rw [value] at unbound; cases unbound
      | bound value' rest => rw [value] at value'; cases value'; exact ih rest

theorem substList_eq_map (σ : Subst) (es : List Atom) :
    subst.substList σ es = es.map (subst σ) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [subst.substList, List.map_cons, ih]

/-- Putting some of the bindings in their places loses nothing, and no more are followed. -/
theorem substitute {s : Subst} (part : ∀ x u, s x = some u → σ x = some u)
    (h : ReadsAt σ n t p l) : ReadsAt σ n (subst s t) p l := by
  induction h with
  | @free n x unbound =>
      cases bound : s x with
      | none => simpa [subst, bound] using ReadsAt.free (n := n) unbound
      | some u => rw [part x u bound] at unbound; cases unbound
  | symbol => exact .symbol
  | grounded => exact .grounded
  | @expression n es =>
      rw [subst, substList_eq_map]
      simpa using ReadsAt.expression (σ := σ) (n := n) (es := es.map (subst s))
  | argument there _ ih =>
      rw [subst, substList_eq_map]
      exact .argument (by simp [there]) ih
  | @bound n x u p l value rest _ =>
      cases inPlace : s x with
      | none => simpa [subst, inPlace] using ReadsAt.bound value rest
      | some u' =>
          have same := part x u' inPlace
          rw [value] at same
          cases same
          simpa [subst, inPlace] using rest.more

theorem iterate {s : Subst} (part : ∀ x u, s x = some u → σ x = some u) (k : ℕ) :
    ∀ {t : Atom}, ReadsAt σ n t p l → ReadsAt σ n ((subst s)^[k] t) p l := by
  induction k with
  | zero => exact fun h => h
  | succ k ih => exact fun h => by rw [Function.iterate_succ_apply]; exact ih (h.substitute part)

/-- Rewriting the values of a store by a function that loses nothing loses nothing. -/
theorem values {f : Atom → Atom} (keeps : ∀ {n t p l}, ReadsAt σ n t p l → ReadsAt σ n (f t) p l) :
    ∀ {n t p l}, ReadsAt σ n t p l → ReadsAt (fun x => (σ x).map f) n t p l := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n below =>
      intro t p l h
      induction h with
      | free unbound => exact .free (by simp [unbound])
      | symbol => exact .symbol
      | grounded => exact .grounded
      | expression => exact .expression
      | argument there _ ih => exact .argument there (ih below)
      | @bound n x u p l value rest _ =>
          exact .bound (u := f u) (by simp [value]) (below n (Nat.lt_succ_self n) (keeps rest))

theorem mem_vars_expression {es : List Atom} {i : ℕ} {e : Atom} (there : es[i]? = some e) :
    ∀ v ∈ vars e, v ∈ vars (.expression es) := by
  intro v inE
  have mem := List.mem_of_getElem? there
  clear there
  rw [vars]
  induction es with
  | nil => cases mem
  | cons a es ih =>
      rw [vars.varsList, List.mem_append]
      rcases List.mem_cons.mp mem with rfl | mem
      · exact .inl inE
      · exact .inr (ih mem)

theorem reaches_expression {es : List Atom} {i : ℕ} {e : Atom} (there : es[i]? = some e) {y : Var}
    (reach : Reaches σ e y) : Reaches σ (.expression es) y := by
  obtain ⟨z, member, rest⟩ := exists_var_of_reaches reach
  exact reaches_of_var (mem_vars_expression there z member) rest

/-- Stores that look alike from a term give it one tree. -/
theorem agree (h : ReadsAt σ n t p l) : AgreeFrom t σ τ → ReadsAt τ n t p l := by
  induction h with
  | free unbound =>
      exact fun same => .free ((same _ (.here (by simp [vars]))).symm.trans unbound)
  | symbol => exact fun _ => .symbol
  | grounded => exact fun _ => .grounded
  | expression => exact fun _ => .expression
  | argument there _ ih =>
      exact fun same => .argument there (ih fun y reach => same y (reaches_expression there reach))
  | bound value _ ih =>
      exact fun same => .bound ((same _ (.here (by simp [vars]))).symm.trans value)
        (ih fun y reach => same y (.through (by simp [vars]) value reach))

end ReadsAt

/-- Rewrite every current and every recorded value. -/
def mapValues (f : Atom → Atom) (L : Bindings) : Bindings :=
  ⟨fun x => (L.store x).map f, L.log.map fun r => ⟨r.1, r.2.map f⟩⟩

theorem rollback_mapValues (f : Atom → Atom) (L : Bindings) (mark : ℕ) :
    ((mapValues f L).rollback restore mark).store =
      fun x => ((L.rollback restore mark).store x).map f := by
  show ((L.log.map _).drop mark).foldr restore _ = fun x => ((L.log.drop mark).foldr restore _ x).map f
  rw [← List.map_drop]
  induction L.log.drop mark with
  | nil => rfl
  | cons r rs ih =>
      rw [List.map_cons, List.foldr_cons, List.foldr_cons, ih]
      funext x
      by_cases same : x = r.1
      · subst same; simp [restore]
      · simp [restore, Function.update_of_ne same]

/-- What the variables without a record are bound to, for every reader. -/
def settled (keep : Var → Bool) (fixed : Subst) : Subst :=
  fun x => if keep x then none else fixed x

section Placed

open Mettapedia.Machines.ObservedUndoLog

variable {I : Type*} (L : Bindings) (mark : I → ℕ) (root : I → Atom)

/-- The variables a reader reaches in its own view. -/
def reads (i : I) (x : Var) : Prop := Reaches (L.rollback restore (mark i)).store (root i) x

/-- **Some variables put in place, the others with their records.**  Take readers, each with a
mark and a root; a selection `keep`; and for each other variable the value that its readers see.
Drop the records outside `keep`, and put the values of those variables in place, `k` passes, in
every root, in every current value and in every recorded value.  Then reclaim what no reader
reaches: `S` is any store that looks like the result to each reader.  Whatever a reader read at
a path, it still reads there. -/
theorem reads_after_collection (keep : Var → Bool) (fixed : Subst)
    (ok : Preserves L mark (reads L mark root) (project L keep fixed) (offset L keep ∘ mark))
    (k : ℕ) (S : Bindings) (reclaimed : ∀ i, AgreeFrom ((subst (settled keep fixed))^[k] (root i))
      ((mapValues (subst (settled keep fixed))^[k] (project L keep fixed)).rollback restore
        (offset L keep (mark i))).store (S.rollback restore (offset L keep (mark i))).store)
    (i : I) {n : ℕ} {p : List ℕ} {l : Label}
    (h : ReadsAt (L.rollback restore (mark i)).store n (root i) p l) :
    ReadsAt (S.rollback restore (offset L keep (mark i))).store n
      ((subst (settled keep fixed))^[k] (root i)) p l := by
  have part : ∀ x u, settled keep fixed x = some u →
      ((project L keep fixed).rollback restore (offset L keep (mark i))).store x = some u := by
    intro x u bound
    rw [rollback_project]
    unfold settled at bound
    split at bound
    · cases bound
    · next gone => simpa [project, gone] using bound
  have projected := h.agree fun x reach => (ok i x reach).symm
  refine ReadsAt.agree ?_ (reclaimed i)
  rw [rollback_mapValues]
  exact ReadsAt.values (fun h => h.iterate part k) (projected.iterate part k)

/-- Values as the theorem asks for them exist exactly when `keep` has every variable that two
readers see with different values. -/
theorem collection_iff (keep : Var → Bool) :
    (∃ fixed, Preserves L mark (reads L mark root) (project L keep fixed) (offset L keep ∘ mark)) ↔
      ∀ x, Varies L mark (reads L mark root) x → keep x = true :=
  can_project_iff L mark _ keep

end Placed

/-- **Sliding.**  Reclaiming everything outside a region that retains the state, and sliding the
survivors and the heap marks down in order, is a step. -/
theorem Config.KeepsViews.slide_step {place : Var → ℕ} {S S' : Bindings} {live : List (Held ℕ)}
    (keeps : Config.KeepsViews ⟨place, S, live⟩) {ρ : Atom} {R : Var → Prop}
    (hold : Retains S ρ (live.map (·.toChoicePoint)) R) (reclaim : Reclaims R S S')
    {retained : Finset ℕ} (kept : ∀ x, R x → place x ∈ retained) :
    Step ⟨place, S, live⟩ ⟨fun x => rank retained (place x), S', live.map fun e =>
      ⟨⟨e.toChoicePoint, rank retained e.frontier⟩, e.store, e.roots⟩⟩ := by
  refine .collect hold reclaim (by rw [List.map_map]; rfl)
    (List.forall_mem_map.mpr fun e mem y reach => ?_) ?_
  · have inMap : e.toChoicePoint ∈ live.map (·.toChoicePoint) := List.mem_map_of_mem mem
    exact (below_mark_iff (kept y (reaches_mem_of_outClosed (hold.rollback_outClosed inMap)
      (hold.saved _ inMap) reach))).mpr (keeps.placed e mem y reach)
  · rw [List.map_map]
    exact List.pairwise_map.mpr (List.Pairwise.imp
      (fun order => ⟨order.1, rank_mono retained order.2⟩) (List.pairwise_map.mp keeps.stack))

/-! ## Copying oldest first -/

/-- What has been copied after the alternatives, oldest first: what the older ones reach, then
what the newest reaches and they do not. -/
def copied (reached : ChoicePoint → List Var) : List (Held ℕ) → List Var
  | [] => []
  | e :: older => copied reached older ++
      (reached e.toChoicePoint).filter (· ∉ copied reached older)

/-- Each alternative gets its new heap mark at the end of what has been copied for it and the
older ones. -/
def remark (reached : ChoicePoint → List Var) : List (Held ℕ) → List (Held ℕ)
  | [] => []
  | e :: older =>
      ⟨⟨e.toChoicePoint, (copied reached (e :: older)).length⟩, e.store, e.roots⟩ ::
        remark reached older

theorem remark_unplaced (reached : ChoicePoint → List Var) (live : List (Held ℕ)) :
    (remark reached live).map Held.unplaced = live.map Held.unplaced := by
  induction live with
  | nil => rfl
  | cons e older ih => simp only [remark, List.map_cons, ih]; rfl

/-- What each alternative reaches lies below its new heap mark, whatever is copied after. -/
theorem remark_placed (reached : ChoicePoint → List Var) (live : List (Held ℕ)) :
    ∀ rest, ∀ e ∈ remark reached live, e.frontier ≤ (copied reached live).length ∧
      ∀ y ∈ reached e.toChoicePoint, (copied reached live ++ rest).idxOf y < e.frontier := by
  induction live with
  | nil => exact fun _ _ mem => absurd mem List.not_mem_nil
  | cons a older ih =>
      intro rest
      refine List.forall_mem_cons.mpr ⟨⟨le_rfl, fun y mem => ?_⟩, fun e mem => ?_⟩
      · have inCopied : y ∈ copied reached (a :: older) := by
          by_cases old : y ∈ copied reached older
          · exact List.mem_append_left _ old
          · exact List.mem_append_right _ (List.mem_filter.mpr ⟨mem, by simpa using old⟩)
        rw [List.idxOf_append_of_mem inCopied]
        exact List.idxOf_lt_length_iff.mpr inCopied
      · obtain ⟨le, below⟩ := ih
          ((reached a.toChoicePoint).filter (· ∉ copied reached older) ++ rest) e mem
        rw [copied, List.append_assoc]
        exact ⟨le.trans (by rw [List.length_append]; exact Nat.le_add_right _ _), below⟩

/-- The new heap marks are in the order of the stack. -/
theorem remark_stacked (reached : ChoicePoint → List Var) {live : List (Held ℕ)}
    (stack : Stacked (live.map (·.toFrontierChoicePoint))) :
    Stacked ((remark reached live).map (·.toFrontierChoicePoint)) := by
  induction live with
  | nil => exact .nil
  | cons a older ih =>
      obtain ⟨newest, stack⟩ := List.pairwise_cons.mp stack
      have marks : ∀ v ∈ (remark reached older).map Held.unplaced, v.1.mark ≤ a.mark := by
        rw [remark_unplaced]
        exact List.forall_mem_map.mpr fun e mem => (newest _ (List.mem_map_of_mem mem)).1
      refine List.pairwise_cons.mpr ⟨List.forall_mem_map.mpr fun e mem =>
        ⟨marks _ (List.mem_map_of_mem mem), (remark_placed reached older [] e mem).1.trans ?_⟩,
        ih stack⟩
      show (copied reached older).length ≤ (copied reached (a :: older)).length
      rw [copied, List.length_append]
      exact Nat.le_add_right _ _

/-- **Copying oldest first.**  Reclaiming everything outside a region that retains the state, and
copying what each retry reaches, the oldest alternative's first, then the `rest`, with each
alternative marked at the end of what has been copied so far, is a step. -/
theorem Config.KeepsViews.oldest_first_step {place : Var → ℕ} {S S' : Bindings}
    {live : List (Held ℕ)} (keeps : Config.KeepsViews ⟨place, S, live⟩) {ρ : Atom}
    {R : Var → Prop} (hold : Retains S ρ (live.map (·.toChoicePoint)) R) (reclaim : Reclaims R S S')
    {reached : ChoicePoint → List Var} (covers : ∀ e ∈ live, ∀ y,
      Reaches (S.rollback restore e.mark).store e.saved y → y ∈ reached e.toChoicePoint)
    (rest : List Var) :
    Step ⟨place, S, live⟩
      ⟨fun y => (copied reached live ++ rest).idxOf y, S', remark reached live⟩ := by
  refine .collect hold reclaim (remark_unplaced reached live) (fun e mem y reach => ?_)
    (remark_stacked reached keeps.stack)
  have all : ∀ v ∈ (remark reached live).map Held.unplaced, ∀ y,
      Reaches (S.rollback restore v.1.mark).store v.1.saved y → y ∈ reached v.1 := by
    rw [remark_unplaced]
    exact List.forall_mem_map.mpr covers
  exact (remark_placed reached live rest e mem).2 y (all _ (List.mem_map_of_mem mem) y reach)

/-- **Following the current bindings.**  When every record since a mark gives back no binding, as
when every write since bound a variable unbound at the mark, what is reached after rolling back
to the mark is reached in the current store. -/
theorem reaches_of_unbinds {L : Bindings} {mark : ℕ}
    (unbinds : ∀ r ∈ L.log.drop mark, r.2 = none) {t : Atom} {y : Var}
    (reach : Reaches (L.rollback restore mark).store t y) : Reaches L.store t y := by
  have sub : ∀ records : List ((_ : Var) × Option Atom), (∀ r ∈ records, r.2 = none) →
      ∀ x u, records.foldr restore L.store x = some u → L.store x = some u := by
    intro records
    induction records with
    | nil => exact fun _ _ _ bound => bound
    | cons r rs ih =>
        intro unbinds x u bound
        rw [List.foldr_cons, restore] at bound
        by_cases same : x = r.1
        · rw [same, Function.update_self, unbinds r List.mem_cons_self] at bound
          cases bound
        · rw [Function.update_of_ne same] at bound
          exact ih (fun s mem => unbinds s (List.mem_cons_of_mem r mem)) x u bound
  induction reach with
  | here member => exact .here member
  | through member bound _ ih => exact .through member (sub _ unbinds _ _ bound) ih

namespace Controls

open Mettapedia.Languages.MeTTa.ChoicePointReclamation.Controls (start a b fu)
open Mettapedia.Machines.ObservedUndoLog

/-- **A view is compared from the roots the retry resumes from.**  With `x := a` when the
alternative is saved, a retry that resumes from `x` and reads it unbound does not keep the view.
From `x` after one substitution pass, which is `a`, the two stores look alike. -/
theorem keepsView_control :
    ¬ KeepsView (start.write "x" (some a)).store (.var "x") start.store (.var "x") ∧
      AgreeFrom ((subst (start.write "x" (some a)).store)^[1] (.var "x"))
        (start.write "x" (some a)).store start.store := by
  refine ⟨fun ⟨_, _, look⟩ => absurd (look "x" (.here (by simp [vars]))) (by decide),
    fun y reach => absurd reach ?_⟩
  rw [show (subst (start.write "x" (some a)).store)^[1] (.var "x") = a by decide]
  exact not_reaches_of_vars_nil (by decide)

/-- Places: `w` at `5`, everything else at `0`. -/
def high (v : Var) : ℕ := if v = "w" then 5 else 0

/-- An alternative saved after `w` was allocated, holding `w`, with the heap mark `6`. -/
def later : Held ℕ := ⟨⟨⟨0, .var "w"⟩, 6⟩, start.store, .var "w"⟩

/-- An older alternative, holding `x`, with the heap mark `3`. -/
def outer : Held ℕ := ⟨⟨⟨0, .var "x"⟩, 3⟩, start.store, .var "x"⟩

/-- **The newest heap mark bounds what may change without a record.**  Both alternatives keep
their views.  A computation that may change the store without a record at or above the older heap
mark `3` can bind `w`, and then the later alternative's view is lost. -/
theorem later_alternative_control :
    Config.KeepsViews ⟨high, start, [later, outer]⟩ ∧
      ∃ T, Continues high 3 0 start T ∧ ¬ Config.KeepsViews ⟨high, T, [later, outer]⟩ := by
  have only : ∀ x y : Var, Reaches start.store (.var x) y → y = x := fun x y reach => by
    simpa [vars] using reaches_unbound (fun _ _ => rfl) reach
  refine ⟨?_, ⟨Function.update start.store "w" (some a), start.log⟩, .above fun v below =>
    Function.update_of_ne (by rintro rfl; exact absurd below (by decide)) _ _, fun keeps => ?_⟩
  · have first : Step ⟨high, start, []⟩ ⟨high, start, [outer]⟩ :=
      .save (fun y reach => by rw [only _ y reach]; decide) (by simp)
    have second : Step ⟨high, start, [outer]⟩ ⟨high, start, [later, outer]⟩ :=
      .save (fun y reach => by rw [only _ y reach]; decide) (by simp [outer])
    exact second.keepsViews (first.keepsViews (keepsViews_nil _ _))
  · obtain ⟨_, _, look⟩ := keeps.views later List.mem_cons_self
    exact absurd (look "w" (.here (by simp [later, vars]))) (by decide)

/-- `x := (f u)`, then `x := a` overwrites it. -/
def overwritten : Bindings := (start.write "x" (some fu)).write "x" (some a)

/-- **After an overwrite the current bindings are not enough.**  An alternative holding `x` is
saved at the mark `1`, before the overwrite, so the record above the mark gives back `(f u)`.
The current bindings reach only `x` from `x`; the retry, rolled back to the mark, reaches `u`. -/
theorem overwrite_control :
    (∃ r ∈ overwritten.log.drop 1, r.2 ≠ none) ∧
      (∀ y, Reaches overwritten.store (.var "x") y → y = "x") ∧
      Reaches (overwritten.rollback restore 1).store (.var "x") "u" := by
  refine ⟨⟨⟨"x", some fu⟩, by decide, by decide⟩, fun y reach => ?_, .through (x := "x") (u := fu)
    (by simp [vars]) (by decide) (.here (by simp [fu, vars, vars.varsList]))⟩
  refine reaches_mem_of_outClosed (L := (· = "x")) (fun z t bound inZ w member => ?_)
    (by simp [vars]) reach
  rw [show z = "x" from inZ, show overwritten.store "x" = some a by decide] at bound
  cases bound
  simp [a, vars] at member

/-- Places: `w`, `x`, `y`, then the rest. -/
def order (v : Var) : ℕ := if v = "w" then 0 else if v = "x" then 1 else if v = "y" then 2 else 3

/-- `w := a`, logged. -/
def wBound : Bindings := start.write "w" (some a)

/-- `w`'s binding is reclaimed; its record is still in the log. -/
def wReclaimed : Bindings := ⟨start.store, wBound.log⟩

/-- Then `y := b`, logged. -/
def yBound : Bindings := wReclaimed.write "y" (some b)

/-- **A run with an alternative saved between two collections.**  `w := a`; an alternative
holding `x` is saved; a collection reclaims `w`'s binding and slides `x`, `y` and the heap mark
down; `y := b`; an alternative holding `y` is saved; a copy substitutes `b` for `y`, drops the
log, reclaims `y`'s binding and copies oldest first.  The store is empty again, and both
alternatives are retried: the newer resumes from `b`, which `y` was when it was saved, and the
older from `x`. -/
theorem run_control : ∃ (place : Var → ℕ) (newer older : Held ℕ),
    Relation.ReflTransGen Step ⟨order, start, []⟩ ⟨place, start, [newer, older]⟩ ∧
      Relation.ReflTransGen Step ⟨place, start, [newer, older]⟩ ⟨place, start, []⟩ ∧
      (newer.store = yBound.store ∧ newer.roots = .var "y" ∧ newer.saved = b) ∧
      (older.store = wBound.store ∧ older.roots = .var "x" ∧ older.saved = .var "x") := by
  have xOnly : ∀ {σ : Subst}, σ "x" = none → ∀ y, Reaches σ (.var "x") y → y = "x" :=
    fun unbound y reach => by simpa [vars] using reaches_unbound (by simpa [vars]) reach
  have yOnly : ∀ y, Reaches yBound.store (.var "y") y → y = "y" := fun y reach => by
    refine reaches_mem_of_outClosed (L := (· = "y")) (fun z t bound inZ w member => ?_)
      (by simp [vars]) reach
    rw [show z = "y" from inZ, show yBound.store "y" = some b by decide] at bound
    cases bound
    simp [b, vars] at member
  have run : Relation.ReflTransGen Step ⟨order, start, []⟩
      ⟨order, wBound, [⟨⟨⟨1, .var "x"⟩, 2⟩, wBound.store, .var "x"⟩]⟩ :=
    .tail (.single (.continues (top := 0) (base := 0) (by simp)
      (.nested (.push (Logged.write_undoes start "w" (some a))))))
      (.save (fun y reach => by rw [xOnly (by decide) y reach]; decide) (by simp))
  have keeps := keepsViews_of_run (keepsViews_nil _ _) run
  have run := run.tail (keeps.slide_step (ρ := .var "y") (R := fun v => v = "x" ∨ v = "y")
    (S' := wReclaimed) (retained := {1, 2})
    { roots := by simp [vars]
      saved := by simp [vars]
      current := fun z t bound inZ => by
        rcases inZ with rfl | rfl <;> exact absurd bound (by simp [wBound, start, Logged.write,
          SubstitutionAlgebra.empty])
      restored := List.forall_mem_singleton.mpr fun r mem => absurd mem List.not_mem_nil }
    ⟨rfl, fun x inX => by rcases inX with rfl | rfl <;> decide⟩
    (fun x inX => by rcases inX with rfl | rfl <;> decide))
  have run := run.tail (.continues (top := 1) (base := 1)
    (List.forall_mem_map.mpr (List.forall_mem_singleton.mpr ⟨le_rfl, by decide⟩))
    (.nested (.push (Logged.write_undoes wReclaimed "y" (some b)))))
  have run := run.tail (.save (ρ := .var "y") (h := 2)
    (fun y reach => by rw [yOnly y reach]; decide)
    (List.forall_mem_map.mpr (List.forall_mem_singleton.mpr (by decide))))
  have run := run.tail (.substitute 1 0 (List.forall_mem_cons.mpr
    ⟨fun _ _ r mem => absurd mem List.not_mem_nil,
      List.forall_mem_map.mpr (List.forall_mem_singleton.mpr fun y reach r mem => by
        rw [xOnly (by decide) y reach, List.mem_singleton.mp mem]
        decide)⟩))
  have keeps := keepsViews_of_run (keepsViews_nil _ _) run
  have run := run.tail (keeps.oldest_first_step (ρ := b) (R := (· = "x")) (S' := start)
    (reached := fun c => vars c.saved)
    { roots := by simp [b, vars]
      saved := List.forall_mem_cons.mpr
        ⟨(by decide : ∀ v ∈ vars ((subst yBound.store)^[1] (.var "y")), v = "x"),
          List.forall_mem_singleton.mpr
            (by decide : ∀ v ∈ vars ((subst yBound.store)^[1] (.var "x")), v = "x")⟩
      current := fun z t bound inZ => by
        rw [show z = "x" from inZ] at bound
        exact absurd ((show yBound.store "x" = none by decide).symm.trans bound) (by simp)
      restored := fun _ _ r mem => absurd mem (by simp) }
    ⟨rfl, fun x inX => by rw [show x = "x" from inX]; decide⟩
    (List.forall_mem_cons.mpr ⟨fun _ reach => reaches_unbound (by decide) reach,
      List.forall_mem_singleton.mpr fun _ reach => reaches_unbound (by decide) reach⟩) [])
  exact ⟨_, _, _, run, .tail (.single (.retry (τ := start.store) fun _ _ => rfl))
    (.retry (τ := start.store) fun _ _ => rfl), ⟨rfl, rfl, by decide⟩, rfl, rfl, by decide⟩

/-- `u := b`, an alternative is saved, `x := a`. -/
def placed : Bindings := (start.write "u" (some b)).write "x" (some a)

/-- The alternative and the computation both hold `(x u)`. -/
def pair : Atom := .expression [.var "x", .var "u"]

/-- The alternative reads at the first mark, the computation at the end of the log. -/
def readAt (now : Bool) : ℕ := if now then 2 else 1

/-- **One variable in place, the other with its record.**  Both readers see `u := b`, and only
the computation sees `x := a`.  So `x` keeps its record, `u` goes from the store and from the
log, and both hold `(x b)`.  The computation still reads `a` and `b` there, and the alternative
reads the free `x` and `b`. -/
theorem placed_control :
    let keep : Var → Bool := (· == "x")
    let fixed : Subst := fun v => if v = "u" then some b else none
    let S := project placed keep fixed
    Preserves placed readAt (reads placed readAt fun _ => pair) S (offset placed keep ∘ readAt) ∧
      subst (settled keep fixed) pair = .expression [.var "x", b] ∧
      S.log.length = 1 ∧ S.store "x" = some a ∧ (S.rollback restore 0).store "x" = none := by
  refine ⟨(project_preserves_iff _ _ _ _ _).2 fun i v read gone => ?_, by decide, by decide,
    by decide, by decide⟩
  have mem : v = "x" ∨ v = "u" := by
    obtain ⟨z, inPair, rest⟩ := exists_var_of_reaches read
    have bound : ∀ w t, (placed.rollback restore (readAt i)).store w = some t → vars t = [] := by
      intro w t found
      have old : ∀ w t, placed.store w = some t → vars t = [] := by
        intro w t found
        simp only [placed, Logged.write, start, SubstitutionAlgebra.empty] at found
        by_cases atX : w = "x"
        · subst atX; rw [Function.update_self] at found; cases found; rfl
        · rw [Function.update_of_ne atX] at found
          by_cases atU : w = "u"
          · subst atU; rw [Function.update_self] at found; cases found; rfl
          · rw [Function.update_of_ne atU] at found; cases found
      cases i with
      | true => exact old w t found
      | false =>
        by_cases atX : w = "x"
        · have free : (placed.rollback restore (readAt false)).store "x" = none := by decide
          rw [atX, free] at found
          cases found
        · refine old w t (Eq.trans ?_ found)
          exact (Function.update_of_ne atX _ _).symm
    cases rest with
    | here inZ => rw [List.mem_singleton.1 inZ]; simpa [pair, vars, vars.varsList] using inPair
    | through inZ found rest => exact absurd rest (not_reaches_of_vars_nil (bound _ _ found))
  rcases mem with rfl | rfl
  · cases gone
  · cases i <;> decide

/-- **Without the record of `x` one of the two reads something else**, whatever value is put in
its place. -/
theorem unplaced_control : ¬ ∃ fixed, Preserves placed readAt (reads placed readAt fun _ => pair)
    (project placed (fun _ => false) fixed) (offset placed (fun _ => false) ∘ readAt) := fun ok =>
  absurd ((collection_iff placed readAt (fun _ => pair) _).1 ok "x"
    ⟨true, false, .here (by decide), .here (by decide), by decide⟩) (by decide)

end Controls

#print axioms KeepsView.refl
#print axioms KeepsView.agree
#print axioms KeepsView.substitute
#print axioms KeepsView.trans
#print axioms KeepsView.readback
#print axioms keepsViews_nil
#print axioms keepsViews_of_stacked
#print axioms rollback_continues
#print axioms Config.KeepsViews.of_agree
#print axioms Step.keepsViews
#print axioms keepsViews_of_run
#print axioms retry_keeps_view
#print axioms retries_run
#print axioms Config.KeepsViews.bind_step
#print axioms Config.KeepsViews.projectLog
#print axioms Config.KeepsViews.minimum_history
#print axioms ReadsAt.unique
#print axioms reads_after_collection
#print axioms collection_iff
#print axioms Config.KeepsViews.slide_step
#print axioms remark_unplaced
#print axioms remark_placed
#print axioms remark_stacked
#print axioms Config.KeepsViews.oldest_first_step
#print axioms reaches_of_unbinds
#print axioms Controls.keepsView_control
#print axioms Controls.later_alternative_control
#print axioms Controls.overwrite_control
#print axioms Controls.run_control
#print axioms Controls.placed_control
#print axioms Controls.unplaced_control

end Mettapedia.Languages.MeTTa.CollectionsBetweenRetries
