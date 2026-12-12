module

public import Mettapedia.GSLT.Dynamics.EpochScopedSweep
public import Mettapedia.Machines.MovingCollectionForwarding

/-!
# Relocating one holder's private storage

Location is a representation of a logical cell identity. Moving private cells forwards their
children to their new locations, keeping references to pinned epochs at the old locations.
The sweep chooses retired epochs from the same census that includes the holder's loan frames.
The result has exactly the relocated reachable graph of the swept universe, not just equal
unfolded values. Other owners and shared epochs need no pointer rewrite.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.EpochReclamation.LoanFrames.ScopedSweep.Universe

open Mettapedia.Machines
open Mettapedia.GSLT.Dynamics.StoreReachability (Store Reach)

variable {Address Owner Slot Label : Type} [DecidableEq Owner]

abbrev Physical (Address Label : Type) := MovingCollectionHolders.Heap Address Label

structure Represents (d : Universe Address Owner Slot) (h : Physical Address Label) : Prop where
  edges : ∀ a b, MovingCollectionHolders.Edge h a b ↔ d.state.loans.visible.pointsTo a b
  allocated : ∀ a, Reach d.state.loans.visible.store a → h a ≠ none

def moves (d : Universe Address Owner Slot) (owner : Owner) (a : Address) : Bool :=
  match d.state.loans.heap.region a with
  | .owned o => decide (o = owner)
  | .static | .epoch _ => false

def drops (d : Universe Address Owner Slot) (a : Address) : Bool :=
  match d.state.loans.heap.region a with
  | .epoch e => decide (e ∈ d.queue)
  | .owned _ | .static => false

def location (d : Universe Address Owner Slot) (owner : Owner) : Address → Address ⊕ Address :=
  MovingCollectionHolders.placement (d.moves owner)

def heapAfter (d : Universe Address Owner Slot) (owner : Owner) (h : Physical Address Label) :
    Physical (Address ⊕ Address) Label :=
  MovingCollectionHolders.forward h (d.moves owner) d.drops

def located (d : Universe Address Owner Slot) (owner : Owner) (h : Physical Address Label) :
    Store (Address ⊕ Address) where
  root addr := ∃ c, d.sweep.state.loans.visible.store.root c ∧ d.location owner c = addr
  pointsTo := MovingCollectionHolders.Edge (d.heapAfter owner h)

theorem drops_no_live_cell {d : Universe Address Owner Slot} (ok : d.state.loans.Sound)
    {a : Address} (reachable : Reach d.state.loans.visible.store a) : d.drops a = false := by
  cases tag : d.state.loans.heap.region a with
  | static => simp [drops, tag]
  | owned owner => simp [drops, tag]
  | epoch e =>
    have notQueued : e ∉ d.queue := fun queued =>
      Heap.freeable_unreachable (LoanFrames.State.visible_sound ok) (d.queue_safe e queued) reachable tag
    simp [drops, tag, notQueued]

theorem static_or_foreign_children_stay {d : Universe Address Owner Slot} (ok : d.state.loans.Sound)
    (owner : Owner) {a b : Address} (fixed : d.moves owner a = false)
    (edge : d.state.loans.visible.pointsTo a b) : d.moves owner b = false := by
  have bound := LoanFrames.State.visible_sound ok
  cases tag : d.state.loans.heap.region a with
  | static =>
    have child : d.state.loans.heap.region b = .static := bound.staticClosed edge tag
    simp [moves, child]
  | epoch epoch =>
    have child : d.state.loans.heap.region b = .epoch epoch ∨ d.state.loans.heap.region b = .static :=
      bound.epochClosed edge tag
    rcases child with child | child <;> simp [moves, child]
  | owned other =>
    have different : other ≠ owner := by simpa [moves, tag] using fixed
    have child := bound.ownedBounded edge tag
    rcases child with child | child | ⟨e, child, _⟩ <;>
      change d.state.loans.heap.region b = _ at child <;> simp [moves, child, different]

theorem foreign_roots_keep_location {d : Universe Address Owner Slot} (ok : d.state.loans.Sound)
    {owner other : Owner} (different : other ≠ owner) (live : d.state.loans.heap.live other)
    {a : Address} (rooted : d.state.loans.visible.ownerRoot other a) : d.location owner a = .inl a := by
  have child := (LoanFrames.State.visible_sound ok).ownerRoots live rooted
  rcases child with child | child | ⟨e, child, _⟩ <;>
    change d.state.loans.heap.region a = _ at child <;>
    simp [location, MovingCollectionHolders.placement, moves, child, different]

theorem foreign_entry_unchanged {d : Universe Address Owner Slot} (ok : d.state.loans.Sound)
    {h : Physical Address Label} (physical : Represents d h) (owner : Owner) {a : Address}
    (fixed : d.moves owner a = false) (reachable : Reach d.state.loans.visible.store a) :
    d.heapAfter owner h (.inl a) = (h a).map (fun entry => (entry.1, entry.2.map Sum.inl)) :=
  MovingCollectionHolders.forward_fixed_entry h _ _ fixed (drops_no_live_cell ok reachable)
    (fun _ edge => static_or_foreign_children_stay ok owner fixed ((physical.edges _ _).mp edge))

private theorem reachable_along {d : Universe Address Owner Slot} {h : Physical Address Label}
    (physical : Represents d h) {a b : Address} (reachable : Reach d.state.loans.visible.store a)
    (path : Relation.ReflTransGen (MovingCollectionHolders.Edge h) a b) :
    Reach d.state.loans.visible.store b := by
  induction path with
  | refl => exact reachable
  | tail _ edge prior => exact .step prior ((physical.edges _ _).mp edge)

theorem unfolds_and_never_dangles {d : Universe Address Owner Slot} (ok : d.state.loans.Sound)
    {h : Physical Address Label} (physical : Represents d h) (owner : Owner) {a : Address}
    (reachable : Reach d.state.loans.visible.store a) (depth : Nat) :
    let view := MovingCollectionHolders.unfold (d.heapAfter owner h) depth (d.location owner a)
    view = MovingCollectionHolders.unfold h depth a ∧ ¬ view.Dangles := by
  have exactView : MovingCollectionHolders.unfold (d.heapAfter owner h) depth (d.location owner a) =
      MovingCollectionHolders.unfold h depth a :=
    MovingCollectionHolders.forward_unfold h (d.moves owner) d.drops depth a
      (fun b along lost => Bool.noConfusion ((drops_no_live_cell ok (reachable_along physical reachable along)).symm.trans lost.1))
  refine ⟨exactView, ?_⟩
  rw [exactView]
  exact MovingCollectionHolders.not_dangles_of_allocated h depth a
    (fun b along => physical.allocated b (reachable_along physical reachable along))

theorem sharing_exact (d : Universe Address Owner Slot) (owner : Owner) (a b : Address) :
    d.location owner a = d.location owner b ↔ a = b :=
  ⟨fun same => MovingCollectionHolders.placement_injective (d.moves owner) same, congrArg _⟩

theorem reflects_reachable {d : Universe Address Owner Slot} (ok : d.state.loans.Sound)
    {h : Physical Address Label} (physical : Represents d h) (owner : Owner) {addr : Address ⊕ Address} :
    Reach (d.located owner h) addr ↔
    ∃ a, Reach d.sweep.state.loans.visible.store a ∧ d.location owner a = addr := by
  have ⟨roots, survivingEdges⟩ := d.state.loans.reap_graph d.queue ok d.queue_safe
  have reachable := (d.state.loans.reap_safe d.queue ok d.queue_safe).2
  constructor
  · intro live
    have reflected : ∃ a, Reach d.state.loans.visible.store a ∧ d.location owner a = addr := by
      refine Reach.reflect (d.location owner) ?_ ?_ live
      · rintro r ⟨original, rooted, moved⟩
        exact ⟨original, (roots original).mp rooted, moved⟩
      · intro a b edge
        have kept : d.drops a = false ∨ d.moves owner a = true := by
          cases drop : d.drops a
          · exact .inl rfl
          cases move : d.moves owner a
          · obtain ⟨entry, present, _⟩ := edge
            change d.heapAfter owner h (d.location owner a) = some entry at present
            rw [heapAfter, location, MovingCollectionHolders.forward_placed_none h _ _ drop move] at present
            cases present
          · exact .inr rfl
        obtain ⟨old, linked, moved⟩ := (MovingCollectionHolders.forward_edge h _ _ kept).mp edge
        exact ⟨old, (physical.edges _ _).mp linked, moved⟩
    obtain ⟨a, live, same⟩ := reflected
    exact ⟨a, (reachable a).mpr live, same⟩
  · rintro ⟨a, live, rfl⟩
    change Reach (d.state.loans.reap d.queue).visible.store a at live
    induction live with
    | root rooted => exact .root ⟨_, rooted, rfl⟩
    | @step source child prior edge ih =>
      have old := (reachable source).mp prior
      have linked : d.state.loans.visible.pointsTo source child := (survivingEdges source child old).mp edge
      exact .step ih ((MovingCollectionHolders.forward_edge h _ _ (.inl (drops_no_live_cell ok old))).mpr
        ⟨child, (physical.edges _ _).mpr linked, rfl⟩)

end Mettapedia.GSLT.Dynamics.EpochReclamation.LoanFrames.ScopedSweep.Universe

namespace Mettapedia.GSLT.Dynamics.EpochReclamation.LoanFrames.ScopedSweep

open Mettapedia.Machines

variable {Address Owner Slot Label U : Type} [DecidableEq Owner] [DecidableEq U]

/-- The stationary embedding changes only the address type, not any object or reference. -/
def stationary (h : Universe.Physical Address Label) : Universe.Physical (Address ⊕ Address) Label :=
  fun address => match address with
    | .inl a => (h a).map fun entry => (entry.1, entry.2.map Sum.inl)
    | .inr _ => none

/-- An admitted moving offer does the sweep and relocation together. One guard selects one
universe and a listed holder; a nonselected universe does not participate in either action. -/
def offerMove (active : Option U) (quiet guarded : Bool) (target : U) (owner : Owner)
    (world : U → Universe Address Owner Slot) (heaps : U → Universe.Physical Address Label) :
    U → Universe Address Owner Slot × Universe.Physical (Address ⊕ Address) Label :=
  let old := fun u => (world u, stationary (heaps u))
  if active = some target ∧ quiet = true ∧ guarded = true ∧ owner ∈ (world target).census.owners then
    Function.update old target ((world target).sweep, (world target).heapAfter owner (heaps target))
  else old

theorem offerMove_other (active : Option U) (quiet guarded : Bool) (target other : U) (owner : Owner)
    (world : U → Universe Address Owner Slot) (heaps : U → Universe.Physical Address Label)
    (different : other ≠ target) :
    offerMove active quiet guarded target owner world heaps other = (world other, stationary (heaps other)) := by
  simp only [offerMove]
  split_ifs <;> simp [Function.update_of_ne different]

theorem offerMove_refused (active : Option U) (quiet guarded : Bool) (target : U) (owner : Owner)
    (world : U → Universe Address Owner Slot) (heaps : U → Universe.Physical Address Label)
    (refused : ¬ (active = some target ∧ quiet = true ∧ guarded = true ∧ owner ∈ (world target).census.owners)) :
    offerMove active quiet guarded target owner world heaps = fun u => (world u, stationary (heaps u)) := by
  simp [offerMove, refused]

theorem offerMove_admitted (target : U) (owner : Owner) (world : U → Universe Address Owner Slot)
    (heaps : U → Universe.Physical Address Label) (listed : owner ∈ (world target).census.owners) :
    offerMove (some target) true true target owner world heaps target =
      (offer (some target) true true target world target, (world target).heapAfter owner (heaps target)) := by
  simp [offerMove, offer, listed]

end Mettapedia.GSLT.Dynamics.EpochReclamation.LoanFrames.ScopedSweep
