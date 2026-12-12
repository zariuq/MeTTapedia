module

public import Mettapedia.GSLT.Dynamics.EpochSweepAccounting
public import Mettapedia.Machines.RememberedSetTrace

/-!
# Scoped loans of epoch values

A suspended continuation still owns its roots. Another continuation can borrow an epoch value
by adding a frame of roots and private references. The borrow has its own epoch obligation, so
releasing the lender is not permission to reclaim the value. Returning to a mark removes the
actual roots, references and obligations of the discarded frames, not just their epoch numbers.
Permanent roots and lower frames survive that rollback.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.EpochReclamation.LoanFrames

open Mettapedia.GSLT.Dynamics.StoreReachability (Reach)
open SweepAccounting (Census)

variable {Cell Owner : Type}

structure Reference (Cell : Type) where
  source : Cell
  target : Cell
  epoch : Nat

structure Frame (Cell : Type) where
  roots : List (Cell × Nat)
  references : List (Reference Cell)

def Frame.targets (frame : Frame Cell) : List (Cell × Nat) :=
  frame.roots ++ frame.references.map fun ref => (ref.target, ref.epoch)

structure State (Cell Owner : Type) where
  heap : Heap Cell Owner
  frames : Owner → List (Frame Cell)
  ready : Owner → Bool

namespace State

def scopedRoot (s : State Cell Owner) (o : Owner) (c : Cell) : Prop :=
  ∃ frame ∈ s.frames o, (∃ e, (c, e) ∈ frame.roots) ∨ ∃ ref ∈ frame.references, ref.source = c

def scopedEdge (s : State Cell Owner) (c d : Cell) : Prop :=
  ∃ o, ∃ frame ∈ s.frames o, ∃ ref ∈ frame.references, ref.source = c ∧ ref.target = d

def scopedHold (s : State Cell Owner) (o : Owner) (e : Nat) : Prop :=
  ∃ frame ∈ s.frames o, ∃ c, (c, e) ∈ frame.targets

def visible (s : State Cell Owner) : Heap Cell Owner where
  region := s.heap.region
  pointsTo c d := s.heap.pointsTo c d ∨ s.scopedEdge c d
  staticRoot := s.heap.staticRoot
  slot := s.heap.slot
  ownerRoot o c := s.heap.ownerRoot o c ∨ s.scopedRoot o c
  live := s.heap.live
  current := s.heap.current
  holds o e := s.heap.holds o e ∨ s.scopedHold o e

structure Sound (s : State Cell Owner) : Prop where
  base : s.heap.WellFormed
  liveFrame : ∀ o frame, frame ∈ s.frames o → s.heap.live o
  roots : ∀ o frame, frame ∈ s.frames o → ∀ c e, (c, e) ∈ frame.roots → s.heap.region c = .epoch e
  references : ∀ o frame, frame ∈ s.frames o → ∀ ref ∈ frame.references,
    s.heap.region ref.source = .owned o ∧ s.heap.region ref.target = .epoch ref.epoch

private theorem extended_target {s : State Cell Owner} {o : Owner} {c : Cell}
    (old : s.heap.OwnerTarget o c) : s.visible.OwnerTarget o c := by
  rcases old with static | owned | ⟨e, shares, held⟩
  · exact .inl static
  · exact .inr (.inl owned)
  · exact .inr (.inr ⟨e, shares, .inl held⟩)

theorem frame_holds {s : State Cell Owner} {owner : Owner} {frame : Frame Cell}
    (present : frame ∈ s.frames owner) {c : Cell} {e : Nat} (ref : (c, e) ∈ frame.targets) :
    s.visible.holds owner e := .inr ⟨frame, present, c, ref⟩

private theorem scoped_target {s : State Cell Owner} (ok : s.Sound) {o : Owner} {c : Cell}
    (root : s.scopedRoot o c) : s.visible.OwnerTarget o c := by
  obtain ⟨frame, present, ⟨e, anchor⟩ | ⟨ref, link, rfl⟩⟩ := root
  · exact .inr (.inr ⟨e, ok.roots o frame present c e anchor,
      frame_holds present (List.mem_append_left _ anchor)⟩)
  · exact .inr (.inl (ok.references o frame present ref link).1)

private theorem scoped_edge_regions {s : State Cell Owner} (ok : s.Sound) {c d : Cell}
    (edge : s.scopedEdge c d) : ∃ o e, s.heap.region c = .owned o ∧
      s.heap.region d = .epoch e ∧ s.visible.holds o e := by
  obtain ⟨o, frame, present, ref, written, rfl, rfl⟩ := edge
  exact ⟨o, ref.epoch, (ok.references o frame present ref written).1,
    (ok.references o frame present ref written).2,
    frame_holds present (List.mem_append_right _ (List.mem_map_of_mem written))⟩

theorem visible_sound {s : State Cell Owner} (ok : s.Sound) : s.visible.WellFormed where
  staticClosed edge static := by
    rcases edge with base | added
    · exact ok.base.staticClosed base static
    · obtain ⟨_, _, owned, _, _⟩ := scoped_edge_regions ok added
      cases owned.symm.trans static
  epochClosed edge epoch := by
    rcases edge with base | added
    · exact ok.base.epochClosed base epoch
    · obtain ⟨_, _, owned, _, _⟩ := scoped_edge_regions ok added
      cases owned.symm.trans epoch
  staticRoots := ok.base.staticRoots
  slotsCurrent := ok.base.slotsCurrent
  ownerRoots live root := root.elim (fun h => extended_target (ok.base.ownerRoots live h)) (scoped_target ok)
  ownedBounded edge own := by
    rcases edge with base | added
    · exact extended_target (ok.base.ownedBounded base own)
    · obtain ⟨owner, epoch, owned, target, hold⟩ := scoped_edge_regions ok added
      have same := Region.owned.inj (owned.symm.trans own)
      exact .inr (.inr ⟨epoch, target, same ▸ hold⟩)

theorem frame_reaches {s : State Cell Owner} {owner : Owner} {frame : Frame Cell}
    (activeOrPaused : s.heap.live owner) (installed : frame ∈ s.frames owner)
    {c : Cell} {e : Nat} (borrowed : (c, e) ∈ frame.targets) : Reach s.visible.store c := by
  rcases List.mem_append.mp borrowed with anchor | written
  · exact .root (.inr (.inr ⟨owner, activeOrPaused, .inr ⟨frame, installed, .inl ⟨e, anchor⟩⟩⟩))
  · obtain ⟨ref, listed, eq⟩ := List.mem_map.mp written
    have target := congrArg Prod.fst eq
    have root : Reach s.visible.store ref.source :=
      .root (.inr (.inr ⟨owner, activeOrPaused, .inr ⟨frame, installed, .inr ⟨ref, listed, rfl⟩⟩⟩))
    exact .step root (.inr ⟨owner, frame, installed, ref, listed, rfl, target⟩)

/-- A borrower may use another owner's reachable epoch values, but cannot install a
cross-owner private pointer. The certificate describes the new frame's actual graph. -/
structure Loan (s : State Cell Owner) (lender borrower : Owner) (frame : Frame Cell) : Prop where
  lenderLive : s.heap.live lender
  borrowerLive : s.heap.live borrower
  available : ∀ c e, (c, e) ∈ frame.targets → s.visible.ownerRoot lender c ∧ s.heap.region c = .epoch e
  privateSources : ∀ ref ∈ frame.references, s.heap.region ref.source = .owned borrower

def canRun (s : State Cell Owner) (o : Owner) : Prop := s.heap.live o ∧ s.ready o = true

variable [DecidableEq Owner]

def suspend (s : State Cell Owner) (o : Owner) : State Cell Owner :=
  { s with ready := Function.update s.ready o false }

def resume (s : State Cell Owner) (o : Owner) : State Cell Owner :=
  { s with ready := Function.update s.ready o true }

theorem suspend_quiet (s : State Cell Owner) (o : Owner) : ¬ (s.suspend o).canRun o := by
  simp [canRun, suspend]

theorem resume_runs (s : State Cell Owner) (o : Owner) (notDetached : s.heap.live o) : (s.resume o).canRun o := by
  simp [canRun, resume, notDetached]

theorem suspend_keeps_heap (s : State Cell Owner) (o : Owner) : (s.suspend o).visible = s.visible := rfl
theorem resume_keeps_heap (s : State Cell Owner) (o : Owner) : (s.resume o).visible = s.visible := rfl

def pushLoan (s : State Cell Owner) (o : Owner) (frame : Frame Cell) : State Cell Owner :=
  { s with frames := Function.update s.frames o (frame :: s.frames o) }

private theorem installed_or_prior {s : State Cell Owner} {host owner : Owner} {frame f : Frame Cell}
    (present : f ∈ (s.pushLoan host frame).frames owner) : (owner = host ∧ f = frame) ∨ f ∈ s.frames owner := by
  by_cases same : owner = host
  · subst owner
    simp [pushLoan] at present
    exact present.imp (fun here => ⟨rfl, here⟩) id
  · exact .inr (by simpa [pushLoan, Function.update_of_ne same] using present)

theorem push_sound {s : State Cell Owner} (ok : s.Sound) {lender host : Owner} {frame : Frame Cell}
    (permitted : s.Loan lender host frame) : (s.pushLoan host frame).Sound where
  base := ok.base
  liveFrame owner f present := by
    rcases installed_or_prior present with ⟨rfl, rfl⟩ | old
    · exact permitted.borrowerLive
    · exact ok.liveFrame owner f old
  roots owner f present c epoch read := by
    rcases installed_or_prior present with ⟨rfl, rfl⟩ | old
    · exact (permitted.available c epoch (List.mem_append_left _ read)).2
    · exact ok.roots owner f old c epoch read
  references owner f present ref link := by
    rcases installed_or_prior present with ⟨rfl, rfl⟩ | old
    · exact ⟨permitted.privateSources ref link,
        (permitted.available _ _ (List.mem_append_right _ (List.mem_map_of_mem link))).2⟩
    · exact ok.references owner f old ref link

/-- Release exactly the frames above a saved depth, including each reference installed
only in those frames. Existing heap edges are not swept by this operation. -/
def restore (s : State Cell Owner) (o : Owner) (depth : Nat) : State Cell Owner :=
  { s with frames := Function.update s.frames o ((s.frames o).drop ((s.frames o).length - depth)) }

theorem restores_tail (s : State Cell Owner) (o : Owner) (higher saved : List (Frame Cell))
    (atMark : s.frames o = higher ++ saved) : (s.restore o saved.length).frames o = saved := by
  simp [restore, atMark]

private theorem restore_sub {s : State Cell Owner} {host owner : Owner} {depth : Nat} {f : Frame Cell}
    (present : f ∈ (s.restore host depth).frames owner) : f ∈ s.frames owner := by
  by_cases same : owner = host
  · subst owner
    exact List.mem_of_mem_drop (by simpa [restore] using present)
  · exact (by simpa [restore, Function.update_of_ne same] using present)

theorem restore_sound {s : State Cell Owner} (ok : s.Sound) (host : Owner) (depth : Nat) :
    (s.restore host depth).Sound where
  base := ok.base
  liveFrame owner f present := ok.liveFrame owner f (restore_sub present)
  roots owner f present c epoch read := ok.roots owner f (restore_sub present) c epoch read
  references owner f present ref link := ok.references owner f (restore_sub present) ref link

def detach (s : State Cell Owner) (o : Owner) : State Cell Owner :=
  { heap := s.heap.exit o, frames := Function.update s.frames o [], ready := Function.update s.ready o false }

private theorem detach_only_other {s : State Cell Owner} {gone o : Owner} {f : Frame Cell}
    (inside : f ∈ (s.detach gone).frames o) : o ≠ gone ∧ f ∈ s.frames o := by
  by_cases same : o = gone
  · subst o
    simp [detach] at inside
  · exact ⟨same, by simpa [detach, Function.update_of_ne same] using inside⟩

theorem detach_sound {s : State Cell Owner} (ok : s.Sound) (gone : Owner) : (s.detach gone).Sound where
  base := Heap.exit_wellFormed ok.base gone
  liveFrame o f inside := ⟨ok.liveFrame o f (detach_only_other inside).2, (detach_only_other inside).1⟩
  roots o f inside c e read := ok.roots o f (detach_only_other inside).2 c e read
  references o f inside ref link := ok.references o f (detach_only_other inside).2 ref link

theorem detached_cannot_resume (s : State Cell Owner) (o : Owner) : ¬ ((s.detach o).resume o).canRun o := by
  rintro ⟨⟨_, notSame⟩, _⟩
  exact notSame rfl

theorem loan_outlives_lender {s : State Cell Owner} {lender host : Owner} {frame : Frame Cell}
    (borrowed : s.Loan lender host frame) (separate : host ≠ lender) {c : Cell} {e : Nat}
    (atTarget : (c, e) ∈ frame.targets) :
    let later := (s.pushLoan host frame).detach lender
    Reach later.visible.store c ∧ ¬ later.visible.Freeable e := by
  let later := (s.pushLoan host frame).detach lender
  have listed : frame ∈ later.frames host := by
    simp [later, detach, pushLoan, Function.update_of_ne separate]
  have stillLive : later.heap.live host := ⟨borrowed.borrowerLive, separate⟩
  exact ⟨frame_reaches stillLive listed atTarget,
    fun free => free.2 host stillLive (frame_holds listed atTarget)⟩

omit [DecidableEq Owner] in
/-- Include borrowed obligations in the same finite holder census as permanent obligations. -/
def census (s : State Cell Owner) (underlying : Census s.heap) : Census s.visible where
  owners := underlying.owners
  epochs o := underlying.epochs o ∪ ((s.frames o).flatMap fun frame => frame.targets.map Prod.snd).toFinset
  live_exact := underlying.live_exact
  held_exact o live e := by
    simp only [Finset.mem_union, underlying.held_exact o live, List.mem_toFinset, List.mem_flatMap, List.mem_map]
    exact or_congr Iff.rfl ⟨fun ⟨f, listed, ⟨c, held⟩, member, equal⟩ =>
      ⟨f, listed, c, equal ▸ member⟩, fun ⟨f, listed, c, member⟩ => ⟨f, listed, (c, e), member, rfl⟩⟩

omit [DecidableEq Owner] in
/-- The frames do not create old-to-young edges when private allocation is young. In this
case their private writes use the existing remembered set without adding entries. -/
theorem remembered_iff {s : State Cell Owner} (ok : s.Sound) (old remembered : Cell → Prop)
    (privateYoung : ∀ c o, s.heap.region c = .owned o → ¬ old c) :
    Mettapedia.Machines.RememberedSetTrace.Barrier s.visible.pointsTo old remembered ↔
      Mettapedia.Machines.RememberedSetTrace.Barrier s.heap.pointsTo old remembered := by
  constructor
  · intro law a b connected
    exact law a b (.inl connected)
  · intro law a b connected prior newer
    rcases connected with base | added
    · exact law a b base prior newer
    · obtain ⟨o, _, owned, _, _⟩ := scoped_edge_regions ok added
      exact (privateYoung a o owned prior).elim

omit [DecidableEq Owner] in
private theorem borrowed_epoch_ne {s : State Cell Owner} (ok : s.Sound) {epoch : Nat}
    (free : s.visible.Freeable epoch) {o : Owner} {frame : Frame Cell}
    (present : frame ∈ s.frames o) {c : Cell} {e : Nat} (ref : (c, e) ∈ frame.targets) : e ≠ epoch := by
  rintro rfl
  exact free.2 o (ok.liveFrame o frame present) (frame_holds present ref)

omit [DecidableEq Owner] in
private theorem root_survives {s : State Cell Owner} (ok : s.Sound) {epoch : Nat}
    (free : s.visible.Freeable epoch) {owner : Owner} {c : Cell} (root : s.scopedRoot owner c) :
    s.heap.region c ≠ .epoch epoch := by
  obtain ⟨frame, listed, ⟨e, target⟩ | ⟨ref, present, rfl⟩⟩ := root
  · intro removed
    have named := ok.roots owner frame listed c e target
    exact borrowed_epoch_ne ok free listed (List.mem_append_left _ target) (Region.epoch.inj (named.symm.trans removed))
  · intro removed
    have owned := (ok.references owner frame listed ref present).1
    cases owned.symm.trans removed

omit [DecidableEq Owner] in
private theorem edge_survives {s : State Cell Owner} (ok : s.Sound) {epoch : Nat}
    (free : s.visible.Freeable epoch) {c d : Cell} (edge : s.scopedEdge c d) :
    s.heap.region c ≠ .epoch epoch ∧ s.heap.region d ≠ .epoch epoch := by
  obtain ⟨owner, frame, listed, ref, present, rfl, rfl⟩ := edge
  obtain ⟨owned, named⟩ := ok.references owner frame listed ref present
  constructor
  · intro removed
    cases owned.symm.trans removed
  · intro removed
    exact borrowed_epoch_ne ok free listed (List.mem_append_right _ (List.mem_map_of_mem present))
      (Region.epoch.inj (named.symm.trans removed))

omit [DecidableEq Owner] in
private theorem guarded_union {base added guard : Prop} (kept : added → guard) :
    ((base ∧ guard) ∨ added) ↔ ((base ∨ added) ∧ guard) := by
  constructor
  · rintro (⟨old, keeps⟩ | new)
    · exact ⟨.inl old, keeps⟩
    · exact ⟨.inr new, kept new⟩
  · rintro ⟨(old | new), keeps⟩
    · exact .inl ⟨old, keeps⟩
    · exact .inr new

omit [DecidableEq Owner] in
def free (s : State Cell Owner) (epoch : Nat) : State Cell Owner := { s with heap := s.heap.free epoch }

omit [DecidableEq Owner] in
theorem free_sound {s : State Cell Owner} (ok : s.Sound) (epoch : Nat) : (s.free epoch).Sound where
  base := Heap.free_wellFormed ok.base epoch
  liveFrame := ok.liveFrame
  roots := ok.roots
  references := ok.references

omit [DecidableEq Owner] in
/-- Deleting a freeable unit from the permanent graph and then reading the frames cannot
reintroduce a removed root or edge. The two orders of deletion and frame interpretation have
the same graph, not just a common byte bound. -/
theorem free_keeps_graph {s : State Cell Owner} (ok : s.Sound) {epoch : Nat} (allowed : s.visible.Freeable epoch) :
    (∀ c, (s.free epoch).visible.store.root c ↔ (s.visible.free epoch).store.root c) ∧
    (∀ c d, (s.free epoch).visible.store.pointsTo c d ↔ (s.visible.free epoch).store.pointsTo c d) := by
  constructor
  · intro c
    refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
    apply exists_congr
    intro owner
    apply and_congr Iff.rfl
    exact guarded_union (root_survives ok allowed)
  · intro c d
    change ((s.heap.pointsTo c d ∧ s.heap.region c ≠ .epoch epoch ∧ s.heap.region d ≠ .epoch epoch) ∨
      s.scopedEdge c d) ↔ ((s.heap.pointsTo c d ∨ s.scopedEdge c d) ∧ s.heap.region c ≠ .epoch epoch ∧
      s.heap.region d ≠ .epoch epoch)
    exact guarded_union (edge_survives ok allowed)

omit [DecidableEq Owner] in
theorem free_preserves_reach {s : State Cell Owner} (ok : s.Sound) {epoch : Nat}
    (allowed : s.visible.Freeable epoch) (c : Cell) :
    Reach (s.free epoch).visible.store c ↔ Reach s.visible.store c := by
  obtain ⟨roots, edges⟩ := free_keeps_graph ok allowed
  refine Iff.trans ?_ (Heap.free_reach_iff (visible_sound ok) allowed c)
  exact ⟨Reach.map id (fun x => (roots x).mp) (fun x y => (edges x y).mp),
    Reach.map id (fun x => (roots x).mpr) (fun x y => (edges x y).mpr)⟩

omit [DecidableEq Owner] in
def reap (s : State Cell Owner) : List Nat → State Cell Owner
  | [] => s
  | epoch :: rest => (s.free epoch).reap rest

omit [DecidableEq Owner] in
theorem reap_safe (s : State Cell Owner) (queue : List Nat) (ok : s.Sound)
    (allowed : ∀ epoch ∈ queue, s.visible.Freeable epoch) :
    (s.reap queue).Sound ∧ ∀ c, Reach (s.reap queue).visible.store c ↔ Reach s.visible.store c := by
  induction queue generalizing s with
  | nil => exact ⟨ok, fun _ => Iff.rfl⟩
  | cons e rest ih =>
    have ⟨sound, kept⟩ := ih (s.free e) (free_sound ok e)
      (fun epoch inTail => allowed epoch (List.mem_cons_of_mem _ inTail))
    exact ⟨sound, fun c => (kept c).trans (free_preserves_reach ok (allowed e (List.mem_cons_self ..)) c)⟩

omit [DecidableEq Owner] in
/-- Sweeping preserves not just membership in the reachable set: it preserves its roots
and every outgoing edge of a reachable cell. -/
theorem reap_graph (s : State Cell Owner) (queue : List Nat) (ok : s.Sound)
    (allowed : ∀ epoch ∈ queue, s.visible.Freeable epoch) :
    (∀ c, (s.reap queue).visible.store.root c ↔ s.visible.store.root c) ∧
    ∀ a b, Reach s.visible.store a → ((s.reap queue).visible.pointsTo a b ↔ s.visible.pointsTo a b) := by
  induction queue generalizing s with
  | nil => exact ⟨fun _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
  | cons epoch later ih =>
    have free := allowed epoch List.mem_cons_self
    obtain ⟨roots, edges⟩ := free_keeps_graph ok free
    have heapWF := visible_sound ok
    have ⟨laterRoots, laterEdges⟩ := ih (s.free epoch) (free_sound ok epoch)
      (fun e inside => allowed e (List.mem_cons_of_mem _ inside))
    refine ⟨fun c => (laterRoots c).trans ((roots c).trans ?_), fun a b reached => ?_⟩
    · constructor
      · rintro (⟨static, _⟩ | ⟨slot, _⟩ | ⟨owner, live, owned, _⟩)
        · exact .inl static
        · exact .inr (.inl slot)
        · exact .inr (.inr ⟨owner, live, owned⟩)
      · intro root
        have stays := Heap.freeable_unreachable heapWF free (.root root)
        rcases root with static | slot | ⟨owner, live, owned⟩
        · exact .inl ⟨static, stays⟩
        · exact .inr (.inl ⟨slot, stays⟩)
        · exact .inr (.inr ⟨owner, live, owned, stays⟩)
    · have still := (free_preserves_reach ok free a).mpr reached
      refine (laterEdges a b still).trans ((edges a b).trans ⟨And.left, ?_⟩)
      intro link
      exact ⟨link, Heap.freeable_unreachable heapWF free reached,
        Heap.freeable_unreachable heapWF free (.step reached link)⟩

omit [DecidableEq Owner] in
theorem sweep_safe {s : State Cell Owner} (ok : s.Sound) (live : Census s.heap) (inventory : List Nat) :
    let next := s.reap ((s.census live).queue inventory)
    next.Sound ∧ ∀ c, Reach next.visible.store c ↔ Reach s.visible.store c := by
  apply reap_safe s _ ok
  exact fun epoch listed => (((s.census live).queue_exact inventory epoch).mp listed).2

end State

end Mettapedia.GSLT.Dynamics.EpochReclamation.LoanFrames
