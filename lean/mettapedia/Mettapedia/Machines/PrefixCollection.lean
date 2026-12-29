module

public import Mettapedia.Machines.ResourceTraceWork
public import Mettapedia.Machines.ResourceOwnershipOpenExtension

/-!
# Resuming collection after a retained set of roots

Previous marks are reusable when all cells they protect are still
present with their complete contents. Unreachable addresses may have
been recycled. Additional roots may point anywhere, including back
into the earlier graph. The algorithm marks only the new part of the
graph and keeps the original address space.

The cost here counts expanded nodes and visited references. It excludes
allocation, indexing and the cost of maintaining the root list.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.PrefixCollection

open ResourceOwnership
open ResourceOwnership.TraceWork

universe u v
variable {Address : Type} {Value : Type u} {Owner : Type v}
  [LinearOrder Address] [DecidableEq Owner]
  {before heap : Heap Address Value} {prior added : Roots Owner Address}

def start (heap : Heap Address Value) (saved : Finset Address) (added : Roots Owner Address) :
    State Address :=
  ⟨saved,(rootAddresses added ∩ heap.allocated) \ saved⟩

/-- Only new roots are supplied to this operation. -/
def resume (heap : Heap Address Value) (saved : Finset Address) (added : Roots Owner Address) :
    Trace Address :=
  run heap (heap.allocated.card - saved.card) (start heap saved added)

omit [DecidableEq Owner] in
theorem retained (good : ValidRoots before prior)
    (keep : (collect before prior).Extends heap) :
    (trace before prior).final.seen = footprint heap prior := by
  have valid : ValidRoots (collect before prior) prior := by
    rintro ⟨o,a⟩ member
    exact (mem_footprint before prior a).mpr
      (live_of_root before prior member (good _ member))
  rw [OpenExtension.footprint_eq keep prior valid,trace_eq_footprint]
  ext i
  rw [mem_footprint,mem_footprint,live_collect_iff]

variable {saved : Finset Address}

theorem invariant (exactMarks : saved = footprint heap prior) (added : Roots Owner Address) :
    Invariant heap (prior ∪ added) (start heap saved added) := by
  subst saved
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro a h
    exact live_mono heap Finset.subset_union_left ((mem_footprint heap prior a).mp h)
  · intro a h
    have root := Finset.mem_inter.mp (Finset.mem_sdiff.mp h).1
    exact live_mono heap Finset.subset_union_right (.root ⟨root.2,root.1⟩)
  · exact Finset.disjoint_left.mpr fun _ seen pending => (Finset.mem_sdiff.mp pending).2 seen
  · intro a h
    obtain ⟨root,existsA⟩ := Finset.mem_inter.mp h
    obtain ⟨pair,member,eq⟩ := Finset.mem_image.mp root
    by_cases seen : a ∈ footprint heap prior
    · exact Finset.mem_union_left _ seen
    refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨?_,existsA⟩,seen⟩)
    rcases Finset.mem_union.mp member with old | more
    · exact (seen ((mem_footprint _ _ _).mpr (.root
        ⟨existsA,Finset.mem_image.mpr ⟨pair,old,eq⟩⟩))).elim
    · exact Finset.mem_image.mpr ⟨pair,more,eq⟩
  · intro a seen b edge
    exact Finset.mem_union_left _ ((mem_footprint heap prior b).mpr
      (successors_live heap prior ((mem_footprint _ _ _).mp seen) edge))

theorem exact_result (exactMarks : saved = footprint heap prior) (added : Roots Owner Address) :
    (resume heap saved added).final.seen = footprint heap (prior ∪ added) := by
  have inv := invariant exactMarks added
  apply exhausted_seen _ _ _ (run_invariant _ _ _ _ inv)
  apply run_exhausted _ _ _ _ inv
  simp only [start]
  omega

theorem append (good : ValidRoots before prior)
    (keep : (collect before prior).Extends heap) (added : Roots Owner Address) :
    (resume heap (trace before prior).final.seen added).final.seen =
      (trace heap (prior ∪ added)).final.seen := by
  rw [trace_eq_footprint heap,exact_result (retained good keep)]

theorem expanded (exactMarks : saved = footprint heap prior) (added : Roots Owner Address) :
    (resume heap saved added).expanded.toFinset = footprint heap (prior ∪ added) \ saved := by
  ext i
  rw [List.mem_toFinset,Finset.mem_sdiff,← exact_result exactMarks added]
  unfold resume
  rw [run_seen]
  exact ⟨fun h => ⟨.inr h,expanded_fresh _ _ _ _ (invariant exactMarks added) _ h⟩,
    fun h => h.1.resolve_left h.2⟩

theorem counts (exactMarks : saved = footprint heap prior) (added : Roots Owner Address) :
    (resume heap saved added).expanded.length + saved.card =
      (trace heap (prior ∪ added)).expanded.length ∧
    (resume heap saved added).edgeVisits + (trace heap prior).edgeVisits =
      (trace heap (prior ∪ added)).edgeVisits := by
  have unique := expanded_nodup _ _ (heap.allocated.card - saved.card) _ (invariant exactMarks added)
  change (resume heap saved added).expanded.Nodup at unique
  have included : saved ⊆ footprint heap (prior ∪ added) :=
    exactMarks.symm ▸ footprint_mono heap Finset.subset_union_left
  constructor
  · rw [← List.toFinset_card_of_nodup unique,expanded exactMarks,trace_expansion_count]
    exact Finset.card_sdiff_add_card_eq_card included
  · have visits : (resume heap saved added).edgeVisits =
        ∑ a ∈ (resume heap saved added).expanded.toFinset, (successors heap a).card := by
      exact (run_edgeVisits heap _ _).trans (List.sum_toFinset _ unique).symm
    rw [visits,expanded exactMarks,trace_edge_count,trace_edge_count,← exactMarks]
    exact Finset.sum_sdiff included


/-- The extension is required only on the collected heap. The new
allocator may fill old holes, or append nodes at previously unused ids. -/
theorem conservation (good : ValidRoots before prior)
    (keep : (collect before prior).Extends heap) (added : Roots Owner Address) :
    let extra := resume heap (trace before prior).final.seen added
    let full := trace heap (prior ∪ added)
    extra.expanded.length + (trace before prior).expanded.length = full.expanded.length ∧
    extra.edgeVisits + (trace before prior).edgeVisits = full.edgeVisits := by
  have saved := retained good keep
  have same : footprint heap prior = footprint before prior :=
    saved.symm.trans (trace_eq_footprint before prior)
  have oldVisits : (trace heap prior).edgeVisits = (trace before prior).edgeVisits := by
    rw [trace_edge_count,trace_edge_count,same]
    apply Finset.sum_congr rfl
    intro i hit
    have read := OpenExtension.Extends.lookup_old keep (a := i) hit
    rw [lookup_collect_of_live before prior ((mem_footprint ..).mp hit)] at read
    rw [successors,successors,read]
  have equal := counts saved added
  rw [oldVisits] at equal
  have length : (trace before prior).expanded.length = (trace before prior).final.seen.card :=
    (trace_expansion_count before prior).trans (congrArg Finset.card (trace_eq_footprint before prior).symm)
  rw [length]
  exact equal

omit [DecidableEq Owner] in
theorem included {a b : Roots Owner Address}
    (protect : ∀ i ∈ rootAddresses a, i ∈ heap.allocated → Live heap b i) :
    footprint heap a ⊆ footprint heap b := by
  intro i seen
  rw [mem_footprint] at seen ⊢
  induction seen with
  | root r => exact protect _ r.2 r.1
  | step _ edge ih => exact .step ih edge

/-- Removal of an explicit root is harmless exactly when some current
path still reaches its cell. All current roots outside the old directory
must be supplied to the resumed pass. -/
theorem reuse_iff (good : ValidRoots before prior)
    (keep : (collect before prior).Extends heap)
    {now : Roots Owner Address} (fresh : added ⊆ now) (listed : now ⊆ prior ∪ added) :
    (resume heap (trace before prior).final.seen added).final.seen = footprint heap now ↔
      ∀ i ∈ rootAddresses prior, Live heap now i := by
  have saved := retained good keep
  rw [exact_result saved,footprint_union]
  constructor
  · intro equal i old
    have present : i ∈ before.allocated := (rootAddresses_subset_iff_validRoots _ _).mpr good old
    have mem : i ∈ footprint heap prior := by
      rw [← saved,trace_eq_footprint,mem_footprint]
      exact .root ⟨present,old⟩
    exact (mem_footprint ..).mp (equal ▸ Finset.mem_union_left (footprint heap added) mem)
  · intro protect
    refine Finset.Subset.antisymm (Finset.union_subset
      (included (fun i m _ => protect i m)) (footprint_mono heap fresh)) ?_
    rw [← footprint_union]
    exact footprint_mono heap listed

/-- With valid old handles, only an unprotected root requires a
restart. A conservative implementation can also restart on any
deletion without diagnosing it. -/
def choose (heap : Heap Address Value) (saved : Finset Address)
    (prior now : Roots Owner Address) :=
  if prior ⊆ now then resume heap saved (now \ prior) else trace heap now

theorem choose_exact (good : ValidRoots before prior)
    (keep : (collect before prior).Extends heap) (now : Roots Owner Address) :
    (choose heap (trace before prior).final.seen prior now).final.seen = footprint heap now := by
  unfold choose
  split
  · next retains =>
    have listed : now ⊆ prior ∪ (now \ prior) := by
      intro i hit
      by_cases h : i ∈ prior
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hit,h⟩)
    refine (reuse_iff good keep Finset.sdiff_subset listed).mpr ?_
    intro i old
    apply live_mono heap retains
    rw [← mem_footprint,← retained good keep,trace_eq_footprint,mem_footprint]
    exact .root ⟨(rootAddresses_subset_iff_validRoots _ _).mpr good old,old⟩
  · exact trace_eq_footprint _ _


/-- The survivor count is a complete test for the case in which
the collection would preserve all lookups. No validity assumption is
needed for the additional roots. Payload packing may have its own
observations besides lookup. -/
theorem identity_iff (exactMarks : saved = footprint heap prior)
    (added : Roots Owner Address) :
    (resume heap saved added).final.seen.card = heap.allocated.card ↔
      (collect heap (prior ∪ added)).lookup = heap.lookup := by
  rw [exact_result exactMarks]
  have sub : footprint heap (prior ∪ added) ⊆ heap.allocated := by
    intro i hit
    exact live_allocated heap _ ((mem_footprint ..).mp hit)
  constructor
  · intro same
    have allRetained := Finset.eq_of_subset_of_card_le sub same.ge
    funext a
    by_cases present : a ∈ heap.allocated
    · exact lookup_collect_of_live heap _ ((mem_footprint ..).mp (allRetained.symm ▸ present))
    · exact lookup_collect_of_unallocated _ _ present
  · intro same
    apply congrArg Finset.card
    apply Finset.Subset.antisymm sub
    intro i present
    exact (mem_footprint ..).mpr ((lookup_collect_eq_iff_live _ _ present).mp (congrFun same i))

section Sweep

variable {h : Heap Nat Value} {base fresh : Roots Owner Nat} {marks : Finset Nat}

/-- All addresses above the old extent and the recorded low allocations.
A log may overestimate the low addresses. -/
def candidates (extent : Nat) (low current : Finset Nat) :=
  current.filter fun a => extent ≤ a ∨ a ∈ low

def sweep (extent : Nat) (low marks : Finset Nat) (h : Heap Nat Value)
    (fresh : Roots Owner Nat) :=
  candidates extent low h.allocated \ (resume h marks fresh).final.seen

def Covered (extent : Nat) (low marks current : Finset Nat) :=
  ∀ i ∈ current, i < extent → i ∉ marks → i ∈ low

/-- Only low addresses which may be dead have to be visited. This is
valid even when an added low address refers to a higher fresh one. -/
theorem sweep_eq (ok : marks = footprint h base) (extent : Nat) (low : Finset Nat)
    (allLow : Covered extent low marks h.allocated) (fresh : Roots Owner Nat) :
    sweep extent low marks h fresh = h.allocated \ footprint h (base ∪ fresh) := by
  rw [sweep,exact_result ok]
  ext i
  simp only [candidates,Finset.mem_sdiff,Finset.mem_filter]
  constructor
  · exact fun both => ⟨both.1.1,both.2⟩
  · rintro ⟨allocated,dead⟩
    refine ⟨⟨allocated,?_⟩,dead⟩
    by_cases upper : extent ≤ i
    · exact .inl upper
    · exact .inr (allLow i allocated (Nat.lt_of_not_ge upper) (fun seen =>
        dead (footprint_mono h Finset.subset_union_left (ok ▸ seen))))

/-- The low-address test is necessary when the next roots are unknown.
Omit just one unmarked low allocation and an empty extension witnesses
the difference. -/
theorem coverage_iff (ok : marks = footprint h base) (extent : Nat) (low : Finset Nat) :
    (∀ fresh : Roots Owner Nat, sweep extent low marks h fresh =
      h.allocated \ footprint h (base ∪ fresh)) ↔ Covered extent low marks h.allocated := by
  refine ⟨?_,fun allLow => sweep_eq ok extent low allLow⟩
  intro every i live small missing
  have none := every ∅
  rw [Finset.union_empty,← ok] at none
  have dead := (Finset.mem_sdiff.mpr ⟨live,missing⟩ : i ∈ h.allocated \ marks)
  rw [← none] at dead
  exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp dead).1).2.resolve_left (Nat.not_le.mpr small)

theorem collected_lookup (ok : marks = footprint h base) (extent : Nat) (low : Finset Nat)
    (allLow : Covered extent low marks h.allocated) (fresh : Roots Owner Nat) (i : Nat) :
    (if i ∈ sweep extent low marks h fresh then none else h.lookup i) =
      (collect h (base ∪ fresh)).lookup i := by
  rw [sweep_eq ok extent low allLow]
  by_cases live : Live h (base ∪ fresh) i
  · simp [lookup_collect_of_live h _ live,live]
  by_cases existsI : i ∈ h.allocated
  · simp [lookup_collect_of_not_live h _ live,existsI,live]
  · simp [lookup_collect_of_unallocated h _ existsI,existsI]

end Sweep


section Controls

open ResourceOwnership.OpenExtension.Controls (after roots connectedOwner)

private theorem saved_two :
    (trace OpenExtension.Controls.before roots).final.seen = {0,1} := by
  change (run OpenExtension.Controls.before 2 (initial OpenExtension.Controls.before roots)).final.seen = _
  simp only [run,expansion_eq]
  decide

private theorem after_two : (trace after roots).final.seen = {0,1} := by
  rw [trace_eq_footprint,
    OpenExtension.footprint_eq OpenExtension.Controls.grows roots OpenExtension.Controls.roots_valid,
    ← trace_eq_footprint]
  exact saved_two

private theorem extra_length : after.allocated.card = 3 := by decide

private theorem two_length : ({0,1} : Finset Nat).card = 2 := by decide

/-- A live new node points into the saved chain and to itself. It is
expanded once, both references are visited, and the old chain can
even lose its explicit root. -/
theorem shared_cycle :
    let extra : Roots Nat Nat := {(1,2)}
    let work := resume after (trace OpenExtension.Controls.before roots).final.seen extra
    work.expanded = [2] ∧ work.edgeVisits = 2 ∧
    work.final.seen = (trace after extra).final.seen ∧
    (trace after (roots ∪ extra)).expanded.length = 3 := by
  simp only [saved_two]
  simp only [resume,trace,extra_length,two_length,show 3 - 2 = 1 from rfl,run,expansion_eq]
  decide

/-- A changed outgoing edge on an earlier descendant invalidates the
saved marks. The old root and the number of roots did not change. -/
theorem replaced_edge :
    (resume connectedOwner (trace OpenExtension.Controls.before roots).final.seen (∅ : Roots Nat Nat)).final.seen ≠
      (trace connectedOwner roots).final.seen := by
  have changed : connectedOwner.allocated.card = 3 := by decide
  simp only [saved_two]
  simp only [resume,trace,changed,two_length,show 3 - 2 = 1 from rfl,run,expansion_eq]
  decide

theorem released :
    (resume OpenExtension.Controls.before (trace OpenExtension.Controls.before roots).final.seen (∅ : Roots Nat Nat)).final.seen ≠ ∅ ∧
    (choose OpenExtension.Controls.before (trace OpenExtension.Controls.before roots).final.seen roots ∅).final.seen = ∅ := by
  have two : OpenExtension.Controls.before.allocated.card = 2 := by decide
  simp only [saved_two]
  simp only [choose,resume,trace,two,two_length,show 2 - 2 = 0 from rfl,run,expansion_eq]
  decide

/-- At the same numeric extent, address 2 was previously dropped.
It is unreachable after reuse unless it is explicitly added as a root.
An empty low-address log misses this dead cell. -/
theorem reused_low :
    let old := (trace after roots).final.seen
    sweep 3 ∅ old after (∅ : Roots Nat Nat) = ∅ ∧
    sweep 3 {2} old after (∅ : Roots Nat Nat) = {2} ∧
    sweep 3 {2} old after ({(1,2)} : Roots Nat Nat) = ∅ := by
  simp only [after_two,sweep,resume,extra_length,two_length,show 3 - 2 = 1 from rfl,run,expansion_eq]
  decide

end Controls

end Mettapedia.Machines.PrefixCollection
