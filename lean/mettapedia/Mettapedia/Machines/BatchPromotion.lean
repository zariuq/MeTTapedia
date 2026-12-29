module

public import Mettapedia.Machines.RegionPromotion
public import Mettapedia.Machines.ReadOnlyQuery

/-!
# Grouping handbacks from a private heap

A call publishes results, persistent writes and any retained cache roots.
A receiver which already owns a closed set of cells need only acquire the
new reachable cells. Compare one combined transfer with successive transfers
that share the growing destination. The source graph is immutable for this
calculation. Reclaiming the source before the second transfer has an
additional condition, proved separately below.

The cost here is the weight of the cells moved. Allocation, revalidation,
scanning and the effects of changing cache temperature are separate costs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.BatchPromotion

open ResourceOwnership RegionPromotion

variable {Address Owner Value : Type} [DecidableEq Address] [DecidableEq Owner]
    (h : Heap Address Value) (owner : Owner) (base : Finset Address)
    (xs ys : Roots Owner Address)

omit [DecidableEq Owner] in
theorem allocated : footprint h xs ⊆ h.allocated := by
  intro a mem
  exact live_allocated h xs ((mem_footprint h xs a).mp mem)

omit [DecidableEq Owner] in
theorem closed : ClosedRegion h (footprint h xs) := by
  intro a live b child
  cases found : h.lookup a with
  | none => simp [Heap.dependencies,found] at child
  | some cell =>
    rw [mem_footprint] at live ⊢
    exact live_step h xs live found (by simpa [Heap.dependencies,found] using child)

theorem boundary (valid : ValidRoots h xs) (stored : base ⊆ h.allocated) :
    ValidRoots h (boundaryRoots xs owner base) := by
  intro p mem
  rcases Finset.mem_union.mp mem with root | old
  · exact valid _ root
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp old
    exact stored ha

theorem union_valid (x : ValidRoots h xs) (y : ValidRoots h ys) :
    ValidRoots h (xs ∪ ys) := by
  intro p mem
  rcases Finset.mem_union.mp mem with a | b
  · exact x p a
  · exact y p b

def advance : Finset Address := base ∪ toPromote h xs owner base

variable (stored : base ⊆ h.allocated) (safe : ClosedRegion h base)
  (x : ValidRoots h xs) (y : ValidRoots h ys)

include stored safe x

theorem advance_eq : advance h owner base xs = base ∪ footprint h xs := by
  rw [advance,toPromote_closed_region h xs owner base (boundary h owner base xs x stored) stored safe]
  ext a
  simp only [Finset.mem_union, Finset.mem_sdiff]
  tauto

theorem advance_stored : advance h owner base xs ⊆ h.allocated := by
  rw [advance_eq h owner base xs stored safe x]
  exact Finset.union_subset stored (allocated h xs)

theorem advance_closed : ClosedRegion h (advance h owner base xs) := by
  rw [advance_eq h owner base xs stored safe x]
  intro a mem
  rcases Finset.mem_union.mp mem with a1 | a2
  · exact fun _ hb => Finset.mem_union_left _ (safe _ a1 hb)
  · exact fun _ hb => Finset.mem_union_right _ (closed h xs _ a2 hb)

include y

/-- Subgraphs common to two jobs cross the boundary exactly once. -/
theorem split :
    toPromote h (xs ∪ ys) owner base =
      toPromote h xs owner base ∪ toPromote h ys owner (advance h owner base xs) := by
  have allocated' := advance_stored h owner base xs stored safe x
  have closed' := advance_closed h owner base xs stored safe x
  rw [toPromote_closed_region h (xs ∪ ys) owner base
        (boundary h owner base _ (union_valid h _ _ x y) stored) stored safe,
      toPromote_closed_region h xs owner base (boundary h owner base xs x stored) stored safe,
      toPromote_closed_region h ys owner _ (boundary h owner _ ys y allocated') allocated' closed',
      advance_eq h owner base xs stored safe x, footprint_union]
  ext a
  simp only [Finset.mem_union, Finset.mem_sdiff]
  tauto

theorem disjoint :
    Disjoint (toPromote h xs owner base) (toPromote h ys owner (advance h owner base xs)) := by
  have allocated' := advance_stored h owner base xs stored safe x
  have closed' := advance_closed h owner base xs stored safe x
  rw [toPromote_closed_region h ys owner _ (boundary h owner _ ys y allocated') allocated' closed']
  exact Finset.disjoint_left.mpr fun _ mem tail =>
    (Finset.mem_sdiff.mp tail).2 (Finset.mem_union_right _ mem)

theorem cost (charge : Address → Nat) :
    (∑ a ∈ toPromote h (xs ∪ ys) owner base, charge a) =
      (∑ a ∈ toPromote h xs owner base, charge a) +
      (∑ a ∈ toPromote h ys owner (advance h owner base xs), charge a) := by
  rw [split h owner base xs ys stored safe x y,
    Finset.sum_union (disjoint h owner base xs ys stored safe x y)]

theorem group : advance h owner (advance h owner base xs) ys =
    advance h owner base (xs ∪ ys) := by
  rw [advance_eq h owner _ ys (advance_stored h owner base xs stored safe x)
      (advance_closed h owner base xs stored safe x) y,
    advance_eq h owner base xs stored safe x,
    advance_eq h owner base _ stored safe (union_valid h _ _ x y),footprint_union,Finset.union_assoc]

omit [DecidableEq Owner] stored x y in
theorem covered (contains : rootAddresses xs ⊆ base) : footprint h xs ⊆ base := by
  intro a live
  rw [mem_footprint] at live
  induction live with
  | root root => exact contains root.2
  | @step p q _ edge ih =>
    obtain ⟨cell,hp,href⟩ := edge
    exact safe p ih (by simpa [Heap.dependencies,hp] using href)

/-- Can the second caller use its original roots after all other
temporary storage was dropped by the first one? The exact criterion
is that its roots are already in the extended destination. -/
theorem reuse_iff :
    ValidRoots (publish h xs owner base) ys ↔
      toPromote h ys owner (advance h owner base xs) = ∅ := by
  have allocated' := advance_stored h owner base xs stored safe x
  have closed' := advance_closed h owner base xs stored safe x
  rw [← rootAddresses_subset_iff_validRoots,
    publish_allocated h xs owner base (boundary h owner base xs x stored),
    toPromote_closed_region h ys owner _ (boundary h owner _ ys y allocated') allocated' closed',
    Finset.sdiff_eq_empty_iff_subset]
  refine ⟨covered h _ _ closed',?_⟩
  intro shared a mem
  obtain ⟨⟨label,b⟩,root,rfl⟩ := Finset.mem_image.mp mem
  exact shared ((mem_footprint h ys b).mpr (live_of_root h ys root (y _ root)))

theorem reads_survive_iff :
    (∀ a ∈ footprint h ys, (publish h xs owner base).lookup a = h.lookup a) ↔
      ValidRoots (publish h xs owner base) ys := by
  rw [reuse_iff h owner base xs ys stored safe x y]
  have allocated' := advance_stored h owner base xs stored safe x
  have closed' := advance_closed h owner base xs stored safe x
  rw [toPromote_closed_region h ys owner _ (boundary h owner _ ys y allocated') allocated' closed',
    Finset.sdiff_eq_empty_iff_subset]
  have same := publish_allocated h xs owner base (boundary h owner base xs x stored)
  change (publish h xs owner base).allocated = advance h owner base xs at same
  rw [← same]
  constructor
  · intro retained a mem
    rw [Heap.allocated_iff,retained a mem,← Heap.allocated_iff]
    exact allocated h ys mem
  · intro kept a mem
    have reachable := kept mem
    rw [publish,allocated_collect,mem_footprint] at reachable
    exact lookup_collect_of_live h _ reachable

section Batches
omit x y

/-- Order is for processing only. Identities of all exported cells
survive, and shared cells are charged on their first handback. -/
def rootsOf (groups : List (Roots Owner Address)) : Roots Owner Address :=
  groups.foldr (· ∪ ·) ∅

def bill (charge : Address → Nat) (durable : Finset Address) :
    List (Roots Owner Address) → Nat
  | [] => 0
  | group :: rest => (∑ a ∈ toPromote h group owner durable, charge a) +
      bill charge (advance h owner durable group) rest

omit stored safe in
theorem roots_valid (groups : List (Roots Owner Address))
    (valid : ∀ g ∈ groups, ValidRoots h g) : ValidRoots h (rootsOf groups) := by
  induction groups with
  | nil => simp [ValidRoots,rootsOf]
  | cons g rest ih =>
    exact union_valid h _ _ (valid g List.mem_cons_self)
      (ih fun y hy => valid y (List.mem_cons_of_mem _ hy))

theorem bill_exact (charge : Address → Nat) (groups : List (Roots Owner Address))
    (valid : ∀ g ∈ groups, ValidRoots h g) :
    bill h owner charge base groups = ∑ a ∈ toPromote h (rootsOf groups) owner base, charge a := by
  induction groups generalizing base with
  | nil =>
    have empty : ValidRoots h (∅ : Roots Owner Address) := by simp [ValidRoots]
    change 0 = ∑ a ∈ toPromote h (∅ : Roots Owner Address) owner base, charge a
    rw [toPromote_closed_region h ∅ owner base (boundary h owner base _ empty stored) stored safe]
    have dead : footprint h (∅ : Roots Owner Address) = ∅ := by
      ext a
      simp [not_live_empty]
    simp [dead]
  | cons g gs ih =>
    have live := valid g List.mem_cons_self
    have rest : ∀ q ∈ gs, ValidRoots h q := fun q hq => valid q (List.mem_cons_of_mem _ hq)
    rw [bill, show rootsOf (g :: gs) = g ∪ rootsOf gs from rfl,
        cost h owner base g _ stored safe live (roots_valid h gs rest) charge,
        ih (advance h owner base g) (advance_stored h owner base g stored safe live)
          (advance_closed h owner base g stored safe live) rest]

theorem regroup (charge : Address → Nat) (first second : List (Roots Owner Address))
    (left : ∀ g ∈ first, ValidRoots h g) (right : ∀ g ∈ second, ValidRoots h g)
    (same : rootsOf first = rootsOf second) :
    bill h owner charge base first = bill h owner charge base second := by
  rw [bill_exact h owner base stored safe charge first left,
      bill_exact h owner base stored safe charge second right, same]

end Batches

section Observations
omit stored safe x y

open ReadOnlyQuery

variable {Answer : Type}

/-- An absent lookup contributes to the observation but needs no
storage while this very heap is being collected. -/
def readRoots (source : Owner) (reads : Reads Address (Option (Cell Address Value))) :
    Roots Owner Address :=
  (reads.filterMap (fun pair => pair.2.map fun _ => (source,pair.1))).toFinset

omit [DecidableEq Address] [DecidableEq Owner] in
theorem agree_some {p : Program Address (Option (Cell Address Value)) Answer}
    {a : Address} {v : Cell Address Value}
    (seen : (a,some v) ∈ (run h.lookup p).reads) : h.lookup a = some v :=
  run_agrees h.lookup p _ seen

theorem readRoots_valid (p : Program Address (Option (Cell Address Value)) Answer) :
    ValidRoots h (readRoots owner (run h.lookup p).reads) := by
  intro pair mem
  rw [readRoots,List.mem_toFinset,List.mem_filterMap] at mem
  obtain ⟨⟨a,_|v⟩, seen, eq⟩ := mem
  · cases eq
  · cases eq
    exact (h.allocated_iff a).mpr ⟨v,agree_some h seen⟩

theorem observation_iff (p : Program Address (Option (Cell Address Value)) Answer) :
    run (collect h xs).lookup p = run h.lookup p ↔
      ValidRoots (collect h xs) (readRoots owner (run h.lookup p).reads) := by
  constructor
  · intro same
    have target := readRoots_valid (collect h xs) owner p
    rw [same] at target
    exact target
  · intro valid
    apply run_eq_of_agrees
    rintro ⟨a,_|v⟩ seen
    · have miss : h.lookup a = none := run_agrees h.lookup p _ seen
      have empty : a ∉ h.allocated := by simp [h.allocated_iff,miss]
      exact (lookup_collect_of_unallocated h xs empty).trans miss
    · have root : (owner,a) ∈ readRoots owner (run h.lookup p).reads :=
        List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨(a,some v), seen, rfl⟩)
      have allocated : a ∈ (collect h xs).allocated := valid _ root
      rw [allocated_collect,mem_footprint] at allocated
      exact (lookup_collect_of_live h xs allocated).trans (agree_some h seen)

include stored safe x

/-- Precisely when retaining a cached observation has no additional
copy cost. This includes nested lookups in a store and their order. -/
theorem reuse_reads_iff (p : Program Address (Option (Cell Address Value)) Answer) :
    run (publish h xs owner base).lookup p = run h.lookup p ↔
      toPromote h (readRoots owner (run h.lookup p).reads) owner (advance h owner base xs) = ∅ :=
  (observation_iff h owner _ p).trans
    (reuse_iff h owner base xs _ stored safe x (readRoots_valid h owner p))

omit safe in
/-- Exporting all positively read roots, along with the ordinary
result, suffices. New writes after reclamation still require separate
read validation, including formerly absent lookups. -/
theorem keep_reads (p : Program Address (Option (Cell Address Value)) Answer) :
    let extra := readRoots owner (run h.lookup p).reads
    run (publish h (xs ∪ extra) owner base).lookup p = run h.lookup p := by
  intro extra
  have valid := union_valid h _ _ x (readRoots_valid h owner p)
  apply (observation_iff h owner _ p).mpr
  rintro ⟨agent,a⟩ mem
  rw [allocated_collect,mem_footprint]
  have present : (agent,a) ∈ boundaryRoots (xs ∪ extra) owner base :=
    Finset.mem_union_left _ (Finset.mem_union_right _ mem)
  exact live_of_root h _ present (boundary h owner base _ valid stored (agent,a) present)

end Observations

omit stored safe x y

namespace Example

open RegionPromotion.Controls (heap)
open ReadOnlyQuery

def value : Roots Bool Bool := {(false,false)}
def field : Roots Bool Bool := {(true,true)}

/-- Both owners mention the child, one indirectly. A third
publication of the outer value adds no transfer cost. -/
theorem charges :
    bill heap true (fun _ => 8) ∅ [value, field, value] = 16 ∧
    bill heap true (fun _ => 8) ∅ [field, value] = 16 ∧
    bill heap true (fun _ => 8) {true} [value, field] = 8 := by
  decide +kernel

def probe (a : Bool) : Program Bool (Option (Cell Bool Nat)) (Option Nat) :=
  .read a fun item => .pure (item.map Cell.value)

private theorem ready : ValidRoots heap field := by
  simp [ValidRoots,field,heap]

/-- A query reading the child stays valid. After retaining just the
child, a query reading the parent has lost part of its world. -/
theorem one_read_survives :
    let kept := publish heap field true ∅
    run kept.lookup (probe true) = run heap.lookup (probe true) ∧
    run kept.lookup (probe false) ≠ run heap.lookup (probe false) := by
  have check := reuse_reads_iff (Answer := Option Nat) heap true ∅ field (Finset.empty_subset _)
    (by simp [ClosedRegion]) ready
  exact ⟨(check _).mpr (by decide +kernel),
    fun eq => (show toPromote heap (readRoots true (run heap.lookup (probe false)).reads)
      true (advance heap true ∅ field) ≠ ∅ by decide +kernel) ((check _).mp eq)⟩

/-- Absence has zero transfer cost but cannot survive arbitrary future
allocation. The lookup is repeated when that observation changes. -/
theorem insertion :
    let missing := fun _ : Bool => (none : Option (Cell Bool Nat))
    readRoots true (run missing (probe false)).reads = ∅ ∧
      run heap.lookup (probe false) ≠ run missing (probe false) := by
  intro missing
  constructor
  · rfl
  · intro eq
    have result : some 23 = (none : Option Nat) := congrArg (·.answer) eq
    cases result

end Example

end Mettapedia.Machines.BatchPromotion
