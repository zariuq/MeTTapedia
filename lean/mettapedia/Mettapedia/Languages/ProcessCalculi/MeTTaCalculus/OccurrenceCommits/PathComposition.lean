module

public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.ScheduleComposition
public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Traces
public import Mathlib.Data.Finset.SymmDiff

/-!
# The composite of a path of commits is a commit

`CommitPreconditions` and `ScheduleComposition` compute the initial condition of a sequence of
commits as data of its own beside the net update. When no identity is used again after it was
taken, and none is made twice, the net update needs no companion: the sequence is itself one
commit, and its own enabling test is the whole condition.

For two steps `c` and `d` the composite (`Commit.andThen`)

* takes what `c` takes, and what `d` takes of the things `c` did not make;
* keeps what `c` keeps and `d` does not take, and what `d` keeps of the things `c` did not make;
* makes what `c` makes and `d` does not take, and what `d` makes;
* carries the queries of both, those of `d` moved across `c`.

A query moves across a commit by a symmetric difference (`PredicateQuery.across`): each occurrence
that the commit took or made in the region changes sides. This is exact with no condition on the
query (`PredicateQuery.holds_fire_iff_across`). The pullback of `ConditionTransport` is the case of
a compatible query (`PredicateQuery.pullback_eq_across`).

A composite does not remember an identity that the path made and took again (`spentOf`). So it speaks
for the path only at stores that contain none of these. At another store it can be enabled where the
path does not run (`Controls.spent_identity_is_forgotten`), even if the steps contradict each other
and the path runs nowhere (`Controls.contradiction_is_forgotten`,
`Controls.contradictory_step_is_forgotten`). What the path made and left there is no such condition:
the composite itself is not enabled where it is already.

## Results

* **The steps are enabled in turn exactly where the composite is enabled and no spent identity is
  there** (`executable_iff`); and the composite has their effect (`fire_composite`).
* **It is a monoid as far as it is defined**: `Commit.idle` is a unit on both sides, and the
  composition is associative for steps that can follow one another (`Commit.andThen_assoc`,
  `composite_append`).
* **What a path rests on**, in closed form: it takes what its steps take and none of them made,
  keeps what they keep, did not make and did not take, and leaves what they made and did not take
  (`composite_taken`, `composite_kept`, `composite_made`).
* **Every executable sequence with fresh identities is such a path** (`neverReused_of_executable`),
  and so is every part of it (`NeverReused.sublist`). So this says where an executed path can run
  again (`executable_iff_composite`).
* **A part of a path can be replaced by its composite** (`executable_segment_iff`).
* **A commit can be led back**: `Commit.reverse` exchanges what is taken and what is made. A store
  is the result of a commit exactly when the reverse is enabled there, and then it is the result of
  one store only (`existsUnique_before_iff`); likewise for a path (`existsUnique_start_iff`).

The composite speaks of the final store. Another process that looks at the store between two steps
can tell the path from its composite (`CompositionControls.fusion_can_hide_readable_output`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits

open scoped symmDiff

universe u v w

variable {O : Type u} [DecidableEq O] {R : Type v}

/-! ## Queries on the other side of a commit -/

theorem mem_regionOf_symmDiff {label : O → R} {seen written : Finset O} {region : R → Bool} {o : O} :
    o ∈ seen ∆ regionOf label written region ↔
      (o ∈ seen ↔ ¬ (o ∈ written ∧ region (label o) = true)) := by
  rw [Finset.mem_symmDiff, mem_regionOf]
  grind

namespace PredicateQuery

/-- The same observation on the other side of `c`: every occurrence that `c` took or made in the
region changes sides. -/
def across (label : O → R) (c : Commit O R) (q : PredicateQuery O R) : PredicateQuery O R :=
  ⟨q.region, q.seen ∆ regionOf label c.writes q.region⟩

@[simp] theorem across_region (label : O → R) (c : Commit O R) (q : PredicateQuery O R) :
    (q.across label c).region = q.region := rfl

theorem mem_across_seen {label : O → R} {c : Commit O R} {q : PredicateQuery O R} {o : O} :
    o ∈ (q.across label c).seen ↔
      (o ∈ q.seen ↔ ¬ ((o ∈ c.taken ∨ o ∈ c.made) ∧ q.region (label o) = true)) := by
  rw [across, mem_regionOf_symmDiff, Commit.mem_writes]

omit [DecidableEq O] in
theorem ext_seen {q r : PredicateQuery O R} (region : q.region = r.region)
    (seen : ∀ o, o ∈ q.seen ↔ o ∈ r.seen) : q = r := by
  obtain ⟨_, _⟩ := q
  obtain ⟨_, _⟩ := r
  obtain rfl : _ = _ := region
  exact congrArg _ (Finset.ext seen)

/-- **A query after a commit is the moved query before it**, with no condition on the query. -/
theorem holds_fire_iff_across (q : PredicateQuery O R) (label : O → R) {store : Finset O}
    {c : Commit O R} (taken : c.taken ⊆ store) (fresh : Disjoint c.made store) :
    q.Holds label (fire store c) ↔ (q.across label c).Holds label store := by
  have fresh' := Finset.disjoint_left.mp fresh
  simp only [Holds, Finset.ext_iff, mem_across_seen, mem_regionOf, mem_fire, across_region]
  refine forall_congr' fun o => ?_
  have := taken (x := o)
  have := fresh' (a := o)
  grind

/-- Moving a query across a commit and back changes nothing. -/
@[simp] theorem across_across (label : O → R) (c : Commit O R) (q : PredicateQuery O R) :
    (q.across label c).across label c = q :=
  ext_seen rfl fun o => by simp only [mem_across_seen, across_region]; grind

/-- For a query that is compatible with the commit, moving it is the existing pullback. -/
theorem pullback_eq_across {q : PredicateQuery O R} {label : O → R} {c : Commit O R}
    (compatible : q.Compatible label c) (apart : Disjoint c.taken c.made) :
    q.pullback label c = q.across label c := by
  refine ext_seen rfl fun o => ?_
  have made := Finset.ext_iff.mp compatible.1 o
  have gone := compatible.2.notMem_of_mem_left_finset (a := o)
  have := apart.notMem_of_mem_left_finset (a := o)
  simp only [Finset.mem_inter, mem_regionOf] at made
  simp only [mem_across_seen, pullback, Finset.mem_union, Finset.mem_sdiff, mem_regionOf]
  grind

end PredicateQuery

/-! ## Two steps as one commit -/

namespace Commit

/-- The commit that does nothing. -/
def idle : Commit O R := ⟨∅, ∅, ∅, []⟩

/-- `c` and then `d`, as one commit. -/
def andThen (label : O → R) (c d : Commit O R) : Commit O R where
  taken := c.taken ∪ (d.taken \ c.made)
  kept := (c.kept \ d.taken) ∪ (d.kept \ c.made)
  made := (c.made \ d.taken) ∪ d.made
  queries := c.queries ++ d.queries.map (PredicateQuery.across label c)

/-- What a commit takes, keeps and makes are three different things. Every enabled commit is
proper (`Enabled.proper`). -/
structure Proper (c : Commit O R) : Prop where
  apart : Disjoint c.taken c.kept
  new : Disjoint c.made c.uses

/-- `d` can follow `c` when identities are never reused: `d` uses nothing that `c` took, and makes
nothing that `c` used or made. -/
structure Precedes (c d : Commit O R) : Prop where
  gone : Disjoint c.taken d.uses
  new : Disjoint d.made (c.uses ∪ c.made)

instance (c : Commit O R) : Decidable c.Proper :=
  decidable_of_iff (Disjoint c.taken c.kept ∧ Disjoint c.made c.uses)
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

instance (c d : Commit O R) : Decidable (Precedes c d) :=
  decidable_of_iff (Disjoint c.taken d.uses ∧ Disjoint d.made (c.uses ∪ c.made))
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

omit [DecidableEq O] in
theorem ext_members {c d : Commit O R} (taken : ∀ o, o ∈ c.taken ↔ o ∈ d.taken)
    (kept : ∀ o, o ∈ c.kept ↔ o ∈ d.kept) (made : ∀ o, o ∈ c.made ↔ o ∈ d.made)
    (queries : c.queries = d.queries) : c = d := by
  obtain ⟨_, _, _, _⟩ := c
  obtain ⟨_, _, _, _⟩ := d
  obtain rfl := Finset.ext taken
  obtain rfl := Finset.ext kept
  obtain rfl := Finset.ext made
  obtain rfl : _ = _ := queries
  rfl

theorem Precedes.notMem {c d : Commit O R} (order : Precedes c d) (o : O) :
    (o ∈ c.taken → o ∉ d.taken ∧ o ∉ d.kept ∧ o ∉ d.made) ∧
      (o ∈ d.made → o ∉ c.kept ∧ o ∉ c.made) := by
  have gone := order.gone.notMem_of_mem_left_finset (a := o)
  have new := order.new.notMem_of_mem_left_finset (a := o)
  simp only [Finset.mem_union, mem_uses] at gone new
  grind

theorem Proper.notMem {c : Commit O R} (proper : c.Proper) (o : O) :
    (o ∈ c.taken → o ∉ c.kept) ∧ (o ∈ c.made → o ∉ c.taken ∧ o ∉ c.kept) := by
  have apart := proper.apart.notMem_of_mem_left_finset (a := o)
  have new := proper.new.notMem_of_mem_left_finset (a := o)
  simp only [mem_uses] at new
  grind

end Commit

theorem Enabled.proper {label : O → R} {store : Finset O} {c : Commit O R}
    (enabled : Enabled label store c) : c.Proper :=
  ⟨enabled.apart, Finset.disjoint_left.mpr fun _ made used =>
    Finset.disjoint_left.mp enabled.fresh made
      ((Commit.mem_uses.mp used).elim (enabled.taken_subset ·) (enabled.kept_subset ·))⟩

namespace Commit

@[simp] theorem mem_andThen_taken {label : O → R} {c d : Commit O R} {o : O} :
    o ∈ (c.andThen label d).taken ↔ o ∈ c.taken ∨ o ∈ d.taken ∧ o ∉ c.made := by
  simp [andThen]

@[simp] theorem mem_andThen_kept {label : O → R} {c d : Commit O R} {o : O} :
    o ∈ (c.andThen label d).kept ↔ o ∈ c.kept ∧ o ∉ d.taken ∨ o ∈ d.kept ∧ o ∉ c.made := by
  simp [andThen]

@[simp] theorem mem_andThen_made {label : O → R} {c d : Commit O R} {o : O} :
    o ∈ (c.andThen label d).made ↔ o ∈ c.made ∧ o ∉ d.taken ∨ o ∈ d.made := by
  simp [andThen]

@[simp] theorem andThen_queries (label : O → R) (c d : Commit O R) :
    (c.andThen label d).queries = c.queries ++ d.queries.map (PredicateQuery.across label c) := rfl

theorem across_idle (label : O → R) (q : PredicateQuery O R) :
    q.across label idle = q :=
  PredicateQuery.ext_seen rfl fun o => by simp [PredicateQuery.mem_across_seen, idle]

@[simp] theorem idle_andThen (label : O → R) (c : Commit O R) : idle.andThen label c = c := by
  refine ext_members ?_ ?_ ?_ ?_
  · simp [idle]
  · simp [idle]
  · simp [idle]
  · rw [andThen_queries, show PredicateQuery.across label idle = id from
      funext (across_idle label)]
    simp [idle]

@[simp] theorem andThen_idle (label : O → R) (c : Commit O R) : c.andThen label idle = c := by
  refine ext_members ?_ ?_ ?_ ?_ <;> simp [idle]

/-- Moving a query across two steps, the second first, is moving it across their composite. -/
theorem across_andThen {label : O → R} {c d : Commit O R} (order : Precedes c d)
    (proper : c.Proper) (q : PredicateQuery O R) :
    q.across label (c.andThen label d) = (q.across label d).across label c := by
  refine PredicateQuery.ext_seen rfl fun o => ?_
  have := order.notMem o
  have := proper.notMem o
  simp only [PredicateQuery.mem_across_seen, PredicateQuery.across_region, mem_andThen_taken,
    mem_andThen_made]
  grind

/-- **Composition is associative** for steps that can follow one another. -/
theorem andThen_assoc {label : O → R} {a b c : Commit O R} (proper : a.Proper)
    (first : Precedes a b) (second : Precedes b c) :
    (a.andThen label b).andThen label c = a.andThen label (b.andThen label c) := by
  refine ext_members (fun o => ?_) (fun o => ?_) (fun o => ?_) ?_
  · have := first.notMem o
    have := second.notMem o
    simp only [mem_andThen_taken, mem_andThen_made]
    grind
  · have := first.notMem o
    have := second.notMem o
    simp only [mem_andThen_taken, mem_andThen_kept, mem_andThen_made]
    grind
  · have := first.notMem o
    have := second.notMem o
    simp only [mem_andThen_taken, mem_andThen_made]
    grind
  · simp only [andThen_queries, List.map_append, List.map_map, List.append_assoc]
    congr 2
    exact List.map_congr_left fun q _ => across_andThen first proper q

/-- The composite reaches the store that the two steps reach. -/
theorem fire_andThen (label : O → R) {store : Finset O} {c : Commit O R} (d : Commit O R)
    (fresh : Disjoint c.made store) :
    fire store (c.andThen label d) = fire (fire store c) d := by
  ext o
  have := fresh.notMem_of_mem_left_finset (a := o)
  simp only [mem_fire, mem_andThen_taken, mem_andThen_made]
  grind

/-- **Two steps in turn enable their composite.** -/
theorem enabled_andThen {label : O → R} {store : Finset O} {c d : Commit O R}
    (order : Precedes c d) (first : Enabled label store c)
    (second : Enabled label (fire store c) d) : Enabled label store (c.andThen label d) := by
  have cProper := first.proper
  have dProper := second.proper
  refine ⟨fun o => ?_, fun o => ?_, Finset.disjoint_left.mpr fun o => ?_,
    Finset.disjoint_left.mpr fun o => ?_, fun q member => ?_⟩
  · have := first.taken_subset (x := o)
    have := second.taken_subset (x := o)
    simp only [mem_andThen_taken, mem_fire] at *
    grind
  · have := first.kept_subset (x := o)
    have := second.kept_subset (x := o)
    simp only [mem_andThen_kept, mem_fire] at *
    grind
  · have := order.notMem o
    have := cProper.notMem o
    have := dProper.notMem o
    simp only [mem_andThen_taken, mem_andThen_kept]
    grind
  · have := order.notMem o
    have := first.fresh.notMem_of_mem_left_finset (a := o)
    have := second.fresh.notMem_of_mem_left_finset (a := o)
    simp only [mem_andThen_made, mem_fire] at *
    grind
  · rcases List.mem_append.mp member with own | moved
    · exact first.queries_hold q own
    · obtain ⟨r, inD, rfl⟩ := List.mem_map.mp moved
      exact (r.holds_fire_iff_across label first.taken_subset first.fresh).mp
        (second.queries_hold r inD)

/-- **The composite is enabled exactly where the two steps are enabled in turn**, at a store that
contains nothing `c` made and `d` took. -/
theorem enabled_andThen_iff {label : O → R} {store : Finset O} {c d : Commit O R}
    (cProper : c.Proper) (dProper : d.Proper) (order : Precedes c d)
    (spent : Disjoint (c.made ∩ d.taken) store) :
    Enabled label store (c.andThen label d) ↔
      Enabled label store c ∧ Enabled label (fire store c) d := by
  refine ⟨fun enabled => ?_, fun ⟨first, second⟩ => enabled_andThen order first second⟩
  have spent' (o : O) := spent.notMem_of_mem_left_finset (a := o)
  have fresh (o : O) := enabled.fresh.notMem_of_mem_left_finset (a := o)
  have taken (o : O) := enabled.taken_subset (x := o)
  have kept (o : O) := enabled.kept_subset (x := o)
  simp only [Finset.mem_inter, mem_andThen_taken, mem_andThen_kept, mem_andThen_made] at *
  have first : Enabled label store c := by
    refine ⟨fun o h => taken o (Or.inl h), fun o h => ?_, cProper.apart,
      Finset.disjoint_left.mpr fun o h => ?_, fun q member => ?_⟩
    · have := cProper.notMem o
      have := taken o
      have := kept o
      grind
    · have := spent' o
      have := fresh o
      grind
    · exact enabled.queries_hold q (List.mem_append_left _ member)
  refine ⟨first, fun o h => ?_, fun o h => ?_, dProper.apart,
    Finset.disjoint_left.mpr fun o h => ?_, fun q member => ?_⟩
  · have := order.notMem o
    have := taken o
    rw [mem_fire]
    grind
  · have := order.notMem o
    have := kept o
    rw [mem_fire]
    grind
  · have := order.notMem o
    have := fresh o
    rw [mem_fire]
    grind
  · exact (q.holds_fire_iff_across label first.taken_subset first.fresh).mpr
      (enabled.queries_hold _ (List.mem_append_right _ (List.mem_map.mpr ⟨q, member, rfl⟩)))

/-- The net update of `SequentialComposition` is the composite without its queries. -/
theorem compose_eq_andThen {c d : Commit O R} (label : O → R) (cProper : c.Proper)
    (dProper : d.Proper) (order : Precedes c d) :
    c.compose d = { c.andThen label d with queries := [] } := by
  refine ext_members (fun o => ?_) (fun o => ?_) (fun o => ?_) rfl <;>
  · have := order.notMem o
    have := cProper.notMem o
    have := dProper.notMem o
    simp only [compose, sequentialTaken, sequentialInput, sequentialMade, andThen,
      Finset.mem_sdiff, Finset.mem_union]
    grind

end Commit

/-! ## Paths -/

open Commit

/-- A path on which no identity is reused: each step is proper, uses nothing that a step before it
took, and makes nothing that a step before it used or made. -/
structure NeverReused (path : List (Commit O R)) : Prop where
  proper : ∀ c ∈ path, c.Proper
  order : path.Pairwise Precedes

instance (path : List (Commit O R)) : Decidable (NeverReused path) :=
  decidable_of_iff ((∀ c ∈ path, c.Proper) ∧ path.Pairwise Precedes)
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

instance decidableExecutable (label : O → R) :
    ∀ (store : Finset O) (path : List (Commit O R)), Decidable (Executable label store path)
  | store, [] => .isTrue (.nil store)
  | store, c :: rest =>
    have := decidableExecutable label (fire store c) rest
    decidable_of_iff (Enabled label store c ∧ Executable label (fire store c) rest)
      executable_cons_iff.symm

namespace NeverReused

theorem nil : NeverReused ([] : List (Commit O R)) := ⟨by simp, .nil⟩

theorem cons_iff {c : Commit O R} {rest : List (Commit O R)} :
    NeverReused (c :: rest) ↔ c.Proper ∧ (∀ d ∈ rest, Precedes c d) ∧ NeverReused rest := by
  constructor
  · rintro ⟨proper, order⟩
    obtain ⟨here, later⟩ := List.pairwise_cons.mp order
    exact ⟨proper c List.mem_cons_self, here,
      fun d member => proper d (List.mem_cons_of_mem _ member), later⟩
  · rintro ⟨proper, here, rest, later⟩
    refine ⟨fun d member => ?_, List.pairwise_cons.mpr ⟨here, later⟩⟩
    rcases List.mem_cons.mp member with rfl | inRest
    · exact proper
    · exact rest d inRest

/-- Any part of such a path, in its order, is such a path. -/
theorem sublist {path part : List (Commit O R)} (h : NeverReused path)
    (sub : part.Sublist path) : NeverReused part :=
  ⟨fun c member => h.proper c (sub.subset member), h.order.sublist sub⟩

theorem append_left {first second : List (Commit O R)} (h : NeverReused (first ++ second)) :
    NeverReused first := h.sublist (List.sublist_append_left _ _)

theorem append_right {first second : List (Commit O R)} (h : NeverReused (first ++ second)) :
    NeverReused second := h.sublist (List.sublist_append_right _ _)

end NeverReused

/-- What the first step made is as old as the start store for the rest of a run. -/
theorem GloballyFresh.tail {store : Finset O} {c : Commit O R} {rest : List (Commit O R)}
    (fresh : GloballyFresh store (c :: rest)) : GloballyFresh (fire store c) rest := by
  obtain ⟨here, later⟩ := List.pairwise_cons.mp fresh.2
  refine ⟨fun d member => Finset.disjoint_left.mpr fun o made present => ?_, later⟩
  rcases mem_fire.mp present with ⟨old, _⟩ | fromC
  · exact Finset.disjoint_left.mp (fresh.1 d (List.mem_cons_of_mem _ member)) made old
  · exact Finset.disjoint_left.mp (here d member) fromC made

/-- **An executed sequence with fresh identities reuses none**: what a step uses was in the start
store or made before, and what a step takes is not used later. -/
theorem neverReused_of_executable {label : O → R} {store : Finset O} {path : List (Commit O R)}
    (executable : Executable label store path) (fresh : GloballyFresh store path) :
    NeverReused path := by
  induction executable with
  | nil => exact .nil
  | @cons store c rest enabled after ih =>
    have here := (List.pairwise_cons.mp fresh.2).1
    have startRest (d : Commit O R) (member : d ∈ rest) : Disjoint d.made store :=
      fresh.1 d (List.mem_cons_of_mem _ member)
    refine NeverReused.cons_iff.mpr ⟨enabled.proper, fun d member => ⟨?_, ?_⟩, ih fresh.tail⟩
    · refine Finset.disjoint_left.mpr fun o taken => ?_
      have old := enabled.taken_subset taken
      refine notMem_uses_of_absent after ?_ (fun e inRest made =>
        Finset.disjoint_left.mp (startRest e inRest) made old) d member
      exact fun present => Finset.disjoint_left.mp (disjoint_taken_fire enabled) taken present
    · refine Finset.disjoint_left.mpr fun o made named => ?_
      rcases Finset.mem_union.mp named with used | fromC
      · exact Finset.disjoint_left.mp (startRest d member) made
          ((mem_uses.mp used).elim (enabled.taken_subset ·) (enabled.kept_subset ·))
      · exact Finset.disjoint_left.mp (here d member) fromC made

/-- **The composite of a path**: its steps, in their order, as one commit. -/
def composite (label : O → R) (path : List (Commit O R)) : Commit O R :=
  path.foldr (Commit.andThen label) Commit.idle

@[simp] theorem composite_nil (label : O → R) :
    composite label ([] : List (Commit O R)) = Commit.idle := rfl

@[simp] theorem composite_cons (label : O → R) (c : Commit O R) (rest : List (Commit O R)) :
    composite label (c :: rest) = c.andThen label (composite label rest) := rfl

@[simp] theorem composite_singleton (label : O → R) (c : Commit O R) :
    composite label [c] = c := by simp

section Closed

variable {label : O → R} {path : List (Commit O R)}

/-- The three parts of a composite, occurrence by occurrence. -/
theorem mem_composite (h : NeverReused path) (o : O) :
    (o ∈ (composite label path).taken ↔ o ∈ takenOf path ∧ o ∉ madeOf path) ∧
    (o ∈ (composite label path).kept ↔ o ∈ keptOf path ∧ o ∉ madeOf path ∧ o ∉ takenOf path) ∧
    (o ∈ (composite label path).made ↔ o ∈ madeOf path ∧ o ∉ takenOf path) := by
  induction path with
  | nil => simp [Commit.idle, takenOf, keptOf, madeOf]
  | cons c rest ih =>
    obtain ⟨proper, here, later⟩ := NeverReused.cons_iff.mp h
    obtain ⟨taken, kept, made⟩ := ih later
    have := proper.notMem o
    have goneTaken : o ∈ c.taken → o ∉ takenOf rest ∧ o ∉ keptOf rest ∧ o ∉ madeOf rest := by
      intro inC
      simp only [mem_takenOf, mem_keptOf, mem_madeOf, not_exists, not_and]
      exact ⟨fun d inRest => (((here d inRest).notMem o).1 inC).1,
        fun d inRest => (((here d inRest).notMem o).1 inC).2.1,
        fun d inRest => (((here d inRest).notMem o).1 inC).2.2⟩
    have newMade : o ∈ madeOf rest → o ∉ c.kept ∧ o ∉ c.made := by
      intro inRest
      obtain ⟨d, member, made⟩ := mem_madeOf.mp inRest
      exact ((here d member).notMem o).2 made
    simp only [composite_cons, mem_andThen_taken, mem_andThen_kept, mem_andThen_made, taken, kept,
      made, takenOf, keptOf, madeOf, Finset.mem_union]
    refine ⟨?_, ?_, ?_⟩ <;> grind

/-- A path takes what its steps take and none of them made. -/
theorem composite_taken (h : NeverReused path) :
    (composite label path).taken = takenOf path \ madeOf path := by
  ext o; rw [Finset.mem_sdiff]; exact (mem_composite h o).1

/-- A path keeps what its steps keep, none of them made and none of them took. -/
theorem composite_kept (h : NeverReused path) :
    (composite label path).kept = keptOf path \ (madeOf path ∪ takenOf path) := by
  ext o; rw [Finset.mem_sdiff, Finset.mem_union, not_or]; exact (mem_composite h o).2.1

/-- A path leaves what its steps make and none of them took. -/
theorem composite_made (h : NeverReused path) :
    (composite label path).made = madeOf path \ takenOf path := by
  ext o; rw [Finset.mem_sdiff]; exact (mem_composite h o).2.2

theorem mem_uses_composite (h : NeverReused path) {o : O}
    (used : o ∈ (composite label path).uses) : ∃ c ∈ path, o ∈ c.uses := by
  rcases mem_uses.mp used with taken | kept
  · obtain ⟨c, member, inC⟩ := mem_takenOf.mp ((mem_composite h o).1.mp taken).1
    exact ⟨c, member, mem_uses.mpr (Or.inl inC)⟩
  · obtain ⟨c, member, inC⟩ := mem_keptOf.mp ((mem_composite h o).2.1.mp kept).1
    exact ⟨c, member, mem_uses.mpr (Or.inr inC)⟩

theorem composite_proper (h : NeverReused path) : (composite label path).Proper := by
  constructor
  · refine Finset.disjoint_left.mpr fun o taken kept => ?_
    have := (mem_composite h o).1.mp taken
    have := (mem_composite h o).2.1.mp kept
    grind
  · refine Finset.disjoint_left.mpr fun o made used => ?_
    have := (mem_composite h o).2.2.mp made
    rcases mem_uses.mp used with taken | kept
    · have := (mem_composite h o).1.mp taken
      grind
    · have := (mem_composite h o).2.1.mp kept
      grind

/-- What can follow every step of a path can follow its composite. -/
theorem precedes_composite {c : Commit O R} (h : NeverReused path)
    (each : ∀ d ∈ path, Precedes c d) : Precedes c (composite label path) := by
  constructor
  · refine Finset.disjoint_left.mpr fun o taken used => ?_
    obtain ⟨d, member, inD⟩ := mem_uses_composite h used
    exact Finset.disjoint_left.mp (each d member).gone taken inD
  · refine Finset.disjoint_left.mpr fun o made named => ?_
    obtain ⟨d, member, inD⟩ := mem_madeOf.mp ((mem_composite h o).2.2.mp made).1
    exact Finset.disjoint_left.mp (each d member).new inD named

theorem composite_precedes {d : Commit O R} (h : NeverReused path)
    (each : ∀ c ∈ path, Precedes c d) : Precedes (composite label path) d := by
  constructor
  · refine Finset.disjoint_left.mpr fun o taken used => ?_
    obtain ⟨c, member, inC⟩ := mem_takenOf.mp ((mem_composite h o).1.mp taken).1
    exact Finset.disjoint_left.mp (each c member).gone inC used
  · refine Finset.disjoint_left.mpr fun o made named => ?_
    rcases Finset.mem_union.mp named with used | fromPath
    · obtain ⟨c, member, inC⟩ := mem_uses_composite h used
      exact Finset.disjoint_left.mp (each c member).new made (Finset.mem_union_left _ inC)
    · obtain ⟨c, member, inC⟩ := mem_madeOf.mp ((mem_composite h o).2.2.mp fromPath).1
      exact Finset.disjoint_left.mp (each c member).new made (Finset.mem_union_right _ inC)

end Closed

/-- **The composite of a path in two parts** is the composite of the parts' composites. -/
theorem composite_append {label : O → R} {first second : List (Commit O R)}
    (h : NeverReused (first ++ second)) :
    composite label (first ++ second) =
      (composite label first).andThen label (composite label second) := by
  induction first with
  | nil => simp
  | cons c rest ih =>
    obtain ⟨proper, here, later⟩ := NeverReused.cons_iff.mp h
    rw [List.cons_append, composite_cons, ih later, composite_cons]
    refine (andThen_assoc proper
      (precedes_composite later.append_left fun d member =>
        here d (List.mem_append_left _ member)) ?_).symm
    refine precedes_composite later.append_right fun d inSecond =>
      composite_precedes later.append_left fun e inFirst => ?_
    exact (List.pairwise_append.mp later.order).2.2 e inFirst d inSecond

/-- **The spent identities** of a path: it makes them and takes them again. The composite does not
mention them. -/
def spentOf (path : List (Commit O R)) : Finset O := madeOf path ∩ takenOf path

theorem mem_spentOf {path : List (Commit O R)} {o : O} :
    o ∈ spentOf path ↔ o ∈ madeOf path ∧ o ∈ takenOf path := Finset.mem_inter

/-- The composite of an executable path reaches the store that the path reaches. -/
theorem fire_composite {label : O → R} {store : Finset O} {path : List (Commit O R)}
    (executable : Executable label store path) :
    fire store (composite label path) = fireList store path := by
  induction executable with
  | nil => simp [Commit.idle, fire]
  | @cons store c rest enabled _ ih =>
    rw [composite_cons, fire_andThen label _ enabled.fresh, ih, fireList_cons]

/-- **An executable path enables its composite.** -/
theorem enabled_composite {label : O → R} {store : Finset O} {path : List (Commit O R)}
    (h : NeverReused path) (executable : Executable label store path) :
    Enabled label store (composite label path) := by
  induction executable with
  | nil => constructor <;> simp [Commit.idle]
  | @cons store c rest enabled _ ih =>
    obtain ⟨_, here, later⟩ := NeverReused.cons_iff.mp h
    exact enabled_andThen (precedes_composite later here) enabled (ih later)

/-- **Where a path runs.** Its steps are enabled in turn exactly where its composite is enabled and no
identity is found that the path makes and takes again. -/
theorem executable_iff {label : O → R} {store : Finset O} {path : List (Commit O R)}
    (h : NeverReused path) :
    Executable label store path ↔
      Disjoint (spentOf path) store ∧ Enabled label store (composite label path) := by
  constructor
  · intro executable
    refine ⟨?_, enabled_composite h executable⟩
    induction executable with
    | nil => simp [spentOf, madeOf]
    | @cons store c rest enabled _ ih =>
      obtain ⟨_, here, later⟩ := NeverReused.cons_iff.mp h
      refine Finset.disjoint_left.mpr fun o spent present => ?_
      obtain ⟨made, taken⟩ := mem_spentOf.mp spent
      rcases Finset.mem_union.mp made with fromC | inRest
      · exact Finset.disjoint_left.mp enabled.fresh fromC present
      · obtain ⟨d, member, inD⟩ := mem_madeOf.mp inRest
        have notC : o ∉ c.taken := fun inC => (((here d member).notMem o).1 inC).2.2 inD
        exact Finset.disjoint_left.mp (ih later)
          (mem_spentOf.mpr ⟨inRest, (Finset.mem_union.mp taken).resolve_left notC⟩)
          (mem_fire.mpr (Or.inl ⟨present, notC⟩))
  · rintro ⟨spent, enabled⟩
    induction path generalizing store with
    | nil => exact .nil store
    | cons c rest ih =>
      obtain ⟨proper, here, later⟩ := NeverReused.cons_iff.mp h
      have spent' := Finset.disjoint_left.mp spent
      obtain ⟨first, second⟩ := (enabled_andThen_iff proper (composite_proper later)
        (precedes_composite later here) (Finset.disjoint_left.mpr fun o member present => by
          obtain ⟨inC, inRest⟩ := Finset.mem_inter.mp member
          exact spent' (mem_spentOf.mpr ⟨Finset.mem_union_left _ inC,
            Finset.mem_union_right _ ((mem_composite later o).1.mp inRest).1⟩) present)).mp enabled
      refine .cons first (ih later (Finset.disjoint_left.mpr fun o inBoth present => ?_) second)
      obtain ⟨made, taken⟩ := mem_spentOf.mp inBoth
      rcases mem_fire.mp present with ⟨old, _⟩ | fromC
      · exact spent' (mem_spentOf.mpr ⟨Finset.mem_union_right _ made,
          Finset.mem_union_right _ taken⟩) old
      · obtain ⟨d, member, inD⟩ := mem_madeOf.mp made
        exact (((here d member).notMem o).2 inD).2 fromC

/-- **The composite of a path is enabled exactly where its steps are enabled in turn**, at every
store without the identities that the path makes and takes again. -/
theorem enabled_composite_iff {label : O → R} {store : Finset O} {path : List (Commit O R)}
    (h : NeverReused path) (spent : Disjoint (spentOf path) store) :
    Enabled label store (composite label path) ↔ Executable label store path := by
  rw [executable_iff h, and_iff_right spent]

/-- **Where an executed path can run again.** A sequence that ran with fresh identities at one
store runs at another exactly when its composite is enabled there and none of the identities is
there that it made and took again. -/
theorem executable_iff_composite {label : O → R} {store other : Finset O}
    {path : List (Commit O R)} (ran : Executable label store path)
    (fresh : GloballyFresh store path) :
    Executable label other path ↔
      Disjoint (spentOf path) other ∧ Enabled label other (composite label path) :=
  executable_iff (neverReused_of_executable ran fresh)

/-- **To run with fresh identities is to be one step of the composite**, for a path that never uses
an identity again, at a store without its spent ones. -/
theorem executable_fresh_iff {label : O → R} {store : Finset O} {path : List (Commit O R)} :
    Executable label store path ∧ GloballyFresh store path ↔
      NeverReused path ∧ Disjoint (spentOf path) store ∧
        Enabled label store (composite label path) := by
  constructor
  · rintro ⟨executable, fresh⟩
    have h := neverReused_of_executable executable fresh
    exact ⟨h, (executable_iff h).mp executable⟩
  · rintro ⟨h, spent, enabled⟩
    refine ⟨(executable_iff h).mpr ⟨spent, enabled⟩, fun c member => ?_, ?_⟩
    · refine Finset.disjoint_left.mpr fun o inC old => ?_
      have made := mem_madeOf.mpr ⟨c, member, inC⟩
      by_cases taken : o ∈ takenOf path
      · exact Finset.disjoint_left.mp spent (mem_spentOf.mpr ⟨made, taken⟩) old
      · exact Finset.disjoint_left.mp enabled.fresh ((mem_composite h o).2.2.mpr ⟨made, taken⟩) old
    · exact h.order.imp fun order => (order.new.mono_right Finset.subset_union_right).symm

/-- **A part of a path can be one step.** A part that never uses an identity again can be replaced by
its composite, if none of its spent identities is there before it: the longer path runs as before,
to the same end. -/
theorem executable_segment_iff {label : O → R} {store after : Finset O}
    {first part last : List (Commit O R)} (h : NeverReused part)
    (spent : Disjoint (spentOf part) (fireList store first)) :
    Executable label store (first ++ (part ++ last)) ∧
        fireList store (first ++ (part ++ last)) = after ↔
      Executable label store (first ++ composite label part :: last) ∧
        fireList store (first ++ composite label part :: last) = after := by
  simp only [executable_append_iff, executable_cons_iff, enabled_composite_iff h spent,
    fireList_append, fireList_cons]
  constructor <;> rintro ⟨⟨one, two, three⟩, same⟩
  · rw [fire_composite two]
    exact ⟨⟨one, two, three⟩, same⟩
  · rw [fire_composite two] at three same
    exact ⟨⟨one, two, three⟩, same⟩

/-- The compiled condition of `ScheduleComposition` is the enabling test of the composite. -/
theorem compile_condition_iff_composite {label : O → R} {store : Finset O}
    {path : List (Commit O R)} (h : NeverReused path) (spent : Disjoint (spentOf path) store) :
    (CompiledSchedule.compile label path).condition.Holds label store ↔
      Enabled label store (composite label path) :=
  (CompiledSchedule.compile_condition_iff label path store).trans
    (enabled_composite_iff h spent).symm

/-! ## Leading a commit back -/

namespace Commit

/-- The commit that leads back: it takes what `c` made and makes what `c` took. -/
def reverse (label : O → R) (c : Commit O R) : Commit O R where
  taken := c.made
  kept := c.kept
  made := c.taken
  queries := c.queries.map (PredicateQuery.across label c)

@[simp] theorem reverse_reverse (label : O → R) (c : Commit O R) :
    (c.reverse label).reverse label = c := by
  refine ext_members (fun _ => .rfl) (fun _ => .rfl) (fun _ => .rfl) ?_
  change (c.queries.map _).map _ = _
  rw [List.map_map]
  refine (List.map_congr_left fun q _ => ?_).trans (List.map_id _)
  refine PredicateQuery.ext_seen rfl fun o => ?_
  simp only [Function.comp_apply, PredicateQuery.mem_across_seen, PredicateQuery.across_region,
    reverse, id]
  grind

theorem fire_reverse {label : O → R} {store : Finset O} {c : Commit O R}
    (enabled : Enabled label store c) : fire (fire store c) (c.reverse label) = store := by
  ext o
  have := enabled.taken_subset (x := o)
  have := enabled.fresh.notMem_of_mem_left_finset (a := o)
  simp only [mem_fire, reverse]
  grind

theorem enabled_reverse {label : O → R} {store : Finset O} {c : Commit O R}
    (enabled : Enabled label store c) : Enabled label (fire store c) (c.reverse label) where
  taken_subset := made_subset_fire
  kept_subset := kept_subset_fire enabled
  apart := Finset.disjoint_left.mpr fun o made kept => (enabled.proper.notMem o).2 made |>.2 kept
  fresh := disjoint_taken_fire enabled
  queries_hold := by
    intro q member
    obtain ⟨r, inC, rfl⟩ := List.mem_map.mp member
    rw [(r.across label c).holds_fire_iff_across label enabled.taken_subset enabled.fresh,
      PredicateQuery.across_across]
    exact enabled.queries_hold r inC

/-- Two stores at which a commit is enabled and from which it reaches one store are the same. -/
theorem before_unique {label : O → R} {store other : Finset O} {c : Commit O R}
    (enabled : Enabled label store c) (enabled' : Enabled label other c)
    (same : fire store c = fire other c) : store = other := by
  rw [← fire_reverse enabled, same, fire_reverse enabled']

/-- **A store is the result of a commit exactly when the reverse is enabled there, and then it is
the result of exactly one store.** -/
theorem existsUnique_before_iff {label : O → R} {after : Finset O} {c : Commit O R} :
    (∃! before, Enabled label before c ∧ fire before c = after) ↔
      Enabled label after (c.reverse label) := by
  constructor
  · rintro ⟨before, ⟨enabled, rfl⟩, _⟩
    exact enabled_reverse enabled
  · intro enabled
    have back := enabled_reverse enabled
    have lead := fire_reverse enabled
    rw [reverse_reverse] at back lead
    exact ⟨_, ⟨back, lead⟩, fun other h => before_unique h.1 back (h.2.trans lead.symm)⟩

end Commit

/-- Two stores from which a path runs to one store are the same. -/
theorem start_unique {label : O → R} {store other : Finset O} {path : List (Commit O R)}
    (first : Executable label store path) (second : Executable label other path)
    (same : fireList store path = fireList other path) : store = other := by
  induction path generalizing store other with
  | nil => exact same
  | cons c rest ih =>
    obtain ⟨enabled, after⟩ := executable_cons_iff.mp first
    obtain ⟨enabled', after'⟩ := executable_cons_iff.mp second
    exact Commit.before_unique enabled enabled' (ih after after' same)

/-- **A store is the end of a path exactly when the reverse of the composite is enabled there, and
then it is the end of the path from exactly one store.** The store must contain nothing that the
path both made and took. -/
theorem existsUnique_start_iff {label : O → R} {after : Finset O} {path : List (Commit O R)}
    (h : NeverReused path) (spent : Disjoint (spentOf path) after) :
    (∃! before, Executable label before path ∧ fireList before path = after) ↔
      Enabled label after ((composite label path).reverse label) := by
  constructor
  · rintro ⟨before, ⟨executable, rfl⟩, _⟩
    rw [← fire_composite executable]
    exact Commit.enabled_reverse (enabled_composite h executable)
  · intro enabled
    obtain ⟨before, ⟨start, lead⟩, _⟩ := Commit.existsUnique_before_iff.mpr enabled
    have spentBefore : Disjoint (spentOf path) before := by
      refine Finset.disjoint_left.mpr fun o inBoth present => ?_
      refine Finset.disjoint_left.mp spent inBoth ?_
      rw [← lead]
      exact mem_fire.mpr (Or.inl ⟨present, fun inComposite =>
        ((mem_composite h o).1.mp inComposite).2 (mem_spentOf.mp inBoth).1⟩)
    have executable := (enabled_composite_iff h spentBefore).mp start
    rw [fire_composite executable] at lead
    exact ⟨before, ⟨executable, lead⟩, fun other h => start_unique h.1 executable
      (h.2.trans lead.symm)⟩

/-! ## Reading steps -/

namespace Commit

/-- A commit that neither takes nor makes. -/
structure ReadOnly (c : Commit O R) : Prop where
  taken : c.taken = ∅
  made : c.made = ∅

instance (c : Commit O R) : Decidable c.ReadOnly :=
  decidable_of_iff (c.taken = ∅ ∧ c.made = ∅) ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

namespace ReadOnly

variable {label : O → R} {store : Finset O} {c d : Commit O R}

/-- A reading step moves no query. -/
theorem across_eq (reads : c.ReadOnly) (q : PredicateQuery O R) : q.across label c = q :=
  PredicateQuery.ext_seen rfl fun o => by
    simp [PredicateQuery.mem_across_seen, reads.taken, reads.made]

theorem andThen_queries_eq (reads : c.ReadOnly) :
    (c.andThen label d).queries = c.queries ++ d.queries := by
  rw [andThen_queries, List.map_congr_left fun q _ => reads.across_eq q, List.map_id']

/-- Two reading steps make a reading step. -/
theorem andThen (first : c.ReadOnly) (second : d.ReadOnly) : (c.andThen label d).ReadOnly :=
  ⟨by simp [Commit.andThen, first.taken, second.taken], by
    simp [Commit.andThen, first.made, second.made]⟩

/-- **A reading step is its own square**, up to asking the same queries twice. -/
theorem andThen_self (reads : c.ReadOnly) :
    c.andThen label c = { c with queries := c.queries ++ c.queries } :=
  ext_members (by simp [reads.made]) (by simp [reads.taken, reads.made])
    (by simp [reads.made]) reads.andThen_queries_eq

/-- **Two reading steps can be exchanged**, up to the order of their queries. -/
theorem andThen_comm (first : c.ReadOnly) (second : d.ReadOnly) :
    d.andThen label c = { c.andThen label d with queries := d.queries ++ c.queries } :=
  ext_members (by simp [first.taken, second.taken])
    (by simp [first.taken, first.made, second.taken, second.made, or_comm])
    (by simp [first.made, second.made]) second.andThen_queries_eq

/-- A reading step before any other asks for what both ask for, and nothing else. -/
theorem enabled_andThen_iff (reads : c.ReadOnly) :
    Enabled label store (c.andThen label d) ↔ Enabled label store c ∧ Enabled label store d := by
  constructor
  · intro h
    have taken (o : O) := h.taken_subset (x := o)
    have kept (o : O) := h.kept_subset (x := o)
    have apart (o : O) := h.apart.notMem_of_mem_left_finset (a := o)
    have fresh (o : O) := h.fresh.notMem_of_mem_left_finset (a := o)
    simp only [mem_andThen_taken, mem_andThen_kept, mem_andThen_made, reads.taken, reads.made,
      Finset.notMem_empty, not_false_eq_true, and_true, false_or, false_and] at taken kept apart fresh
    refine ⟨⟨by simp [reads.taken], fun o inC => ?_, by simp [reads.taken], by simp [reads.made],
        fun q member => h.queries_hold q (List.mem_append_left _ member)⟩,
      fun o => taken o, fun o inD => kept o (Or.inr inD),
      Finset.disjoint_left.mpr fun o inD inKept => apart o inD (Or.inr inKept),
      Finset.disjoint_left.mpr fun o => fresh o, fun q member => ?_⟩
    · by_cases inD : o ∈ d.taken
      · exact taken o inD
      · exact kept o (Or.inl ⟨inC, inD⟩)
    · refine h.queries_hold q ?_
      rw [reads.andThen_queries_eq]
      exact List.mem_append_right _ member
  · rintro ⟨first, second⟩
    have still : fire store c = store := by simp [fire, reads.taken, reads.made]
    refine enabled_andThen ⟨by simp [reads.taken], ?_⟩ first (by rwa [still])
    refine Finset.disjoint_left.mpr fun o inD named => ?_
    simp only [reads.made, Finset.union_empty, mem_uses, reads.taken, Finset.notMem_empty,
      false_or] at named
    exact Finset.disjoint_left.mp second.fresh inD (first.kept_subset named)

end ReadOnly

end Commit

omit [DecidableEq O] in
theorem enabled_idle (label : O → R) (store : Finset O) :
    Enabled label store (Commit.idle : Commit O R) := by
  constructor <;> simp [Commit.idle]

omit [DecidableEq O] in
/-- To keep an occurrence is possible where it is. -/
theorem enabled_keepOne_iff {label : O → R} {store : Finset O} {o : O} :
    Enabled label store (.keepOne o) ↔ o ∈ store :=
  ⟨fun h => h.kept_subset (Finset.mem_singleton_self o),
    fun present => by constructor <;> simp [Commit.keepOne, present]⟩

omit [DecidableEq O] in
/-- To see that a region consists of these occurrences is possible where it does. -/
theorem enabled_query_iff {label : O → R} {store seen : Finset O} {region : R → Bool} :
    Enabled label store ⟨∅, ∅, ∅, [⟨region, seen⟩]⟩ ↔ regionOf label store region = seen :=
  ⟨fun h => h.queries_hold _ (List.mem_singleton_self _),
    fun same => by constructor <;> simp [PredicateQuery.Holds, same]⟩

/-- **The composite of reading steps is enabled where each of them is.** Their order and their
repetitions do not matter. -/
theorem enabled_composite_iff_of_readOnly {label : O → R} {store : Finset O}
    {path : List (Commit O R)} (reads : ∀ c ∈ path, c.ReadOnly) :
    Enabled label store (composite label path) ↔ ∀ c ∈ path, Enabled label store c := by
  induction path with
  | nil => simpa using enabled_composite (label := label) (store := store) .nil (.nil store)
  | cons c rest ih =>
    rw [composite_cons, (reads c List.mem_cons_self).enabled_andThen_iff,
      ih fun d member => reads d (List.mem_cons_of_mem _ member), List.forall_mem_cons]

theorem composite_readOnly {label : O → R} {path : List (Commit O R)}
    (reads : ∀ c ∈ path, c.ReadOnly) : (composite label path).ReadOnly := by
  induction path with
  | nil => exact ⟨rfl, rfl⟩
  | cons c rest ih =>
    exact (reads c List.mem_cons_self).andThen
      (ih fun d member => reads d (List.mem_cons_of_mem _ member))

/-- **A reading step leaves no trace**: whichever reading steps are dropped from a run, the rest
runs and ends in the same store. -/
theorem drop_readOnly {α : Type w} {label : O → R} {store : Finset O} (step : α → Commit O R)
    (kept : α → Bool) {run : List α} (reads : ∀ x ∈ run, kept x = false → (step x).ReadOnly)
    (executable : Executable label store (run.map step)) :
    Executable label store ((run.filter kept).map step) ∧
      fireList store ((run.filter kept).map step) = fireList store (run.map step) := by
  induction run generalizing store with
  | nil => exact ⟨.nil _, rfl⟩
  | cons x rest ih =>
    obtain ⟨enabled, after⟩ := executable_cons_iff.mp executable
    obtain ⟨runs, same⟩ := ih (fun y member => reads y (List.mem_cons_of_mem _ member)) after
    cases keep : kept x with
    | true =>
      rw [List.filter_cons_of_pos keep]
      exact ⟨.cons enabled runs, same⟩
    | false =>
      have step_reads := reads x List.mem_cons_self keep
      have still : fire store (step x) = store := by
        simp [fire, step_reads.taken, step_reads.made]
      rw [List.filter_cons_of_neg (by simp [keep]), List.map_cons, fireList_cons, still]
      rw [still] at runs same
      exact ⟨runs, same⟩

/-! ## Controls -/

namespace Controls

/-- It sees that the store is empty. -/
def seesNothing : Commit ℕ ℕ := ⟨∅, ∅, ∅, [⟨fun _ => true, ∅⟩]⟩

/-- **A spent identity is forgotten.** A path that makes `5` and takes it again has the composite
that does nothing. This is enabled at a store that contains `5`, and the path does not run there. So
the condition on the spent identities cannot be left out of `executable_iff`. -/
theorem spent_identity_is_forgotten :
    NeverReused [makeOne 5, (takeOne 5 : Commit ℕ ℕ)] ∧
      Enabled id {5} (composite id [makeOne 5, (takeOne 5 : Commit ℕ ℕ)]) ∧
      ¬ Executable id {5} [makeOne 5, (takeOne 5 : Commit ℕ ℕ)] := by
  decide

/-- **A contradiction is forgotten with it.** The path makes `0`, sees an empty store and takes `0`.
It reuses no identity and runs nowhere. Its composite asks for a store with `0` and nothing else. -/
theorem contradiction_is_forgotten :
    NeverReused [makeOne 0, seesNothing, takeOne 0] ∧
      (∀ store, ¬ Executable id store [makeOne 0, seesNothing, takeOne 0]) ∧
      Enabled id {0} (composite id [makeOne 0, seesNothing, takeOne 0]) := by
  refine ⟨by decide, fun store run => ?_, by decide⟩
  obtain ⟨enabled, _⟩ := executable_cons_iff.mp (executable_cons_iff.mp run).2
  have none_there : regionOf id (fire store (makeOne 0 : Commit ℕ ℕ)) (fun _ => true) = ∅ :=
    enabled.queries_hold ⟨fun _ => true, ∅⟩ (List.mem_singleton_self _)
  have here : 0 ∈ regionOf id (fire store (makeOne 0 : Commit ℕ ℕ)) fun _ => true :=
    mem_regionOf.mpr ⟨made_subset_fire (Finset.mem_singleton_self 0), rfl⟩
  rw [none_there] at here
  exact Finset.notMem_empty 0 here

/-- The same with two steps: the second takes `0` out of a store that it sees to be empty. -/
theorem contradictory_step_is_forgotten :
    NeverReused [makeOne 0, { seesNothing with taken := {0} }] ∧
      (∀ store, ¬ Executable id store [makeOne 0, { seesNothing with taken := {0} }]) ∧
      Enabled id {0} (composite id [makeOne 0, { seesNothing with taken := {0} }]) := by
  refine ⟨by decide, fun store run => ?_, by decide⟩
  obtain ⟨enabled, _⟩ := executable_cons_iff.mp (executable_cons_iff.mp run).2
  have none_there : regionOf id (fire store (makeOne 0 : Commit ℕ ℕ)) (fun _ => true) = ∅ :=
    enabled.queries_hold ⟨fun _ => true, ∅⟩ (List.mem_singleton_self _)
  have here : 0 ∈ regionOf id (fire store (makeOne 0 : Commit ℕ ℕ)) fun _ => true :=
    mem_regionOf.mpr ⟨enabled.taken_subset (Finset.mem_singleton_self 0), rfl⟩
  rw [none_there] at here
  exact Finset.notMem_empty 0 here

end Controls

end Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits
