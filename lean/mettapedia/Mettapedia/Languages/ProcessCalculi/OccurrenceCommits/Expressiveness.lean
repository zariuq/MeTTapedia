module

public import Mettapedia.Languages.ProcessCalculi.OccurrenceCommits.Independence

/-!
# Expressiveness of one occurrence commit

An encoding preserves enabledness, the resulting multiset of labels
and independence from every other enabled commit. With this choice of
observations the separation laws depend on whether labels can repeat
and whether a queried region can grow beyond every finite bound.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits

universe u v w

variable {O : Type u} [DecidableEq O] {R : Type v}

/-! ## Separations -/

/-- **Without take, stores never shrink.** -/
theorem subset_fire_of_noTake {store : Finset O} {c : Commit O R} (noTake : c.taken = ∅) :
    store ⊆ fire store c := by
  intro o member
  exact mem_fire.mpr (Or.inl ⟨member, by simp [noTake]⟩)

/-- **Without make, stores never grow.** -/
theorem fire_subset_of_noMake {store : Finset O} {c : Commit O R} (noMake : c.made = ∅) :
    fire store c ⊆ store := by
  intro o member
  rcases mem_fire.mp member with ⟨inStore, _⟩ | made
  · exact inStore
  · simp [noMake] at made

/-- **No make spoils a keep.** A commit without predicate queries is spoiled only by takes. -/
theorem keep_never_spoiled_by_make {label : O → R} {c d : Commit O R} (positive : c.Positive)
    (noTake : d.taken = ∅) : ¬ Spoils label d c := by
  rintro (kept | ⟨read, member, -⟩)
  · simp [noTake] at kept
  · simp [show c.queries = [] from positive] at member

/-- **Every predicate query is spoiled by an arrival into its region.** Whatever a predicate query
saw, a commit that makes one occurrence with a label of its region spoils it. -/
theorem predicateQuery_spoiled_by_maker {label : O → R} {c : Commit O R} {read : PredicateQuery O R}
    (member : read ∈ c.queries) {o : O} (inRegion : read.region (label o) = true) :
    Spoils label ⟨∅, ∅, {o}, []⟩ c :=
  Or.inr ⟨read, member, o, by simp, inRegion⟩

/-! ### Fresh names -/

section Names

variable {N : Type w} [DecidableEq N] (label : O → R) (names : R → Finset N)

/-- The names occurring in a set of occurrences. -/
def storeNames (X : Finset O) : Finset N := X.biUnion fun o => names (label o)

variable {label names}

/-- A commit builds names only from the names it uses and from constants. -/
def NameClosed (constants : Finset N) (c : Commit O R) : Prop :=
  ∀ o ∈ c.made, names (label o) ⊆ storeNames label names (c.taken ∪ c.kept) ∪ constants

theorem storeNames_fire_subset {constants : Finset N} {store : Finset O} {c : Commit O R}
    (enabled : Enabled label store c) (closed : NameClosed (label := label) (names := names) constants c) :
    storeNames label names (fire store c) ⊆ storeNames label names store ∪ constants := by
  intro n member
  obtain ⟨o, inFire, inNames⟩ := Finset.mem_biUnion.mp member
  rcases mem_fire.mp inFire with ⟨inStore, _⟩ | made
  · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨o, inStore, inNames⟩)
  · rcases Finset.mem_union.mp (closed o made inNames) with used | constant
    · obtain ⟨x, inUses, inX⟩ := Finset.mem_biUnion.mp used
      have inStore : x ∈ store := by
        rcases Finset.mem_union.mp inUses with taken | kept
        · exact enabled.taken_subset taken
        · exact enabled.kept_subset kept
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨x, inStore, inX⟩)
    · exact Finset.mem_union_right _ constant

end Names

/-! ## Definability -/

/-- `e` **encodes** `c`: at every store it is enabled exactly when `c` is, it then fires to a store
with the same labels counted, and it is independent of exactly the commits enabled alongside that
`c` is independent of. -/
structure Encodes (label : O → R) (c e : Commit O R) : Prop where
  enabled_iff : ∀ store, Enabled label store c ↔ Enabled label store e
  labels_eq : ∀ store, Enabled label store c → labels label (fire store c) = labels label (fire store e)
  independent_iff : ∀ store d, Enabled label store c → Enabled label store d →
    (Independent label c d ↔ Independent label e d)

theorem Encodes.refl (label : O → R) (c : Commit O R) : Encodes label c c :=
  ⟨fun _ => Iff.rfl, fun _ _ => rfl, fun _ _ _ _ => Iff.rfl⟩

theorem Encodes.trans {label : O → R} {c e f : Commit O R} (first : Encodes label c e)
    (second : Encodes label e f) : Encodes label c f where
  enabled_iff store := (first.enabled_iff store).trans (second.enabled_iff store)
  labels_eq store enabled :=
    (first.labels_eq store enabled).trans
      (second.labels_eq store ((first.enabled_iff store).mp enabled))
  independent_iff store d enabledC enabledD :=
    (first.independent_iff store d enabledC enabledD).trans
      (second.independent_iff store d ((first.enabled_iff store).mp enabledC) enabledD)

/-- **Take is not encoded without take.** A commit that removes a label from a store it fires at
is encoded by no commit that takes nothing. -/
theorem not_encodes_of_takeFree {label : O → R} {store : Finset O} {c e : Commit O R}
    (enabled : Enabled label store c) (removes : ¬ labels label store ≤ labels label (fire store c))
    (takeFree : e.taken = ∅) : ¬ Encodes label c e := fun encodes => by
  rw [encodes.labels_eq store enabled] at removes
  exact removes (labels_mono (subset_fire_of_noTake takeFree))

/-- **Make is not encoded without make.** A commit that adds a label to a store it fires at is
encoded by no commit that makes nothing. -/
theorem not_encodes_of_makeFree {label : O → R} {store : Finset O} {c e : Commit O R}
    (enabled : Enabled label store c) (adds : ¬ labels label (fire store c) ≤ labels label store)
    (makeFree : e.made = ∅) : ¬ Encodes label c e := fun encodes => by
  rw [encodes.labels_eq store enabled] at adds
  exact adds (labels_mono (fire_subset_of_noMake makeFree))

/-- **A predicate query is not encoded by a positive commit**, when its region can receive an
occurrence outside any finite set: such an arrival disables the predicate query, and by the frame
law it disables no positive commit that does not make it. -/
theorem not_encodes_predicateQuery {label : O → R} {store : Finset O} {c e : Commit O R}
    {read : PredicateQuery O R} (enabled : Enabled label store c) (member : read ∈ c.queries)
    (unbounded : ∀ F : Finset O, ∃ o ∉ F, read.region (label o) = true) (positive : e.Positive) :
    ¬ Encodes label c e := fun encodes => by
  obtain ⟨o, outside, inRegion⟩ := unbounded (store ∪ e.made)
  have absent : o ∉ store := fun inStore => outside (Finset.mem_union_left _ inStore)
  have notMade : o ∉ e.made := fun made => outside (Finset.mem_union_right _ made)
  have eLater : Enabled label (store ∪ {o}) e :=
    ((encodes.enabled_iff store).mp enabled).frame_of_positive positive
      (Finset.disjoint_singleton_right.mpr notMade)
  have holds := ((encodes.enabled_iff _).mpr eLater).queries_hold read member
  have before := enabled.queries_hold read member
  unfold PredicateQuery.Holds at holds before
  have seen : o ∈ read.seen := by
    rw [← holds]
    exact mem_regionOf.mpr ⟨Finset.mem_union_right _ (Finset.mem_singleton_self o), inRegion⟩
  rw [← before] at seen
  exact absent (mem_regionOf.mp seen).1

/-- **Keep is not encoded without keep**, when labels repeat. Let a positive commit keep `o`,
and let an occurrence `o'` with the label of `o` be able to arrive. A commit without keep that
took `o` would stop commuting with a second keeper of `o`; one that did not take `o` must query the
label of `o` to be disabled where `o` is missing, and then the arrival of `o'` disables it while
the keeper stays enabled. -/
theorem not_encodes_keep {label : O → R} {store : Finset O} {c e : Commit O R} {o o' : O}
    (positive : c.Positive) (enabled : Enabled label store c) (kept : o ∈ c.kept)
    (absent : o' ∉ store) (notMade : o' ∉ c.made) (sameLabel : label o' = label o)
    (keepFree : e.kept = ∅) : ¬ Encodes label c e := fun encodes => by
  have eEnabled := (encodes.enabled_iff store).mp enabled
  have present : o ∈ store := enabled.kept_subset kept
  have cQueries : c.queries = [] := positive
  by_cases taken : o ∈ e.taken
  · -- A second keeper of `o` commutes with `c`, not with `e`.
    let second : Commit O R := ⟨∅, {o}, ∅, []⟩
    have secondEnabled : Enabled label store second :=
      ⟨Finset.empty_subset _, Finset.singleton_subset_iff.mpr present, Finset.disjoint_empty_left _,
        Finset.disjoint_empty_left _, by simp [second]⟩
    have independentC : Independent label c second := by
      refine ⟨?_, ?_, ?_⟩
      · rintro (common | common) <;> simp [second] at common
      · rintro (common | ⟨read, member, -⟩)
        · refine common (Finset.disjoint_singleton_right.mpr fun inTaken => ?_)
          exact Finset.disjoint_left.mp enabled.apart inTaken kept
        · simp [second] at member
      · rintro (common | ⟨read, member, -⟩)
        · simp [second] at common
        · simp [cQueries] at member
    have independentE := (encodes.independent_iff store second enabled secondEnabled).mp independentC
    exact independentE.2.1 (Or.inl (Finset.not_disjoint_iff.mpr ⟨o, taken, by simp [second]⟩))
  · -- `e` must query the label of `o`.
    have readsLabel : ∃ read ∈ e.queries, read.region (label o) = true := by
      by_contra none
      simp only [not_exists, not_and, Bool.not_eq_true] at none
      have eEarlier : Enabled label (store.erase o) e := by
        refine ⟨fun x inTaken => Finset.mem_erase.mpr ⟨fun same => taken (same ▸ inTaken),
            eEnabled.taken_subset inTaken⟩, by simp [keepFree], eEnabled.apart,
          Finset.disjoint_of_subset_right (Finset.erase_subset _ _) eEnabled.fresh, ?_⟩
        intro read member
        have holds := eEnabled.queries_hold read member
        unfold PredicateQuery.Holds at holds ⊢
        rw [← holds]
        ext x
        simp only [mem_regionOf, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, inStore⟩, inRegion⟩
          exact ⟨inStore, inRegion⟩
        · rintro ⟨inStore, inRegion⟩
          refine ⟨⟨fun same => ?_, inStore⟩, inRegion⟩
          subst same
          rw [none read member] at inRegion
          exact absurd inRegion (by decide)
      have cEarlier := (encodes.enabled_iff _).mpr eEarlier
      exact (Finset.notMem_erase o store) (cEarlier.kept_subset kept)
    obtain ⟨read, member, inRegion⟩ := readsLabel
    have cLater : Enabled label (store ∪ {o'}) c :=
      enabled.frame_of_positive positive (Finset.disjoint_singleton_right.mpr notMade)
    have holds := ((encodes.enabled_iff _).mp cLater).queries_hold read member
    have before := eEnabled.queries_hold read member
    unfold PredicateQuery.Holds at holds before
    have seen : o' ∈ read.seen := by
      rw [← holds]
      exact mem_regionOf.mpr ⟨Finset.mem_union_right _ (Finset.mem_singleton_self o'),
        sameLabel ▸ inRegion⟩
    rw [← before] at seen
    exact absent (mem_regionOf.mp seen).1

section Injective

variable [DecidableEq R]

/-- A predicate query of the region of one label, having seen one occurrence. -/
def singletonQuery (label : O → R) (o : O) : PredicateQuery O R :=
  ⟨fun r => decide (r = label o), {o}⟩

/-- Replace the keep of `o` by a predicate query of the label of `o`. -/
def keepAsQuery (label : O → R) (o : O) (c : Commit O R) : Commit O R :=
  ⟨c.taken, c.kept.erase o, c.made, singletonQuery label o :: c.queries⟩

theorem singletonQuery_holds_iff {label : O → R} (injective : Function.Injective label)
    {store : Finset O} {o : O} : (singletonQuery label o).Holds label store ↔ o ∈ store := by
  unfold PredicateQuery.Holds singletonQuery
  dsimp only
  constructor
  · intro holds
    have member : o ∈ ({o} : Finset O) := Finset.mem_singleton_self o
    rw [← holds] at member
    exact (mem_regionOf.mp member).1
  · intro present
    ext x
    simp only [mem_regionOf, Finset.mem_singleton, decide_eq_true_eq, injective.eq_iff]
    constructor
    · exact fun both => both.2
    · rintro rfl
      exact ⟨present, rfl⟩

/-- **With an injective label, a keep is encoded by a predicate query of its own label.** So the
separation of keep from predicate query needs labels that repeat. -/
theorem encodes_keepAsQuery {label : O → R} (injective : Function.Injective label)
    {c : Commit O R} {o : O} (kept : o ∈ c.kept) (notTaken : o ∉ c.taken) :
    Encodes label c (keepAsQuery label o c) where
  enabled_iff store := by
    constructor
    · intro enabled
      refine ⟨enabled.taken_subset, (Finset.erase_subset _ _).trans enabled.kept_subset,
        Finset.disjoint_of_subset_right (Finset.erase_subset _ _) enabled.apart, enabled.fresh, ?_⟩
      intro read member
      rcases List.mem_cons.mp member with same | member
      · subst same
        exact (singletonQuery_holds_iff injective).mpr (enabled.kept_subset kept)
      · exact enabled.queries_hold read member
    · intro enabled
      have present : o ∈ store :=
        (singletonQuery_holds_iff injective).mp (enabled.queries_hold _ List.mem_cons_self)
      refine ⟨enabled.taken_subset, ?_, ?_, enabled.fresh,
        fun read member => enabled.queries_hold read (List.mem_cons_of_mem _ member)⟩
      · intro x keptX
        by_cases same : x = o
        · exact same ▸ present
        · exact enabled.kept_subset (Finset.mem_erase.mpr ⟨same, keptX⟩)
      · refine Finset.disjoint_left.mpr fun x inTaken keptX => ?_
        by_cases same : x = o
        · exact notTaken (same ▸ inTaken)
        · exact Finset.disjoint_left.mp enabled.apart inTaken (Finset.mem_erase.mpr ⟨same, keptX⟩)
  labels_eq _ _ := rfl
  independent_iff store d enabledC enabledD := by
    have present : o ∈ store := enabledC.kept_subset kept
    have notMade : o ∉ d.made := fun made => Finset.disjoint_left.mp enabledD.fresh made present
    have spoils : Spoils label d c ↔ Spoils label d (keepAsQuery label o c) := by
      unfold Spoils WritesInto keepAsQuery singletonQuery
      simp only [Finset.not_disjoint_iff, Finset.mem_erase, List.mem_cons, exists_eq_or_imp,
        decide_eq_true_eq, injective.eq_iff, exists_eq_right, Finset.mem_union, notMade, or_false]
      constructor
      · rintro (⟨x, inTaken, keptX⟩ | writes)
        · by_cases same : x = o
          · exact Or.inr (Or.inl (same ▸ inTaken))
          · exact Or.inl ⟨x, inTaken, same, keptX⟩
        · exact Or.inr (Or.inr writes)
      · rintro (⟨x, inTaken, -, keptX⟩ | inTaken | writes)
        · exact Or.inl ⟨x, inTaken, keptX⟩
        · exact Or.inl ⟨o, inTaken, kept⟩
        · exact Or.inr writes
    exact and_congr Iff.rfl (and_congr Iff.rfl (not_congr spoils))

end Injective

/-! ### Fresh names are separated from name-closed commits, and refine make -/

section NewNames

variable {N : Type w} [DecidableEq N] {label : O → R} {names : R → Finset N}

omit [DecidableEq O] in
/-- The names of a set of occurrences depend only on its labels. -/
theorem storeNames_eq_of_labels_eq {X Y : Finset O} (same : labels label X = labels label Y) :
    storeNames label names X = storeNames label names Y := by
  have mem : ∀ r, r ∈ labels label X ↔ r ∈ labels label Y := fun r => by rw [same]
  simp only [labels, Multiset.mem_map, Finset.mem_val] at mem
  ext n
  simp only [storeNames, Finset.mem_biUnion]
  constructor
  · rintro ⟨x, inX, inNames⟩
    obtain ⟨y, inY, eq⟩ := (mem (label x)).mp ⟨x, inX, rfl⟩
    exact ⟨y, inY, by rw [eq]; exact inNames⟩
  · rintro ⟨y, inY, inNames⟩
    obtain ⟨x, inX, eq⟩ := (mem (label y)).mpr ⟨y, inY, rfl⟩
    exact ⟨x, inX, by rw [eq]; exact inNames⟩

/-- **Fresh names are not encoded by name-closed commits.** A commit that brings a name into a
store, outside its names and the constants, is encoded by no name-closed commit. -/
theorem not_encodes_of_nameClosed {constants : Finset N} {store : Finset O} {c e : Commit O R}
    (enabled : Enabled label store c)
    (newName : ¬ storeNames label names (fire store c) ⊆ storeNames label names store ∪ constants)
    (closed : NameClosed (label := label) (names := names) constants e) : ¬ Encodes label c e :=
  fun encodes => by
    rw [storeNames_eq_of_labels_eq (encodes.labels_eq store enabled)] at newName
    exact newName (storeNames_fire_subset ((encodes.enabled_iff store).mp enabled) closed)

omit [DecidableEq N] in
theorem storeNames_fire_subset_of_noMake [DecidableEq N] {store : Finset O} {c : Commit O R}
    (noMake : c.made = ∅) :
    storeNames label names (fire store c) ⊆ storeNames label names store :=
  Finset.biUnion_subset_biUnion_of_subset_left _ (fire_subset_of_noMake noMake)

/-- **A fresh name refines make.** A commit that brings in a name outside the store's names and
the constants makes something, and grows the store: in this model a fresh name exists only on a
made occurrence, so ν breaks the law that separates make and is not a component beside it. -/
theorem newName_grows_store {constants : Finset N} {store : Finset O} {c : Commit O R}
    (enabled : Enabled label store c)
    (newName : ¬ storeNames label names (fire store c) ⊆ storeNames label names store ∪ constants) :
    c.made.Nonempty ∧ ¬ fire store c ⊆ store := by
  have made : c.made.Nonempty := by
    by_contra empty
    rw [Finset.not_nonempty_iff_eq_empty] at empty
    exact newName ((storeNames_fire_subset_of_noMake empty).trans Finset.subset_union_left)
  refine ⟨made, fun sub => ?_⟩
  obtain ⟨x, madeX⟩ := made
  exact Finset.disjoint_left.mp enabled.fresh madeX (sub (made_subset_fire madeX))

end NewNames

end Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits
