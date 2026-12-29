module

public import Mettapedia.Languages.ProcessCalculi.OccurrenceCommits.Store

/-!
# Exactness of occurrence-level independence with predicate queries

Two commits are enabled at one store. When may they run in parallel, or in either order, without
changing what the program means? This module gives a relation that is computed from the two
commits alone, and proves that it is exactly the commutation relation, at every store.

## The static relation

* Two commits **clash** when they take a common occurrence, or claim a common fresh identity
  (`Clash`). A clash blocks both orders.
* A commit `d` **spoils** a commit `c` when `d` takes something `c` keeps, or writes (takes or
  makes) an occurrence inside the region of a predicate query of `c` (`Spoils`, `WritesInto`).
* Two commits are **independent** when they do not clash and neither spoils the other
  (`Independent`). The relation mentions no store.

## Exactness

* **One order** (`enabled_fire_iff`): for commits `c` and `d` enabled at a store, `c` is still
  enabled after `d` fires exactly when they do not clash and `d` does not spoil `c`.
* **Both orders** (`independent_iff_both_orders`): two enabled commits are independent exactly when
  each stays enabled after the other. Then both orders reach one store (`fire_comm`).
* A clash or mutual spoiling blocks both orders (`neither_order_iff`).
  Without a clash, a one-way spoil forces the spoiled commit to go first
  (`spoils_blocks_one_order`). The write-skew example in `Waves` has disjoint
  takes and fresh outputs, yet each step takes an input the other keeps.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits

universe u v

variable {O : Type u} [DecidableEq O] {R : Type v}

/-- `d` writes, by taking or making, an occurrence inside the region of a predicate query of `c`. -/
def WritesInto (label : O → R) (d c : Commit O R) : Prop :=
  ∃ read ∈ c.queries, ∃ o ∈ d.taken ∪ d.made, read.region (label o) = true

/-- `WritesInto` is `Writes` at the region of some predicate query of `c`: `d` writes into `c`'s
queried regions exactly when it writes the region of one of `c`'s predicate queries. -/
theorem writesInto_iff {label : O → R} {d c : Commit O R} :
    WritesInto label d c ↔ ∃ read ∈ c.queries, Writes label d read.region := Iff.rfl

/-- `c` and `d` take a common occurrence or claim a common fresh identity. -/
def Clash (c d : Commit O R) : Prop :=
  ¬ Disjoint c.taken d.taken ∨ ¬ Disjoint c.made d.made

/-- `d` spoils `c`: it takes what `c` keeps, or writes inside the region of a predicate query of
`c`. -/
def Spoils (label : O → R) (d c : Commit O R) : Prop :=
  ¬ Disjoint d.taken c.kept ∨ WritesInto label d c

/-- **Independence**: no clash, and neither commit spoils the other. -/
def Independent (label : O → R) (c d : Commit O R) : Prop :=
  ¬ Clash c d ∧ ¬ Spoils label c d ∧ ¬ Spoils label d c

omit [DecidableEq O] in
theorem Clash.symm {c d : Commit O R} (clash : Clash c d) : Clash d c := by
  unfold Clash at *
  rcases clash with taken | made
  · exact Or.inl fun apart => taken apart.symm
  · exact Or.inr fun apart => made apart.symm

theorem Independent.symm {label : O → R} {c d : Commit O R} (independent : Independent label c d) :
    Independent label d c :=
  ⟨fun clash => independent.1 clash.symm, independent.2.2, independent.2.1⟩

section Exactness

variable {label : O → R} {store : Finset O} {c d : Commit O R}

/-- **Exactness, one order.** For commits enabled at one store, `c` stays enabled after `d` fires
exactly when they do not clash and `d` does not spoil `c`. -/
theorem enabled_fire_iff (enabledC : Enabled label store c) (enabledD : Enabled label store d) :
    Enabled label (fire store d) c ↔ ¬ Clash c d ∧ ¬ Spoils label d c := by
  constructor
  · intro after
    refine ⟨?_, ?_⟩
    · rintro (taken | made)
      · obtain ⟨o, inC, inD⟩ := Finset.not_disjoint_iff.mp taken
        exact Finset.disjoint_left.mp (disjoint_taken_fire enabledD) inD (after.taken_subset inC)
      · obtain ⟨o, inC, inD⟩ := Finset.not_disjoint_iff.mp made
        exact Finset.disjoint_left.mp after.fresh inC (made_subset_fire inD)
    · rintro (kept | ⟨read, member, o, written, inRegion⟩)
      · obtain ⟨o, inD, inC⟩ := Finset.not_disjoint_iff.mp kept
        exact Finset.disjoint_left.mp (disjoint_taken_fire enabledD) inD (after.kept_subset inC)
      · have before := enabledC.queries_hold read member
        have later := after.queries_hold read member
        unfold PredicateQuery.Holds at before later
        rcases Finset.mem_union.mp written with taken | made
        · have inSeen : o ∈ read.seen := by
            rw [← before]
            exact mem_regionOf.mpr ⟨enabledD.taken_subset taken, inRegion⟩
          rw [← later] at inSeen
          exact Finset.disjoint_left.mp (disjoint_taken_fire enabledD) taken
            (mem_regionOf.mp inSeen).1
        · have inSeen : o ∈ read.seen := by
            rw [← later]
            exact mem_regionOf.mpr ⟨made_subset_fire made, inRegion⟩
          rw [← before] at inSeen
          exact Finset.disjoint_left.mp enabledD.fresh made (mem_regionOf.mp inSeen).1
  · rintro ⟨noClash, noSpoil⟩
    unfold Clash at noClash
    unfold Spoils at noSpoil
    push Not at noClash noSpoil
    obtain ⟨takenApart, madeApart⟩ := noClash
    obtain ⟨keptApart, noWrite⟩ := noSpoil
    refine
      { taken_subset := fun o taken => mem_fire.mpr (Or.inl ⟨enabledC.taken_subset taken,
          fun inD => Finset.disjoint_left.mp takenApart taken inD⟩)
        kept_subset := fun o kept => mem_fire.mpr (Or.inl ⟨enabledC.kept_subset kept,
          fun inD => Finset.disjoint_left.mp keptApart inD kept⟩)
        apart := enabledC.apart
        fresh := ?_
        queries_hold := ?_ }
    · refine Finset.disjoint_left.mpr fun o made inFire => ?_
      rcases mem_fire.mp inFire with ⟨inStore, _⟩ | madeD
      · exact Finset.disjoint_left.mp enabledC.fresh made inStore
      · exact Finset.disjoint_left.mp madeApart made madeD
    · intro read member
      have before := enabledC.queries_hold read member
      unfold PredicateQuery.Holds at before ⊢
      rw [← before]
      ext o
      simp only [mem_regionOf, mem_fire]
      constructor
      · rintro ⟨⟨inStore, _⟩ | made, inRegion⟩
        · exact ⟨inStore, inRegion⟩
        · exact absurd ⟨read, member, o, Finset.mem_union_right _ made, inRegion⟩ noWrite
      · rintro ⟨inStore, inRegion⟩
        refine ⟨Or.inl ⟨inStore, fun taken => ?_⟩, inRegion⟩
        exact noWrite ⟨read, member, o, Finset.mem_union_left _ taken, inRegion⟩

/-- **Exactness, both orders.** Two commits enabled at one store are independent exactly when
each stays enabled after the other. -/
theorem independent_iff_both_orders (enabledC : Enabled label store c)
    (enabledD : Enabled label store d) :
    Independent label c d ↔ Enabled label (fire store c) d ∧ Enabled label (fire store d) c := by
  rw [enabled_fire_iff enabledD enabledC, enabled_fire_iff enabledC enabledD]
  constructor
  · rintro ⟨noClash, noSpoilCD, noSpoilDC⟩
    exact ⟨⟨fun clash => noClash clash.symm, noSpoilCD⟩, ⟨noClash, noSpoilDC⟩⟩
  · rintro ⟨⟨_, noSpoilCD⟩, ⟨noClash, noSpoilDC⟩⟩
    exact ⟨noClash, noSpoilCD, noSpoilDC⟩

/-- **The diamond.** Two commits enabled at one store reach one store in either order, whenever
both orders are executable: the composite removes both takings and adds both productions. What
independence adds is that both orders *are* executable. -/
theorem fire_comm (enabledC : Enabled label store c) (enabledD : Enabled label store d) :
    fire (fire store c) d = fire (fire store d) c := by
  ext o
  simp only [mem_fire]
  have madeNotTakenC : o ∈ d.made → o ∉ c.taken := fun made taken =>
    Finset.disjoint_left.mp enabledD.fresh made (enabledC.taken_subset taken)
  have madeNotTakenD : o ∈ c.made → o ∉ d.taken := fun made taken =>
    Finset.disjoint_left.mp enabledC.fresh made (enabledD.taken_subset taken)
  constructor
  · rintro (⟨⟨inStore, notC⟩ | madeC, notD⟩ | madeD)
    · exact Or.inl ⟨Or.inl ⟨inStore, notD⟩, notC⟩
    · exact Or.inr madeC
    · exact Or.inl ⟨Or.inr madeD, madeNotTakenC madeD⟩
  · rintro (⟨⟨inStore, notD⟩ | madeD, notC⟩ | madeC)
    · exact Or.inl ⟨Or.inl ⟨inStore, notC⟩, notD⟩
    · exact Or.inr madeD
    · exact Or.inl ⟨Or.inr madeC, madeNotTakenD madeC⟩

/-- **A clash blocks both orders**: after either commit, the other is disabled. -/
theorem clash_blocks_both_orders (enabledC : Enabled label store c)
    (enabledD : Enabled label store d) (clash : Clash c d) :
    ¬ Enabled label (fire store c) d ∧ ¬ Enabled label (fire store d) c :=
  ⟨fun after => ((enabled_fire_iff enabledD enabledC).mp after).1 clash.symm,
    fun after => ((enabled_fire_iff enabledC enabledD).mp after).1 clash⟩

/-- **A spoil in one direction blocks exactly one order**: the spoiled commit must go first. -/
theorem spoils_blocks_one_order (enabledC : Enabled label store c)
    (enabledD : Enabled label store d) (noClash : ¬ Clash c d) (spoils : Spoils label d c)
    (notBack : ¬ Spoils label c d) :
    Enabled label (fire store c) d ∧ ¬ Enabled label (fire store d) c :=
  ⟨(enabled_fire_iff enabledD enabledC).mpr ⟨fun clash => noClash clash.symm, notBack⟩,
    fun after => ((enabled_fire_iff enabledC enabledD).mp after).2 spoils⟩

/-- Two enabled commits can each disable the other even with disjoint writes. -/
theorem neither_order_iff (enabledC : Enabled label store c) (enabledD : Enabled label store d) :
    (¬ Enabled label (fire store c) d ∧ ¬ Enabled label (fire store d) c) ↔
      Clash c d ∨ (Spoils label c d ∧ Spoils label d c) := by
  have swap : Clash d c ↔ Clash c d := ⟨Clash.symm, Clash.symm⟩
  rw [enabled_fire_iff enabledD enabledC, enabled_fire_iff enabledC enabledD, swap]
  by_cases clash : Clash c d <;> simp [clash]

end Exactness

/-- With no predicate reads, two commits may share kept occurrences.
Each must leave the other's inputs alone and their fresh outputs must be disjoint. -/
theorem independent_iff_disjoint_of_positive {label : O → R} {c d : Commit O R}
    (hc : c.Positive) (hd : d.Positive) :
    Independent label c d ↔
      Disjoint c.taken d.uses ∧ Disjoint d.taken c.uses ∧ Disjoint c.made d.made := by
  have clear {x y : Commit O R} (hy : y.Positive) : ¬ WritesInto label x y := by
    rintro ⟨read, mem, -⟩
    simp [show y.queries = [] from hy] at mem
  simp only [Independent, Clash, Spoils, clear hc, clear hd, or_false,
    not_or, not_not, Commit.uses, Finset.disjoint_union_right]
  exact ⟨fun ⟨⟨tt, mm⟩, tk, kt⟩ => ⟨⟨tt, tk⟩, ⟨tt.symm, kt⟩, mm⟩,
    fun ⟨⟨tt, tk⟩, ⟨_, kt⟩, mm⟩ => ⟨⟨tt, mm⟩, tk, kt⟩⟩

end Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits
