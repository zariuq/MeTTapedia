module

public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Exactness
import all Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Exactness
import all Mathlib.Data.Finset.Defs
import all Mathlib.Data.Multiset.Defs
import all Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Commits

/-!
# The race between an add and a complete query

An add and a read of many rows of one shape can race. With honest footprints the race is a
theorem of the step.

A **complete query** (`queryCommit`) reads the occurrences of its region and observes that the
region holds exactly them. An **add** (`Commit.makeOne`) makes one occurrence.

* `add_into_region_race`: an add into the region **conflicts** with the query: the add spoils the
  query's observation (their footprints overlap), the query does not spoil the add, and they do not
  clash. So the step orders them. Query first, the add still runs; add first, the query as it was
  is disabled, and the query asked again reads one occurrence more. Both serializations reach the
  same store, but the query observes two different region contents: two distinct outcomes.
* `write_outside_commutes`, `add_outside_region_commutes`: a write that takes and makes nothing in
  the region is independent of the query: both orders run, reach one store, and the query observes
  the same rows.

PeTTa's complete read request is such a query (`PeTTa.RunsQueryRace.readRequest_commit`); a firing
of a row-world machine, HE's included, carries its complete observation
(`HEOnTheStep.rowStep_spoiled_by_make_inside`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits

/-! ## Complete queries and adds -/

section QueryRace

variable {O R : Type} [DecidableEq O]

/-- **A complete query**: it reads the occurrences `seen` and observes that its region holds exactly
them. It takes and makes nothing. -/
def queryCommit (region : R → Bool) (seen : Finset O) : Commit O R :=
  ⟨∅, seen, ∅, [⟨region, seen⟩]⟩

omit [DecidableEq O] in
/-- A complete query of a region is enabled at every store, seeing the region's occurrences. -/
theorem query_enabled (label : O → R) (store : Finset O) (region : R → Bool) :
    Enabled label store (queryCommit region (regionOf label store region)) where
  taken_subset := by simp [queryCommit]
  kept_subset := fun _ member => (mem_regionOf.mp member).1
  apart := by simp [queryCommit]
  fresh := by simp [queryCommit]
  queries_hold := by
    intro read member
    simp only [queryCommit, List.mem_singleton] at member
    subst member
    rfl

omit [DecidableEq O] in
/-- An add of a fresh occurrence is enabled. -/
theorem add_enabled (label : O → R) {store : Finset O} {o : O} (fresh : o ∉ store) :
    Enabled label store (Commit.makeOne o : Commit O R) where
  taken_subset := by simp
  kept_subset := by simp
  apart := by simp
  fresh := Finset.disjoint_singleton_left.mpr fresh
  queries_hold := by simp

theorem fire_query (store : Finset O) (region : R → Bool) (seen : Finset O) :
    fire store (queryCommit region seen) = store := by
  ext o
  simp [mem_fire, queryCommit]

theorem query_not_spoils (label : O → R) (region : R → Bool) (seen : Finset O) (d : Commit O R) :
    ¬ Spoils label (queryCommit region seen) d := by
  rintro (taken | ⟨read, _, x, written, _⟩)
  · exact taken (by simp [queryCommit])
  · simp [queryCommit] at written

omit [DecidableEq O] in
theorem query_no_clash (region : R → Bool) (seen : Finset O) (d : Commit O R) :
    ¬ Clash (queryCommit region seen) d := by
  rintro (taken | made)
  · exact taken (by simp [queryCommit])
  · exact made (by simp [queryCommit])

/-- **Zar's race: an add into the region of a complete query conflicts with it.** The add spoils
the query and not conversely, and they do not clash, so the step orders them. With the query first
the add still runs; with the add first the query as it was cannot run, and asked again it reads the
added occurrence too. Both orders reach the same store, and the query observes two different
contents of its region. -/
theorem add_into_region_race (label : O → R) {store : Finset O} {region : R → Bool} {o : O}
    (fresh : o ∉ store) (inside : region (label o) = true) :
    Spoils label (Commit.makeOne o) (queryCommit region (regionOf label store region)) ∧
      ¬ Spoils label (queryCommit region (regionOf label store region)) (Commit.makeOne o) ∧
      ¬ Clash (queryCommit region (regionOf label store region)) (Commit.makeOne o : Commit O R) ∧
      Enabled label (fire store (queryCommit region (regionOf label store region)))
        (Commit.makeOne o : Commit O R) ∧
      ¬ Enabled label (fire store (Commit.makeOne o : Commit O R))
        (queryCommit region (regionOf label store region)) ∧
      Enabled label (fire store (Commit.makeOne o : Commit O R))
        (queryCommit region (regionOf label (fire store (Commit.makeOne o : Commit O R)) region)) ∧
      regionOf label (fire store (Commit.makeOne o : Commit O R)) region =
        insert o (regionOf label store region) ∧
      o ∉ regionOf label store region ∧
      fire (fire store (queryCommit region (regionOf label store region)))
          (Commit.makeOne o : Commit O R) =
        fire (fire store (Commit.makeOne o : Commit O R))
          (queryCommit region
            (regionOf label (fire store (Commit.makeOne o : Commit O R)) region)) := by
  have spoils : Spoils label (Commit.makeOne o) (queryCommit region (regionOf label store region)) :=
    Or.inr ⟨⟨region, regionOf label store region⟩, by simp [queryCommit], o, by simp, inside⟩
  have orders := spoils_blocks_one_order (query_enabled label store region) (add_enabled label fresh)
    (query_no_clash region _ _) spoils (query_not_spoils label region _ _)
  have grown : regionOf label (fire store (Commit.makeOne o : Commit O R)) region =
      insert o (regionOf label store region) := by
    ext x
    simp only [mem_regionOf, mem_fire, Finset.mem_insert, Commit.makeOne_taken,
      Commit.makeOne_made, Finset.notMem_empty, not_false_eq_true, and_true,
      Finset.mem_singleton]
    constructor
    · rintro ⟨inStore | rfl, inRegion⟩
      · exact Or.inr ⟨inStore, inRegion⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨inStore, inRegion⟩)
      · exact ⟨Or.inr rfl, inside⟩
      · exact ⟨Or.inl inStore, inRegion⟩
  refine ⟨spoils, query_not_spoils label region _ _, query_no_clash region _ _, orders.1, orders.2,
    query_enabled label _ region, grown, fun member => fresh (mem_regionOf.mp member).1, ?_⟩
  rw [fire_query, fire_query]

/-- **A write outside the region commutes with the complete query**: a commit that takes and makes
nothing in the region is independent of the query. -/
theorem write_outside_commutes (label : O → R) {store : Finset O} {region : R → Bool}
    {d : Commit O R} (outside : ∀ x ∈ d.taken ∪ d.made, region (label x) = false) :
    Independent label (queryCommit region (regionOf label store region)) d := by
  refine ⟨query_no_clash region _ d, query_not_spoils label region _ d, ?_⟩
  rintro (taken | ⟨read, member, x, written, inRegion⟩)
  · obtain ⟨x, inTaken, inKept⟩ := Finset.not_disjoint_iff.mp taken
    have := outside x (Finset.mem_union_left _ inTaken)
    rw [(mem_regionOf.mp inKept).2] at this
    cases this
  · simp only [queryCommit, List.mem_singleton] at member
    subst member
    exact Bool.false_ne_true ((outside x written).symm.trans inRegion)

/-- **An add outside the region commutes with the complete query**: both orders run, they reach
one store, and the query observes the same rows in both. -/
theorem add_outside_region_commutes (label : O → R) {store : Finset O} {region : R → Bool} {o : O}
    (fresh : o ∉ store) (outside : region (label o) = false) :
    Independent label (queryCommit region (regionOf label store region))
        (Commit.makeOne o : Commit O R) ∧
      Enabled label (fire store (queryCommit region (regionOf label store region)))
        (Commit.makeOne o : Commit O R) ∧
      Enabled label (fire store (Commit.makeOne o : Commit O R))
        (queryCommit region (regionOf label store region)) ∧
      fire (fire store (queryCommit region (regionOf label store region)))
          (Commit.makeOne o : Commit O R) =
        fire (fire store (Commit.makeOne o : Commit O R))
          (queryCommit region (regionOf label store region)) ∧
      regionOf label (fire store (Commit.makeOne o : Commit O R)) region =
        regionOf label store region := by
  have independent : Independent label (queryCommit region (regionOf label store region))
      (Commit.makeOne o : Commit O R) :=
    write_outside_commutes label fun x written => by
      simp only [Commit.makeOne_taken, Commit.makeOne_made, Finset.empty_union,
        Finset.mem_singleton] at written
      rw [written]
      exact outside
  have both := (independent_iff_both_orders (query_enabled label store region)
    (add_enabled label fresh)).mp independent
  refine ⟨independent, both.1, both.2,
    fire_comm (query_enabled label store region) (add_enabled label fresh), ?_⟩
  apply regionOf_fire_of_no_write
  intro x written
  simp only [Commit.makeOne_taken, Commit.makeOne_made, Finset.empty_union,
    Finset.mem_singleton] at written
  rw [written]
  exact outside

end QueryRace

#print axioms query_enabled
#print axioms add_into_region_race
#print axioms write_outside_commutes
#print axioms add_outside_region_commutes

end Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits
