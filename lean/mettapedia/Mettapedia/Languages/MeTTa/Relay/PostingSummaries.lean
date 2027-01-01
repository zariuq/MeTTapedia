module

public import Mettapedia.Languages.MeTTa.Relay.PostingRevisions

/-!
# Which summary can a suspended computation use?

A conservative read set suffices when a failed check merely requests
recomputation. An exposed pause imposes a stronger requirement. If a
failed check invalidates the branch, a spurious refusal is observable
too. Characterize *both* directions for inserting rules under fixed
conversion. A single inserted occurrence distinguishes any two
different validation decisions.

The information needed here is extensional. A program can represent
the affected region by a finite collection of inputs, a range, or
another description that represents exactly the same predicate.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.RequestFrontier.Postings

variable {X I A K : Type}

/-- Include unsuccessful reads and both the written and the effective
form of each request. Multiple copies of a query need only one test. -/
def Touches (reads : Reads (Reply X I)) (active : I → Bool) (fits : I → X → Bool) (i : I) :=
  active i = true ∧ ∃ q ∈ reads, fits i q.1 = true ∨ fits i q.2.1 = true

def Accepts (stale : I → Prop) (ins : List I) := ∀ i ∈ ins, ¬ stale i

variable {own imports : List I} {active : I → Bool} {fits : I → X → Bool}
  {before : X → Option X} {saved : Tree X (Reply X I) A}

/-- Completed validation. Occurrence identifiers retain their
interpretation, and the same conversion is used across the insertion. -/
theorem accepts_iff [DecidableEq I]
    (reviewed : Current (table (own ++ imports) active fits before) saved.consumed)
    (ins : List I) :
    (∃ next, Resumes (table (own ++ ins ++ imports) active fits before) saved next) ↔
      Accepts (Touches saved.consumed active fits) ins := by
  have enough : ins.length + 2 < ins.length + 3 + 0 := by omega
  rw [rearmed_iff reviewed (ins.length+3) 0 enough]
  constructor
  · intro valid i present
    rintro ⟨used,q,seen,either⟩
    obtain ⟨_,l,r⟩ := (clearBlock_iff ..).mp (valid q seen).2
    rcases either with hit|hit
    · have h := List.filter_eq_nil_iff.mp l i present
      simp [hit,used] at h
    · have h := List.filter_eq_nil_iff.mp r i present
      simp [hit,used] at h
  · intro safe q seen
    have old := reviewed q seen
    obtain ⟨x,y,l,r⟩ := q
    simp [table] at old
    refine ⟨old.1,(clearBlock_iff ..).mpr ⟨enough,?_,?_⟩⟩
    · apply List.filter_eq_nil_iff.mpr
      intro i present h
      obtain ⟨used,hit⟩ := Bool.and_eq_true_iff.mp h
      exact safe i present ⟨used,_,seen,.inl hit⟩
    · apply List.filter_eq_nil_iff.mpr
      intro i present h
      obtain ⟨used,hit⟩ := Bool.and_eq_true_iff.mp h
      exact safe i present ⟨used,_,seen,.inr hit⟩

theorem sufficient (stale touched : I → Prop) :
    (∀ ins, Accepts stale ins → Accepts touched ins) ↔ ∀ i, touched i → stale i := by
  classical
  constructor
  · intro safe i hit
    by_contra absent
    have keep : Accepts stale [i] := by simp [Accepts,absent]
    exact safe _ keep i List.mem_cons_self hit
  · exact fun includeAll _ keep i mem hit => keep i mem (includeAll _ hit)

/-- Safe reuse *and* no false invalidations for every edit require
the exact same influence predicate on the class of possible inserts. -/
theorem exact_summary [DecidableEq I]
    (reviewed : Current (table (own ++ imports) active fits before) saved.consumed)
    (stale : I → Prop) :
    (∀ ins, Accepts stale ins ↔
      ∃ next, Resumes (table (own ++ ins ++ imports) active fits before) saved next) ↔
      ∀ i, stale i ↔ Touches saved.consumed active fits i := by
  constructor
  · intro same i
    exact ⟨(sufficient _ _).mp
      (fun ins h => (same ins).mpr ((accepts_iff reviewed ins).mpr h)) i,
      (sufficient _ _).mp
      (fun ins h => (accepts_iff reviewed ins).mp ((same ins).mp h)) i⟩
  · intro equal ins
    rw [accepts_iff reviewed ins]
    simp only [Accepts,equal]

/-- Classifying an edit by its head alone is possible exactly when
all insertions at that head have identical impact on this saved tree. -/
theorem factors_iff (key : I → K) (affected : I → Prop) :
    (∃ decideAt : K → Prop, ∀ i, decideAt (key i) ↔ affected i) ↔
      ∀ i j, key i = key j → (affected i ↔ affected j) := by
  constructor
  · rintro ⟨judge,exactly⟩ i j same
    rw [← exactly,← exactly,same]
  · intro same
    refine ⟨fun k => ∃ j, key j = k ∧ affected j, fun i => ?_⟩
    exact ⟨fun ⟨j,eq,h⟩ => (same j i eq).mp h,fun h => ⟨i,rfl,h⟩⟩

/-- An exact summary expressed with keys. No assumption on how
equations select arguments beyond the two ordered posting tests. -/
theorem can_index [DecidableEq I]
    (reviewed : Current (table (own ++ imports) active fits before) saved.consumed)
    (key : I → K) :
    (∃ stale : K → Prop, ∀ ins, Accepts (fun i => stale (key i)) ins ↔
      ∃ next, Resumes (table (own ++ ins ++ imports) active fits before) saved next) ↔
    ∀ i j, key i = key j →
      (Touches saved.consumed active fits i ↔ Touches saved.consumed active fits j) := by
  simp only [exact_summary reviewed,← factors_iff]

end Mettapedia.Languages.MeTTa.Relay.RequestFrontier.Postings
