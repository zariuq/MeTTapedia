module

public import Mettapedia.Languages.MeTTa.SpaceTheory.Assignments
public import Mettapedia.Languages.MeTTa.SpaceTheory.ReachableReads

/-!
# Which declarations can change a type query?

The first new declaration in a path to a type is either a type
assignment to the queried term, or a subtype edge out of a type
already reachable for that term. This gives separate exact criteria
for a single endpoint and for the entire set of answers.

Assignment-generated typing forgets how often a declaration appears.
A reader of the declarations themselves also observes duplicates.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.Reachable

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)

/-- For additions alone, even equality of the number of postings already
guarantees equality of the whole ordered read. -/
theorem posting_length_iff (P A : List Atom) (q : Bucket) :
    ((P ++ A).filter q.accepts).length = (P.filter q.accepts).length ↔
      Outside P A (.rows q) := by
  simp [List.filter_append, List.filter_eq_nil_iff, Outside]

theorem posting_bag_iff (P A : List Atom) (q : Bucket) :
    ((P ++ A).filter q.accepts : Multiset Atom) = (P.filter q.accepts : Multiset Atom) ↔
      Outside P A (.rows q) := by
  constructor
  · intro same
    exact (posting_length_iff ..).mp (congrArg Multiset.card same)
  · intro outside
    rw [(filter_same P A q).mpr outside]

end Mettapedia.Languages.MeTTa.SpaceTheory.Reachable

namespace Mettapedia.Languages.MeTTa.SpaceTheory.ReachableTyping

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Atoms (Content content)
open Assignments
open Reachable (Bucket Outside read)

variable {B S : Atom → Atom → Prop} {P A : List Atom} {t s u : Atom}

theorem assignment_append :
    TypeAssignment (P ++ A : List Atom) t u ↔ TypeAssignment P t u ∨ TypeAssignment A t u := by
  simp [TypeAssignment]

theorem subtype_append :
    SubtypeAssignment (P ++ A : List Atom) s u ↔
      SubtypeAssignment P s u ∨ SubtypeAssignment A s u := by
  simp [SubtypeAssignment]

theorem keep (A : List Atom) (old : HasType B S P t u) :
    HasType B S (P ++ A : List Atom) t u := by
  apply type_mono _ old
  simp only [Multiset.mem_coe, List.mem_append]
  exact fun _ h => .inl h

/-- A new origin, or the end of the first new explicit edge on a path.
The new declaration may be redundant. -/
def Entry (B S : Atom → Atom → Prop) (P A : List Atom) (t u : Atom) : Prop :=
  TypeAssignment A t u ∨ ∃ s, HasType B S P t s ∧ SubtypeAssignment A s u

theorem Entry.typed (new : Entry B S P A t u) : HasType B S (P ++ A : List Atom) t u := by
  rcases new with seed | ⟨_, old, edge⟩
  · exact type_assignment (assignment_append.mpr (.inr seed))
  · exact subsumes (keep A old) (.single (.inr (subtype_append.mpr (.inr edge))))

/-- Factor at the first new declaration. Any later part of the proof can
use old and new declarations in arbitrary order, including cycles. -/
theorem first_entry (B S : Atom → Atom → Prop) (P A : List Atom) (t u : Atom) :
    HasType B S (P ++ A : List Atom) t u ↔ HasType B S P t u ∨
      ∃ v, Entry B S P A t v ∧ Subtype S (P ++ A : List Atom) v u := by
  constructor
  · rintro ⟨v, seed, path⟩
    induction path with
    | refl =>
      rcases seed with base | written
      · exact .inl ⟨v, .inl base, .refl⟩
      rcases assignment_append.mp written with old | new
      · exact .inl (type_assignment old)
      · exact .inr ⟨v, .inl new, .refl⟩
    | tail _ step ih =>
      rcases ih with old | ⟨first, entry, rest⟩
      · rcases step with base | written
        · exact .inl (subsumes old (.single (.inl base)))
        rcases subtype_append.mp written with prev | new
        · exact .inl (subsumes old (.single (.inr prev)))
        · exact .inr ⟨_, .inr ⟨_, old, new⟩, .refl⟩
      · exact .inr ⟨first, entry, rest.tail step⟩
  · rintro (old | ⟨_, entry, rest⟩)
    · exact keep A old
    · exact subsumes entry.typed rest

/-- For one endpoint only the entries which can reach it matter. -/
theorem endpoint_iff (B S : Atom → Atom → Prop) (P A : List Atom) (t u : Atom) :
    (HasType B S (P ++ A : List Atom) t u ↔ HasType B S P t u) ↔
      ∀ v, Entry B S P A t v → Subtype S (P ++ A : List Atom) v u → HasType B S P t u := by
  constructor
  · exact fun same _ new path => same.mp (subsumes new.typed path)
  · intro h
    rw [first_entry]
    exact ⟨fun answer => answer.elim id fun ⟨v, new, path⟩ => h v new path, Or.inl⟩

/-- New assignments to the subject must stay inside the old answer set.
New edges can start anywhere outside it, but cannot leave it. -/
structure ClosedExtension (B S : Atom → Atom → Prop) (P A : List Atom) (t : Atom) : Prop where
  seeds : ∀ u, TypeAssignment A t u → HasType B S P t u
  edges : ∀ s u, HasType B S P t s → SubtypeAssignment A s u → HasType B S P t u

theorem stable_iff (B S : Atom → Atom → Prop) (P A : List Atom) (t : Atom) :
    (∀ u, HasType B S (P ++ A : List Atom) t u ↔ HasType B S P t u) ↔
      ClosedExtension B S P A t := by
  constructor
  · intro same
    exact ⟨fun u seed => (same u).mp (Entry.typed (.inl seed)),
      fun s u old edge => (same u).mp (Entry.typed (.inr ⟨s, old, edge⟩))⟩
  · intro closed u
    refine ⟨?_, keep A⟩
    rintro ⟨v, seed, path⟩
    induction path with
    | refl =>
      rcases seed with base | written
      · exact ⟨v, .inl base, .refl⟩
      exact (assignment_append.mp written).elim type_assignment (closed.seeds v)
    | tail _ step ih =>
      rcases step with base | written
      · exact subsumes ih (.single (.inl base))
      exact (subtype_append.mp written).elim
        (fun prev => subsumes ih (.single (.inr prev))) (closed.edges _ _ ih)

theorem judgment_hit (t a : Atom) :
    (Bucket.judgment t).accepts a = true ↔ ∃ u, a = (Content.assignment t u).syntax := by
  constructor
  · intro hit
    have written := (Atoms.content_syntax a).symm
    cases kind : content a with
    | assignment term u =>
      have same : term = t := by simpa [Bucket.accepts, kind] using hit
      exact ⟨u, by rw [kind, same] at written; exact written⟩
    | _ => simp [Bucket.accepts, kind] at hit
  · rintro ⟨u, rfl⟩
    simp [Bucket.accepts, Content.syntax, content]

theorem supers_hit (s a : Atom) :
    (Bucket.supers s).accepts a = true ↔ ∃ u, a = (Content.subtype s u).syntax := by
  constructor
  · intro hit
    have written := (Atoms.content_syntax a).symm
    cases kind : content a with
    | subtype small u =>
      have same : small = s := by simpa [Bucket.accepts, kind] using hit
      exact ⟨u, by rw [kind, same] at written; exact written⟩
    | _ => simp [Bucket.accepts, kind] at hit
  · rintro ⟨u, rfl⟩
    simp [Bucket.accepts, Content.syntax, content]

private theorem outside_iff (P A : List Atom) (q : Bucket) (row : Atom → Atom)
    (hit : ∀ a, q.accepts a = true ↔ ∃ u, a = row u) :
    Outside P A (.rows q) ↔ ∀ u, row u ∉ (A : Multiset Atom) := by
  constructor
  · intro h u mem
    have yes := (hit _).mpr ⟨u, rfl⟩
    rw [h _ (Multiset.mem_coe.mp mem)] at yes
    contradiction
  · intro h a mem
    cases act : q.accepts a with
    | false => rfl
    | true =>
      obtain ⟨u, rfl⟩ := (hit _).mp act
      exact (h u (Multiset.mem_coe.mpr mem)).elim

theorem outside_judgment (P A : List Atom) (t : Atom) :
    Outside P A (.rows (.judgment t)) ↔ ∀ u, ¬TypeAssignment A t u :=
  outside_iff P A _ _ (judgment_hit t)

theorem outside_supers (P A : List Atom) (s : Atom) :
    Outside P A (.rows (.supers s)) ↔ ∀ u, ¬SubtypeAssignment A s u :=
  outside_iff P A _ _ (supers_hit s)

/-- Structural independence. The supers of types with no old derivation
for the subject need not be inspected. This condition is exact for all
the indicated reads, even when some old answer sets are infinite. -/
def Untouched (B S : Atom → Atom → Prop) (P A : List Atom) (t : Atom) : Prop :=
  Outside P A (.rows (.judgment t)) ∧
    ∀ s, HasType B S P t s → Outside P A (.rows (.supers s))

theorem untouched_iff (B S : Atom → Atom → Prop) (P A : List Atom) (t : Atom) :
    Untouched B S P A t ↔
      (∀ u, ¬TypeAssignment A t u) ∧
      ∀ s, HasType B S P t s → ∀ u, ¬SubtypeAssignment A s u := by
  simp only [Untouched, outside_judgment, outside_supers]

theorem Untouched.closed (h : Untouched B S P A t) : ClosedExtension B S P A t := by
  obtain ⟨noSeeds, noEdges⟩ := (untouched_iff ..).mp h
  exact ⟨fun u seed => (noSeeds u seed).elim,
    fun s u old edge => (noEdges s old u edge).elim⟩

theorem Untouched.stable (h : Untouched B S P A t) (u : Atom) :
    HasType B S (P ++ A : List Atom) t u ↔ HasType B S P t u :=
  (stable_iff ..).mpr h.closed u

theorem same_reads_iff (B S : Atom → Atom → Prop) (P A : List Atom) (t : Atom) :
    (read (P ++ A) (.rows (.judgment t)) = read P (.rows (.judgment t)) ∧
      ∀ s, HasType B S P t s →
        read (P ++ A) (.rows (.supers s)) = read P (.rows (.supers s))) ↔
      Untouched B S P A t := by
  simp only [Reachable.observe_iff, Untouched]

section Controls

private theorem assigned_only (u : Atom) :
    HasType noBase noBase ([assigned] : List Atom) matcha u ↔ u = tea := by
  constructor
  · rintro ⟨v, origin, path⟩
    have seed : v = tea := by
      simpa [noBase, TypeAssignment, assigned, Content.syntax] using origin
    induction path with
    | refl => exact seed
    | tail _ edge _ => simp [noBase, SubtypeAssignment, assigned, Content.syntax] at edge
  · rintro rfl
    exact type_assignment (by simp [TypeAssignment, assigned])

/-- An empty query can acquire an answer from a single declaration. -/
theorem first_seed_changes :
    ¬HasType noBase noBase ([] : List Atom) matcha tea ∧
      HasType noBase noBase ([assigned] : List Atom) matcha tea := by
  refine ⟨?_, (assigned_only _).mpr rfl⟩
  rintro ⟨_, origin, _⟩
  simp [noBase, TypeAssignment] at origin

/-- Looking only at direct assignments misses the newly reached type. -/
theorem single_edge_changes :
    Outside [assigned] [sub] (.rows (.judgment matcha)) ∧
      ¬HasType noBase noBase ([assigned] : List Atom) matcha drink ∧
      HasType noBase noBase ([assigned, sub] : List Atom) matcha drink := by
  refine ⟨?_, ?_, assigned_tea_is_a_drink⟩
  · simp [outside_judgment, TypeAssignment, sub, Content.syntax]
  · rw [assigned_only]
    decide

/-- An edge out of a type not reachable for this subject does no harm.
Here the source becomes reachable if another row is added later. -/
theorem dormant_edge :
    Untouched noBase noBase [] [sub] matcha ∧
      ¬HasType noBase noBase ([sub] : List Atom) matcha drink ∧
      HasType noBase noBase ([sub, assigned] : List Atom) matcha drink := by
  refine ⟨?_, a_subtype_does_not_type_a_value, ?_⟩
  · simp [untouched_iff, HasType, noBase, TypeAssignment, sub, Content.syntax]
  · exact subsumes (small := tea) (type_assignment (by simp [TypeAssignment, assigned]))
      (.single (.inr (by simp [SubtypeAssignment, sub])))

/-- The new explicit type is already derived. Reading declarations,
unlike asking for derivable types, distinguishes the change. -/
theorem redundant_seed :
    let P := [assigned, sub]
    let A := [(Content.assignment matcha drink).syntax]
    (∀ u, HasType noBase noBase (P ++ A : List Atom) matcha u ↔
      HasType noBase noBase P matcha u) ∧
      ¬Untouched noBase noBase P A matcha := by
  intro P A
  constructor
  · rw [stable_iff]
    constructor
    · intro u hit
      have eq : u = drink := by simpa [TypeAssignment, A, Content.syntax] using hit
      rw [eq]
      exact assigned_tea_is_a_drink
    · intro _ _ _ edge
      simp [SubtypeAssignment, A, Content.syntax] at edge
  · intro touched
    exact (untouched_iff ..).mp touched |>.1 drink (by simp [TypeAssignment, A])

/-- Even a repeated occurrence changes the bag and the work of reading
the direct assignments, without changing any typing judgment. -/
theorem duplicate_seed :
    let P := [assigned]
    let q := Bucket.judgment matcha
    (∀ u, HasType noBase noBase (P ++ P : List Atom) matcha u ↔
      HasType noBase noBase P matcha u) ∧
      ((P ++ P).filter q.accepts : Multiset Atom) ≠ (P.filter q.accepts : Multiset Atom) ∧
      ((P ++ P).filter q.accepts).length = (P.filter q.accepts).length + 1 := by
  intro P q
  refine ⟨?_, ?_, ?_⟩
  · rw [stable_iff]
    exact ⟨fun _ h => type_assignment h,
      fun _ _ old edge => subsumes old (.single (.inr edge))⟩
  · rw [Ne, Reachable.posting_bag_iff, outside_judgment]
    exact fun h => h tea (by simp [TypeAssignment, P, assigned])
  · have yes : q.accepts assigned = true := (judgment_hit ..).mpr ⟨tea, rfl⟩
    simp [P, yes]

end Controls

end Mettapedia.Languages.MeTTa.SpaceTheory.ReachableTyping
