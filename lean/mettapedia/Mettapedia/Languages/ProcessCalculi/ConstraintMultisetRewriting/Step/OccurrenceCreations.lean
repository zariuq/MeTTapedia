module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.RetainedEvidence
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.OccurrenceAllocationRenaming

/-!
# Retained evidence and creation of occurrences

An occurrence number may return after consumption. Track its initial
or allocated name through a run. Checking these names at the endpoint
agrees exactly with dropping positive evidence on each consumption.
This tests the cited occurrences. Knowledge and predicates on the
store can still change admission.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Step.Run

open OccurrenceAllocationRenaming
open MeTTaCalculus.OccurrenceCommits (mem_fire)

universe uO uT uH uS uF

variable {Obj : Type uO} {Tm : Obj → Type uT} {Hom : Obj → Obj → Type uH}
  {X : Frames Tm Hom} {O : Type} [DecidableEq O] {State : Type uS}
  {Firing : State → Type uF} {P : Step X O State Firing} {s : State}

/-- The selections in chronological order. -/
def allocations (r : P.Run s) : List (Selection O) :=
  r.word.map fun a => P.selection a.2

/-- An old name seen at the end must have survived the whole run.
A newly made occurrence receives the next name even at a recycled number. -/
theorem old_name_iff (r : P.Run s) (c : Cursor O) (o : O) (name : Name O)
    (old : ∀ stage origin, name = Sum.inr (stage, origin) → stage < c.next) :
    (o ∈ P.present r.last ∧ (finish c r.allocations).current o = name) ↔
      continuous {o} r ∧ c.current o = name := by
  induction r generalizing c with
  | nil s => simp [allocations, word, finish, continuous, last]
  | @cons s f ok later ih =>
    let pick := P.selection f
    change (o ∈ P.present later.last ∧
        (finish (c.advance pick) later.allocations).current o = name) ↔
      ({o} ⊆ P.present s ∧ continuous {o} later) ∧ c.current o = name
    rw [ih (c.advance pick) (fun n a eq => Nat.lt_succ_of_lt (old n a eq)), Finset.singleton_subset_iff]
    constructor
    · rintro ⟨rest,eq⟩
      have kept : o ∉ pick.made := by
        intro made
        have clash : name = Sum.inr (c.next, o) := by
          rw [← eq, Cursor.advance]
          simp only [made, ↓reduceIte, fresh]
        exact (Nat.lt_irrefl _) (old _ _ clash)
      have next := (continuous_iff later _).mp rest |>.1 (Finset.mem_singleton_self o)
      rw [present_result, mem_fire] at next
      have here := (next.resolve_right (fun h => kept (List.mem_toFinset.mp h))).1
      exact ⟨⟨here, rest⟩, by simpa [Cursor.advance, kept] using eq⟩
    · rintro ⟨⟨here,rest⟩,eq⟩
      have kept : o ∉ pick.made := fun made =>
        Finset.disjoint_left.mp (P.prepares ok).2.1.fresh (List.mem_toFinset.mpr made) here
      exact ⟨rest, by simp [Cursor.advance, kept, eq]⟩

/-- A single check at the endpoint is exact for any finite set of
cited occurrences when the cursor tracks their creations. -/
theorem continuous_iff_creations (r : P.Run s) (c : Cursor O) (need : Finset O) :
    continuous need r ↔ ∀ o ∈ need, o ∈ P.present r.last ∧
      (finish c r.allocations).current o = c.current o := by
  simp only [old_name_iff r c _ _ (c.older _), and_true, continuous_iff,
    Finset.singleton_subset_iff, Finset.disjoint_left, Finset.mem_singleton]
  constructor
  · exact fun ⟨live,apart⟩ o h => ⟨live h, fun _ e => e.symm ▸ apart h⟩
  · exact fun all => ⟨fun _ h => (all _ h).1, fun _ h => (all _ h).2 rfl⟩

theorem replay_creations {D : Type*} (uses : D → Finset O) (r : P.Run s) (c : Cursor O)
    {ds : List D} (initial : ∀ d ∈ ds, uses d ⊆ P.present s) (d : D) :
    d ∈ replay uses r ds ↔ d ∈ ds ∧ ∀ o ∈ uses d, o ∈ P.present r.last ∧
      (finish c r.allocations).current o = c.current o := by
  rw [replay_iff uses r initial, continuous_iff_creations r c]

#print axioms replay_creations

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Step.Run
