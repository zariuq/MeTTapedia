module

public import Mettapedia.Languages.MeTTa.SpaceTheory.EquationCursorVisibility
public import Mettapedia.Machines.RetainedSourceReceipt

/-!
# A retained choice reads its entry itinerary

The linked lookup checks both the importer's observation and the
member's observation. The former says the occurrence was in scope; the
latter says which occurrence it was. A selected projection can outlive
both the catalogue and that scope. Its receipt concerns the original
equation opening, not type, demand or callable reads made by the body.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.LinkedChoiceCapture

open EquationCursorVisibility (Slice word word_exact itinerary)
open Mettapedia.Machines.RetainedSourceReceipt

structure Occurrence (Member Entry : Type) where
  member : Member
  memberRead : ReadMark
  position : Nat
  atom : Entry
  deriving DecidableEq

structure View (Member Entry : Type) where
  rootRead : ReadMark
  memberRead : Member → ReadMark
  store : Member → List Entry
  plan : List (Slice Member)

structure Receipt (Member Entry : Type) where
  entryRead : ReadMark
  occurrence : Occurrence Member Entry
  deriving DecidableEq

variable {Member Entry : Type} [DecidableEq Member] [DecidableEq Entry]

def issue (claimed : ReadMark) (live : View Member Entry) (select : Entry → Bool)
    (catalogue : List (Occurrence Member Entry)) : Read (Receipt Member Entry) := fun i =>
  (capture claimed live.rootRead catalogue i).bind fun c =>
    if c.memberRead = live.memberRead c.member ∧
        (c.member, c.position, c.atom) ∈ word live.store select live.plan
    then some ⟨live.rootRead, c⟩ else none

theorem issue_exact (claimed : ReadMark) (live : View Member Entry) (select : Entry → Bool)
    (catalogue : List (Occurrence Member Entry)) (i : Nat) (r : Receipt Member Entry) :
    issue claimed live select catalogue i = some r ↔
      claimed = live.rootRead ∧ r.entryRead = live.rootRead ∧
      catalogue[i]? = some r.occurrence ∧
      r.occurrence.memberRead = live.memberRead r.occurrence.member ∧
      ∃ s ∈ live.plan, s.member = r.occurrence.member ∧ s.lower ≤ r.occurrence.position ∧
        r.occurrence.position < s.upper ∧ select r.occurrence.atom = true ∧
        (live.store r.occurrence.member)[r.occurrence.position]? = some r.occurrence.atom := by
  simp only [issue, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨c, acquired, observed⟩
    obtain ⟨root, atSlot⟩ := capture_uses_witnessed_revision acquired
    split at observed
    · rename_i correct
      obtain rfl := Option.some.inj observed
      exact ⟨root, rfl, atSlot, correct.1, (word_exact ..).mp correct.2⟩
    · contradiction
  · rcases r with ⟨entry, c⟩
    rintro ⟨root, rfl, atSlot, member, seen⟩
    refine ⟨c, by simp [capture, root, atSlot], ?_⟩
    have visible := (word_exact live.store select live.plan c.member c.position c.atom).mpr seen
    change c.memberRead = live.memberRead c.member at member
    simp [member, visible]

/-- Compaction reads the original checked catalogue slot even after its
address has been reused for a different catalogue from another view. -/
theorem retry_after_replacement (claimed : ReadMark) (live : View Member Entry)
    (select : Entry → Bool) (catalogue : List (Occurrence Member Entry))
    (owners : Owners (Receipt Member Entry)) {old projected : Nat} (separate : projected ≠ old)
    (selection : List Nat) (replacement : Read (Receipt Member Entry)) (i : Nat) :
    let captured := owners.install old (issue claimed live select catalogue)
    let suspended := captured.install projected (compact (captured.read old) selection)
    let edited := (suspended.forget old).install old replacement
    edited.read projected i = shared (issue claimed live select catalogue) selection i := by
  dsimp only
  rw [projection_after_replacement _ separate selection replacement i]
  have acquired : (owners.install old (issue claimed live select catalogue)).read old =
      issue claimed live select catalogue := by
    funext slot
    simp [Owners.install, Owners.read]
  rw [acquired]

/-- A successful retry has the exact selected catalogue ordinal and the
member's original visibility slice. Equal payloads do not witness either. -/
theorem selected_slot_was_visible (claimed : ReadMark) (live : View Member Entry)
    (select : Entry → Bool) (catalogue : List (Occurrence Member Entry))
    (selection : List Nat) (i : Nat) (r : Receipt Member Entry)
    (checked : compact (issue claimed live select catalogue) selection i = some r) :
    claimed = live.rootRead ∧ r.entryRead = live.rootRead ∧
      r.occurrence.memberRead = live.memberRead r.occurrence.member ∧
      ∃ slot, selection[i]? = some slot ∧ catalogue[slot]? = some r.occurrence ∧
        ∃ s ∈ live.plan, s.member = r.occurrence.member ∧
          s.lower ≤ r.occurrence.position ∧ r.occurrence.position < s.upper ∧
          select r.occurrence.atom = true ∧
          (live.store r.occurrence.member)[r.occurrence.position]? = some r.occurrence.atom := by
  rw [compact_exact, shared, Option.bind_eq_some_iff] at checked
  obtain ⟨slot, picked, checked⟩ := checked
  obtain ⟨root, issued, atSlot, member, seen⟩ := (issue_exact ..).mp checked
  exact ⟨root, issued, member, slot, picked, atSlot, seen⟩

section Controls

def rootBefore : ReadMark := ⟨10, 4, 9⟩
def rootAfter : ReadMark := ⟨10, 5, 12⟩
def marks (m : Nat) : ReadMark := ⟨m, 1, 0⟩
def terms (m : Nat) : List Nat := if m = 0 then [] else [42]
def exampleView (root : ReadMark) (imports : List Nat) : View Nat Nat :=
  ⟨root, marks, terms, itinerary terms (fun _ => 0) 0 imports⟩
def a : Occurrence Nat Nat := ⟨1, marks 1, 0, 42⟩
def b : Occurrence Nat Nat := ⟨2, marks 2, 0, 42⟩

theorem new_member_cannot_be_backdated :
    issue rootBefore (exampleView rootBefore [1]) (· == 42) [a, b] 1 = none ∧
    issue rootAfter (exampleView rootAfter [1,2]) (· == 42) [a, b] 1 =
      some ⟨rootAfter, b⟩ ∧
    issue rootBefore (exampleView rootAfter [1,2]) (· == 42) [a, b] 1 = none := by
  decide_cbv

/-- The two histories can reach the same live view with the same written
body and the same local offset. The correct old source is still different. -/
theorem live_view_and_payload_do_not_determine_origin :
    let now := exampleView rootAfter [1,2]
    let left := issue rootBefore (exampleView rootBefore [1]) (· == 42) [a] 0
    let right := issue rootBefore (exampleView rootBefore [2]) (· == 42) [b] 0
    a.position = b.position ∧ a.atom = b.atom ∧
    now.store a.member = now.store b.member ∧ left ≠ right := by
  decide_cbv

theorem cannot_recover_entry_origin_from_present_word :
    let now := exampleView rootAfter [1,2]
    let visible := word now.store (· == 42) now.plan
    ¬ ∃ lookup : List (Nat × Nat × Nat) → Nat → Nat → Option (Receipt Nat Nat),
      lookup visible a.position a.atom =
        issue rootBefore (exampleView rootBefore [1]) (· == 42) [a] 0 ∧
      lookup visible b.position b.atom =
        issue rootBefore (exampleView rootBefore [2]) (· == 42) [b] 0 := by
  dsimp only
  rintro ⟨lookup, left, right⟩
  obtain ⟨position, atom, _, distinct⟩ := live_view_and_payload_do_not_determine_origin
  rw [position, atom] at left
  exact distinct (left.symm.trans right)

end Controls

section DistinguishableEntries

variable {n : Nat}

def familyMarks (m : Option (Fin n)) : ReadMark :=
  ⟨m.elim 0 (fun k => k.val + 1), 1, 0⟩

def familyStore (m : Option (Fin n)) : List Unit :=
  m.elim [] (fun _ => [()])

def familyBefore (m : Fin n) : View (Option (Fin n)) Unit :=
  ⟨⟨0, 1, 1⟩, familyMarks, familyStore,
    itinerary familyStore (fun _ => 0) none [some m]⟩

def familyOccurrence (m : Fin n) : Occurrence (Option (Fin n)) Unit :=
  ⟨some m, familyMarks (some m), 0, ()⟩

/-- Every entry in the family really issues a receipt: the choice is at
the same numeric offset with the same payload, but in a different member. -/
theorem family_issued (m : Fin n) :
    issue (familyBefore m).rootRead (familyBefore m) (fun _ => true) [familyOccurrence m] 0 =
      some ⟨(familyBefore m).rootRead, familyOccurrence m⟩ := by
  apply (issue_exact ..).mpr
  refine ⟨rfl, rfl, rfl, rfl, ⟨⟨some m, 0, 1⟩, ?_, rfl, ?_, ?_, rfl, rfl⟩⟩
  · simp [familyBefore, familyStore, EquationCursorVisibility.itinerary_eq]
  · exact Nat.le_refl 0
  · exact Nat.zero_lt_succ 0

/-- If the reached view is fixed and only a history key varies, an exact
source decoder needs at least as many keys as possible entry members.
This is a bound on distinguishable evidence, not on instructions or on
the size of any particular representation. -/
theorem at_least_one_key_per_possible_member {Key : Type} [Fintype Key]
    (reached : List (Option (Fin n) × Nat × Unit))
    (key : Fin n → Key)
    (recover : List (Option (Fin n) × Nat × Unit) → Nat → Unit → Key →
      Option (Receipt (Option (Fin n)) Unit))
    (exact : ∀ m, recover reached 0 () (key m) =
      issue (familyBefore m).rootRead (familyBefore m) (fun _ => true) [familyOccurrence m] 0) :
    n ≤ Fintype.card Key := by
  have different : Function.Injective key := by
    intro a b same
    have a_issued := exact a
    have b_issued := exact b
    rw [same, family_issued] at a_issued
    rw [family_issued] at b_issued
    have witnesses := Option.some.inj (a_issued.symm.trans b_issued)
    have members := congrArg (fun r : Receipt (Option (Fin n)) Unit => r.occurrence.member) witnesses
    exact Option.some.inj members
  simpa using Fintype.card_le_of_injective key different

end DistinguishableEntries
end Mettapedia.Languages.MeTTa.SpaceTheory.LinkedChoiceCapture
