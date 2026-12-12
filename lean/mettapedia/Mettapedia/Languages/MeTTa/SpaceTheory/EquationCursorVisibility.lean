module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationMemberVisits

/-!
# Which occurrences a composed equation cursor reads

The root's own suffix is read first, followed by its imported prefix.
Each linked member contributes only its own suffix. The member itinerary
is an input: this does not implement module resolution or PeTTa's later
declaration-catalogue join. Projecting the atoms does not erase their
member-local occurrence coordinates.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.EquationCursorVisibility

open EquationMemberVisits
open EquationVisits

structure Slice (Member : Type) where
  member : Member
  lower : Nat
  upper : Nat
  deriving DecidableEq

variable {Member Entry : Type}

/-- The root's own atoms precede its imported prefix; linked members
contribute only their own atoms. These keys do not freeze raw ranks. -/
def regionKeys (root : Member) (members : List Member) : List (Member × Bool) :=
  (root, false) :: (root, true) :: members.map (·, false)

def sliceAt (store : Member → List Entry) (imported : Member → Nat)
    (member : Member) (importedPart : Bool) : Slice Member :=
  if importedPart then ⟨member, 0, imported member⟩
  else ⟨member, imported member, (store member).length⟩

def itinerary (store : Member → List Entry) (imported : Member → Nat)
    (root : Member) (members : List Member) : List (Slice Member) :=
  (regionKeys root members).map (fun key => sliceAt store imported key.1 key.2)

theorem itinerary_eq (store : Member → List Entry) (imported : Member → Nat)
    (root : Member) (members : List Member) :
    itinerary store imported root members =
      ⟨root, imported root, (store root).length⟩ :: ⟨root, 0, imported root⟩ ::
        members.map (fun m => ⟨m, imported m, (store m).length⟩) := by
  simp [itinerary, regionKeys, sliceAt, List.map_map, Function.comp_def]

/-- Local coordinates are assigned before slicing and projection. -/
def visit (store : Member → List Entry) (select : Entry → Bool) (slice : Slice Member) :
    List (Nat × Entry) :=
  ((store slice.member).zipIdx.filterMap fun (entry, n) =>
    if slice.lower ≤ n ∧ n < slice.upper ∧ select entry = true
    then some (n, entry) else none)

/-- Read a possibly absent observation once at each reached coordinate.
The observation can depend on the coordinate without changing the order. -/
def projectVisit {A : Type} (store : Member → List Entry)
    (project : Nat × Entry → Option A) (slice : Slice Member) : List A :=
  (store slice.member).zipIdx.filterMap fun (entry, n) =>
    if slice.lower ≤ n ∧ n < slice.upper then project (n, entry) else none

theorem projectVisit_after_selection {A : Type} (store : Member → List Entry)
    (select : Entry → Bool) (project : Nat × Entry → Option A) (slice : Slice Member)
    (noLoss : ∀ p, select p.2 = false → project p = none) :
    projectVisit store project slice = (visit store select slice).filterMap project := by
  unfold projectVisit visit
  rw [List.filterMap_filterMap]
  apply List.filterMap_congr
  rintro ⟨entry, n⟩ _
  by_cases bounded : slice.lower ≤ n ∧ n < slice.upper
  · cases recognized : select entry
    · simp [bounded.1, bounded.2, recognized, noLoss (n, entry) recognized]
    · simp [bounded.1, bounded.2, recognized]
  · have excluded : ¬(slice.lower ≤ n ∧ n < slice.upper ∧ select entry = true) :=
      fun admitted => bounded ⟨admitted.1, admitted.2.1⟩
    simp [bounded, excluded]

def word (store : Member → List Entry) (select : Entry → Bool) (plan : List (Slice Member)) :
    List (Member × Nat × Entry) :=
  plan.flatMap fun s => tag s.member (visit store select s)

theorem visit_exact (store : Member → List Entry) (select : Entry → Bool)
    (s : Slice Member) (n : Nat) (entry : Entry) :
    (n, entry) ∈ visit store select s ↔
      s.lower ≤ n ∧ n < s.upper ∧ select entry = true ∧ (store s.member)[n]? = some entry := by
  simp only [visit, List.mem_filterMap]
  constructor
  · rintro ⟨⟨value, k⟩, placed, found⟩
    split at found
    · rename_i eligible
      simp only [Option.some.injEq, Prod.mk.injEq] at found
      obtain ⟨rfl, rfl⟩ := found
      exact ⟨eligible.1, eligible.2.1, eligible.2.2, List.mk_mem_zipIdx_iff_getElem?.mp placed⟩
    · contradiction
  · rintro ⟨lower, upper, chosen, stored⟩
    exact ⟨(entry, n), List.mk_mem_zipIdx_iff_getElem?.mpr stored,
      by simp [lower, upper, chosen]⟩

theorem word_exact (store : Member → List Entry) (select : Entry → Bool)
    (plan : List (Slice Member)) (m : Member) (n : Nat) (entry : Entry) :
    (m, n, entry) ∈ word store select plan ↔ ∃ s ∈ plan,
      s.member = m ∧ s.lower ≤ n ∧ n < s.upper ∧
      select entry = true ∧ (store m)[n]? = some entry := by
  simp only [word, List.mem_flatMap, tag, List.mem_map]
  constructor
  · rintro ⟨s, included, ⟨k, value⟩, hit, eq⟩
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl, rfl⟩ := eq
    exact ⟨s, included, rfl, (visit_exact store select s k value).mp hit⟩
  · rintro ⟨s, included, rfl, found⟩
    exact ⟨s, included, (n, entry), (visit_exact store select s n entry).mpr found, rfl⟩

/-- Completion is for the raw cursor. No statement about equation selection
after a catalogue join, or evaluation of a selected body, follows. -/
theorem member_reports_close [DecidableEq Member]
    (store : Member → List Entry) (select : Entry → Bool) (plan : List (Slice Member)) :
    assess (plan.map Slice.member)
      (closed (plan.map fun s => (s.member, visit store select s))) =
      .complete (word store select plan) := by
  apply (complete_exact ..).mpr
  refine ⟨plan.map fun s => (s.member, visit store select s), ?_, rfl, ?_⟩
  · simp
  · simp [word, observations, List.flatMap_map]

/-- A linked member's imported prefix is not re-exported as this member's
own occurrences, even if it stores an atom of the right shape. -/
theorem linked_prefix_excluded (store : Member → List Entry) (imported : Member → Nat)
    (root member : Member) (dependencies : List Member) (select : Entry → Bool) (n : Nat)
    (entry : Entry) (different : member ≠ root) (below : n < imported member) :
    (member, n, entry) ∉ word store select (itinerary store imported root dependencies) := by
  intro seen
  obtain ⟨s, included, same, lower, _, _⟩ := (word_exact ..).mp seen
  simp only [itinerary_eq, List.mem_cons, List.mem_map] at included
  rcases included with first | second | ⟨m, _, rfl⟩
  · subst s
    exact different same.symm
  · subst s
    exact different same.symm
  · change m = member at same
    subst m
    exact (Nat.not_le_of_lt below) lower

section Controls

def store (m : Nat) : List Nat :=
  if m = 0 then [77, 42] else [77, 42, 42]

def exampleWord (members : List Nat) : List (Nat × Nat × Nat) :=
  word store (· == 42) (itinerary store (fun _ => 1) 0 members)

theorem read_local_then_members :
    exampleWord [1, 2] = [(0,1,42), (1,1,42), (1,2,42), (2,1,42), (2,2,42)] := by
  decide

theorem root_prefix_follows_own_and_member_prefix_is_omitted :
    word (fun _ : Nat => [42, 42]) (· == 42)
      (itinerary (fun _ : Nat => [42, 42]) (fun _ => 1) 0 [1]) =
      [(0,1,42), (0,0,42), (1,1,42)] := by
  decide

/-- Same written equations, same numeric ranks and same multiplicities;
the wrong member order is still detected. -/
theorem member_order_not_determined_by_payloads_or_ranks :
    (exampleWord [1,2]).map Prod.snd = (exampleWord [2,1]).map Prod.snd ∧
    exampleWord [1,2] ≠ exampleWord [2,1] := by
  decide

end Controls
end Mettapedia.Languages.MeTTa.SpaceTheory.EquationCursorVisibility
