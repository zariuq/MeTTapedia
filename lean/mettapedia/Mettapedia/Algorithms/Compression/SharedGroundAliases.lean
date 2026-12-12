module

public import Mettapedia.Algorithms.Compression.CompactDag

/-!
# One canonical ground identity, separate local handles

The ground interner has already decided the key. Its client can retain
representation-specific metadata at a local handle without doing another
structural interning. Fresh private allocations interleave with these
handles, but are not names for a ground key. A book belongs to one owner;
physical keys alone do not identify terms across owners.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Algorithms.Compression.SharedGroundAliases

universe u
variable {Key : Type u}

structure Book (Key : Type u) where
  slots : List (Option Key)
  aliasFor : Key → Option Nat

def Exact (b : Book Key) : Prop :=
  ∀ key handle, b.aliasFor key = some handle ↔ b.slots[handle]? = some (some key)

def empty : Book Key := ⟨[], fun _ => none⟩

theorem empty_exact : Exact (empty : Book Key) := by
  intro key handle
  simp [empty]

/-- Reserve a new private handle. Canonicalizing a private term, if
needed, is a different operation and does not consult the ground book. -/
def reserve (b : Book Key) : Book Key :=
  ⟨b.slots ++ [none], b.aliasFor⟩

def issue [DecidableEq Key] (b : Book Key) (key : Key) : Nat × Book Key :=
  match b.aliasFor key with
  | some known => (known, b)
  | none => (b.slots.length, ⟨b.slots ++ [some key],
      fun q => if q = key then some b.slots.length else b.aliasFor q⟩)

private theorem append_slot {A : Type u} (slots : List A) (next value : A) (i : Nat) :
    (slots ++ [next])[i]? = some value ↔
      slots[i]? = some value ∨ i = slots.length ∧ next = value := by
  by_cases inside : i < slots.length
  · rw [List.getElem?_append_left inside]
    simp [Nat.ne_of_lt inside]
  · have old : slots[i]? = none := List.getElem?_eq_none_iff.mpr (by omega)
    rw [List.getElem?_append_right (by omega), old]
    cases cut : i - slots.length with
    | zero =>
      have atEnd : i = slots.length := by omega
      simp [atEnd]
    | succ n =>
      have past : i ≠ slots.length := by omega
      simp [past]

theorem reserve_exact {b : Book Key} (valid : Exact b) : Exact (reserve b) := by
  intro key i
  simp [reserve, append_slot, valid key i]

theorem issue_exact [DecidableEq Key] {b : Book Key} (valid : Exact b) (key : Key) :
    Exact (issue b key).2 := by
  cases found : b.aliasFor key with
  | some i => simpa [issue, found] using valid
  | none =>
    intro q i
    simp only [issue, found, append_slot, Option.some.injEq]
    by_cases same : q = key
    · subst q
      simp [← valid key i, found, eq_comm]
    · simp [same, Ne.symm same, valid q i]

/-- The returned handle names exactly the host key which was requested. -/
theorem issue_reads [DecidableEq Key] {b : Book Key} (valid : Exact b) (key : Key) :
    ((issue b key).2.slots)[(issue b key).1]? = some (some key) := by
  apply (issue_exact valid key key (issue b key).1).mp
  cases found : b.aliasFor key <;> simp [issue, found]

theorem repeat_uses_same_handle [DecidableEq Key] {b : Book Key}
    (valid : Exact b) (key : Key) :
    (issue (issue b key).2 key).1 = (issue b key).1 := by
  have hit := (issue_exact valid key key (issue b key).1).mpr (issue_reads valid key)
  have hit_returns {book : Book Key} {i : Nat} (found : book.aliasFor key = some i) :
      issue book key = (i, book) := by simp only [issue, found]
  rw [hit_returns hit]

theorem existing_slot_preserved [DecidableEq Key] (b : Book Key) (key : Key)
    {i : Nat} (old : i < b.slots.length) :
    (issue b key).2.slots[i]? = b.slots[i]? := by
  cases found : b.aliasFor key
  · simp [issue, found, List.getElem?_append_left old]
  · simp [issue, found]

theorem private_slot_is_not_a_ground_alias {b : Book Key} (valid : Exact b) (key : Key) :
    (reserve b).aliasFor key ≠ some b.slots.length := by
  intro found
  have used := (reserve_exact valid key b.slots.length).mp found
  simp [reserve] at used

theorem alias_survives_extension {before after : Book Key} (validBefore : Exact before)
    (validAfter : Exact after) (prefix_held : before.slots <+: after.slots)
    {key : Key} {handle : Nat} (old : before.aliasFor key = some handle) :
    after.aliasFor key = some handle := by
  have seen := (validBefore key handle).mp old
  have inside := (List.getElem?_eq_some_iff.mp seen).choose
  obtain ⟨suffix, same⟩ := List.prefix_iff_exists_append_eq.mp prefix_held
  apply (validAfter key handle).mpr
  rw [← same, List.getElem?_append_left inside]
  exact seen

def issueWithRecent [DecidableEq Key] (b : Book Key) (cached : Key × Nat)
    (key : Key) : Nat × Book Key :=
  if key = cached.1 then (cached.2, b) else issue b key

/-- A hint may choose which cache entry to inspect, but the complete key
must agree. The cached handle can be served without canonicalizing again. -/
theorem recent_exact [DecidableEq Key] {b : Book Key} (valid : Exact b)
    (cached : Key × Nat) (live : b.slots[cached.2]? = some (some cached.1))
    (key : Key) :
    issueWithRecent b cached key = issue b key := by
  have agreed := (valid cached.1 cached.2).mpr live
  by_cases same : key = cached.1
  · subst key
    simp [issueWithRecent, issue, agreed]
  · simp [issueWithRecent, same]

theorem repeat_after_private_slot :
    let b := issue (reserve (empty : Book Nat)) 7
    b.1 = 1 ∧ (issue (reserve b.2) 7).1 = b.1 := by decide

theorem an_alias_from_another_owner_can_name_a_private_slot :
    let first := issue (empty : Book Nat) 7
    let second := issue (reserve (empty : Book Nat)) 7
    second.2.slots[first.1]? = some none ∧
      second.2.slots[second.1]? = some (some 7) := by decide

theorem equal_ends_do_not_certify_the_middle :
    let first := issue (empty : Book (List Nat)) [1, 2, 9]
    let cached := ([1, 2, 9], first.1)
    -- Looking only at the two ends would incorrectly reuse `first.1`.
    (issueWithRecent first.2 cached [1, 3, 9]).1 ≠ first.1 := by decide

theorem child_after_word {Child : Type u} (values : List Child)
    (ports : List Nat) (child : Nat) (present : child ∈ ports)
    (later : values.length ≤ child) : CompactDag.gather values ports = none := by
  induction ports with
  | nil => simp at present
  | cons first rest ih =>
    rcases List.mem_cons.mp present with rfl | inRest
    · simp [CompactDag.gather, List.getElem?_eq_none_iff.mpr later]
    · simp [CompactDag.gather, ih inRest]

end Mettapedia.Algorithms.Compression.SharedGroundAliases
