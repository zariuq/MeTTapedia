module

public import Mettapedia.Languages.MeTTa.Relay.RequestFrontier
public import Mettapedia.Machines.Cursor.PollingAgreement

/-!
# Resuming with revised occurrence selections

An answer can depend on both a written call and the call after conversion.
For arbitrary changes we can compare the two ordered streams. For a common
order of immutable occurrences, a complete list of changed identifiers
suffices. For an inserted block between unchanged rows, just scan the
block. The cost of conversion and of establishing the edit is separate
from the cost of the comparisons.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.Relay.RequestFrontier.Postings

open Handler RetainedAnswers Mettapedia.Machines.Cursor.Polling

variable {X I A : Type}

/-- Check both orders, with a separate selection predicate for each.
An occurrence identifier must keep its meaning across the two editions. -/
def compareAt [DecidableEq I] (old new : List I) (was now : I → Bool)
    (prior current : I → X → Bool) (x : X) (first later : Nat) : Prop :=
  Agreement.returns (fun i => was i && prior i x) (fun i => now i && current i x)
    old new first later true

theorem compareAt_iff [DecidableEq I] (old new : List I) (was now : I → Bool)
    (prior current : I → X → Bool) (x : X) (first later : Nat)
    (paid : old.length + new.length + 2 < first + later) :
    compareAt old new was now prior current x first later ↔
      select new now current x = select old was prior x := by
  rw [compareAt, Agreement.confirms_iff]
  exact (and_iff_right paid).trans eq_comm

/-- Reusing a particular run requires agreement at every consumed
input on its conversion and on the two ordered selections. -/
theorem selections_iff {old new : List I} {was now : I → Bool}
    {prior current : I → X → Bool} {before after : X → Option X}
    {p : Program X (Reply X I) A} {saved : Tree X (Reply X I) A}
    (ran : Runs (table old was prior before) [] p saved) :
    (∃ next, Resumes (table new now current after) saved next) ↔
      ∀ use ∈ saved.consumed,
        after use.1 = some use.2.1 ∧
        select new now current use.1 = select old was prior use.1 ∧
        select new now current use.2.1 = select old was prior use.2.1 := by
  rw [Tree.resume_iff]
  have seen := ran.current (by simp [Current])
  unfold Current
  apply forall_congr'
  rintro ⟨x, y, l, r⟩
  apply forall_congr'
  intro occurs
  have original := seen _ occurs
  simp [table] at original
  obtain ⟨_, rfl, rfl⟩ := original
  simp [table]

/-- Both comparisons may stop between matching occurrences. Each receives
its own pair of grants. An unentered continuation contributes no use. -/
theorem rechecked_iff [DecidableEq I] {old new : List I} {was now : I → Bool}
    {prior current : I → X → Bool} {before after : X → Option X}
    {p : Program X (Reply X I) A} {saved : Tree X (Reply X I) A}
    (ran : Runs (table old was prior before) [] p saved) (a b c d : Nat)
    (written : old.length + new.length + 2 < a + b)
    (effective : old.length + new.length + 2 < c + d) :
    (∃ next, Resumes (table new now current after) saved next) ↔
      ∀ use ∈ saved.consumed,
        after use.1 = some use.2.1 ∧
        compareAt old new was now prior current use.1 a b ∧
        compareAt old new was now prior current use.2.1 c d := by
  rw [selections_iff ran]
  simp only [compareAt_iff _ _ _ _ _ _ _ _ _ written, compareAt_iff _ _ _ _ _ _ _ _ _ effective]

/-- Every changed identifier on the common carrier occurs in the edit
list. It may also contain unchanged identifiers and repetitions. -/
def Covers (order edits : List I) (was now : I → Bool) : Prop :=
  ∀ i ∈ order, now i ≠ was i → i ∈ edits

def hit (was now : I → Bool) (fits : I → X → Bool) (x y : X) (i : I) :=
  (now i != was i) && (fits i x || fits i y)

/-- One scan of the edits checks both views. The empty stream on the
other side has just its end marker. -/
def unchangedAt [DecidableEq I] (edits : List I) (was now : I → Bool)
    (fits : I → X → Bool) (x y : X) (first later : Nat) : Prop :=
  Agreement.returns (hit was now fits x y) (fun _ => false) edits [] first later true

theorem unchangedAt_iff [DecidableEq I] {order edits : List I} {was now : I → Bool}
    (within : ∀ i ∈ edits, i ∈ order) (covers : Covers order edits was now)
    (fits : I → X → Bool) (x y : X) (a b : Nat) (paid : edits.length + 2 < a + b) :
    unchangedAt edits was now fits x y a b ↔
      ∀ i ∈ order, now i ≠ was i → fits i x = false ∧ fits i y = false := by
  rw [unchangedAt, Agreement.confirms_iff]
  simp only [List.length_nil, Nat.add_zero, paid, true_and, List.filter_nil,
    List.filter_eq_nil_iff, hit, Bool.and_eq_true, bne_iff_ne, not_and, Bool.not_eq_true,
    Bool.or_eq_false_iff]
  exact ⟨fun h i hi diff => h i (covers i hi diff) diff, fun h i hi => h i (within i hi)⟩

/-- With stable ordering and matching, charge by the edit list, even
when the full presentations contain arbitrarily many unrelated rows. -/
theorem edited_iff [DecidableEq I] {order edits : List I} {was now : I → Bool}
    {fits : I → X → Bool} {before after : X → Option X}
    {p : Program X (Reply X I) A} {saved : Tree X (Reply X I) A}
    (ran : Runs (table order was fits before) [] p saved)
    (within : ∀ i ∈ edits, i ∈ order) (covers : Covers order edits was now)
    (a b : Nat) (paid : edits.length + 2 < a + b) :
    (∃ next, Resumes (table order now fits after) saved next) ↔
      ∀ use ∈ saved.consumed,
        after use.1 = some use.2.1 ∧
        unchangedAt edits was now fits use.1 use.2.1 a b := by
  rw [retained_iff ran]
  simp only [unchangedAt_iff within covers fits _ _ a b paid]

/-- A missing changed identifier has a separating singleton query. -/
theorem covers_iff [DecidableEq I] (order edits : List I) (was now : I → Bool) :
    Covers order edits was now ↔
      ∀ fits : I → Bool, (∀ i ∈ edits, now i ≠ was i → fits i = false) →
        ∀ i ∈ order, now i ≠ was i → fits i = false := by
  constructor
  · exact fun cover _ small i hi diff => small i (cover i hi diff) diff
  · intro test i hi changed
    by_contra missing
    have := test (fun j => decide (i = j)) (fun j hj _ =>
      decide_eq_false (fun eq => missing (eq.symm ▸ hj))) i hi changed
    simp at this

/-- Insertions before an untouched suffix, such as a new group of
local rules before imports. Neither side of the block need be scanned.
Even inserting another copy of an existing match changes the list. -/
theorem select_insert_iff (own block imports : List I) (active : I → Bool)
    (fits : I → X → Bool) (x : X) :
    select (own ++ block ++ imports) active fits x = select (own ++ imports) active fits x ↔
      select block active fits x = [] := by
  simp only [select, List.filter_append, List.append_assoc, List.append_cancel_left_eq,
    List.append_left_eq_self]

/-- One pass over the inserted block tests both forms of the call. -/
def clearBlock [DecidableEq I] (block : List I) (active : I → Bool)
    (fits : I → X → Bool) (x y : X) (first later : Nat) : Prop :=
  Agreement.returns (fun i => active i && (fits i x || fits i y))
    (fun _ => false) block [] first later true

theorem clearBlock_iff [DecidableEq I] (block : List I) (active : I → Bool)
    (fits : I → X → Bool) (x y : X) (a b : Nat) :
    clearBlock block active fits x y a b ↔ block.length + 2 < a + b ∧
      select block active fits x = [] ∧ select block active fits y = [] := by
  rw [clearBlock, Agreement.confirms_iff]
  simp only [List.length_nil, Nat.add_zero, List.filter_nil, select, List.filter_eq_nil_iff,
    Bool.and_or_distrib_left, Bool.not_eq_true, Bool.or_eq_false_iff, forall_and]

/-- After a completed comparison, the selected occurrences at that
edition suffice as a baseline for the next insertion. This works even
when the saved frontier predates the baseline. A stopped scan is not
evidence that the earlier reads are current. -/
theorem rearmed_iff [DecidableEq I] {own block imports : List I} {active : I → Bool}
    {fits : I → X → Bool} {before after : X → Option X}
    {saved : Tree X (Reply X I) A}
    (reviewed : Current (table (own ++ imports) active fits before) saved.consumed)
    (a b : Nat) (paid : block.length + 2 < a + b) :
    (∃ next, Resumes (table (own ++ block ++ imports) active fits after) saved next) ↔
      ∀ use ∈ saved.consumed,
        after use.1 = some use.2.1 ∧ clearBlock block active fits use.1 use.2.1 a b := by
  rw [Tree.resume_iff]
  unfold Current
  apply forall_congr'
  rintro ⟨x, y, l, r⟩
  apply forall_congr'
  intro occurs
  have seen := reviewed _ occurs
  simp [table] at seen
  obtain ⟨_, rfl, rfl⟩ := seen
  simp [table, -List.append_assoc, select_insert_iff, clearBlock_iff, paid]

/-- Only consumed calls need rechecking. A match in either form changes
the ordered result. Conversion itself must still give the saved value. -/
theorem inserted_iff [DecidableEq I] {own block imports : List I} {active : I → Bool}
    {fits : I → X → Bool} {before after : X → Option X}
    {p : Program X (Reply X I) A} {saved : Tree X (Reply X I) A}
    (ran : Runs (table (own ++ imports) active fits before) [] p saved)
    (a b : Nat) (paid : block.length + 2 < a + b) :
    (∃ next, Resumes (table (own ++ block ++ imports) active fits after) saved next) ↔
      ∀ use ∈ saved.consumed,
        after use.1 = some use.2.1 ∧ clearBlock block active fits use.1 use.2.1 a b := by
  exact rearmed_iff (ran.current (by simp [Current])) a b paid

/-- The first block has a late match. Looking only at the subsequent
block after an incomplete scan would wrongly permit delivery. -/
theorem skipped_match :
    let active := fun _ : Nat => true
    let fits := fun i x : Nat => i == x
    let saved : Tree Nat (Reply Nat Nat) Nat := .answer 1 [⟨0, 1, [], []⟩]
    let convert := fun x => some (x+1)
    Current (table [] active fits convert) saved.consumed ∧
      clearBlock [8,9] active fits 0 1 4 1 ∧
      clearBlock [7] active fits 0 1 2 2 ∧
      ¬ ∃ next, Resumes (table ([8,9,1] ++ [7]) active fits convert) saved next := by
  intro active fits saved convert
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [saved, Tree.consumed, Current, table, select, convert]
  · rw [clearBlock_iff]; decide
  · rw [clearBlock_iff]; decide
  · rw [Tree.resume_iff]
    simp [saved, Tree.consumed, Current, table, select, active, fits, convert]

/-- A one-row scan needs four units across the grants to confirm a miss. A match
only after conversion is as significant as a match on the written call. -/
example :
    let scan := fun rows => clearBlock rows (fun _ => true) (fun i x : Nat => i == x) 0 1
    scan [9] 1 3 ∧ ¬ scan [9] 1 2 ∧ ¬ scan [0] 1 3 ∧ ¬ scan [1] 1 3 := by
  intro scan
  simp only [scan, clearBlock_iff]
  decide

/-- A new rule at 9 misses 0 and both conversions of 0. The repeated
matches at 0 survive, but the remembered conversion 1 has become 2. -/
theorem conversion_changed :
    let active := fun _ : Nat => true
    let fits := fun i x : Nat => i == x
    let ask : Program Nat (Reply Nat Nat) Nat := .ask 0 fun ans => .ret ans.1
    let saved : Tree Nat (Reply Nat Nat) Nat := .answer 1 [⟨0, 1, [0,0], []⟩]
    Runs (table ([0] ++ [0]) active fits (fun x => some (x+1))) [] ask saved ∧
      clearBlock [9] active fits 0 1 1 3 ∧ clearBlock [9] active fits 0 2 1 3 ∧
      (∃ next, Resumes (table ([0] ++ [9] ++ [0]) active fits (fun x => some (x+1)))
        saved next) ∧
      ¬ ∃ next, Resumes (table ([0] ++ [9] ++ [0]) active fits (fun x => some (x+2)))
        saved next := by
  intro active fits ask saved
  refine ⟨.reply (a := (1, [0,0], [])) rfl .done, ?_, ?_, ?_, ?_⟩
  · rw [clearBlock_iff]; decide
  · rw [clearBlock_iff]; decide
  · rw [Tree.resume_iff]
    simp [saved, Tree.consumed, Current, table, select, active, fits]
  · rw [Tree.resume_iff]
    simp [saved, Tree.consumed, Current, table]

#print axioms selections_iff
#print axioms clearBlock_iff
#print axioms inserted_iff
#print axioms rearmed_iff
#print axioms skipped_match
#print axioms conversion_changed

#print axioms rechecked_iff
#print axioms edited_iff
#print axioms covers_iff

end Mettapedia.Languages.MeTTa.Relay.RequestFrontier.Postings
