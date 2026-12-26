module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.List.Basic
public import Mathlib.Logic.Function.Basic
public import Mathlib.Tactic.Ring

/-!
# A read is judged in steps

The condition of a rule can contain a *question*: a piece of program that reads the store, may change it, and gives
answers. Each answer can fire the rule. Between the question and the firing others may change the store, so an answer
that wants to fire asks first whether what its question has read still stands.

The store keeps a *journal* of its changes. A read is made at a *moment*, which is the length that the journal has then.
A change *meets* a read if it can alter what the read gives, as an atom that comes or goes and could match the pattern
that was asked for. The rule is (`Reads.Stands`, for plain reads `Reads.plain_stands_iff`):

* what a question has read must still be so: no change since then meets the read;
* except what the question changed itself: a read that a change of its own question meets, before the read or after it,
  is no condition.

`Record` follows this rule to the letter: whenever an answer wants to fire, it looks at the journal from the read on.
`Judge` notes the moment at which a read stood last, and looks only at what has come since. Each read is one occurrence:
a question that reads the same thing twice makes two reads.

## Laws

* **In steps** (`Reads.plain_append_iff`, and in general `Reads.stands_append_iff`). A read that its question doesn't
  change itself stands later exactly if it stood before and no change in between meets it.
* **The same verdicts** (`same_verdicts`). Judged in steps, or each time from the read on, every firing is admitted or
  refused alike, for any sequence of changes, reads and firings, and for reads that several answers share. The judge
  never has to know whose a change is that comes later: a change of the question itself that meets the read ends the
  condition when it is made, and all others count alike.
* **A read is moved only by a judgement** (`Reads.may_move_iff`, `Reads.plain_may_move_iff`). To judge a read from now
  on only by what comes later is right in every future exactly if it stands now.
* **What has fallen has fallen for all** (`Reads.fallen_stays`, `refused_for_all`): for every answer that rests on the
  read, now and later, as long as its question changes nothing itself that meets it.
* **Each change is looked at once** (`looks_once`). For all reads together that is at most the number of the reads times
  that of the changes (`looks_at_most`). A judge that doesn't move looks at all changes since the read again for each
  answer (`looks_without_moving`). A judge that moves but doesn't remember what has fallen looks again for each answer
  that it refuses (`Controls.refused_again`).
* **Only what meets a read counts** (`Reads.through_met`): where the changes can be found by what they meet, no others
  need be looked at.
* **What need not be noted**: a read that is made again (`Reads.plain_again`), and one that an earlier read covers, as
  long as the earlier one is a condition (`Reads.plain_covered`, `Controls.covered_no_longer`).

What is kept of a read besides the moment is its *account*, and it moves with the moment. A plain read has none. An
answer that is one of several equal rows has a rank among them (`SeveralFirings`).

Validation of what a transaction has read against what others have written since it began, in several stages of which
each goes on from the last, is in H. T. Kung and J. T. Robinson, *On Optimistic Methods for Concurrency Control*, ACM
Transactions on Database Systems 6(2), 1981, section 4. There a transaction writes to copies of its own, and nobody sees
them before it is validated. Here a question changes the store itself, which is why a change needs a maker.

This is a law of a model with one journal, whose changes come one after another. Where several threads work on copies,
the changes of the others are judged for a whole step when it is committed, which is another check.

`Controls` has the rule at work on a store of cells, and a case for each condition that is left out.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.StandingAnswers

universe u v w x

variable {Change : Type u} {Asker : Type v} {Read : Type w} {Account : Type x}

/-! ## The journal, and the rule for one read -/

/-- **An entry of the journal**: a change of the store, and the question that made it, if a question did. -/
structure Made (Change : Type u) (Asker : Type v) where
  change : Change
  maker : Option Asker

/-- **The reads of questions**, as a judge sees them. -/
structure Reads (Change : Type u) (Asker : Type v) (Read : Type w) (Account : Type x) where
  /-- The question that has made the read. -/
  asker : Read → Asker
  /-- The change can alter what the read gives. -/
  meets : Change → Read → Bool
  /-- What a change leaves of the account that is kept of a read. Nothing, if the read falls by it. -/
  after : Read → Account → Change → Option Account

namespace Reads

/-- What several changes leave of the account of a read, one after another. -/
def through (R : Reads Change Asker Read Account) (r : Read) (a : Account) (changes : List (Made Change Asker)) :
    Option Account :=
  changes.foldlM (fun kept made => R.after r kept made.change) a

/-- The question that made the read has made this change too, and the change meets the read. -/
def OwnMeets (R : Reads Change Asker Read Account) (r : Read) (made : Made Change Asker) : Prop :=
  made.maker = some (R.asker r) ∧ R.meets made.change r = true

/-- **A read that is no condition**: its question has changed itself what it reads, before it read it or after it. -/
def Free (R : Reads Change Asker Read Account) (journal : List (Made Change Asker)) (r : Read) : Prop :=
  ∃ made ∈ journal, R.OwnMeets r made

/-- **The rule.** The read `r` was made at the moment `i`, when the journal had `i` entries, and `a` was kept of it. It
stands if it is no condition, or if the changes since then leave something of the account. -/
def Stands (R : Reads Change Asker Read Account) (journal : List (Made Change Asker)) (r : Read) (i : ℕ) (a : Account) :
    Prop :=
  R.Free journal r ∨ (R.through r a (journal.drop i)).isSome = true

instance [DecidableEq Asker] (R : Reads Change Asker Read Account) (r : Read) (made : Made Change Asker) :
    Decidable (R.OwnMeets r made) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance [DecidableEq Asker] (R : Reads Change Asker Read Account) (journal : List (Made Change Asker)) (r : Read) :
    Decidable (R.Free journal r) :=
  inferInstanceAs (Decidable (∃ made ∈ journal, R.OwnMeets r made))

instance [DecidableEq Asker] (R : Reads Change Asker Read Account) (journal : List (Made Change Asker)) (r : Read)
    (i : ℕ) (a : Account) : Decidable (R.Stands journal r i a) :=
  inferInstanceAs (Decidable (_ ∨ _))

variable (R : Reads Change Asker Read Account) {journal later : List (Made Change Asker)} {r : Read} {i : ℕ}
  {a kept : Account}

/-! ## In steps -/

theorem through_append (r : Read) (a : Account) (first later : List (Made Change Asker)) :
    R.through r a (first ++ later) = (R.through r a first).bind fun kept => R.through r kept later := by
  simp [through, List.foldlM_append]

/-- **In steps.** A read was made at the moment `i`, and its question changes nothing that it reads. It stands after
more changes exactly if it stood before them, and they leave something of what was kept of it then. -/
theorem stands_append_iff (before : i ≤ journal.length) (condition : ¬ R.Free (journal ++ later) r) :
    R.Stands (journal ++ later) r i a ↔
      ∃ kept, R.through r a (journal.drop i) = some kept ∧ (R.through r kept later).isSome = true := by
  unfold Stands
  rw [or_iff_right condition, List.drop_append_of_le_length before, through_append]
  cases R.through r a (journal.drop i) <;> simp

/-- **A read may be moved to now exactly if it is judged now.** To take it as if it were made now, with the account
`kept`, gives the right verdict whatever comes later, exactly if `kept` is what the changes up to now have left. -/
theorem may_move_iff (before : i ≤ journal.length) :
    (∀ later, R.through r a ((journal ++ later).drop i) =
        R.through r kept ((journal ++ later).drop journal.length)) ↔
      R.through r a (journal.drop i) = some kept := by
  constructor
  · intro same
    simpa [through] using same []
  · intro now later
    rw [List.drop_append_of_le_length before, through_append, now, List.drop_left]
    rfl

/-- **What has fallen stays so**, for every answer that rests on the read, as long as its question changes nothing that
it reads. -/
theorem fallen_stays (before : i ≤ journal.length) (fallen : ¬ R.Stands journal r i a)
    (others : ∀ made ∈ later, ¬ R.OwnMeets r made) : ¬ R.Stands (journal ++ later) r i a := by
  have condition : ¬ R.Free (journal ++ later) r := by
    rintro ⟨made, member, own⟩
    rcases List.mem_append.mp member with old | new
    · exact fallen (.inl ⟨made, old, own⟩)
    · exact others made new own
  rw [R.stands_append_iff before condition]
  rintro ⟨kept, now, -⟩
  exact fallen (.inr (by rw [now]; rfl))

/-- **Only what meets a read counts**, if everything else leaves its account as it is. Where the changes can be found by
what they meet, no others need be looked at. -/
theorem through_met (quiet : ∀ a c, R.meets c r = false → R.after r a c = some a)
    (changes : List (Made Change Asker)) :
    R.through r a changes = R.through r a (changes.filter fun made => R.meets made.change r) := by
  induction changes generalizing a with
  | nil => rfl
  | cons made rest ih =>
    have step : ∀ rest, R.through r a (made :: rest) =
        (R.after r a made.change).bind fun kept => R.through r kept rest := fun _ => rfl
    cases met : R.meets made.change r with
    | false => rw [List.filter_cons_of_neg (by simp [met]), step, quiet a _ met, Option.bind_some, ih]
    | true =>
      rw [List.filter_cons_of_pos (by simpa using met), step, step]
      exact congrArg _ (funext fun kept => ih)

/-! ## Plain reads -/

/-- **A plain read** falls by the first change that meets it, and nothing else is kept of it. -/
def plain (asker : Read → Asker) (meets : Change → Read → Bool) : Reads Change Asker Read Unit where
  asker := asker
  meets := meets
  after r _ c := if meets c r then none else some ()

variable {asker : Read → Asker} {meets : Change → Read → Bool}

theorem plain_through_iff (r : Read) (changes : List (Made Change Asker)) :
    ((plain asker meets).through r () changes).isSome = true ↔ ∀ made ∈ changes, meets made.change r = false := by
  induction changes with
  | nil => simp [through]
  | cons made rest ih =>
    cases same : meets made.change r
    · have here : (plain asker meets).through r () (made :: rest) = (plain asker meets).through r () rest := by
        simp [through, plain, same]
      rw [here, ih]
      simp [same]
    · have here : (plain asker meets).through r () (made :: rest) = none := by
        simp [through, plain, same]
      rw [here]
      simp [same]

/-- **The rule for a plain read**: its question has changed it itself, or none of the changes since then meets it. -/
theorem plain_stands_iff : (plain asker meets).Stands journal r i () ↔
    (plain asker meets).Free journal r ∨ ∀ made ∈ journal.drop i, meets made.change r = false :=
  or_congr_right (plain_through_iff r _)

/-- **A plain read is judged in steps.** It stands after more changes exactly if it stood before them and none of them
meets it. So no judge has to know whose a change is: the changes of the question itself that meet the read end the
condition, and all others count alike. -/
theorem plain_append_iff (before : i ≤ journal.length) (condition : ¬ (plain asker meets).Free (journal ++ later) r) :
    (plain asker meets).Stands (journal ++ later) r i () ↔
      (plain asker meets).Stands journal r i () ∧ ∀ made ∈ later, meets made.change r = false := by
  have condition' : ¬ (plain asker meets).Free journal r := fun ⟨made, member, own⟩ =>
    condition ⟨made, List.mem_append_left _ member, own⟩
  rw [plain_stands_iff, plain_stands_iff, or_iff_right condition, or_iff_right condition',
    List.drop_append_of_le_length before]
  simp [or_imp, forall_and]

/-- **A base is moved only by a judgement.** To judge a plain read from now on only by what comes later is right in
every future exactly if nothing has met it up to now. -/
theorem plain_may_move_iff (before : i ≤ journal.length) :
    (∀ later : List (Made Change Asker), (∀ made ∈ (journal ++ later).drop i, meets made.change r = false) ↔
        ∀ made ∈ later, meets made.change r = false) ↔
      ∀ made ∈ journal.drop i, meets made.change r = false := by
  constructor
  · intro same
    have now := (same []).mpr (by simp)
    simpa using now
  · intro now later
    rw [List.drop_append_of_le_length before]
    simp only [List.mem_append, or_imp, forall_and]
    exact and_iff_right now

/-- **A read that is made again need not be noted**: if the first one stands, so does the second. -/
theorem plain_again {j : ℕ} (earlier : i ≤ j) (stands : (plain asker meets).Stands journal r i ()) :
    (plain asker meets).Stands journal r j () := by
  rw [plain_stands_iff] at stands ⊢
  exact stands.imp_right fun quiet made member => quiet made (List.drop_subset_drop_left journal earlier member)

/-- **A read that an earlier one covers need not be noted either**, as that of one cell is covered by that of all. This
is so as long as the earlier one is a condition: the question has changed nothing that it gives. -/
theorem plain_covered {j : ℕ} {covered : Read} (covers : ∀ c, meets c covered = true → meets c r = true)
    (earlier : i ≤ j) (condition : ¬ (plain asker meets).Free journal r)
    (stands : (plain asker meets).Stands journal r i ()) : (plain asker meets).Stands journal covered j () := by
  rw [plain_stands_iff] at stands ⊢
  refine .inr fun made member => Bool.eq_false_iff.mpr fun met => ?_
  have quiet := stands.resolve_left condition made (List.drop_subset_drop_left journal earlier member)
  exact absurd (covers _ met) (by simp [quiet])

end Reads

/-! ## A judge that moves what it has judged -/

/-- What a judge has noted of a read. -/
inductive Mark (Account : Type x)
  /-- It is no condition: nobody has made it yet, or its question has changed itself what it reads. -/
  | free
  /-- It has fallen. -/
  | fallen
  /-- It stood at this moment, and this was left of its account. -/
  | stood (moment : ℕ) (kept : Account)

/-- **What happens**: the store is changed, a question makes a read, or an answer that rests on some reads wants to
fire. -/
inductive Event (Change : Type u) (Asker : Type v) (Read : Type w) (Account : Type x)
  | changed (made : Made Change Asker)
  | reads (r : Read) (a : Account)
  | fires (rests : List Read)

/-- **A judge** with the journal, what it has noted of each read, and how many changes it has looked at for it. -/
structure Judge (Change : Type u) (Asker : Type v) (Read : Type w) (Account : Type x) where
  journal : List (Made Change Asker)
  mark : Read → Mark Account
  looked : Read → ℕ

namespace Judge

variable [DecidableEq Asker] [DecidableEq Read] (R : Reads Change Asker Read Account) (moves remembers : Bool)

/-- Nothing has happened. -/
def new : Judge Change Asker Read Account := ⟨[], fun _ => .free, fun _ => 0⟩

/-- **An answer asks whether the read stands.** The judge looks at the changes since the moment that it has noted. If
they leave something of the account, the read stands, and a judge that *moves* notes this moment and what is left.
Otherwise it has fallen, which a judge that *remembers* notes. -/
def asks (judge : Judge Change Asker Read Account) (r : Read) : Judge Change Asker Read Account × Bool :=
  match judge.mark r with
  | .free => (judge, true)
  | .fallen => (judge, false)
  | .stood i a =>
    let looked := Function.update judge.looked r (judge.looked r + (judge.journal.length - i))
    match R.through r a (judge.journal.drop i) with
    | some kept =>
      (⟨judge.journal, if moves then Function.update judge.mark r (.stood judge.journal.length kept) else judge.mark,
        looked⟩, true)
    | none =>
      (⟨judge.journal, if remembers then Function.update judge.mark r .fallen else judge.mark, looked⟩, false)

/-- **An answer wants to fire.** The reads that it rests on are judged one after another, until one has fallen. -/
def fires (judge : Judge Change Asker Read Account) : List Read → Judge Change Asker Read Account × Bool
  | [] => (judge, true)
  | r :: rest =>
    match judge.asks R moves remembers r with
    | (next, true) => next.fires rest
    | (next, false) => (next, false)

/-- What the judge does with each event, and its verdict if an answer wants to fire. -/
def step (judge : Judge Change Asker Read Account) :
    Event Change Asker Read Account → Judge Change Asker Read Account × List Bool
  | .changed made =>
    (⟨judge.journal ++ [made], fun r => if R.OwnMeets r made then .free else judge.mark r, judge.looked⟩, [])
  | .reads r a =>
    (⟨judge.journal, Function.update judge.mark r (if R.Free judge.journal r then .free
      else .stood judge.journal.length a), Function.update judge.looked r 0⟩, [])
  | .fires rests => ((judge.fires R moves remembers rests).1, [(judge.fires R moves remembers rests).2])

/-- Many events one after another, with all the verdicts. -/
def run (judge : Judge Change Asker Read Account) :
    List (Event Change Asker Read Account) → Judge Change Asker Read Account × List Bool
  | [] => (judge, [])
  | event :: rest =>
    (((judge.step R moves remembers event).1.run rest).1,
      (judge.step R moves remembers event).2 ++ ((judge.step R moves remembers event).1.run rest).2)

end Judge

/-! ## The rule itself, for all reads -/

/-- **What the rule looks at**: the journal, and for each read the moment at which it was made and what was kept of it
then. -/
structure Record (Change : Type u) (Asker : Type v) (Read : Type w) (Account : Type x) where
  journal : List (Made Change Asker)
  start : Read → Option (ℕ × Account)

namespace Record

variable [DecidableEq Asker] [DecidableEq Read] (R : Reads Change Asker Read Account)

/-- Nothing has happened. -/
def new : Record Change Asker Read Account := ⟨[], fun _ => none⟩

/-- **The rule**, for a read that was made, from the moment on at which it was made. -/
def Stands (record : Record Change Asker Read Account) (r : Read) : Prop :=
  ∀ i a, record.start r = some (i, a) → R.Stands record.journal r i a

instance (record : Record Change Asker Read Account) (r : Read) : Decidable (record.Stands R r) :=
  match found : record.start r with
  | none => isTrue fun i a same => by rw [found] at same; cases same
  | some (i, a) => decidable_of_iff (R.Stands record.journal r i a)
      ⟨fun stands i' a' same => by rw [found] at same; cases same; exact stands, fun all => all i a found⟩

/-- What becomes of the record with each event, and the verdict of the rule if an answer wants to fire: all reads that
it rests on stand. -/
def step (record : Record Change Asker Read Account) :
    Event Change Asker Read Account → Record Change Asker Read Account × List Bool
  | .changed made => (⟨record.journal ++ [made], record.start⟩, [])
  | .reads r a => (⟨record.journal, Function.update record.start r (some (record.journal.length, a))⟩, [])
  | .fires rests => (record, [decide (∀ r ∈ rests, record.Stands R r)])

/-- Many events one after another, with all the verdicts. -/
def run (record : Record Change Asker Read Account) :
    List (Event Change Asker Read Account) → Record Change Asker Read Account × List Bool
  | [] => (record, [])
  | event :: rest =>
    (((record.step R event).1.run rest).1, (record.step R event).2 ++ ((record.step R event).1.run rest).2)

end Record

/-! ## Both give the same verdicts -/

section Agreement

variable (R : Reads Change Asker Read Account) (moves remembers : Bool)

/-- What the judge has noted of a read is right. If it moves what stands and remembers what has fallen, it has looked at
each change since the read was made once at most. -/
def Right (journal : List (Made Change Asker)) (r : Read) (looked : ℕ) : Option (ℕ × Account) → Mark Account → Prop
  | none, .free => looked = 0
  | none, _ => False
  | some (i, _), .free => i ≤ journal.length ∧ R.Free journal r ∧
      (moves = true → remembers = true → looked ≤ journal.length - i)
  | some (i, a), .fallen => i ≤ journal.length ∧ ¬ R.Free journal r ∧ R.through r a (journal.drop i) = none ∧
      (moves = true → remembers = true → looked ≤ journal.length - i)
  | some (i, a), .stood b kept => i ≤ b ∧ b ≤ journal.length ∧ ¬ R.Free journal r ∧
      R.through r a ((journal.take b).drop i) = some kept ∧ (moves = true → remembers = true → looked = b - i)

/-- The judge and the record are at the same point. -/
def Agree (judge : Judge Change Asker Read Account) (record : Record Change Asker Read Account) : Prop :=
  judge.journal = record.journal ∧
    ∀ r, Right R moves remembers judge.journal r (judge.looked r) (record.start r) (judge.mark r)

variable {R moves remembers}

/-- One more change. -/
theorem Right.changed [DecidableEq Asker] {journal : List (Made Change Asker)} {r : Read} {looked : ℕ}
    {start : Option (ℕ × Account)} {mark : Mark Account} (right : Right R moves remembers journal r looked start mark)
    (made : Made Change Asker) :
    Right R moves remembers (journal ++ [made]) r looked start (if R.OwnMeets r made then .free else mark) := by
  have grown : (journal ++ [made]).length = journal.length + 1 := by simp
  have free_iff : R.Free (journal ++ [made]) r ↔ R.Free journal r ∨ R.OwnMeets r made := by
    simp [Reads.Free, or_and_right, exists_or]
  by_cases own : R.OwnMeets r made
  · rw [ite_eq_left own]
    match start, mark, right with
    | none, .free, right => exact right
    | some (i, a), .free, ⟨before, _, cost⟩ =>
      exact ⟨by omega, free_iff.mpr (.inr own), fun yes too => by have := cost yes too; omega⟩
    | some (i, a), .fallen, ⟨before, _, _, cost⟩ =>
      exact ⟨by omega, free_iff.mpr (.inr own), fun yes too => by have := cost yes too; omega⟩
    | some (i, a), .stood b kept, ⟨le, before, _, _, cost⟩ =>
      exact ⟨by omega, free_iff.mpr (.inr own), fun yes too => by have := cost yes too; omega⟩
  · rw [ite_eq_right own]
    match start, mark, right with
    | none, .free, right => exact right
    | some (i, a), .free, ⟨before, free, cost⟩ =>
      exact ⟨by omega, free_iff.mpr (.inl free), fun yes too => by have := cost yes too; omega⟩
    | some (i, a), .fallen, ⟨before, condition, fallen, cost⟩ =>
      refine ⟨by omega, fun free => (free_iff.mp free).elim condition own, ?_,
        fun yes too => by have := cost yes too; omega⟩
      rw [List.drop_append_of_le_length before, R.through_append, fallen]
      rfl
    | some (i, a), .stood b kept, ⟨le, before, condition, left, cost⟩ =>
      refine ⟨le, by omega, fun free => (free_iff.mp free).elim condition own, ?_, cost⟩
      rw [List.take_append_of_le_length before]
      exact left

theorem Agree.changed [DecidableEq Asker] [DecidableEq Read] {judge : Judge Change Asker Read Account}
    {record : Record Change Asker Read Account} (agree : Agree R moves remembers judge record)
    (made : Made Change Asker) :
    Agree R moves remembers (judge.step R moves remembers (.changed made)).1 (record.step R (.changed made)).1 :=
  ⟨congrArg (· ++ [made]) agree.1, fun r => (agree.2 r).changed made⟩

theorem Agree.reads [DecidableEq Asker] [DecidableEq Read] {judge : Judge Change Asker Read Account}
    {record : Record Change Asker Read Account} (agree : Agree R moves remembers judge record) (r : Read)
    (a : Account) :
    Agree R moves remembers (judge.step R moves remembers (.reads r a)).1 (record.step R (.reads r a)).1 := by
  refine ⟨agree.1, fun r' => ?_⟩
  by_cases same : r' = r
  · subst same
    simp only [Judge.step, Record.step, Function.update_self, ← agree.1]
    by_cases free : R.Free judge.journal r'
    · rw [ite_eq_left free]
      exact ⟨Nat.le_refl _, free, fun _ _ => Nat.zero_le _⟩
    · rw [ite_eq_right free]
      exact ⟨Nat.le_refl _, Nat.le_refl _, free, by simp [Reads.through], fun _ _ => by simp⟩
  · simpa [Judge.step, Record.step, Function.update_of_ne same] using agree.2 r'

/-- One read is judged: the verdict is that of the rule, and what is noted then is right again. -/
theorem Agree.asks [DecidableEq Asker] [DecidableEq Read] {judge : Judge Change Asker Read Account}
    {record : Record Change Asker Read Account} (agree : Agree R moves remembers judge record) (r : Read) :
    Agree R moves remembers (judge.asks R moves remembers r).1 record ∧
      ((judge.asks R moves remembers r).2 = true ↔ record.Stands R r) := by
  have right := agree.2 r
  unfold Judge.asks
  cases marked : judge.mark r with
  | free =>
    refine ⟨agree, iff_of_true rfl fun i a start => ?_⟩
    rw [marked, start] at right
    exact .inl (agree.1 ▸ right.2.1)
  | fallen =>
    refine ⟨agree, iff_of_false (by simp) fun stands => ?_⟩
    rw [marked] at right
    cases start : record.start r with
    | none => rw [start] at right; exact right
    | some known =>
      obtain ⟨i, a⟩ := known
      rw [start] at right
      obtain ⟨-, condition, fallen, -⟩ := right
      rcases stands i a start with free | left
      · exact condition (agree.1 ▸ free)
      · rw [← agree.1, fallen] at left
        cases left
  | stood b kept =>
    rw [marked] at right
    cases start : record.start r with
    | none => rw [start] at right; exact right.elim
    | some known =>
      obtain ⟨i, a⟩ := known
      rw [start] at right
      obtain ⟨le, before, condition, left, cost⟩ := right
      have whole : R.through r a (judge.journal.drop i) = R.through r kept (judge.journal.drop b) := by
        have parts : judge.journal.drop i = (judge.journal.take b).drop i ++ judge.journal.drop b := by
          conv_lhs => rw [← List.take_append_drop b judge.journal]
          rw [List.drop_append_of_le_length (by simp; omega)]
        rw [parts, R.through_append, left]
        rfl
      have others : ∀ r' ≠ r, ∀ {looked' : Read → ℕ} {mark' : Read → Mark Account},
          looked' r' = judge.looked r' → mark' r' = judge.mark r' →
          Right R moves remembers judge.journal r' (looked' r') (record.start r') (mark' r') := by
        intro r' _ looked' mark' sameLooked sameMark
        rw [sameLooked, sameMark]
        exact agree.2 r'
      cases now : R.through r kept (judge.journal.drop b) with
      | some kept' =>
        simp only [now]
        refine ⟨⟨agree.1, fun r' => ?_⟩, iff_of_true (by simp) fun i' a' start' => ?_⟩
        · by_cases same : r' = r
          · subst same
            simp only [Function.update_self, start]
            cases moves with
            | true =>
              simp only [ite_true, Function.update_self]
              refine ⟨by omega, Nat.le_refl _, condition, ?_, fun yes too => by have := cost yes too; omega⟩
              rw [List.take_length, whole, now]
            | false =>
              simp only [Bool.false_eq_true, ite_false, marked]
              exact ⟨le, before, condition, left, fun no => by cases no⟩
          · refine others r' same (Function.update_of_ne same _ _) ?_
            cases moves with
            | true => exact Function.update_of_ne same _ _
            | false => rfl
        · rw [start] at start'
          cases start'
          refine .inr ?_
          rw [← agree.1, whole, now]
          rfl
      | none =>
        simp only [now]
        refine ⟨⟨agree.1, fun r' => ?_⟩, iff_of_false (by simp) fun stands => ?_⟩
        · by_cases same : r' = r
          · subst same
            simp only [Function.update_self, start]
            cases remembers with
            | true =>
              simp only [ite_true, Function.update_self]
              exact ⟨by omega, condition, by rw [whole, now], fun yes too => by have := cost yes too; omega⟩
            | false =>
              simp only [Bool.false_eq_true, ite_false, marked]
              exact ⟨le, before, condition, left, fun _ no => by cases no⟩
          · refine others r' same (Function.update_of_ne same _ _) ?_
            cases remembers with
            | true => exact Function.update_of_ne same _ _
            | false => rfl
        · rcases stands i a start with free | left'
          · exact condition (agree.1 ▸ free)
          · rw [← agree.1, whole, now] at left'
            cases left'

/-- An answer wants to fire: the verdict is that of the rule for all reads that it rests on. -/
theorem Agree.fires [DecidableEq Asker] [DecidableEq Read] {record : Record Change Asker Read Account}
    (rests : List Read) {judge : Judge Change Asker Read Account} (agree : Agree R moves remembers judge record) :
    Agree R moves remembers (judge.fires R moves remembers rests).1 record ∧
      (judge.fires R moves remembers rests).2 = decide (∀ r ∈ rests, record.Stands R r) := by
  induction rests generalizing judge with
  | nil => exact ⟨agree, by simp [Judge.fires]⟩
  | cons r rest ih =>
    obtain ⟨next, verdict⟩ := agree.asks r
    unfold Judge.fires
    rcases asked : judge.asks R moves remembers r with ⟨after, _ | _⟩
    · rw [asked] at next verdict
      refine ⟨next, ?_⟩
      have falls : ¬ record.Stands R r := fun stands => by simpa using verdict.mpr stands
      simp [falls]
    · rw [asked] at next verdict
      obtain ⟨next', verdict'⟩ := ih next
      refine ⟨next', verdict'.trans ?_⟩
      simp [verdict.mp rfl]

theorem Agree.step [DecidableEq Asker] [DecidableEq Read] {judge : Judge Change Asker Read Account}
    {record : Record Change Asker Read Account} (agree : Agree R moves remembers judge record)
    (event : Event Change Asker Read Account) :
    Agree R moves remembers (judge.step R moves remembers event).1 (record.step R event).1 ∧
      (judge.step R moves remembers event).2 = (record.step R event).2 := by
  cases event with
  | changed made => exact ⟨agree.changed made, rfl⟩
  | reads r a => exact ⟨agree.reads r a, rfl⟩
  | fires rests => exact ⟨(agree.fires rests).1, congrArg (fun v => [v]) (agree.fires rests).2⟩

theorem Agree.run [DecidableEq Asker] [DecidableEq Read] (events : List (Event Change Asker Read Account))
    {judge : Judge Change Asker Read Account} {record : Record Change Asker Read Account}
    (agree : Agree R moves remembers judge record) :
    Agree R moves remembers (judge.run R moves remembers events).1 (record.run R events).1 ∧
      (judge.run R moves remembers events).2 = (record.run R events).2 := by
  induction events generalizing judge record with
  | nil => exact ⟨agree, rfl⟩
  | cons event rest ih =>
    obtain ⟨next, same⟩ := agree.step event
    obtain ⟨last, all⟩ := ih next
    exact ⟨last, by simp only [Judge.run, Record.run, same, all]⟩

theorem agree_new : Agree R moves remembers (Judge.new : Judge Change Asker Read Account) Record.new :=
  ⟨rfl, fun _ => rfl⟩

variable (R moves remembers) [DecidableEq Asker] [DecidableEq Read]

/-- **Judged in steps, or each time from the read on: the verdicts are the same.** This holds for every sequence of
changes, reads and firings, for reads that several answers share, and whether or not the judge remembers what has
fallen. -/
theorem same_verdicts (events : List (Event Change Asker Read Account)) :
    (Judge.new.run R moves remembers events).2 = (Record.new.run R events).2 :=
  (agree_new.run events).2

/-- **A judge that moves what it has judged looks once at each change**, however many answers rest on the read: if it
remembers too what has fallen, it looks at no more changes for a read than have been made since. -/
theorem looks_once (events : List (Event Change Asker Read Account)) {r : Read} {i : ℕ} {a : Account}
    (made : (Record.new.run R events).1.start r = some (i, a)) :
    (Judge.new.run R true true events).1.looked r ≤ (Record.new.run R events).1.journal.length - i := by
  obtain ⟨⟨same, right⟩, -⟩ := (agree_new (R := R) (moves := true) (remembers := true)).run events
  have here := right r
  rw [made] at here
  rw [← same]
  cases marked : (Judge.new.run R true true events).1.mark r with
  | free => rw [marked] at here; exact here.2.2 rfl rfl
  | fallen => rw [marked] at here; exact here.2.2.2 rfl rfl
  | stood b kept =>
    rw [marked] at here
    obtain ⟨le, before, -, -, cost⟩ := here
    rw [cost rfl rfl]
    omega

/-- **For all reads together** that is at most the number of the reads times that of the changes, whatever the number of
the firings. -/
theorem looks_at_most (events : List (Event Change Asker Read Account)) (all : Finset Read) :
    ∑ r ∈ all, (Judge.new.run R true true events).1.looked r ≤
      all.card * (Record.new.run R events).1.journal.length := by
  refine (Finset.sum_le_card_nsmul _ _ _ fun r _ => ?_).trans_eq (Nat.nsmul_eq_mul _ _)
  cases made : (Record.new.run R events).1.start r with
  | some known => exact (looks_once R events made).trans (Nat.sub_le _ _)
  | none =>
    have here := (agree_new (R := R) (moves := true) (remembers := true)).run events |>.1.2 r
    rw [made] at here
    cases marked : (Judge.new.run R true true events).1.mark r with
    | free => rw [marked] at here; rw [show _ = 0 from here]; exact Nat.zero_le _
    | fallen => rw [marked] at here; exact here.elim
    | stood b kept => rw [marked] at here; exact here.elim

omit [DecidableEq Asker] [DecidableEq Read] in
theorem through_replicate {r : Read} {a : Account} {made : Made Change Asker}
    (same : R.after r a made.change = some a) (n : ℕ) : R.through r a (List.replicate n made) = some a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ', R.through_append, ih]
    simp [Reads.through, same]

/-- `n` times: somebody makes a change, and an answer that rests on the read wants to fire. -/
def rounds (made : Made Change Asker) (r : Read) : ℕ → List (Event Change Asker Read Account)
  | 0 => []
  | n + 1 => .changed made :: .fires [r] :: rounds made r n

/-- **A judge that doesn't move looks at all changes again for each answer.** `n` answers ask, one after each of `n`
changes that leave the read alone. It has looked at `n * (n + 1) / 2` changes in the end. -/
theorem looks_without_moving {r : Read} {a : Account} {made : Made Change Asker} (others : ¬ R.OwnMeets r made)
    (same : R.after r a made.change = some a) (n : ℕ) :
    2 * (Judge.new.run R false remembers (.reads r a :: rounds made r n)).1.looked r = n * (n + 1) := by
  have loop : ∀ (n k : ℕ) (judge : Judge Change Asker Read Account), judge.journal = List.replicate k made →
      judge.mark r = .stood 0 a →
      2 * (judge.run R false remembers (rounds made r n)).1.looked r = 2 * judge.looked r + n * (2 * k + n + 1) := by
    intro n
    induction n with
    | zero => intro k judge _ _; simp [rounds, Judge.run]
    | succ n ih =>
      intro k judge journal mark
      have grown : judge.journal ++ [made] = List.replicate (k + 1) made := by
        rw [journal, List.replicate_succ']
      have left := through_replicate R same (k + 1)
      have asked : ((⟨judge.journal ++ [made], fun r' => if R.OwnMeets r' made then .free else judge.mark r',
          judge.looked⟩ : Judge Change Asker Read Account).fires R false remembers [r]) =
          (⟨List.replicate (k + 1) made, fun r' => if R.OwnMeets r' made then .free else judge.mark r',
            Function.update judge.looked r (judge.looked r + (k + 1))⟩, true) := by
        simp [Judge.fires, Judge.asks, grown, mark, others, left]
      have next := ih (k + 1) _ (congrArg (fun j => j.1.journal) asked)
        ((congrArg (fun j => j.1.mark r) asked).trans (by simp [others, mark]))
      have looked := congrArg (fun j => j.1.looked r) asked
      simp only [Function.update_self] at looked
      simp only [rounds, Judge.run, Judge.step]
      rw [next, looked]
      ring
  have start := loop n 0 ((Judge.new : Judge Change Asker Read Account).step R false remembers (.reads r a)).1
    (by simp [Judge.step, Judge.new]) (by simp [Judge.step, Judge.new, Reads.Free])
  rw [Judge.run, start]
  simp [Judge.step, Judge.new]

/-- After some events and then some others. -/
theorem Record.run_append (first later : List (Event Change Asker Read Account))
    (record : Record Change Asker Read Account) :
    (record.run R (first ++ later)).1 = ((record.run R first).1.run R later).1 := by
  induction first generalizing record with
  | nil => rfl
  | cons event rest ih => exact ih _

/-- A read was made at a moment that has been. -/
theorem read_before (events : List (Event Change Asker Read Account)) {r : Read} {i : ℕ} {a : Account}
    (made : (Record.new.run R events).1.start r = some (i, a)) : i ≤ (Record.new.run R events).1.journal.length := by
  obtain ⟨⟨same, right⟩, -⟩ := (agree_new (R := R) (moves := true) (remembers := true)).run events
  have here := right r
  rw [made] at here
  rw [← same]
  cases marked : (Judge.new.run R true true events).1.mark r with
  | free => rw [marked] at here; exact here.1
  | fallen => rw [marked] at here; exact here.1
  | stood b kept => rw [marked] at here; exact here.1.trans here.2.1

/-- **A read that has fallen has fallen for all answers that rest on it**, now and later, as long as its question
doesn't read it anew and makes no change itself that meets it. -/
theorem refused_for_all (first later : List (Event Change Asker Read Account)) {r : Read}
    (fallen : ¬ (Record.new.run R first).1.Stands R r) (once : ∀ a, .reads r a ∉ later)
    (others : ∀ made, .changed made ∈ later → ¬ R.OwnMeets r made) :
    ¬ (Record.new.run R (first ++ later)).1.Stands R r := by
  have before : ∀ i a, (Record.new.run R first).1.start r = some (i, a) →
      i ≤ (Record.new.run R first).1.journal.length := fun i a made => read_before R first made
  rw [Record.run_append]
  generalize (Record.new.run R first).1 = record at fallen before
  induction later generalizing record with
  | nil => exact fallen
  | cons event rest ih =>
    refine ih (fun a member => once a (.tail _ member)) (fun made member => others made (.tail _ member)) _ ?_ ?_
    · cases event with
      | changed made =>
        intro stands
        simp only [Record.Stands, not_forall] at fallen
        obtain ⟨i, a, start, falls⟩ := fallen
        exact R.fallen_stays (before i a start) falls
          (fun m member => List.mem_singleton.mp member ▸ others made (.head _)) (stands i a start)
      | reads r' a =>
        have different : r ≠ r' := fun same => once a (same ▸ .head _)
        intro stands
        refine fallen fun i a' start => ?_
        exact stands i a' (by simpa [Record.step, Function.update_of_ne different] using start)
      | fires rests => exact fallen
    · cases event with
      | changed made =>
        intro i a start
        have := before i a start
        simp only [Record.step, List.length_append]
        omega
      | reads r' a =>
        have different : r ≠ r' := fun same => once a (same ▸ .head _)
        intro i a' start
        exact before i a' (by simpa [Record.step, Function.update_of_ne different] using start)
      | fires rests => exact before

end Agreement

/-! ## Controls -/

namespace Controls

/-- **A store of cells.** A change writes into a cell and a read reads one. A read has two numbers, that of the question
that made it and that of the cell. -/
abbrev cells : Reads ℕ ℕ (ℕ × ℕ) Unit :=
  .plain Prod.fst fun cell r => cell == r.2

/-- The question 1 has read the cell 7. -/
abbrev seven : ℕ × ℕ := (1, 7)

/-- The question 1 writes into a cell. -/
abbrev itself (cell : ℕ) : Event ℕ ℕ (ℕ × ℕ) Unit := .changed ⟨cell, some 1⟩

/-- Somebody else writes into a cell. -/
abbrev other (cell : ℕ) : Event ℕ ℕ (ℕ × ℕ) Unit := .changed ⟨cell, none⟩

/-- A change of another cell leaves the read alone, a change of its cell ends it for all answers that rest on it. -/
theorem met_or_not : (Judge.new.run cells true true
    [.reads seven (), other 8, .fires [seven], other 7, .fires [seven], other 8, .fires [seven]]).2 =
      [true, false, false] := by
  decide

/-- What the question changed itself is no condition, whether it wrote before it read or after it, and whatever others
do there. -/
theorem its_own : (Judge.new.run cells true true [.reads seven (), itself 7, other 7, .fires [seven]]).2 = [true] ∧
    (Judge.new.run cells true true [itself 7, .reads seven (), other 7, .fires [seven]]).2 = [true] := by
  decide

/-- A change that another question makes counts like any other. -/
theorem of_another_question :
    (Judge.new.run cells true true [.reads seven (), .changed ⟨7, some 2⟩, .fires [seven]]).2 = [false] := by
  decide

/-- **Moved without a judgement.** Somebody has written into the cell. From the read on it doesn't stand, and from the
moment after the change on it would. -/
theorem moved_unjudged : ¬ cells.Stands [⟨7, none⟩] seven 0 () ∧ cells.Stands [⟨7, none⟩] seven 1 () := by
  decide

/-- **If its question may change it**, what has fallen can stand again: the change ends the condition. -/
theorem no_condition_any_more : (Judge.new.run cells true true
    [.reads seven (), other 7, .fires [seven], itself 7, .fires [seven]]).2 = [false, true] := by
  decide

/-- **In steps, the question's own changes must be left out**: with one that meets the read it stands, though a change
in between meets it. -/
theorem own_changes_left_out : cells.Stands ([] ++ [⟨7, some 1⟩]) seven 0 () ∧
    ¬ ∀ made ∈ ([⟨7, some 1⟩] : List (Made ℕ ℕ)), (made.change == seven.2) = false := by
  decide

/-- **In steps, the read must have been made**: with a moment that is yet to come a change is overlooked. -/
theorem made_before : cells.Stands ([] ++ [⟨7, none⟩]) seven 1 () ∧
    ¬ ∀ made ∈ ([⟨7, none⟩] : List (Made ℕ ℕ)), (made.change == seven.2) = false := by
  decide

/-- The cells again, and a read is of one cell or of all. -/
abbrev someOrAll : Reads ℕ ℕ (ℕ × Option ℕ) Unit :=
  .plain Prod.fst fun cell r => r.2.all (· == cell)

/-- **Covered by a read that is no condition any more.** The question 1 has read all cells, and the cell 7 in
particular. It writes into the cell 8 itself, and somebody else into the cell 7. The read of all is no condition, and
that of the cell 7 has fallen: it had to be noted. -/
theorem covered_no_longer : (Judge.new.run someOrAll true true [.reads (1, none) (), .reads (1, some 7) (),
      .changed ⟨8, some 1⟩, .changed ⟨7, none⟩, .fires [(1, none)], .fires [(1, some 7)]]).2 = [true, false] := by
  decide

/-- **If a change that doesn't meet a read could end it**, the changes that meet it wouldn't be enough to look at. -/
theorem only_met_needs_quiet : let R : Reads Unit Unit Unit Unit := ⟨id, fun _ _ => false, fun _ _ _ => none⟩
    R.through () () [⟨(), none⟩] = none ∧
      R.through () () ([⟨(), none⟩].filter fun made => R.meets made.change ()) = some () := by
  decide

/-- **Five answers, one after each of five changes**: five looks for a judge that moves, and fifteen for one that
doesn't. -/
theorem five_answers :
    (Judge.new.run cells true true (.reads seven () :: rounds ⟨8, none⟩ seven 5)).1.looked seven = 5 ∧
      (Judge.new.run cells false true (.reads seven () :: rounds ⟨8, none⟩ seven 5)).1.looked seven = 15 := by
  decide

/-- **Four answers that are refused**: a judge that remembers has looked at the three changes once, and one that doesn't
four times. -/
theorem refused_again : let events := [.reads seven (), other 7, other 8, other 8, .fires [seven], .fires [seven],
      .fires [seven], .fires [seven]]
    (Judge.new.run cells true true events).1.looked seven = 3 ∧
      (Judge.new.run cells true false events).1.looked seven = 12 := by
  decide

end Controls

#print axioms Reads.stands_append_iff
#print axioms Reads.may_move_iff
#print axioms Reads.fallen_stays
#print axioms Reads.through_met
#print axioms Reads.plain_stands_iff
#print axioms Reads.plain_append_iff
#print axioms Reads.plain_may_move_iff
#print axioms Reads.plain_again
#print axioms Reads.plain_covered
#print axioms same_verdicts
#print axioms looks_once
#print axioms looks_at_most
#print axioms looks_without_moving
#print axioms read_before
#print axioms refused_for_all
#print axioms Controls.met_or_not
#print axioms Controls.its_own
#print axioms Controls.of_another_question
#print axioms Controls.moved_unjudged
#print axioms Controls.no_condition_any_more
#print axioms Controls.own_changes_left_out
#print axioms Controls.made_before
#print axioms Controls.covered_no_longer
#print axioms Controls.only_met_needs_quiet
#print axioms Controls.five_answers
#print axioms Controls.refused_again

end Mettapedia.GSLT.Coordination.StandingAnswers
