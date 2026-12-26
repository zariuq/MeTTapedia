module

public import Mettapedia.GSLT.Coordination.StandingAnswers.JudgedInSteps
public import Mettapedia.GSLT.Coordination.StandingAnswers.OneMoment
public import Mathlib.Algebra.Order.Group.Multiset
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Several firings from one question

A question can have several answers, and they fire the rule one after another. Each firing changes the store, so what
was judged for one answer can be wrong for the next. These are the laws on what must be judged again.

## What the next answer has to judge

* **What a firing changes is nobody's own** (`fired_ends_no_condition`): the rule has made the change, and no question.
  It counts like a change by anybody else.
* **Only that, and what others have changed since** (`next_firing`): the rest was judged for the answer before.
* **If each firing changes what the question has read, one answer fires** (`one_fires`): of two answers to "is there no
  mark?", when each firing makes the mark, the second doesn't fire (`Controls.one_mark`). If what a firing changes
  counted as the question's own, both would fire, the second one with the mark there (`Controls.if_it_were_its_own`).

Each firing has its own moment in this way. For a question that only looked, `looked_only` and `asked_again` hold at
each of them, with what the firings before have changed among the changes of the others.

## Answers that are rows

A question that lists the rows of a space would have one firing in all, if each took the row that it was given: the list
is no longer the same (`Controls.two_rows`). But such an answer rests on its row alone, and on how many equal ones came
before it. That is its *rank*, and it goes down when an equal one goes (`rows`).

* **The row is there** (`row_is_there`): when an answer stands, there is a copy for it, and one for each that is still
  before it.
* **As many answers stand as copies are left** (`as_many_as_left`), and never more than copies are there
  (`never_more_than_there`).
* **All are served in one visit** (`all_fire`), if they fire in their order and nobody else interferes. An answer that
  fires before an equal one that came earlier makes that one fall (`Controls.out_of_order`).
* **The rank moves with the moment**: whoever judges in steps and keeps the old rank lets an answer fire without a row
  (`Controls.rank_left_behind`). `Reads.may_move_iff` says it for any account.

When an equal row comes, the answers with this row can stand or fall (`mayCome`). All of the above holds in both cases,
so to let them fall is safe, and more than is needed (`Controls.another_comes`).

## Asked again

A question that only looked can be asked again for each of its answers. It is enough that this answer is still among the
others now (`still_an_answer`), and for equal ones, that no more of them are gone than came before it (`StillThere`):
then as many fire as there are (`as_many_as_there`). To want the whole bag of answers to be the same is stricter
(`StillThere.of_same`): where each firing takes away what has given its answer, one answer fires in all
(`Controls.first_job_done`). That is safe, and it has fewer firings in one visit.

These are laws of a model with one journal. Which rows are equal and which patterns meet them is given.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.StandingAnswers

universe u v w x

/-! ## What the next firing has to judge -/

section Next

variable {Change : Type u} {Asker : Type v} {Read : Type w} {Account : Type x}

/-- What a firing changes. No question has made these changes. -/
def fired (changes : List Change) : List (Made Change Asker) :=
  changes.map fun c => ⟨c, none⟩

/-- What a firing changes is nobody's own: it ends no condition. -/
theorem fired_ends_no_condition (R : Reads Change Asker Read Account) {journal : List (Made Change Asker)} {r : Read}
    (changes : List Change) : R.Free (journal ++ fired changes) r ↔ R.Free journal r := by
  refine ⟨fun ⟨made, member, own⟩ => ?_, fun ⟨made, member, own⟩ => ⟨made, List.mem_append_left _ member, own⟩⟩
  rcases List.mem_append.mp member with member | member
  · exact ⟨made, member, own⟩
  · obtain ⟨c, _, rfl⟩ := List.mem_map.mp member
    exact absurd own.1 (by simp)

/-- **What the next firing has to judge**: an answer has fired when the read stood, with `kept` left of its account. For
the next answer that rests on the same read, only what that firing has changed is judged, and what others have changed
since. -/
theorem next_firing (R : Reads Change Asker Read Account) {journal later : List (Made Change Asker)} {r : Read} {i : ℕ}
    {a kept : Account} (changes : List Change) (before : i ≤ journal.length)
    (condition : ¬ R.Free (journal ++ (fired changes ++ later)) r)
    (stood : R.through r a (journal.drop i) = some kept) :
    R.Stands (journal ++ (fired changes ++ later)) r i a ↔
      ∃ left, R.through r kept (fired changes) = some left ∧ (R.through r left later).isSome = true := by
  rw [R.stands_append_iff before condition]
  constructor
  · rintro ⟨kept', same, stands⟩
    obtain rfl : kept = kept' := Option.some.inj (stood.symm.trans same)
    rw [R.through_append] at stands
    cases left : R.through r kept (fired changes) with
    | none => rw [left] at stands; exact absurd stands (by simp)
    | some now => rw [left] at stands; exact ⟨now, rfl, stands⟩
  · rintro ⟨left, by_firing, stands⟩
    exact ⟨kept, stood, by rw [R.through_append, by_firing]; exact stands⟩

/-- **If each firing changes what the question has read, one answer fires.** An answer has fired and has changed what a
plain read gives. From then on nobody who rests on that read fires, unless its question reads it anew or changes it
itself. -/
theorem one_fires [DecidableEq Asker] [DecidableEq Read] {asker : Read → Asker} {meets : Change → Read → Bool}
    (first later : List (Event Change Asker Read Unit)) {r : Read} {i : ℕ} {c : Change}
    (made : (Record.new.run (.plain asker meets) first).1.start r = some (i, ()))
    (condition : ¬ (Reads.plain asker meets).Free (Record.new.run (.plain asker meets) first).1.journal r)
    (changes : meets c r = true) (once : ∀ a, .reads r a ∉ later)
    (others : ∀ made, .changed made ∈ later → ¬ (Reads.plain asker meets).OwnMeets r made) :
    ¬ (Record.new.run (.plain asker meets) (first ++ .changed ⟨c, none⟩ :: later)).1.Stands (.plain asker meets) r := by
  rw [show first ++ .changed ⟨c, none⟩ :: later = (first ++ [.changed ⟨c, none⟩]) ++ later by simp]
  refine refused_for_all (R := .plain asker meets) _ later (fun stands => ?_) once others
  rw [Record.run_append] at stands
  have here := stands i () made
  have grown : ((Record.new.run (.plain asker meets) first).1.run (.plain asker meets) [.changed ⟨c, none⟩]).1.journal =
      (Record.new.run (.plain asker meets) first).1.journal ++ [⟨c, none⟩] := rfl
  rw [grown, Reads.plain_append_iff (read_before _ first made)] at here
  · exact absurd (here.2 ⟨c, none⟩ (.head _)) (by simp [changes])
  · exact fun free => condition ((fired_ends_no_condition _ [c]).mp free)

end Next

/-! ## Answers that are rows -/

section Rows

variable {Row : Type u}

/-- One copy of a row comes to the store, or goes from it. -/
inductive Copy (Row : Type u)
  | came (row : Row)
  | gone (row : Row)
  deriving DecidableEq

/-- Which row it is. -/
def Copy.row : Copy Row → Row
  | .came row => row
  | .gone row => row

variable [DecidableEq Row]

/-- The rows in the store afterwards. -/
def Copy.on : Multiset Row → Copy Row → Multiset Row
  | rows, .came row => row ::ₘ rows
  | rows, .gone row => rows.erase row

/-- **Answers that are rows.** The answer `(row, n)` of a question is a row, and `n` equal ones came before it. What is
kept of it is its rank: how many equal ones are before it now. When one goes, it moves up, unless it is the first one
itself. When an equal one comes, the answer falls or not, as `mayCome` says. -/
def rows (mayCome : Bool) : Reads (Copy Row) Unit (Row × ℕ) ℕ where
  asker _ := ()
  meets change answer := decide (change.row = answer.1)
  after answer rank
    | .came row => if row = answer.1 ∧ mayCome = false then none else some rank
    | .gone row => if row = answer.1 then (if rank = 0 then none else some (rank - 1)) else some rank

variable {mayCome : Bool} {row : Row} {n k left : ℕ} {changes : List (Made (Copy Row) Unit)} {store : Multiset Row}

/-- How many copies of the row have gone. -/
def gone (row : Row) (changes : List (Made (Copy Row) Unit)) : ℕ :=
  changes.countP fun made => made.change = .gone row

/-- The rows that are there after all these changes. -/
def rowsAfter (changes : List (Made (Copy Row) Unit)) (store : Multiset Row) : Multiset Row :=
  (changes.map Made.change).foldl Copy.on store

theorem after_came (other : Row) :
    (rows mayCome).after (row, n) k (.came other) = if other = row ∧ mayCome = false then none else some k := rfl

theorem after_gone (other : Row) : (rows mayCome).after (row, n) k (.gone other) =
    if other = row then (if k = 0 then none else some (k - 1)) else some k := rfl

theorem rows_through_cons (made : Made (Copy Row) Unit) : (rows mayCome).through (row, n) k (made :: changes) =
    ((rows mayCome).after (row, n) k made.change).bind fun kept => (rows mayCome).through (row, n) kept changes := rfl

/-- **What is left of the rank**: nothing, if more have gone than were before it, or one has come that may not.
Otherwise as many are before it as haven't gone. -/
theorem rows_through : (rows mayCome).through (row, n) k changes =
    if (mayCome = false ∧ ∃ made ∈ changes, made.change = .came row) ∨ k < gone row changes then none
    else some (k - gone row changes) := by
  induction changes generalizing k with
  | nil => simp [Reads.through, gone]
  | cons made rest ih =>
    obtain ⟨change, maker⟩ := made
    rw [rows_through_cons]
    cases change with
    | came other =>
      have : gone row (⟨.came other, maker⟩ :: rest) = gone row rest := by simp [gone]
      rw [after_came, this]
      by_cases falls : other = row ∧ mayCome = false
      · simp [falls]
      · rw [ite_eq_right falls, Option.bind_some, ih]
        have : (mayCome = false ∧ ∃ made ∈ (⟨.came other, maker⟩ :: rest : List (Made (Copy Row) Unit)),
            made.change = .came row) ↔ (mayCome = false ∧ ∃ made ∈ rest, made.change = .came row) := by
          refine and_congr_right fun strict => ?_
          simp [show other ≠ row from fun same => falls ⟨same, strict⟩]
        simp only [this]
    | gone other =>
      rw [after_gone]
      by_cases same : other = row
      · have : gone row (⟨.gone other, maker⟩ :: rest) = gone row rest + 1 := by simp [gone, same]
        rw [ite_eq_left same, this]
        cases k with
        | zero => simp
        | succ k => simp [ih]
      · have : gone row (⟨.gone other, maker⟩ :: rest) = gone row rest := by simp [gone, same]
        rw [ite_eq_right same, Option.bind_some, ih, this]
        simp

/-- **The row is there.** If the answer still stands, there is a copy of its row for it, and one for each of those that
are before it. That is so, too, if equal rows may come. -/
theorem row_is_there (first : k < store.count row) (stands : (rows mayCome).through (row, n) k changes = some left) :
    left < (rowsAfter changes store).count row := by
  induction changes generalizing k store with
  | nil =>
    obtain rfl : k = left := Option.some.inj stands
    exact first
  | cons made rest ih =>
    obtain ⟨change, maker⟩ := made
    rw [rows_through_cons] at stands
    change left < (rowsAfter rest (Copy.on store change)).count row
    cases change with
    | came other =>
      rw [after_came] at stands
      by_cases falls : other = row ∧ mayCome = false
      · simp [falls] at stands
      · rw [ite_eq_right falls, Option.bind_some] at stands
        exact ih (first.trans_le (Multiset.count_le_count_cons row other store)) stands
    | gone other =>
      rw [after_gone] at stands
      by_cases same : other = row
      · rw [ite_eq_left same] at stands
        subst same
        cases k with
        | zero => simp at stands
        | succ k =>
          rw [ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel, Option.bind_some] at stands
          exact ih (by simp only [Copy.on, Multiset.count_erase_self]; omega) stands
      · rw [ite_eq_right same, Option.bind_some] at stands
        exact ih (by simpa [Copy.on, Multiset.count_erase_of_ne (Ne.symm same)] using first) stands

/-- How many copies are left, if none has come. -/
theorem count_left (none_came : ¬ ∃ made ∈ changes, made.change = .came row) :
    (rowsAfter changes store).count row = store.count row - gone row changes := by
  induction changes generalizing store with
  | nil => simp [gone, rowsAfter]
  | cons made rest ih =>
    obtain ⟨change, maker⟩ := made
    have later : ¬ ∃ made ∈ rest, made.change = .came row := fun ⟨made, member, same⟩ =>
      none_came ⟨made, .tail _ member, same⟩
    change (rowsAfter rest (Copy.on store change)).count row = _
    rw [ih later]
    cases change with
    | came other =>
      have different : other ≠ row := fun same => none_came ⟨_, .head _, congrArg Copy.came same⟩
      have : gone row (⟨.came other, maker⟩ :: rest) = gone row rest := by simp [gone]
      simp [Copy.on, Multiset.count_cons_of_ne different.symm, this]
    | gone other =>
      by_cases same : other = row
      · subst same
        have : gone other (⟨.gone other, maker⟩ :: rest) = gone other rest + 1 := by simp [gone]
        simp only [Copy.on, Multiset.count_erase_self, this]
        omega
      · have : gone row (⟨.gone other, maker⟩ :: rest) = gone row rest := by simp [gone, same]
        simp [Copy.on, Multiset.count_erase_of_ne (Ne.symm same), this]

/-- The answers with this row that still stand, by their rank when the question was asked. -/
def standing (mayCome : Bool) (row : Row) (changes : List (Made (Copy Row) Unit)) (store : Multiset Row) : Finset ℕ :=
  (Finset.range (store.count row)).filter fun k => ((rows mayCome).through (row, k) k changes).isSome = true

/-- Those stand before which at least as many were as have gone. -/
theorem standing_eq (fine : ¬ (mayCome = false ∧ ∃ made ∈ changes, made.change = .came row)) :
    standing mayCome row changes store = Finset.Ico (gone row changes) (store.count row) := by
  ext k
  simp only [standing, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, rows_through, fine, false_or]
  by_cases below : k < gone row changes
  · simp [below]
  · simp [below]
    omega

/-- **As many answers stand as copies are left**, if none has come. -/
theorem as_many_as_left (none_came : ¬ ∃ made ∈ changes, made.change = .came row) :
    (standing mayCome row changes store).card = (rowsAfter changes store).count row := by
  rw [standing_eq fun came => none_came came.2, Nat.card_Ico, count_left none_came]

/-- **Never more than the copies that are there**, whatever others have done. -/
theorem never_more_than_there :
    (standing mayCome row changes store).card ≤ (rowsAfter changes store).count row := by
  by_cases falls : mayCome = false ∧ ∃ made ∈ changes, made.change = .came row
  · have : standing mayCome row changes store = ∅ := by
      ext k
      simp [standing, rows_through, falls]
    simp [this]
  · rw [standing_eq falls, Nat.card_Ico]
    by_cases some_stand : gone row changes < store.count row
    · have last : (rows mayCome).through (row, 0) (store.count row - 1) changes =
          some (store.count row - 1 - gone row changes) := by
        rw [rows_through, ite_eq_right]
        rintro (impossible | below)
        · exact falls impossible
        · omega
      have := row_is_there (store := store) (by omega) last
      omega
    · omega

/-- **All equal rows are served in one visit**: the next answer stands when those before it have fired and each has
taken its row, if nobody else interferes. -/
theorem all_fire (row : Row) (k : ℕ) :
    (rows mayCome).Stands (fired (List.replicate k (Copy.gone row))) (row, k) 0 k := by
  refine .inr ?_
  have none_came : ¬ ∃ made ∈ fired (Asker := Unit) (List.replicate k (Copy.gone row)), made.change = .came row := by
    simp [fired]
  have taken : gone row (fired (List.replicate k (Copy.gone row))) = k := by
    simp [gone, fired, List.countP_replicate]
  rw [List.drop_zero, rows_through, taken]
  simp [none_came]

end Rows

/-! ## Asked again -/

section AskedAgain

variable {State : Type u} {Read : Type v} {Change : Type w} {Value : Type x} {A : Type u}

/-- **It is enough that this answer is still there.** A question that has only looked is asked again when one of its
answers is to fire, and has it still. Then one moment explains this firing: in one piece, after all that others have
changed, the question has this answer among its own. -/
theorem still_an_answer {S : Store State Read Change Value} {q : Question Read Change Value (Multiset A)} {s t : State}
    {h : List (Did Read Change Value)} {all : Multiset A} (went : Went S q s h all t) (looked : ∀ c, .changed c ∉ h)
    {a : A} (still : a ∈ (q.run S t).1) : a ∈ (q.run S (S.all (others h) s)).1 :=
  went.no_trace looked ▸ still

variable [DecidableEq A]

/-- **Of equal answers, no more are gone than came before this one.** The question had the answers `all`, and has the
answers `now`. The answer `a` is meant that had `rank` equal ones before it. -/
def StillThere (all now : Multiset A) (a : A) (rank : ℕ) : Prop :=
  all.count a ≤ now.count a + rank

instance (all now : Multiset A) (a : A) (rank : ℕ) : Decidable (StillThere all now a rank) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- With the same answers as before, all are still there. -/
theorem StillThere.of_same (all : Multiset A) (a : A) (rank : ℕ) : StillThere all all a rank :=
  Nat.le_add_right _ _

/-- An answer that is still there is one of those that the question has now. -/
theorem StillThere.mem {all now : Multiset A} {a : A} {rank : ℕ} (first : rank < all.count a)
    (still : StillThere all now a rank) : a ∈ now := by
  refine Multiset.count_pos.mp ?_
  unfold StillThere at still
  omega

/-- **As many of equal answers are still there as the question has now**, and not more than it had. -/
theorem as_many_as_there (all now : Multiset A) (a : A) :
    ((Finset.range (all.count a)).filter (StillThere all now a)).card = min (all.count a) (now.count a) := by
  have same : (Finset.range (all.count a)).filter (StillThere all now a) =
      Finset.Ico (all.count a - now.count a) (all.count a) := by
    ext rank
    simp only [StillThere, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [same, Nat.card_Ico]
  omega

end AskedAgain

/-! ## Controls -/

namespace Controls

/-- **Each firing makes a mark.** The question 1 has asked whether there is one, and has two answers. What the first
firing changes counts, and the second answer doesn't fire. -/
theorem one_mark :
    (Judge.new.run cells true true [.reads seven (), .fires [seven], other 7, .fires [seven]]).2 = [true, false] := by
  decide

/-- If it counted as the question's own, both would fire. -/
theorem if_it_were_its_own :
    (Judge.new.run cells true true [.reads seven (), .fires [seven], itself 7, .fires [seven]]).2 = [true, true] := by
  decide

/-- A question that has read all rows at once. -/
abbrev whole : Reads (Copy ℕ) Unit Unit Unit :=
  .plain (fun _ => ()) fun _ _ => true

/-- **Two rows, and each firing takes its own.** Both answers fire if each rests on its row, and one if they rest on the
whole list. -/
theorem two_rows :
    (Judge.new.run (rows false) true true [.reads (1, 0) 0, .reads (2, 0) 0, .fires [(1, 0)], .changed ⟨.gone 1, none⟩,
        .fires [(2, 0)]]).2 = [true, true] ∧
      (Judge.new.run whole true true [.reads () (), .fires [()], .changed ⟨.gone 1, none⟩, .fires [()]]).2 =
        [true, false] := by
  decide

/-- **Three equal rows** are all served, and there is no fourth answer to a row that isn't there. -/
theorem three_equal_rows : (Judge.new.run (rows false) true true [.reads (7, 0) 0, .reads (7, 1) 1, .reads (7, 2) 2,
      .fires [(7, 0)], .changed ⟨.gone 7, none⟩, .fires [(7, 1)], .changed ⟨.gone 7, none⟩, .fires [(7, 2)],
      .changed ⟨.gone 7, none⟩, .fires [(7, 2)]]).2 = [true, true, true, false] := by
  decide

/-- **Out of order.** The second of two equal rows is taken for the first one, which was before it. The other answer
falls, though a copy is left. -/
theorem out_of_order : (Judge.new.run (rows true) true true [.reads (7, 0) 0, .reads (7, 1) 1, .fires [(7, 1)],
      .changed ⟨.gone 7, none⟩, .fires [(7, 0)]]).2 = [true, false] := by
  decide

/-- **An equal row comes.** The answer falls or not, as one likes: its row is there in both cases. -/
theorem another_comes (mayCome : Bool) : (Judge.new.run (rows mayCome) true true [.reads (7, 0) 0,
      .changed ⟨.came 7, none⟩, .fires [(7, 0)]]).2 = [mayCome] ∧ Copy.on {7} (.came 7) = {7, 7} := by
  cases mayCome <;> decide

/-- **Gone and come again**: that is another copy, and the answer falls in both cases. -/
theorem another_copy (mayCome : Bool) : (Judge.new.run (rows mayCome) true true [.reads (7, 0) 0,
      .changed ⟨.gone 7, none⟩, .changed ⟨.came 7, none⟩, .fires [(7, 0)]]).2 = [false] := by
  cases mayCome <;> decide

/-- **The rank left behind.** There are three equal rows, and others take them one by one. From the read on, the third
answer has fallen in the end. A judge that goes on from the moment before the last change must take the rank that was
left then, and gets the same. With the old rank it lets the answer fire, though no row is there. -/
theorem rank_left_behind : let changes := fired [Copy.gone 7, .gone 7, .gone 7]
    ¬ (rows false).Stands changes (7, 2) 0 2 ∧ (rows false).through (7, 2) 2 (changes.take 2) = some 0 ∧
      ¬ (rows false).Stands changes (7, 2) 2 0 ∧ (rows false).Stands changes (7, 2) 2 2 ∧
      rowsAfter changes {7, 7, 7} = 0 := by
  decide

/-- **The first job is done** and taken away with what has given it. Asked again, the question has two answers for
three. They were both among the first ones, and are still there. The whole bag isn't the same. -/
theorem first_job_done : let all : Multiset ℕ := {1, 2, 3}
    let now : Multiset ℕ := {2, 3}
    StillThere all now 2 0 ∧ StillThere all now 3 0 ∧ ¬ StillThere all now 1 0 ∧ all ≠ now := by
  decide

end Controls

#print axioms fired_ends_no_condition
#print axioms next_firing
#print axioms one_fires
#print axioms rows_through
#print axioms row_is_there
#print axioms count_left
#print axioms as_many_as_left
#print axioms never_more_than_there
#print axioms all_fire
#print axioms still_an_answer
#print axioms StillThere.mem
#print axioms as_many_as_there
#print axioms Controls.one_mark
#print axioms Controls.if_it_were_its_own
#print axioms Controls.two_rows
#print axioms Controls.three_equal_rows
#print axioms Controls.out_of_order
#print axioms Controls.another_comes
#print axioms Controls.another_copy
#print axioms Controls.rank_left_behind
#print axioms Controls.first_job_done

end Mettapedia.GSLT.Coordination.StandingAnswers
