module

public import Mettapedia.GSLT.Coordination.StandingAnswers.JudgedInSteps
public import Mettapedia.Machines.ReadOnlyQuery
public import Mathlib.Algebra.Order.Group.Multiset
public import Mathlib.Data.Multiset.Filter

/-!
# What the answers of a question are worth when a rule fires, and when one moment explains them

A question is a piece of program in the condition of a rule. It reads the store, changes it, and gives answers, and what
it does next can depend on what it has read. While it is asked, and until an answer of it fires, others may change the
store: another question of the same condition, asked for each answer as it comes, whoever receives an earlier answer, or
another thread.

The rule that is studied here lets the answers fire if all that the question has read is still so, except what it has
changed itself (`Admits`, read by read `stands_iff`). `JudgedInSteps` has the way to judge it.

## What is guaranteed at a firing

* **All that the question has read and hasn't changed itself is as it was** (`as_it_was`).
* **And nothing more**: if it has changed itself all that it has read, its answers fire whatever others have done
  (`admitted_whatever_others_do`).
* **Nobody is refused without a reason**: if no other has changed anything, the answers fire (`admitted_alone`).

## A question that only looked

It leaves no trace (`Went.no_trace`). Judged by its reads, it is as if it had been asked at the firing (`looked_only`).
It can as well be asked again at the firing: if the answers are the same, it is as if it had been asked only then
(`asked_again`). That lets more answers fire (`Controls.same_answer`), and it is the way where it isn't noted what was
read, as with the program itself.

## A question that did something

It has happened, and isn't asked again: a ticket drawn twice is another ticket (`Controls.drawn_twice`). What it has
changed itself must be left out: a function that keeps its result would be refused for ever, by its own change
(`Controls.kept_result`).

**One moment explains it** (`OneMoment`), if the question in one piece at some place between the changes of the others
gives the same answers and leaves the same store. The rule alone doesn't promise that. This does:

* `one_moment`: choose a moment. The question's steps before it aren't disturbed by what others do between them and the
  moment (`Undisturbed`: a read before a change of the question is held against the store without that change, one after
  it against the store with it). Its steps after it notice nothing of what others have done between the moment and them
  (`Unnoticed`).
* `nobody_in_between`: nobody has changed anything between the first and the last step of the question. Then others may
  change what it has changed before its answers fire, as the next ticket may be drawn before this one is used
  (`Controls.next_ticket`).
* `firing_is_the_moment`: the rule, and two conditions on the others for what the question changes itself. From a read
  on they leave alone what it both reads and changes (`LeaveItsReads`), and after a change of the question they change
  nothing that can't be exchanged with it (`LeaveItsChanges`). Then it is as if it had been asked at the firing.

## The limit of the rule

Within one visit, another question can change what this one has read before this one overwrites it. The rule lets the
answers fire, and no moment explains them:

* `Controls.lost_update`: the change of the other is lost.
* `Controls.two_numbers`: the question has seen two numbers in the same cell.
* `Controls.seen_half_done`: the other has seen a question half done.

The first shows that `firing_is_the_moment` needs its condition on the reads, the last one that on the changes, and
`Controls.refused` the rule itself. A question that changes what it reads is explained by one moment if it is left alone
while it is asked. Within one condition that means that no later question changes the same things.

## Literature

`one_moment` is the reduction of R. J. Lipton, *Reduction: A Method of Proving Properties of Parallel Programs*,
Communications of the ACM 18(12), 1975, for one question, read as L. Lamport and F. B. Schneider state it in *Pretending
Atomicity*, 1989, section 2: steps that move right, one step, and steps that move left. The three limits are the lost
update, the non-repeatable read and the dirty read of H. Berenson, P. Bernstein, J. Gray, J. Melton, E. O'Neil and
P. O'Neil, *A Critique of ANSI SQL Isolation Levels*, SIGMOD 1995, sections 3 and 4.1.

A question that changes nothing is a program of `Machines.ReadOnlyQuery` (`Question.run_looking`), and
`GSLT.Contracts.ReadWindowCuts` finds one moment for several of its reads from the time in which each of them holds.

This is a law of a model: which changes meet a read is given (`Store.meets`), and must be right (`Store.apart`). It can
be coarse: a number that is 5, then 9, then 5 again has been changed (`Controls.there_and_back`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.StandingAnswers

universe u v w x y

variable {State : Type u} {Read : Type v} {Change : Type w} {Value : Type x} {Answer : Type y}

/-! ## A store, and a question that is asked there -/

/-- **A store** that can be read and changed, and a test that tells which changes can alter what a read gives. -/
structure Store (State : Type u) (Read : Type v) (Change : Type w) (Value : Type x) where
  /-- What a read gives. -/
  look : Read → State → Value
  /-- What a change makes of the store. -/
  does : Change → State → State
  /-- The change can alter what the read gives. -/
  meets : Change → Read → Bool
  /-- A change that doesn't meet a read leaves it as it is. -/
  apart : ∀ {c r}, meets c r = false → ∀ s, look r (does c s) = look r s

/-- Many changes, one after another. -/
def Store.all (S : Store State Read Change Value) (changes : List Change) (s : State) : State :=
  changes.foldl (fun s c => S.does c s) s

/-- **A question**: a piece of program that reads the store, changes it, and gives answers in the end. What it does next
can depend on what it has read. -/
inductive Question (Read : Type v) (Change : Type w) (Value : Type x) (Answer : Type y)
  | answers (all : Answer)
  | reads (r : Read) (next : Value → Question Read Change Value Answer)
  | changes (c : Change) (next : Question Read Change Value Answer)

/-- **In one piece**: the answers of the question, and the store that it leaves, if nobody else changes anything while
it is asked. -/
def Question.run (S : Store State Read Change Value) : Question Read Change Value Answer → State → Answer × State
  | .answers all, s => (all, s)
  | .reads r next, s => (next (S.look r s)).run S s
  | .changes c next, s => next.run S (S.does c s)

/-- **One event** while a question is asked and before an answer of it fires: the question reads something, it changes
something, or somebody else changes something. -/
inductive Did (Read : Type v) (Change : Type w) (Value : Type x)
  | read (r : Read) (v : Value)
  | changed (c : Change)
  | other (c : Change)

/-- **With others in between.** The question begins at the store `s`, all that happens is the history `h`, its answers
are `a`, and `t` is the store in the end. Others may change the store at any time, also after its last step. -/
inductive Went (S : Store State Read Change Value) :
    Question Read Change Value Answer → State → List (Did Read Change Value) → Answer → State → Prop
  | answers (all : Answer) (s : State) : Went S (.answers all) s [] all s
  | read {r : Read} {next : Value → Question Read Change Value Answer} {s t : State} {h : List (Did Read Change Value)}
      {a : Answer} : Went S (next (S.look r s)) s h a t → Went S (.reads r next) s (.read r (S.look r s) :: h) a t
  | changed {c : Change} {next : Question Read Change Value Answer} {s t : State} {h : List (Did Read Change Value)}
      {a : Answer} : Went S next (S.does c s) h a t → Went S (.changes c next) s (.changed c :: h) a t
  | other {q : Question Read Change Value Answer} (c : Change) {s t : State} {h : List (Did Read Change Value)}
      {a : Answer} : Went S q (S.does c s) h a t → Went S q s (.other c :: h) a t

/-- What an event writes into the journal: nothing for a read. The question has the name `()`. -/
def Did.made : Did Read Change Value → Option (Made Change Unit)
  | .read _ _ => none
  | .changed c => some ⟨c, some ()⟩
  | .other c => some ⟨c, none⟩

/-- The journal of a history. -/
def journal (h : List (Did Read Change Value)) : List (Made Change Unit) :=
  h.filterMap Did.made

/-- The changes that others have made. -/
def others (h : List (Did Read Change Value)) : List Change :=
  h.filterMap fun
    | .other c => some c
    | _ => none

/-- The reads of the question, as a judge sees them. -/
def Store.reads (S : Store State Read Change Value) : Reads Change Unit Read Unit :=
  .plain (fun _ => ()) S.meets

/-- **The rule lets the answers fire**: each read that the question has made stands. -/
def Admits (S : Store State Read Change Value) (h : List (Did Read Change Value)) : Prop :=
  ∀ before r v after, h = before ++ .read r v :: after →
    S.reads.Stands (journal h) r (journal before).length ()

section Rule

variable {S : Store State Read Change Value} {q : Question Read Change Value Answer} {s t : State}
  {h before after : List (Did Read Change Value)} {r : Read} {v : Value} {a : Answer}

theorem mem_journal_changed {c : Change} : (⟨c, some ()⟩ : Made Change Unit) ∈ journal h ↔ .changed c ∈ h := by
  unfold journal
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨event, member, same⟩
    cases event <;> simp [Did.made] at same
    exact same ▸ member
  · exact fun member => ⟨_, member, rfl⟩

theorem mem_journal_other {c : Change} : (⟨c, none⟩ : Made Change Unit) ∈ journal h ↔ .other c ∈ h := by
  unfold journal
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨event, member, same⟩
    cases event <;> simp [Did.made] at same
    exact same ▸ member
  · exact fun member => ⟨_, member, rfl⟩

/-- A read is no condition if the question makes a change that meets it. -/
theorem free_iff : S.reads.Free (journal h) r ↔ ∃ c, .changed c ∈ h ∧ S.meets c r = true := by
  constructor
  · rintro ⟨⟨c, maker⟩, member, own, met⟩
    obtain rfl : maker = some () := own
    exact ⟨c, mem_journal_changed.mp member, met⟩
  · rintro ⟨c, member, met⟩
    exact ⟨⟨c, some ()⟩, mem_journal_changed.mpr member, rfl, met⟩

/-- **The rule, read by read**: the question has changed itself what it read, or nobody has changed it since. -/
theorem stands_iff (split : h = before ++ .read r v :: after) :
    S.reads.Stands (journal h) r (journal before).length () ↔
      (∃ c, .changed c ∈ h ∧ S.meets c r = true) ∨ ∀ made ∈ journal after, S.meets made.change r = false := by
  have later : (journal h).drop (journal before).length = journal after := by
    rw [split]
    simp only [journal, List.filterMap_append, List.drop_left]
    rfl
  exact Reads.plain_stands_iff.trans (or_congr free_iff (by rw [later]))

end Rule

/-! ## What is guaranteed at a firing -/

section Guarantee

variable {S : Store State Read Change Value} {q : Question Read Change Value Answer} {s t : State}
  {h before after past future : List (Did Read Change Value)} {r : Read} {v : Value} {a : Answer}

theorem Store.all_append (first second : List Change) (s : State) :
    S.all (first ++ second) s = S.all second (S.all first s) :=
  List.foldl_append

/-- Changes that don't meet a read leave it as it is. -/
theorem Store.look_all {changes : List Change} (quiet : ∀ c ∈ changes, S.meets c r = false) (s : State) :
    S.look r (S.all changes s) = S.look r s := by
  induction changes generalizing s with
  | nil => rfl
  | cons c rest ih =>
    exact (ih (fun d member => quiet d (.tail _ member)) (S.does c s)).trans (S.apart (quiet c (.head _)) s)

/-- The store has changed as the journal says. -/
theorem Went.all_changes (went : Went S q s h a t) : t = S.all ((journal h).map Made.change) s := by
  induction went with
  | answers all s => rfl
  | read _ ih => exact ih
  | changed _ ih => exact ih
  | other c _ ih => exact ih

/-- Since a read, the store has changed as the journal says. -/
theorem Went.since (went : Went S q s h a t) (split : h = before ++ .read r v :: after) :
    ∃ s', v = S.look r s' ∧ t = S.all ((journal after).map Made.change) s' := by
  subst split
  induction before generalizing q s with
  | nil =>
    cases went with
    | read rest => exact ⟨s, rfl, rest.all_changes⟩
  | cons event rest ih =>
    cases went with
    | read rest => exact ih rest
    | changed rest => exact ih rest
    | other c rest => exact ih rest

/-- **What is guaranteed at a firing**: a read that stands, and that its question hasn't changed itself, gives what it
gave. -/
theorem as_it_was (went : Went S q s h a t) (split : h = before ++ .read r v :: after)
    (stands : S.reads.Stands (journal h) r (journal before).length ())
    (condition : ¬ ∃ c, .changed c ∈ h ∧ S.meets c r = true) : S.look r t = v := by
  obtain ⟨s', rfl, rfl⟩ := went.since split
  refine S.look_all (fun c member => ?_) s'
  obtain ⟨made, inside, rfl⟩ := List.mem_map.mp member
  exact ((stands_iff split).mp stands).resolve_left condition made inside

/-- **And nothing more.** If the question has changed itself all that it has read, then the rule lets its answers fire
whatever others have done. -/
theorem admitted_whatever_others_do (own : ∀ r v, .read r v ∈ h → ∃ c, .changed c ∈ h ∧ S.meets c r = true) :
    Admits S h := fun _ r v _ split =>
  (stands_iff split).mpr (.inl (own r v (split ▸ List.mem_append_right _ (.head _))))

/-- **Nobody is refused without a reason.** If nobody else changes anything, the answers of a question may fire,
whatever it has read and changed itself. -/
theorem admitted_alone (alone : ∀ c, .other c ∉ h) : Admits S h := by
  intro before r v after split
  rw [stands_iff split]
  by_cases own : ∃ c, .changed c ∈ h ∧ S.meets c r = true
  · exact .inl own
  · refine .inr fun ⟨c, maker⟩ member => ?_
    match maker with
    | none => exact absurd (split ▸ List.mem_append_right _ (.tail _ (mem_journal_other.mp member))) (alone c)
    | some () =>
      refine Bool.eq_false_iff.mpr fun met => own ⟨c, ?_, met⟩
      exact split ▸ List.mem_append_right _ (.tail _ (mem_journal_changed.mp member))

/-! ## A question that only looked -/

/-- A question that has changed nothing leaves no trace. -/
theorem Went.no_trace (went : Went S q s h a t) (looked : ∀ c, .changed c ∉ h) : t = S.all (others h) s := by
  induction went with
  | answers all s => rfl
  | read _ ih => exact ih fun c member => looked c (.tail _ member)
  | changed _ _ => exact absurd (.head _) (looked _)
  | other c _ ih => exact ih fun c member => looked c (.tail _ member)

/-- If all that it has read is as it was, a question that has changed nothing gives the same answers again. -/
theorem Went.again (went : Went S q s h a t) (looked : ∀ c, .changed c ∉ h)
    (still : ∀ r v, .read r v ∈ h → S.look r t = v) : q.run S t = (a, t) := by
  induction went with
  | answers all s => rfl
  | read _ ih =>
    have rest := ih (fun c member => looked c (.tail _ member)) fun r v member => still r v (.tail _ member)
    rw [← still _ _ (.head _)] at rest
    exact rest
  | changed _ _ => exact absurd (.head _) (looked _)
  | other c _ ih =>
    exact ih (fun c member => looked c (.tail _ member)) fun r v member => still r v (.tail _ member)

/-- **A question that only looked, judged by its reads**: if they all stand, it is as if it had been asked at the
firing. -/
theorem looked_only (went : Went S q s h a t) (looked : ∀ c, .changed c ∉ h) (admits : Admits S h) :
    q.run S (S.all (others h) s) = (a, t) := by
  rw [← went.no_trace looked]
  refine went.again looked fun r v member => ?_
  obtain ⟨before, after, split⟩ := List.append_of_mem member
  exact as_it_was went split (admits before r v after split) fun ⟨c, own, _⟩ => looked c own

/-- **A question that only looked, asked again at the firing**: if it has the same answers, it is as if it had been
asked only then. What it changes when it is asked again counts, as nothing has been changed before. -/
theorem asked_again (went : Went S q s h a t) (looked : ∀ c, .changed c ∉ h) (same : (q.run S t).1 = a) :
    q.run S (S.all (others h) s) = (a, (q.run S t).2) := by
  rw [← went.no_trace looked, ← same]

/-- A question without changes is one of the read-only queries of `Machines.ReadOnlyQuery`. -/
def Question.looking : Machines.ReadOnlyQuery.Program Read Value Answer → Question Read Change Value Answer
  | .pure answer => .answers answer
  | .read r next => .reads r fun v => looking (next v)

theorem Question.run_looking (program : Machines.ReadOnlyQuery.Program Read Value Answer) (s : State) :
    (looking program).run S s = ((Machines.ReadOnlyQuery.run (fun r => S.look r s) program).answer, s) := by
  induction program with
  | pure answer => rfl
  | read r next ih => exact ih (S.look r s)

end Guarantee

/-! ## When one moment explains the question -/

/-- **One moment explains** what the question answered and what it left: put in between the changes of the others at
some place, the question in one piece gives these answers, and the store is what it is in the end. -/
def OneMoment (S : Store State Read Change Value) (q : Question Read Change Value Answer) (s : State)
    (h : List (Did Read Change Value)) (a : Answer) (t : State) : Prop :=
  ∃ first second, others h = first ++ second ∧ (q.run S (S.all first s)).1 = a ∧
    S.all second (q.run S (S.all first s)).2 = t

/-- **Undisturbed by what comes later.** A read would give the same after all that others change later, and a change of
the question can be exchanged with all that. For a read, the store is meant that it has seen, with the changes that the
question has made before and without those that it makes later. -/
def Undisturbed (S : Store State Read Change Value) : State → List (Did Read Change Value) → Prop
  | _, [] => True
  | s, .read r _ :: h => S.look r (S.all (others h) s) = S.look r s ∧ Undisturbed S s h
  | s, .changed c :: h => S.does c (S.all (others h) s) = S.all (others h) (S.does c s) ∧ Undisturbed S (S.does c s) h
  | s, .other c :: h => Undisturbed S (S.does c s) h

/-- **Unnoticed.** What the question does in the history `h` is the same with the change `c` before all of it and after
it. -/
def Quiet (S : Store State Read Change Value) (c : Change) (h : List (Did Read Change Value)) : Prop :=
  (∀ r v, .read r v ∈ h → ∀ s, S.look r (S.does c s) = S.look r s) ∧
    ∀ d, .changed d ∈ h → ∀ s, S.does d (S.does c s) = S.does c (S.does d s)

/-- **Unnoticed by what comes later**: the question notices nothing of the changes that others have made before. -/
def Unnoticed (S : Store State Read Change Value) : List (Did Read Change Value) → Prop
  | [] => True
  | .other c :: h => Quiet S c h ∧ Unnoticed S h
  | _ :: h => Unnoticed S h

/-- **The others leave alone what the question both reads and changes**, from its read on. -/
def LeaveItsReads (S : Store State Read Change Value) (h : List (Did Read Change Value)) : Prop :=
  ∀ before r v after, h = before ++ .read r v :: after → (∃ c, .changed c ∈ h ∧ S.meets c r = true) →
    ∀ c, .other c ∈ after → S.meets c r = false

/-- **The others leave alone what the question has changed**: after a change of the question they change nothing that
can't be exchanged with it. -/
def LeaveItsChanges (S : Store State Read Change Value) (h : List (Did Read Change Value)) : Prop :=
  ∀ before d after, h = before ++ .changed d :: after →
    ∀ c, .other c ∈ after → ∀ s, S.does d (S.does c s) = S.does c (S.does d s)

section Moments

variable {S : Store State Read Change Value} {q : Question Read Change Value Answer} {s t : State}
  {h before after past future : List (Did Read Change Value)} {r : Read} {v : Value} {a : Answer}

/-- What a read gives, if none of the changes before it alters it. -/
theorem Store.look_unaltered {changes : List Change}
    (quiet : ∀ c ∈ changes, ∀ s, S.look r (S.does c s) = S.look r s) (s : State) :
    S.look r (S.all changes s) = S.look r s := by
  induction changes generalizing s with
  | nil => rfl
  | cons c rest ih =>
    exact (ih (fun d member => quiet d (.tail _ member)) (S.does c s)).trans (quiet c (.head _) s)

/-- A change goes past others, if it can be exchanged with each of them. -/
theorem Store.does_all {changes : List Change} {d : Change}
    (quiet : ∀ c ∈ changes, ∀ s, S.does d (S.does c s) = S.does c (S.does d s)) (s : State) :
    S.does d (S.all changes s) = S.all changes (S.does d s) := by
  induction changes generalizing s with
  | nil => rfl
  | cons c rest ih =>
    exact (ih (fun e member => quiet e (.tail _ member)) (S.does c s)).trans
      (congrArg (S.all rest) (quiet c (.head _) s))

theorem Quiet.tail {c : Change} {event : Did Read Change Value} (quiet : Quiet S c (event :: h)) : Quiet S c h :=
  ⟨fun r v inside => quiet.1 r v (.tail _ inside), fun d inside => quiet.2 d (.tail _ inside)⟩

/-- **Changes that nobody has noticed can wait.** -/
theorem Went.postponed {s' : State} (went : Went S q s' h a t) (unnoticed : Unnoticed S h) {waiting : List Change}
    (start : s' = S.all waiting s) (quiet : ∀ c ∈ waiting, Quiet S c h) :
    (q.run S s).1 = a ∧ S.all (waiting ++ others h) (q.run S s).2 = t := by
  induction went generalizing s waiting with
  | answers all s' =>
    subst start
    simp [Question.run, others]
  | @read r next s' t h a _ ih =>
    have same : S.look r s' = S.look r s :=
      start ▸ S.look_unaltered (fun c member => (quiet c member).1 r _ (.head _)) s
    have rest := ih unnoticed start fun c member => (quiet c member).tail
    rw [same] at rest
    exact rest
  | @changed d next s' t h a _ ih =>
    have exchanged : S.does d s' = S.all waiting (S.does d s) :=
      start ▸ S.does_all (fun c member => (quiet c member).2 d (.head _)) s
    exact ih unnoticed exchanged fun c member => (quiet c member).tail
  | @other q c s' t h a _ ih =>
    obtain ⟨here, later⟩ := unnoticed
    have rest := ih later (waiting := waiting ++ [c]) (by rw [S.all_append, start]; rfl) fun d member => by
      rcases List.mem_append.mp member with old | new
      · exact (quiet d old).tail
      · exact List.mem_singleton.mp new ▸ here
    simpa [others] using rest

/-- **When one moment explains the question.** Choose a moment. What others did before it, but after a step of the
question, doesn't disturb that step, and what they did after it, but before a step of the question, isn't noticed there.
Then the question in one piece at this moment gives the same answers and leaves the same store.

Both conditions are needed. In `Controls.lost_update` no moment explains the question, though one of them holds for
want of steps at the beginning of the history, and the other at its end. -/
theorem one_moment_at (went : Went S q s (past ++ future) a t) (undisturbed : Undisturbed S s past)
    (unnoticed : Unnoticed S future) :
    (q.run S (S.all (others past) s)).1 = a ∧ S.all (others future) (q.run S (S.all (others past) s)).2 = t := by
  induction past generalizing q s with
  | nil => exact went.postponed (waiting := []) unnoticed rfl fun c member => by cases member
  | cons event rest ih =>
    cases went with
    | read went =>
      obtain ⟨same, later⟩ := undisturbed
      have here := ih went later
      rw [← same] at here
      exact here
    | changed went =>
      obtain ⟨same, later⟩ := undisturbed
      have here := ih went later
      rw [← same] at here
      exact here
    | other c went => exact ih went undisturbed

theorem others_append (past future : List (Did Read Change Value)) :
    others (past ++ future) = others past ++ others future :=
  List.filterMap_append ..

theorem one_moment (went : Went S q s (past ++ future) a t) (undisturbed : Undisturbed S s past)
    (unnoticed : Unnoticed S future) : OneMoment S q s (past ++ future) a t :=
  ⟨others past, others future, others_append past future, one_moment_at went undisturbed unnoticed⟩

/-- Where others do nothing, nothing is disturbed. -/
theorem undisturbed_alone (alone : ∀ c, .other c ∉ h) : Undisturbed S s h := by
  have none : ∀ {h : List (Did Read Change Value)}, (∀ c, .other c ∉ h) → others h = [] := by
    intro h alone
    refine List.filterMap_eq_nil_iff.mpr fun event member => ?_
    cases event with
    | other c => exact absurd member (alone c)
    | read _ _ => rfl
    | changed _ => rfl
  induction h generalizing s with
  | nil => trivial
  | cons event rest ih =>
    have later : ∀ c, .other c ∉ rest := fun c member => alone c (.tail _ member)
    cases event with
    | read r v => exact ⟨by rw [none later]; rfl, ih later⟩
    | changed c => exact ⟨by rw [none later]; rfl, ih later⟩
    | other c => exact absurd (.head _) (alone c)

/-- **A question that is left alone while it is asked** has a moment of its own, whatever others have done before it
began and do after its last step. -/
theorem nobody_in_between {own : List (Did Read Change Value)} (went : Went S q s (before ++ own ++ after) a t)
    (first : ∀ event ∈ before, ∃ c, event = .other c) (alone : ∀ c, .other c ∉ own)
    (last : ∀ event ∈ after, ∃ c, event = .other c) : OneMoment S q s (before ++ own ++ after) a t := by
  refine one_moment went ?_ ?_
  · clear went
    induction before generalizing s with
    | nil => exact undisturbed_alone alone
    | cons event rest ih =>
      obtain ⟨c, rfl⟩ := first event (.head _)
      exact ih fun event member => first event (.tail _ member)
  · clear went
    induction after with
    | nil => trivial
    | cons event rest ih =>
      have later : ∀ event ∈ rest, ∃ c, event = .other c := fun event member => last event (.tail _ member)
      obtain ⟨c, rfl⟩ := last event (.head _)
      refine ⟨⟨fun r v member => ?_, fun d member => ?_⟩, ih later⟩
      · obtain ⟨_, impossible⟩ := later _ member
        cases impossible
      · obtain ⟨_, impossible⟩ := later _ member
        cases impossible

/-- **When the firing is the moment of the question.** The rule sees to all that the question has read and hasn't
changed itself. For what it changes itself, it is up to the others. If they leave alone what it both reads and changes,
and what it has changed, it is as if it had been asked at the firing. -/
theorem firing_is_the_moment (went : Went S q s h a t) (admits : Admits S h) (reads : LeaveItsReads S h)
    (changes : LeaveItsChanges S h) : q.run S (S.all (others h) s) = (a, t) := by
  have quiet : ∀ before r v after, h = before ++ .read r v :: after → ∀ c, .other c ∈ after → S.meets c r = false := by
    intro before r v after split c member
    by_cases own : ∃ c, .changed c ∈ h ∧ S.meets c r = true
    · exact reads before r v after split own c member
    · exact ((stands_iff split).mp (admits before r v after split)).resolve_left own ⟨c, none⟩
        (mem_journal_other.mpr member)
  have mem_others : ∀ {c : Change} {h : List (Did Read Change Value)}, c ∈ others h → .other c ∈ h := by
    intro c h member
    obtain ⟨event, inside, same⟩ := List.mem_filterMap.mp member
    cases event <;> simp at same
    exact same ▸ inside
  have undisturbed : ∀ (before after : List (Did Read Change Value)) (s : State), h = before ++ after →
      Undisturbed S s after := by
    intro before after
    induction after generalizing before with
    | nil => intro s _; trivial
    | cons event rest ih =>
      intro s split
      have next : h = (before ++ [event]) ++ rest := by rw [split, List.append_assoc]; rfl
      cases event with
      | read r v =>
        exact ⟨S.look_all (fun c member => quiet before r v rest split c (mem_others member)) s, ih _ s next⟩
      | changed d =>
        exact ⟨S.does_all (fun c member => changes before d rest split c (mem_others member)) s, ih _ _ next⟩
      | other c => exact ih _ _ next
  have whole := one_moment_at (future := []) ((List.append_nil h).symm ▸ went) (undisturbed [] h s rfl) trivial
  exact Prod.ext whole.1 whole.2

end Moments

/-! ## Controls -/

namespace Controls

/-- One cell with a number. A change writes a number into it. -/
abbrev cell : Store ℕ Unit ℕ ℕ where
  look _ number := number
  does new _ := new
  meets _ _ := true
  apart impossible := nomatch impossible

/-- Two cells. A change writes a number into the first one, or copies the first one into the second. A read gives the
first one. -/
abbrev pair : Store (ℕ × ℕ) Unit (Option ℕ) ℕ where
  look _ cells := cells.1
  does
    | some new, cells => (new, cells.2)
    | none, cells => (cells.1, cells.1)
  meets _ _ := true
  apart impossible := nomatch impossible

/-- **A ticket**: read the number, write the next one, and answer the number that was read. -/
abbrev ticket : Question Unit ℕ ℕ ℕ :=
  .reads () fun n => .changes (n + 1) (.answers n)

/-- **What a cell holds twice**: read it, read it again, and write the second number back. -/
abbrev twice : Question Unit ℕ ℕ (ℕ × ℕ) :=
  .reads () fun n => .reads () fun m => .changes m (.answers (n, m))

/-- **A result that is kept**: if the cell is empty, work the number out and write it there. -/
abbrev keeps : Question Unit ℕ ℕ ℕ :=
  .reads () fun n => if n = 0 then .changes 42 (.answers 42) else .answers n

/-- What was read first falls, if somebody else writes into the cell and the question doesn't. -/
theorem falls {v c : ℕ} {h : List (Did Unit ℕ ℕ)} (member : .other c ∈ h) (looked : ∀ d, .changed d ∉ h) :
    ¬ Admits cell (.read () v :: h) := by
  intro admits
  rcases (stands_iff (S := cell) (before := []) rfl).mp (admits [] () v h rfl) with ⟨d, own, _⟩ | quiet
  · rcases List.mem_cons.mp own with impossible | own
    · cases impossible
    · exact looked d own
  · exact Bool.noConfusion (quiet ⟨c, none⟩ (mem_journal_other.mpr member))

/-- A ticket is drawn, and the next one by somebody else before the first is used. -/
theorem next_ticket : Went cell ticket 5 [.read () 5, .changed 6, .other 7] 5 7 ∧
    Admits cell ([.read () 5, .changed 6, .other 7] : List (Did Unit ℕ ℕ)) ∧
    OneMoment cell ticket 5 [.read () 5, .changed 6, .other 7] 5 7 := by
  have went : Went cell ticket 5 [.read () 5, .changed 6, .other 7] 5 7 :=
    .read (.changed (.other 7 (.answers 5 7)))
  refine ⟨went, admitted_whatever_others_do fun _ _ _ => ⟨6, by simp, rfl⟩, ?_⟩
  exact nobody_in_between (before := []) (own := [.read () 5, .changed 6]) (after := [.other 7]) went
    (fun _ member => nomatch member) (by simp) (by simp)

/-- **A lost update.** The question reads 5, somebody else writes 9, and the question writes 6. The rule lets its answer
fire, and no moment explains what has happened: before the change of the other the store would be 9 in the end, and
after it the question would have answered 9. The others have left alone what the question has changed, but not what it
has read. -/
theorem lost_update : let h : List (Did Unit ℕ ℕ) := [.read () 5, .other 9, .changed 6]
    Went cell ticket 5 h 5 6 ∧ Admits cell h ∧ LeaveItsChanges cell h ∧ ¬ LeaveItsReads cell h ∧
      ¬ OneMoment cell ticket 5 h 5 6 := by
  intro h
  refine ⟨.read (.other 9 (.changed (.answers 5 6))), admitted_whatever_others_do fun _ _ _ => ⟨6, by simp [h], rfl⟩,
    ?_, fun leave => ?_, ?_⟩
  · intro before d after split c member
    match before, split with
    | [_, _], split =>
      obtain rfl : [] = after := by simpa [h] using congrArg (List.drop 3) split
      cases member
    | [], split => simp [h] at split
    | [_], split => simp [h] at split
    | _ :: _ :: _ :: before, split => simp [h] at split
  · exact absurd (leave [] () 5 [.other 9, .changed 6] rfl ⟨6, by simp [h], rfl⟩ 9 (.head _)) (by decide)
  · rintro ⟨first, second, split, answer, store⟩
    match first, second, split with
    | [], _, rfl => exact absurd store (by decide)
    | [_], [], rfl => exact absurd answer (by decide)

/-- **Two numbers in one cell.** The question has read 5 and then 9, for somebody has written in between. As it has
changed the cell itself, the rule lets its answer fire. In one piece it gives the same number twice. -/
theorem two_numbers : Went cell twice 5 [.read () 5, .other 9, .read () 9, .changed 9] (5, 9) 9 ∧
    Admits cell ([.read () 5, .other 9, .read () 9, .changed 9] : List (Did Unit ℕ ℕ)) ∧
    ¬ OneMoment cell twice 5 [.read () 5, .other 9, .read () 9, .changed 9] (5, 9) 9 := by
  refine ⟨.read (.other 9 (.read (.changed (.answers (5, 9) 9)))),
    admitted_whatever_others_do fun _ _ _ => ⟨9, by simp, rfl⟩, ?_⟩
  rintro ⟨first, second, _, answer, _⟩
  have same : ∀ n, ((twice.run cell n).1).1 = ((twice.run cell n).1).2 := fun _ => rfl
  have := same (cell.all first 5)
  rw [answer] at this
  exact absurd this (by decide)

/-- **Seen half done.** The question writes 1 and then 2, and somebody else has copied the 1. It has read nothing, so
the rule has nothing to judge, and no moment explains the copy. What the others haven't left alone is what the question
has changed. -/
theorem seen_half_done : let q : Question Unit (Option ℕ) ℕ Unit := .changes (some 1) (.changes (some 2) (.answers ()))
    let h : List (Did Unit (Option ℕ) ℕ) := [.changed (some 1), .other none, .changed (some 2)]
    Went pair q (0, 0) h () (2, 1) ∧ Admits pair h ∧ LeaveItsReads pair h ∧ ¬ LeaveItsChanges pair h ∧
      ¬ OneMoment pair q (0, 0) h () (2, 1) := by
  intro q h
  have reads_nothing : ∀ r v, .read r v ∉ h := by simp [h]
  refine ⟨.changed (.other none (.changed (.answers () (2, 1)))),
    admitted_whatever_others_do fun r v member => absurd member (reads_nothing r v), ?_, fun leave => ?_, ?_⟩
  · intro before r v after split
    exact absurd (split ▸ List.mem_append_right _ (.head _)) (reads_nothing r v)
  · exact absurd (leave [] (some 1) [.other none, .changed (some 2)] rfl none (.head _) (0, 0)) (by decide)
  · rintro ⟨first, second, split, _, store⟩
    match first, second, split with
    | [], _, rfl => exact absurd store (by decide)
    | [_], [], rfl => exact absurd store (by decide)

/-- **Without the rule**: the same two numbers from a question that changes nothing. The others have left alone what it
changes, for that is nothing, and no moment explains it. The rule refuses its answer. -/
theorem refused : let q : Question Unit ℕ ℕ (ℕ × ℕ) := .reads () fun n => .reads () fun m => .answers (n, m)
    let h : List (Did Unit ℕ ℕ) := [.read () 5, .other 9, .read () 9]
    Went cell q 5 h (5, 9) 9 ∧ LeaveItsReads cell h ∧ LeaveItsChanges cell h ∧ ¬ Admits cell h ∧
      ¬ OneMoment cell q 5 h (5, 9) 9 := by
  intro q h
  have changes_nothing : ∀ c, .changed c ∉ h := by simp [h]
  refine ⟨.read (.other 9 (.read (.answers (5, 9) 9))), ?_, ?_, falls (.head _) (by simp), ?_⟩
  · exact fun _ _ _ _ _ ⟨c, member, _⟩ => absurd member (changes_nothing c)
  · intro before d after split
    exact absurd (split ▸ List.mem_append_right _ (.head _)) (changes_nothing d)
  · rintro ⟨first, second, _, answer, _⟩
    have := congrArg Prod.fst answer |>.symm.trans (congrArg Prod.snd answer)
    exact absurd this (by decide)

/-- **A ticket can't be drawn again to see whether it is still the same.** Drawn twice, it gives another number each
time, and the numbers have moved on by two. -/
theorem drawn_twice (n : ℕ) : ticket.run cell n = (n, n + 1) ∧
    ticket.run cell (ticket.run cell n).2 = (n + 1, n + 2) ∧
    (ticket.run cell (ticket.run cell n).2).1 ≠ (ticket.run cell n).1 :=
  ⟨rfl, rfl, Nat.succ_ne_self n⟩

/-- **What a question changes itself must be left out.** A result that is kept gives the same answer when it is asked
for again, but what it read first is no longer so, by its own change. With nobody else around, a rule without the
exception would refuse it for ever. -/
theorem kept_result : Went cell keeps 0 [.read () 0, .changed 42] 42 42 ∧
    Admits cell ([.read () 0, .changed 42] : List (Did Unit ℕ ℕ)) ∧
    keeps.run cell 42 = (42, 42) ∧ cell.look () 42 ≠ 0 ∧
    ¬ ∀ made ∈ journal ([.changed 42] : List (Did Unit ℕ ℕ)), cell.meets made.change () = false :=
  ⟨.read (.changed (.answers 42 42)), admitted_alone (by simp), rfl, by decide,
    fun quiet => absurd (quiet ⟨42, some ()⟩ (by simp [journal, Did.made])) (by decide)⟩

/-- **Asked again, or judged by its reads.** Is the number at most 7? It was 5 and is 6 now. The answer is the same, and
what the question has read isn't: asking again lets more answers fire than judging the reads. -/
theorem same_answer : let q : Question Unit ℕ ℕ Bool := .reads () fun n => .answers (decide (n ≤ 7))
    Went cell q 5 [.read () 5, .other 6] true 6 ∧ q.run cell 6 = (true, 6) ∧
      ¬ Admits cell ([.read () 5, .other 6] : List (Did Unit ℕ ℕ)) := by
  exact ⟨.read (.other 6 (.answers true 6)), rfl, falls (.head _) (by simp)⟩

/-- **There and back.** The number has been 9 for a while, and is 5 again as it was read. The rule goes by the changes,
and refuses the answer. -/
theorem there_and_back : let q : Question Unit ℕ ℕ ℕ := .reads () fun n => .answers n
    Went cell q 5 [.read () 5, .other 9, .other 5] 5 5 ∧ q.run cell 5 = (5, 5) ∧
      ¬ Admits cell ([.read () 5, .other 9, .other 5] : List (Did Unit ℕ ℕ)) := by
  exact ⟨.read (.other 9 (.other 5 (.answers 5 5))), rfl, falls (.head _) (by simp)⟩

end Controls

#print axioms stands_iff
#print axioms as_it_was
#print axioms admitted_whatever_others_do
#print axioms admitted_alone
#print axioms Went.no_trace
#print axioms looked_only
#print axioms asked_again
#print axioms Question.run_looking
#print axioms one_moment_at
#print axioms one_moment
#print axioms nobody_in_between
#print axioms firing_is_the_moment
#print axioms Controls.next_ticket
#print axioms Controls.lost_update
#print axioms Controls.two_numbers
#print axioms Controls.seen_half_done
#print axioms Controls.refused
#print axioms Controls.drawn_twice
#print axioms Controls.kept_result
#print axioms Controls.same_answer
#print axioms Controls.there_and_back

end Mettapedia.GSLT.Coordination.StandingAnswers
