module

public import Mettapedia.Machines.Tables.Trees
public import Mettapedia.Machines.CreditSimulation
public import Mathlib.Data.Set.Card

/-!
# A table that is read while it is being filled

The equations of a recursive function may ask for the very call that they are answering. The answers of this call are
then the least set that its equations do not leave (`answers`). This module says when a single table, filled by a
depth-first exploration that reads it at the same time, ends up with exactly these answers.

## The equations

What the equations do for the call is a tree (`Tree`). It has no answer, it gives one, it is two trees one after the
other, or it asks for an answer of the call and goes on with a tree for each of them. A path through the tree reads
finitely many answers, one after the other, and what comes next may depend on what has been read. The trees of several
equations are one tree, their alternatives in order (`Layer.choose`).

## The process

There is one list of distinct answers, the table. The tree is explored depth first (`Step`):

* An answer that is given goes to the end of the table, unless it is there already.
* At a question a **reader** begins. It takes the answers of the table one by one, by their number, and explores for
  each of them the tree that comes next, before it takes the following one. So it also gets the answers that come in
  while it is at work. It ends when its number reaches the present end of the table.
* When all is explored, somebody may have ended too early: a reader with a number that is smaller than the length that
  the table has now (`State.Early`). Then a new **round** begins. Everything is explored once more, and the table is
  kept. Otherwise the process stops.

## What is proved

* `sound`: at every moment everything in the table is an answer, and nothing is there twice (`order_nodup`).
* **`exact`**: when the process stops, the table holds exactly the answers.
* **`stops_iff`**: it stops if and only if there are finitely many answers. The number of rounds is at most the number
  of answers plus one (`stops`), and at every moment at most the length of the table plus one (`rounds_le`).

`OneRound` has a case in which one round is enough, `WholeList` says what goes wrong if somebody takes the whole table
at once, and `Controls` has examples.

## What is not covered

Calls that ask for each other while the tables of both are being filled. The time that the process takes, except for
the number of rounds.

## Related work

Iterating a call that depends on itself, with answers used as soon as they are found, is called linear tabling:
N.-F. Zhou, Y.-D. Shen, L.-Y. Yuan and J.-H. You, *Implementation of a linear tabling mechanism*, PADL 2000,
LNCS 1753, 109-123. Suspending the readers instead of ending them is SLG resolution: W. Chen and D. S. Warren,
*Tabled evaluation with delaying for general logic programs*, Journal of the ACM 43 (1996), 20-74.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Tables

open ReadOnlyAlternatives (Layer)
open CreditSimulation (Machine)

universe u

variable {A : Type u}

/-! ## The process -/

/-- What is still to be explored: a tree, or what a reader has left that comes to the answer with the number `index`
next. -/
inductive Work (A : Type u) where
  | tree (t : Tree A)
  | reader (next : A → Tree A) (index : ℕ)

/-- What can be seen of the process: a reader takes an answer from the table, and a tree gives an answer, which may be
in the table already. -/
inductive Event (A : Type u) where
  | read (a : A)
  | give (a : A)
  deriving DecidableEq

/-- Where the process stands. -/
structure State (A : Type u) where
  /-- What is still to be explored in this round, the next piece first. -/
  todo : List (Work A)
  /-- The table, in the order in which the answers came. -/
  order : List A
  /-- The numbers at which readers have ended in this round. -/
  ended : List ℕ
  /-- How many rounds have begun. -/
  rounds : ℕ
  /-- What has been seen. -/
  log : List (Event A)

/-- The beginning of the first round. -/
def start (t : Tree A) : State A := ⟨[.tree t], [], [], 1, []⟩

/-- **A reader has ended too early**: answers have come in after it. -/
def State.Early (s : State A) : Prop := ∃ i ∈ s.ended, i < s.order.length

instance (s : State A) : Decidable s.Early := inferInstanceAs (Decidable (∃ i ∈ s.ended, i < s.order.length))

variable [DecidableEq A]

/-- An answer comes in: it goes to the end of the table, unless it is there already. -/
def enter (order : List A) (a : A) : List A := if a ∈ order then order else order ++ [a]

/-- **The steps of the process.** -/
inductive Step (t : Tree A) : State A → State A → Prop where
  /-- No answer. -/
  | reject {todo : List (Work A)} {order : List A} {ended : List ℕ} {rounds : ℕ} {log : List (Event A)} :
      Step t ⟨.tree .reject :: todo, order, ended, rounds, log⟩ ⟨todo, order, ended, rounds, log⟩
  /-- An answer. -/
  | give {a : A} {todo : List (Work A)} {order : List A} {ended : List ℕ} {rounds : ℕ} {log : List (Event A)} :
      Step t ⟨.tree (.give a) :: todo, order, ended, rounds, log⟩
        ⟨todo, enter order a, ended, rounds, log ++ [.give a]⟩
  /-- First the one, then the other. -/
  | either {u v : Tree A} {todo : List (Work A)} {order : List A} {ended : List ℕ} {rounds : ℕ}
      {log : List (Event A)} :
      Step t ⟨.tree (.either u v) :: todo, order, ended, rounds, log⟩
        ⟨.tree u :: .tree v :: todo, order, ended, rounds, log⟩
  /-- At a question a reader begins. -/
  | ask {next : A → Tree A} {todo : List (Work A)} {order : List A} {ended : List ℕ} {rounds : ℕ}
      {log : List (Event A)} :
      Step t ⟨.tree (.ask () next) :: todo, order, ended, rounds, log⟩
        ⟨.reader next 0 :: todo, order, ended, rounds, log⟩
  /-- A reader takes the next answer, and goes on after the tree for it has been explored. -/
  | read {next : A → Tree A} {index : ℕ} {a : A} {todo : List (Work A)} {order : List A} {ended : List ℕ}
      {rounds : ℕ} {log : List (Event A)} (here : order[index]? = some a) :
      Step t ⟨.reader next index :: todo, order, ended, rounds, log⟩
        ⟨.tree (next a) :: .reader next (index + 1) :: todo, order, ended, rounds, log ++ [.read a]⟩
  /-- A reader has come to the present end of the table. -/
  | ends {next : A → Tree A} {index : ℕ} {todo : List (Work A)} {order : List A} {ended : List ℕ} {rounds : ℕ}
      {log : List (Event A)} (past : order.length ≤ index) :
      Step t ⟨.reader next index :: todo, order, ended, rounds, log⟩ ⟨todo, order, index :: ended, rounds, log⟩
  /-- All is explored, but somebody has ended too early: a new round begins, and the table is kept. -/
  | again {order : List A} {ended : List ℕ} {rounds : ℕ} {log : List (Event A)}
      (early : ∃ i ∈ ended, i < order.length) :
      Step t ⟨[], order, ended, rounds, log⟩ ⟨[.tree t], order, [], rounds + 1, log⟩

/-- What is explored next within a round. None: the round is over. -/
def explore (s : State A) : Option (State A) :=
  match s with
  | ⟨[], _, _, _, _⟩ => none
  | ⟨.tree .reject :: todo, order, ended, rounds, log⟩ => some ⟨todo, order, ended, rounds, log⟩
  | ⟨.tree (.give a) :: todo, order, ended, rounds, log⟩ =>
      some ⟨todo, enter order a, ended, rounds, log ++ [.give a]⟩
  | ⟨.tree (.either u v) :: todo, order, ended, rounds, log⟩ =>
      some ⟨.tree u :: .tree v :: todo, order, ended, rounds, log⟩
  | ⟨.tree (.ask _ next) :: todo, order, ended, rounds, log⟩ =>
      some ⟨.reader next 0 :: todo, order, ended, rounds, log⟩
  | ⟨.reader next index :: todo, order, ended, rounds, log⟩ =>
      match order[index]? with
      | some a => some ⟨.tree (next a) :: .reader next (index + 1) :: todo, order, ended, rounds, log ++ [.read a]⟩
      | none => some ⟨todo, order, index :: ended, rounds, log⟩

/-- **The process, as a machine.** It stops when a round is over and nobody has ended too early. -/
def process (t : Tree A) : Machine (State A) (List (Event A)) where
  next s :=
    match explore s with
    | some s' => some s'
    | none => if s.Early then some ⟨[.tree t], s.order, [], s.rounds + 1, s.log⟩ else none
  seen := State.log

/-- The machine makes exactly these steps. -/
theorem next_iff {t : Tree A} {s s' : State A} : (process t).next s = some s' ↔ Step t s s' := by
  obtain ⟨todo, order, ended, rounds, log⟩ := s
  constructor
  · intro step
    match todo with
    | [] =>
        simp only [process, explore] at step
        split at step
        · next early => cases step; exact .again early
        · cases step
    | .tree .reject :: todo => cases step; exact .reject
    | .tree (.give a) :: todo => cases step; exact .give
    | .tree (.either u v) :: todo => cases step; exact .either
    | .tree (.ask () next) :: todo => cases step; exact .ask
    | .reader next index :: todo =>
        cases here : order[index]? with
        | some a =>
            simp only [process, explore, here] at step
            cases step
            exact .read here
        | none =>
            simp only [process, explore, here] at step
            cases step
            exact .ends (List.getElem?_eq_none_iff.mp here)
  · intro step
    cases step with
    | reject => rfl
    | give => rfl
    | either => rfl
    | ask => rfl
    | read here => simp only [process, explore, here]
    | ends past => simp only [process, explore, List.getElem?_eq_none_iff.mpr past]
    | again early => exact ite_eq_left early

/-- It stops exactly when a round is over and nobody has ended too early. -/
theorem stopped_iff {t : Tree A} {s : State A} :
    (process t).next s = none ↔ s.todo = [] ∧ ∀ i ∈ s.ended, s.order.length ≤ i := by
  obtain ⟨todo, order, ended, rounds, log⟩ := s
  constructor
  · intro stopped
    match todo with
    | [] =>
        refine ⟨rfl, fun i inside => not_lt.mp fun less => ?_⟩
        have more := next_iff.mpr (Step.again (t := t) (rounds := rounds) (log := log) ⟨i, inside, less⟩)
        rw [stopped] at more
        cases more
    | .tree .reject :: todo => cases stopped
    | .tree (.give a) :: todo => cases stopped
    | .tree (.either u v) :: todo => cases stopped
    | .tree (.ask _ next) :: todo => cases stopped
    | .reader next index :: todo =>
        cases here : order[index]? with
        | some a => simp [process, explore, here] at stopped
        | none => simp [process, explore, here] at stopped
  · rintro ⟨rfl, late⟩
    exact ite_eq_right fun ⟨i, inside, less⟩ => absurd (late i inside) (not_le.mpr less)

/-- A fact that every step keeps holds at every moment. -/
theorem holds_of_steps {t : Tree A} {P : State A → Prop} (begins : P (start t))
    (kept : ∀ {s s'}, P s → Step t s s' → P s') {n : ℕ} {s : State A}
    (ran : (process t).run n (start t) = some s) : P s :=
  Machine.Keeps.run (P := P) (fun _ _ holds step => kept holds (next_iff.mp step)) begins ran

/-! ## At every moment -/

theorem mem_enter {order : List A} {a b : A} : b ∈ enter order a ↔ b ∈ order ∨ b = a := by
  unfold enter
  split
  · next inside => exact ⟨.inl, fun h => h.elim id (· ▸ inside)⟩
  · simp

theorem nodup_enter {order : List A} (distinct : order.Nodup) (a : A) : (enter order a).Nodup := by
  unfold enter
  split
  · exact distinct
  · next outside =>
      refine List.nodup_append.mpr ⟨distinct, List.nodup_singleton a, fun b inside c here same => outside ?_⟩
      rwa [← List.mem_singleton.mp here, ← same]

theorem prefix_enter (order : List A) (a : A) : order <+: enter order a := by
  unfold enter
  split
  · exact List.prefix_rfl
  · exact List.prefix_append ..

/-- **No answer is in the table twice.** -/
theorem order_nodup {t : Tree A} {n : ℕ} {s : State A} (ran : (process t).run n (start t) = some s) :
    s.order.Nodup := by
  refine holds_of_steps (P := fun s => s.order.Nodup) List.nodup_nil (fun distinct step => ?_) ran
  cases step with
  | give => exact nodup_enter distinct _
  | _ => exact distinct

/-- What has been counted of the rounds is in agreement with the length of the table: each new round began because an
answer had come in since the reader ended for whose sake it began. -/
def Counted (s : State A) : Prop := s.rounds ≤ s.order.length + 1 ∧ ∀ i ∈ s.ended, s.rounds ≤ i + 1

theorem Counted.step {t : Tree A} {s s' : State A} (counted : Counted s) (step : Step t s s') : Counted s' := by
  obtain ⟨table, readers⟩ := counted
  cases step with
  | give => exact ⟨table.trans (Nat.succ_le_succ (prefix_enter _ _).length_le), readers⟩
  | ends past =>
      refine ⟨table, fun i inside => ?_⟩
      rcases List.mem_cons.mp inside with rfl | inside
      · exact table.trans (Nat.succ_le_succ past)
      · exact readers i inside
  | again early =>
      obtain ⟨i, inside, less⟩ := early
      exact ⟨Nat.succ_le_succ ((readers i inside).trans less), nofun⟩
  | _ => exact ⟨table, readers⟩

/-- **The number of rounds is at most the length of the table plus one**, at every moment. -/
theorem rounds_le {t : Tree A} {n : ℕ} {s : State A} (ran : (process t).run n (start t) = some s) :
    s.rounds ≤ s.order.length + 1 :=
  (holds_of_steps (P := Counted) (show Counted (start t) from ⟨le_rfl, nofun⟩) Counted.step ran).1

/-- What a piece of work gives stays in `S` as long as it is answered from `S`. -/
def Work.Within (S : Set A) : Work A → Prop
  | .tree t => Tables.Within S t
  | .reader next _ => ∀ a ∈ S, Tables.Within S (next a)

/-- **What a tree does not leave the table does not leave either**, at any moment. -/
theorem stays_within {S : Set A} {t : Tree A} (within : Within S t) {n : ℕ} {s : State A}
    (ran : (process t).run n (start t) = some s) : ∀ a ∈ s.order, a ∈ S := by
  refine (holds_of_steps (P := fun s => (∀ a ∈ s.order, a ∈ S) ∧ ∀ w ∈ s.todo, w.Within S)
    ⟨nofun, fun w here => List.mem_singleton.mp here ▸ within⟩ (fun holds step => ?_) ran).1
  obtain ⟨table, work⟩ := holds
  cases step with
  | reject | ends => exact ⟨table, fun w here => work w (List.mem_cons_of_mem _ here)⟩
  | give =>
      refine ⟨fun a inside => ?_, fun w here => work w (List.mem_cons_of_mem _ here)⟩
      rcases mem_enter.mp inside with old | rfl
      · exact table a old
      · exact work _ List.mem_cons_self
  | either =>
      have both := work _ List.mem_cons_self
      refine ⟨table, fun w here => ?_⟩
      rcases List.mem_cons.mp here with rfl | here
      · exact both.1
      rcases List.mem_cons.mp here with rfl | here
      · exact both.2
      · exact work w (List.mem_cons_of_mem _ here)
  | @ask next _ _ _ _ _ =>
      have all := work (.tree (.ask () next)) List.mem_cons_self
      refine ⟨table, fun w here => ?_⟩
      rcases List.mem_cons.mp here with rfl | here
      · exact all
      · exact work w (List.mem_cons_of_mem _ here)
  | read here =>
      have all := work _ List.mem_cons_self
      refine ⟨table, fun w there => ?_⟩
      rcases List.mem_cons.mp there with rfl | there
      · exact all _ (table _ (List.mem_of_getElem? here))
      rcases List.mem_cons.mp there with rfl | there
      · exact all
      · exact work w (List.mem_cons_of_mem _ there)
  | again => exact ⟨table, fun w here => List.mem_singleton.mp here ▸ within⟩

/-- **At every moment everything in the table is an answer.** -/
theorem sound {t : Tree A} {n : ℕ} {s : State A} (ran : (process t).run n (start t) = some s) :
    ∀ a ∈ s.order, a ∈ answers t :=
  stays_within (within_answers t) ran

/-! ## When it stops -/

/-- What a piece of work still gives, if `table` is the whole table. -/
def Work.Gives (table : List A) : Work A → A → Prop
  | .tree t, a => t.Gives {b | b ∈ table} a
  | .reader next index, a => ∃ i b, index ≤ i ∧ table[i]? = some b ∧ (next b).Gives {b | b ∈ table} a

/-- **Nothing is forgotten.** Suppose that the table has all answers that are still to come, and that nobody has ended
before its last answer. Then everything that the equations give with this table is in the table by now, or will be
given by the work that is left. -/
def Accounted (t : Tree A) (s : State A) : Prop :=
  ∀ table : List A, s.order <+: table → (∀ i ∈ s.ended, table.length ≤ i) →
    ∀ a, t.Gives {b | b ∈ table} a → a ∈ s.order ∨ ∃ w ∈ s.todo, w.Gives table a

theorem Accounted.step {t : Tree A} {s s' : State A} (accounted : Accounted t s) (step : Step t s s') :
    Accounted t s' := by
  intro table grows late a gives
  cases step with
  | reject =>
      rcases accounted table grows late a gives with known | ⟨w, here, w_gives⟩
      · exact .inl known
      rcases List.mem_cons.mp here with rfl | here
      · exact w_gives.elim
      · exact .inr ⟨w, here, w_gives⟩
  | @give b todo order _ _ _ =>
      rcases accounted table ((prefix_enter order b).trans grows) late a gives with known | ⟨w, here, w_gives⟩
      · exact .inl (mem_enter.mpr (.inl known))
      rcases List.mem_cons.mp here with rfl | here
      · exact .inl (mem_enter.mpr (.inr w_gives))
      · exact .inr ⟨w, here, w_gives⟩
  | either =>
      rcases accounted table grows late a gives with known | ⟨w, here, w_gives⟩
      · exact .inl known
      rcases List.mem_cons.mp here with rfl | here
      · rcases w_gives with first | second
        · exact .inr ⟨_, List.mem_cons_self, first⟩
        · exact .inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, second⟩
      · exact .inr ⟨w, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ here), w_gives⟩
  | ask =>
      rcases accounted table grows late a gives with known | ⟨w, here, w_gives⟩
      · exact .inl known
      rcases List.mem_cons.mp here with rfl | here
      · obtain ⟨b, inside, rest⟩ := w_gives
        obtain ⟨i, at_i⟩ := List.mem_iff_getElem?.mp inside
        exact .inr ⟨_, List.mem_cons_self, i, b, Nat.zero_le i, at_i, rest⟩
      · exact .inr ⟨w, List.mem_cons_of_mem _ here, w_gives⟩
  | @read next index b _ order _ _ _ now =>
      rcases accounted table grows late a gives with known | ⟨w, here, w_gives⟩
      · exact .inl known
      rcases List.mem_cons.mp here with rfl | here
      · obtain ⟨i, c, from_, at_i, rest⟩ := w_gives
        rcases Nat.eq_or_lt_of_le from_ with rfl | later
        · obtain ⟨more, rfl⟩ := grows
          rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp now).1, now] at at_i
          cases at_i
          exact .inr ⟨_, List.mem_cons_self, rest⟩
        · exact .inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, i, c, later, at_i, rest⟩
      · exact .inr ⟨w, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ here), w_gives⟩
  | ends past =>
      rcases accounted table grows (fun i inside => late i (List.mem_cons_of_mem _ inside)) a gives with
        known | ⟨w, here, w_gives⟩
      · exact .inl known
      rcases List.mem_cons.mp here with rfl | here
      · obtain ⟨i, c, from_, at_i, -⟩ := w_gives
        have short := late _ List.mem_cons_self
        rw [List.getElem?_eq_none_iff.mpr (short.trans from_)] at at_i
        cases at_i
      · exact .inr ⟨w, here, w_gives⟩
  | again => exact .inr ⟨_, List.mem_cons_self, gives⟩

theorem accounted {t : Tree A} {n : ℕ} {s : State A} (ran : (process t).run n (start t) = some s) :
    Accounted t s :=
  holds_of_steps (P := Accounted t) (fun _ _ _ _ gives => .inr ⟨_, List.mem_cons_self, gives⟩) Accounted.step ran

/-- **When the process stops, every answer is in the table.** -/
theorem complete {t : Tree A} {n : ℕ} {s : State A} (ran : (process t).run n (start t) = some s)
    (stopped : (process t).next s = none) : ∀ a ∈ answers t, a ∈ s.order := by
  obtain ⟨explored, late⟩ := stopped_iff.mp stopped
  refine answers_subset (S := {a | a ∈ s.order}) fun a gives => ?_
  rcases accounted ran s.order List.prefix_rfl late a gives with known | ⟨w, here, -⟩
  · exact known
  · rw [explored] at here
    cases here

/-- **When the process stops, the table holds exactly the answers.** -/
theorem exact {t : Tree A} {n : ℕ} {s : State A} (ran : (process t).run n (start t) = some s)
    (stopped : (process t).next s = none) : {a | a ∈ s.order} = answers t :=
  Set.Subset.antisymm (sound ran) (complete ran stopped)

/-! ## That it stops -/

omit [DecidableEq A] in
/-- A list of distinct members of a finite set is not longer than the set. -/
theorem length_le_ncard {S : Set A} (finite : S.Finite) {order : List A} (distinct : order.Nodup)
    (inside : ∀ a ∈ order, a ∈ S) : order.length ≤ S.ncard := by
  classical
  have card : order.length = (order.toFinset : Set A).ncard := by
    rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup distinct]
  rw [card]
  exact Set.ncard_le_ncard (fun a here => inside a (List.mem_toFinset.mp here)) finite

/-- **A tree is explored in finitely many steps**, if everything that may come into the table is in a finite set. A
reader that is at work while answers come in ends, too: there are no more than the members of this set. -/
theorem tree_explored {S : Set A} (finite : S.Finite) {t : Tree A} (u : Tree A) (within : Within S u) :
    ∀ (todo : List (Work A)) (order : List A) (ended : List ℕ) (rounds : ℕ) (log : List (Event A)),
      (∀ a ∈ order, a ∈ S) → order.Nodup → ∃ n order' ended' log',
        (process t).run n ⟨.tree u :: todo, order, ended, rounds, log⟩ =
          some ⟨todo, order', ended', rounds, log'⟩ ∧ (∀ a ∈ order', a ∈ S) ∧ order'.Nodup := by
  induction u with
  | reject => exact fun todo order ended rounds log inside distinct =>
      ⟨1, order, ended, log, rfl, inside, distinct⟩
  | give a =>
      refine fun todo order ended rounds log inside distinct =>
        ⟨1, enter order a, ended, log ++ [.give a], rfl, fun b here => ?_, nodup_enter distinct a⟩
      rcases mem_enter.mp here with old | rfl
      · exact inside b old
      · exact within
  | either u v ihu ihv =>
      intro todo order ended rounds log inside distinct
      obtain ⟨n, order₁, ended₁, log₁, first, inside₁, distinct₁⟩ :=
        ihu within.1 (.tree v :: todo) order ended rounds log inside distinct
      obtain ⟨m, order₂, ended₂, log₂, second, inside₂, distinct₂⟩ :=
        ihv within.2 todo order₁ ended₁ rounds log₁ inside₁ distinct₁
      exact ⟨1 + n + m, order₂, ended₂, log₂,
        Machine.run_trans (Machine.run_trans (m := 1) rfl first) second, inside₂, distinct₂⟩
  | ask _ next ih =>
      intro todo order ended rounds log inside distinct
      have reads : ∀ (k index : ℕ) (order : List A) (ended : List ℕ) (log : List (Event A)),
          (∀ a ∈ order, a ∈ S) → order.Nodup → S.ncard ≤ index + k → ∃ n order' ended' log',
            (process t).run n ⟨.reader next index :: todo, order, ended, rounds, log⟩ =
              some ⟨todo, order', ended', rounds, log'⟩ ∧ (∀ a ∈ order', a ∈ S) ∧ order'.Nodup := by
        intro k
        induction k with
        | zero =>
            intro index order ended log inside distinct enough
            have past := (length_le_ncard finite distinct inside).trans enough
            refine ⟨1, order, index :: ended, log, ?_, inside, distinct⟩
            rw [Machine.run_one]
            exact next_iff.mpr (.ends past)
        | succ k more =>
            intro index order ended log inside distinct enough
            cases here : order[index]? with
            | none =>
                refine ⟨1, order, index :: ended, log, ?_, inside, distinct⟩
                rw [Machine.run_one]
                exact next_iff.mpr (.ends (List.getElem?_eq_none_iff.mp here))
            | some a =>
                obtain ⟨n, order₁, ended₁, log₁, first, inside₁, distinct₁⟩ :=
                  ih a (within a (inside a (List.mem_of_getElem? here))) (.reader next (index + 1) :: todo)
                    order ended rounds (log ++ [.read a]) inside distinct
                obtain ⟨m, order₂, ended₂, log₂, rest, inside₂, distinct₂⟩ :=
                  more (index + 1) order₁ ended₁ log₁ inside₁ distinct₁ (by omega)
                refine ⟨1 + n + m, order₂, ended₂, log₂,
                  Machine.run_trans (Machine.run_trans (m := 1) ?_ first) rest, inside₂, distinct₂⟩
                rw [Machine.run_one]
                exact next_iff.mpr (.read here)
      obtain ⟨n, order', ended', log', ran, inside', distinct'⟩ :=
        reads S.ncard 0 order ended log inside distinct (Nat.le_add_left _ _)
      exact ⟨1 + n, order', ended', log', Machine.run_trans (m := 1) rfl ran, inside', distinct'⟩

/-- The count of the rounds is kept from the beginning of any round on. -/
theorem counted_run {t : Tree A} {order : List A} {rounds : ℕ} {log : List (Event A)}
    (counted : rounds ≤ order.length + 1) {n : ℕ} {s : State A}
    (ran : (process t).run n ⟨[.tree t], order, [], rounds, log⟩ = some s) : Counted s :=
  Machine.Keeps.run (P := Counted) (fun _ _ holds step => holds.step (next_iff.mp step))
    (show Counted ⟨[.tree t], order, [], rounds, log⟩ from ⟨counted, nofun⟩) ran

/-- From the beginning of any round the process comes to an end, after at most `more` rounds that are still to begin. -/
theorem stops_from {S : Set A} (finite : S.Finite) {t : Tree A} (within : Within S t) :
    ∀ (more : ℕ) (order : List A) (rounds : ℕ) (log : List (Event A)), (∀ a ∈ order, a ∈ S) → order.Nodup →
      rounds ≤ order.length + 1 → S.ncard + 1 ≤ rounds + more →
      ∃ n s, (process t).run n ⟨[.tree t], order, [], rounds, log⟩ = some s ∧ (process t).next s = none := by
  intro more
  induction more with
  | zero =>
      intro order rounds log inside distinct counted enough
      obtain ⟨n, order', ended', log', ran, inside', distinct'⟩ :=
        tree_explored finite (t := t) t within [] order [] rounds log inside distinct
      have readers : ∀ i ∈ ended', rounds ≤ i + 1 := (counted_run counted ran).2
      refine ⟨n, _, ran, stopped_iff.mpr ⟨rfl, fun i here => ?_⟩⟩
      have short := length_le_ncard finite distinct' inside'
      have late := readers i here
      exact short.trans (by omega)
  | succ more ih =>
      intro order rounds log inside distinct counted enough
      obtain ⟨n, order', ended', log', ran, inside', distinct'⟩ :=
        tree_explored finite (t := t) t within [] order [] rounds log inside distinct
      have readers : ∀ i ∈ ended', rounds ≤ i + 1 := (counted_run counted ran).2
      by_cases early : ∃ i ∈ ended', i < order'.length
      · have later : rounds + 1 ≤ order'.length + 1 := by
          obtain ⟨i, here, less⟩ := early
          exact Nat.succ_le_succ ((readers i here).trans less)
        obtain ⟨m, s, rest, stopped⟩ := ih order' (rounds + 1) log' inside' distinct' later (by omega)
        refine ⟨n + (1 + m), s, Machine.run_trans ran (Machine.run_trans (m := 1) ?_ rest), stopped⟩
        rw [Machine.run_one]
        exact next_iff.mpr (.again early)
      · exact ⟨n, _, ran, stopped_iff.mpr ⟨rfl, fun i here => not_lt.mp fun less => early ⟨i, here, less⟩⟩⟩

/-- **If there are finitely many answers, the process stops**, and the number of its rounds is at most the number of
answers plus one. -/
theorem stops {t : Tree A} (finite : (answers t).Finite) :
    ∃ n s, (process t).run n (start t) = some s ∧ (process t).next s = none ∧
      s.rounds ≤ (answers t).ncard + 1 := by
  obtain ⟨n, s, ran, stopped⟩ := stops_from finite (within_answers t) (answers t).ncard [] 1 [] nofun
    List.nodup_nil le_rfl (Nat.add_comm _ _).le
  exact ⟨n, s, ran, stopped, (rounds_le ran).trans
    (Nat.succ_le_succ (length_le_ncard finite (order_nodup ran) (sound ran)))⟩

/-- **The process stops if and only if there are finitely many answers.** -/
theorem stops_iff {t : Tree A} :
    (∃ n s, (process t).run n (start t) = some s ∧ (process t).next s = none) ↔ (answers t).Finite := by
  refine ⟨fun ⟨_, s, ran, stopped⟩ => ?_, fun finite => ?_⟩
  · rw [← exact ran stopped]
    exact s.order.finite_toSet
  · obtain ⟨n, s, ran, stopped, -⟩ := stops finite
    exact ⟨n, s, ran, stopped⟩

end Mettapedia.Machines.Tables
