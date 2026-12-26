module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Range
public import Mathlib.Tactic.Ring

/-!
# Messages handed along a line

Rules wait in a line for messages, each rule for messages that it accepts. Some take what they accept, so
that nobody else has it, and others only read it; some are done after the first message, and others go on.
Whoever tells the rules of a new message need not tell all of them. It can ask the first, and the next one
only if the message is still there. How many looks does that save, can a wake-up be lost by it, and in which
order must the rules be asked so that the outcome does not depend on how fast anybody is?

## Model

* Rules and messages are numbered; who has waited longer, and what came earlier, has the smaller number.
  `Rules` says who accepts what, who takes, and who is done after one.
* A look is a pair of a rule and a message. A `schedule` is a list of looks, in the order in which they are
  decided, by any number of workers. A look serves the rule with the message if the rule accepts it, is not
  done and finds it there (`step`, `outcome`).

## Nothing is lost if everybody is asked who can still use it

* `nobody_left`: after **any** schedule, a rule that waits does not accept a message that is still there, if
  the two were looked at together at some time. The order of the looks plays no part.
* `gone_is_gone`: once a message is taken, or a rule is done, further looks at them change nothing and need
  not be made. So a message may stop at the rule that takes it.
* `one_is_enough`: in particular one telling is enough if whoever is told takes the message. This is the
  condition under which Lampson and Redell (*Experience with processes and monitors in Mesa*, 1980,
  section 4.1) prefer NOTIFY, which wakes one, to BROADCAST, which wakes all: that any waiting process can
  respond properly.
* `Controls.first_only_loses`: otherwise it must go on when a rule declines it. If only the first rule in
  the line is told, a message that this rule declines is never seen by the next, which accepts it.

## What it costs

* `asks_le`: with rules that take, `n` messages need at most `n` looks and one more for each time that a
  rule declines.
* `allTold_staying`: if `m` rules stay after a message, telling all costs `m * n` looks.
* `allTold_receivers`, `asks_receivers`: if `n` rules each take one of `n` messages and accept every
  message, telling all that wait costs `n (n + 1) / 2` looks, and handing on costs `n`.

## Which order makes the outcome certain

* `Serves`: the fair outcome. A rule is served with a message that it accepts, unless it was done with an
  earlier message or somebody before it in the line took it. `serves_unique`: there is just one such
  relation. Where every rule takes one message it is the stable matching of Gale and Shapley (*College
  admissions and the stability of marriage*, 1962) for the case that both sides prefer who has waited
  longer (`nobody_blocked`).
* `InOrder`: a rule that is done after one message is asked about the earlier ones first; and about one
  message the rules are asked in the order of the line, except that rules that only read need not wait for
  each other.
* `outcome_inOrder`: **every schedule in this order has the fair outcome** for the pairs it looks at. So the
  outcome depends on the two orders of arrival alone, and not on the number of workers, on how long a look
  takes, or on whether the rule or the message was there first (`same_outcome`, `message_or_rule_first`).
* `Controls.passing_changes`: handing a message past a rule that is still busy with an earlier one loses no
  wake-up, and gives the message to another rule than the fair one.
* `Controls.reader_after_taker`, `Controls.later_message_first`: so does asking a taker before a reader that
  stands before it, and asking a rule that is done after one message about a later message first.

## Nobody waits for those who come later

* `older_suffice`, `outcome_older`: a look has to wait only for looks at rules and messages that are at least
  as old, and only they decide it.
* `older_can_go`, `older_le`: as long as the rule `r` has not been asked about the message `x`, one of these
  looks can be made at once, and if nobody is asked twice about the same there are at most
  `(r + 1) * (x + 1) - 1` of them before its own. So nobody starves, whatever arrives.

## Scope

A look concerns one message. Rules that need several messages at once, or that wait for something to be
absent, are not served by pairs; for them the line of `WaitingLine` decides, turn by turn.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.Notification.HandingOn

/-- Rules that wait for messages. Rules and messages are numbered by age. -/
structure Rules where
  /-- The rule can use the message. -/
  accepts : ℕ → ℕ → Bool
  /-- What the rule is served with is gone for the others. -/
  takes : ℕ → Bool
  /-- The rule is done after one message. -/
  once : ℕ → Bool

namespace Rules

variable (R : Rules)

/-- The rule still waits, and the message is still there. -/
def Free (held : Finset (ℕ × ℕ)) (r x : ℕ) : Prop :=
  (∀ p ∈ held, p.1 = r → R.once r = false) ∧ ∀ p ∈ held, p.2 = x → R.takes p.1 = false

instance (held : Finset (ℕ × ℕ)) (r x : ℕ) : Decidable (R.Free held r x) := by
  unfold Free; infer_instance

/-- One look: the rule is served if it still waits, the message is still there, and it accepts it. -/
def step (held : Finset (ℕ × ℕ)) (p : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  if R.accepts p.1 p.2 = true ∧ R.Free held p.1 p.2 then insert p held else held

/-- Who has been served with what after some looks. -/
def outcomeFrom (held : Finset (ℕ × ℕ)) (schedule : List (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  schedule.foldl R.step held

/-- Who is served with what by a schedule. -/
def outcome (schedule : List (ℕ × ℕ)) : Finset (ℕ × ℕ) := R.outcomeFrom ∅ schedule

theorem step_grows (held : Finset (ℕ × ℕ)) (p : ℕ × ℕ) : held ⊆ R.step held p := by
  unfold step
  split_ifs
  · exact Finset.subset_insert p held
  · exact Finset.Subset.refl held

theorem outcomeFrom_grows (held : Finset (ℕ × ℕ)) (schedule : List (ℕ × ℕ)) :
    held ⊆ R.outcomeFrom held schedule := by
  induction schedule generalizing held with
  | nil => exact Finset.Subset.refl held
  | cons p rest ih => exact (R.step_grows held p).trans (ih _)

variable {R}

theorem Free.anti {held more : Finset (ℕ × ℕ)} {r x : ℕ} (free : R.Free more r x) (le : held ⊆ more) :
    R.Free held r x :=
  ⟨fun p member => free.1 p (le member), fun p member => free.2 p (le member)⟩

variable (R)

/-! ## Nothing is lost -/

/-- **No wake-up is lost, in whatever order the looks are made.** If a rule and a message were looked at
together, then afterwards the rule has been served with it, or is done, or the message is gone, or the rule
does not accept it. -/
theorem nobody_left {schedule : List (ℕ × ℕ)} {r x : ℕ} (looked : (r, x) ∈ schedule)
    (accepted : R.accepts r x = true) (free : R.Free (R.outcome schedule) r x) :
    (r, x) ∈ R.outcome schedule := by
  suffices ∀ (held : Finset (ℕ × ℕ)), R.Free (R.outcomeFrom held schedule) r x →
      (r, x) ∈ R.outcomeFrom held schedule from this ∅ free
  clear free
  induction schedule with
  | nil => simp at looked
  | cons p rest ih =>
      intro held free
      rcases List.mem_cons.mp looked with rfl | later
      · have now : R.Free held r x :=
          free.anti ((R.step_grows held (r, x)).trans (R.outcomeFrom_grows _ rest))
        refine R.outcomeFrom_grows _ rest ?_
        rw [step, ite_eq_left ⟨accepted, now⟩]
        exact Finset.mem_insert_self _ _
      · exact ih later _ free

/-- **What is taken is gone, and who is done is done**: further looks change nothing. -/
theorem gone_is_gone {held : Finset (ℕ × ℕ)} {r x : ℕ} (over : ¬ R.Free held r x) :
    R.step held (r, x) = held := by
  rw [step, ite_eq_right]
  exact fun both => over both.2

/-- **If whoever is told takes the message, one telling is enough**: nobody else in the line need be asked
about it. -/
theorem one_is_enough {held : Finset (ℕ × ℕ)} {r x : ℕ} (takes : R.takes r = true)
    (accepted : R.accepts r x = true) (free : R.Free held r x) (q : ℕ) :
    R.step (R.step held (r, x)) (q, x) = R.step held (r, x) := by
  refine R.gone_is_gone fun still => ?_
  have served : (r, x) ∈ R.step held (r, x) := by
    rw [step, ite_eq_left ⟨accepted, free⟩]
    exact Finset.mem_insert_self _ _
  have := still.2 (r, x) served rfl
  rw [takes] at this
  exact Bool.noConfusion this

/-! ## What it costs -/

/-- The looks at which the rule still waits and the message is still there. The others need not be made. -/
def asksFrom (held : Finset (ℕ × ℕ)) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: rest => (if R.Free held p.1 p.2 then 1 else 0) + asksFrom (R.step held p) rest

/-- The looks at which such a rule declines the message. -/
def declinesFrom (held : Finset (ℕ × ℕ)) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: rest =>
      (if R.Free held p.1 p.2 ∧ R.accepts p.1 p.2 = false then 1 else 0) +
        declinesFrom (R.step held p) rest

/-- The looks that a schedule needs. -/
def asks (schedule : List (ℕ × ℕ)) : ℕ := R.asksFrom ∅ schedule

/-- How often a rule declines in it. -/
def declines (schedule : List (ℕ × ℕ)) : ℕ := R.declinesFrom ∅ schedule

theorem asksFrom_eq (allTake : ∀ r, R.takes r = true) (held : Finset (ℕ × ℕ))
    (schedule : List (ℕ × ℕ)) :
    held.card + R.asksFrom held schedule =
      (R.outcomeFrom held schedule).card + R.declinesFrom held schedule := by
  induction schedule generalizing held with
  | nil => rfl
  | cons p rest ih =>
      have next := ih (R.step held p)
      simp only [asksFrom, declinesFrom, outcomeFrom, List.foldl_cons] at next ⊢
      by_cases free : R.Free held p.1 p.2
      · cases accepted : R.accepts p.1 p.2 with
        | true =>
            have new : p ∉ held := fun member => by
              have := free.2 p member rfl
              rw [allTake] at this
              exact Bool.noConfusion this
            have grown : (R.step held p).card = held.card + 1 := by
              rw [step, ite_eq_left ⟨accepted, free⟩, Finset.card_insert_of_notMem new]
            rw [grown] at next
            simp only [free, ite_true, Bool.true_eq_false, and_false, ite_false]
            omega
        | false =>
            have same : R.step held p = held := by
              rw [step, ite_eq_right]
              rw [accepted]
              exact fun both => Bool.noConfusion both.1
            rw [same] at next ⊢
            simp only [free, ite_true, and_self]
            omega
      · have same : R.step held p = held := R.gone_is_gone free
        rw [same] at next ⊢
        simp only [free, ite_false, false_and]
        omega

/-- A message that is taken is taken once. -/
theorem taken_once {schedule : List (ℕ × ℕ)} {q r x : ℕ} (takes : R.takes q = true)
    (one : (q, x) ∈ R.outcome schedule) (other : (r, x) ∈ R.outcome schedule)
    (takes' : R.takes r = true) : q = r := by
  suffices ∀ held : Finset (ℕ × ℕ),
      (∀ q r, R.takes q = true → R.takes r = true → (q, x) ∈ held → (r, x) ∈ held → q = r) →
      ∀ q r, R.takes q = true → R.takes r = true → (q, x) ∈ R.outcomeFrom held schedule →
        (r, x) ∈ R.outcomeFrom held schedule → q = r from
    this ∅ (by simp) q r takes takes' one other
  clear one other takes takes'
  induction schedule with
  | nil => exact fun _ unique => unique
  | cons p rest ih =>
      intro held unique
      refine ih _ fun q r takes takes' one other => ?_
      unfold step at one other
      split_ifs at one other with served
      · rcases Finset.mem_insert.mp one with new | old <;> rcases Finset.mem_insert.mp other with new' | old'
        · exact (Prod.mk.inj (new.trans new'.symm)).1
        · subst new
          have := served.2.2 (r, x) old' rfl
          rw [takes'] at this
          exact Bool.noConfusion this
        · subst new'
          have := served.2.2 (q, x) old rfl
          rw [takes] at this
          exact Bool.noConfusion this
        · exact unique q r takes takes' old old'
      · exact unique q r takes takes' one other

theorem outcomeFrom_sub (held : Finset (ℕ × ℕ)) (schedule : List (ℕ × ℕ)) :
    ∀ p ∈ R.outcomeFrom held schedule, p ∈ held ∨ p ∈ schedule := by
  induction schedule generalizing held with
  | nil => exact fun p member => .inl member
  | cons q rest ih =>
      intro p member
      rcases ih _ p member with before | later
      · unfold step at before
        split_ifs at before
        · rcases Finset.mem_insert.mp before with rfl | before
          · exact .inr List.mem_cons_self
          · exact .inl before
        · exact .inl before
      · exact .inr (List.mem_cons_of_mem q later)

/-- **At most one look for each message, and one more for each time that a rule declines.** -/
theorem asks_le (allTake : ∀ r, R.takes r = true) {schedule : List (ℕ × ℕ)} {n : ℕ}
    (few : ∀ p ∈ schedule, p.2 < n) : R.asks schedule ≤ n + R.declines schedule := by
  have count := R.asksFrom_eq allTake ∅ schedule
  have served : (R.outcome schedule).card ≤ n := by
    rw [← Finset.card_range n]
    refine Finset.card_le_card_of_injOn Prod.snd (fun p member => ?_) ?_
    · refine Finset.mem_coe.mpr (Finset.mem_range.mpr (few p ?_))
      exact (R.outcomeFrom_sub ∅ schedule p member).resolve_left (Finset.notMem_empty p)
    · rintro ⟨q, x⟩ one ⟨r, y⟩ other same
      have same : x = y := same
      subst same
      rw [R.taken_once (allTake q) one other (allTake r)]
  simp only [Finset.card_empty, Nat.zero_add] at count
  simp only [asks, declines, outcome] at served ⊢
  omega

/-! ## The fair outcome -/

/-- **The fair outcome**: a rule is served with a message that it accepts, unless it was done with an earlier
one, or somebody before it in the line took it. -/
def Serves (r x : ℕ) : Prop :=
  R.accepts r x = true ∧ (R.once r = true → ∀ y, (_ : y < x) → ¬ Serves r y) ∧
    ∀ q, (_ : q < r) → R.takes q = true → ¬ Serves q x
termination_by r + x

theorem serves_iff (r x : ℕ) :
    R.Serves r x ↔ R.accepts r x = true ∧ (R.once r = true → ∀ y < x, ¬ R.Serves r y) ∧
      ∀ q < r, R.takes q = true → ¬ R.Serves q x := by
  rw [Serves]

/-- There is only one relation that is fair in this sense. -/
theorem serves_unique {serves : ℕ → ℕ → Prop}
    (fair : ∀ r x, serves r x ↔ R.accepts r x = true ∧ (R.once r = true → ∀ y < x, ¬ serves r y) ∧
      ∀ q < r, R.takes q = true → ¬ serves q x) (r x : ℕ) : serves r x ↔ R.Serves r x := by
  induction size : r + x using Nat.strong_induction_on generalizing r x with
  | _ size' ih =>
      subst size
      rw [fair, serves_iff]
      refine and_congr_right fun _ => and_congr ?_ ?_
      · exact imp_congr_right fun _ => forall₂_congr fun y less => not_congr (ih _ (by omega) r y rfl)
      · exact forall₂_congr fun q less => imp_congr_right fun _ => not_congr (ih _ (by omega) q x rfl)

/-- Where every rule takes one message, nobody could do better: a rule and a message that it accepts are
paired, or one of the two is paired with somebody older. -/
theorem nobody_blocked {r x : ℕ} (accepted : R.accepts r x = true) :
    R.Serves r x ∨ (∃ y < x, R.Serves r y) ∨ ∃ q < r, R.Serves q x := by
  by_contra blocked
  simp only [not_or, not_exists, not_and] at blocked
  exact blocked.1 ((R.serves_iff r x).mpr
    ⟨accepted, fun _ y less => blocked.2.1 y less, fun q less _ => blocked.2.2 q less⟩)

/-! ## The order that makes the outcome certain -/

/-- The looks that have to be decided before that at the rule `r` and the message `x`: at the earlier
messages, if the rule is done after one; and at the same message by those before it in the line, except of
a reader by a reader. -/
def Prepared (looked : List (ℕ × ℕ)) (r x : ℕ) : Prop :=
  (R.once r = true → ∀ y < x, (r, y) ∈ looked) ∧
    ∀ q < r, (R.takes q = true ∨ R.takes r = true) → (q, x) ∈ looked

/-- Every look comes after those that have to be decided before it. -/
def InOrder (schedule : List (ℕ × ℕ)) : Prop :=
  ∀ before r x after, schedule = before ++ (r, x) :: after → R.Prepared before r x

theorem inOrder_nil : R.InOrder [] := fun before r x after same => by simp at same

theorem inOrder_snoc {schedule : List (ℕ × ℕ)} {r x : ℕ} :
    R.InOrder (schedule ++ [(r, x)]) ↔ R.InOrder schedule ∧ R.Prepared schedule r x := by
  constructor
  · intro ordered
    refine ⟨fun before q y after same => ordered before q y (after ++ [(r, x)]) ?_,
      ordered schedule r x [] rfl⟩
    rw [same, List.append_assoc, List.cons_append]
  · rintro ⟨ordered, prepared⟩ before q y after same
    rcases List.eq_nil_or_concat after with rfl | ⟨after, last, rfl⟩
    · obtain ⟨rfl, last⟩ := List.append_inj' same rfl
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.head_eq_of_cons_eq last)
      exact prepared
    · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at same
      exact ordered before q y after (List.append_inj' same rfl).1

/-- **Every schedule in this order has the fair outcome.** Who is served with what does not depend on the
number of workers or on how long anybody takes. -/
theorem outcome_inOrder {schedule : List (ℕ × ℕ)} (ordered : R.InOrder schedule) (r x : ℕ) :
    (r, x) ∈ R.outcome schedule ↔ (r, x) ∈ schedule ∧ R.Serves r x := by
  induction schedule using List.reverseRecOn generalizing r x with
  | nil => simp [outcome, outcomeFrom]
  | append_singleton schedule last ih =>
      obtain ⟨r₀, x₀⟩ := last
      obtain ⟨earlier, prepared⟩ := R.inOrder_snoc.mp ordered
      have ih := ih earlier
      have next : R.outcome (schedule ++ [(r₀, x₀)]) = R.step (R.outcome schedule) (r₀, x₀) := by
        simp [outcome, outcomeFrom]
      -- a look that serves is fair
      have fair : R.accepts r₀ x₀ = true → R.Free (R.outcome schedule) r₀ x₀ → R.Serves r₀ x₀ := by
        intro accepted free
        refine (R.serves_iff r₀ x₀).mpr ⟨accepted, fun one y less served => ?_, fun q less takes served => ?_⟩
        · have := free.1 (r₀, y) ((ih r₀ y).mpr ⟨prepared.1 one y less, served⟩) rfl
          rw [one] at this
          exact Bool.noConfusion this
        · have := free.2 (q, x₀) ((ih q x₀).mpr ⟨prepared.2 q less (.inl takes), served⟩) rfl
          rw [takes] at this
          exact Bool.noConfusion this
      -- who is to be served is served now, or was before
      have now : R.Serves r₀ x₀ → (r₀, x₀) ∈ R.outcome schedule ∨
          R.accepts r₀ x₀ = true ∧ R.Free (R.outcome schedule) r₀ x₀ := by
        intro served
        by_cases before : (r₀, x₀) ∈ schedule
        · exact .inl ((ih r₀ x₀).mpr ⟨before, served⟩)
        obtain ⟨accepted, first, foremost⟩ := (R.serves_iff r₀ x₀).mp served
        refine .inr ⟨accepted, fun p member same => ?_, fun p member same => ?_⟩
        · obtain ⟨q, y⟩ := p
          have same : q = r₀ := same
          subst same
          obtain ⟨looked, servedToo⟩ := (ih q y).mp member
          by_contra notFalse
          have one : R.once q = true := by simpa using notFalse
          rcases lt_trichotomy y x₀ with less | rfl | more
          · exact first one y less servedToo
          · exact before looked
          · obtain ⟨early, late, rfl⟩ := List.append_of_mem looked
            exact before (List.mem_append_left _ ((earlier early q y late rfl).1 one x₀ more))
        · obtain ⟨q, y⟩ := p
          have same : y = x₀ := same
          subst same
          obtain ⟨looked, servedToo⟩ := (ih q y).mp member
          by_contra notFalse
          have takes : R.takes q = true := by simpa using notFalse
          rcases lt_trichotomy q r₀ with less | rfl | more
          · exact foremost q less takes servedToo
          · exact before looked
          · obtain ⟨early, late, rfl⟩ := List.append_of_mem looked
            exact before (List.mem_append_left _ ((earlier early q y late rfl).2 r₀ more (.inr takes)))
      rw [next]
      simp only [List.mem_append, List.mem_singleton]
      constructor
      · intro member
        unfold step at member
        split_ifs at member with served
        · rcases Finset.mem_insert.mp member with same | member
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
            exact ⟨.inr rfl, fair served.1 served.2⟩
          · exact ⟨.inl ((ih r x).mp member).1, ((ih r x).mp member).2⟩
        · exact ⟨.inl ((ih r x).mp member).1, ((ih r x).mp member).2⟩
      · rintro ⟨looked | same, served⟩
        · exact R.step_grows _ _ ((ih r x).mpr ⟨looked, served⟩)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
          rcases now served with before | free
          · exact R.step_grows _ _ before
          · rw [step, ite_eq_left free]
            exact Finset.mem_insert_self _ _

/-- Two schedules in this order that make the same looks have the same outcome. -/
theorem same_outcome {one other : List (ℕ × ℕ)} (ordered : R.InOrder one) (ordered' : R.InOrder other)
    (same : ∀ p, p ∈ one ↔ p ∈ other) : R.outcome one = R.outcome other := by
  ext ⟨r, x⟩
  rw [R.outcome_inOrder ordered, R.outcome_inOrder ordered', same]

/-! ## Nobody waits for those who come later -/

/-- **Without the looks at younger rules and at later messages a schedule is still in order**: no look has
to wait for them. -/
theorem older_suffice {schedule : List (ℕ × ℕ)} (ordered : R.InOrder schedule) (r x : ℕ) :
    R.InOrder (schedule.filter fun p => p.1 ≤ r ∧ p.2 ≤ x) := by
  induction schedule using List.reverseRecOn with
  | nil => exact R.inOrder_nil
  | append_singleton schedule last ih =>
      obtain ⟨q, y⟩ := last
      obtain ⟨earlier, prepared⟩ := R.inOrder_snoc.mp ordered
      rw [List.filter_append]
      by_cases older : q ≤ r ∧ y ≤ x
      · rw [List.filter_singleton,
          show decide ((q, y).1 ≤ r ∧ (q, y).2 ≤ x) = true from decide_eq_true older, Bool.cond_true]
        refine R.inOrder_snoc.mpr ⟨ih earlier, fun once z less => ?_, fun p less takes => ?_⟩
        · exact List.mem_filter.mpr ⟨prepared.1 once z less, by simpa using ⟨older.1, by omega⟩⟩
        · exact List.mem_filter.mpr ⟨prepared.2 p less takes, by simpa using ⟨by omega, older.2⟩⟩
      · rw [List.filter_singleton,
          show decide ((q, y).1 ≤ r ∧ (q, y).2 ≤ x) = false from decide_eq_false older, Bool.cond_false,
          List.append_nil]
        exact ih earlier

/-- And they change nothing for the older ones. -/
theorem outcome_older {schedule : List (ℕ × ℕ)} (ordered : R.InOrder schedule) (r x : ℕ) :
    (r, x) ∈ R.outcome (schedule.filter fun p => p.1 ≤ r ∧ p.2 ≤ x) ↔ (r, x) ∈ R.outcome schedule := by
  rw [R.outcome_inOrder (R.older_suffice ordered r x), R.outcome_inOrder ordered]
  simp

/-- **Somebody who is not younger can always be asked now**: as long as a rule has not been asked about a
message, there is a look at a rule and a message at least as old for which nothing is left to wait for. -/
theorem older_can_go {schedule : List (ℕ × ℕ)} {r x : ℕ} (waits : (r, x) ∉ schedule) :
    ∃ q ≤ r, ∃ y ≤ x, (q, y) ∉ schedule ∧ R.Prepared schedule q y := by
  classical
  have some : ∃ n, ∃ q ≤ r, ∃ y ≤ x, (q, y) ∉ schedule ∧ q + y = n :=
    ⟨r + x, r, le_rfl, x, le_rfl, waits, rfl⟩
  obtain ⟨q, qr, y, yx, missing, size⟩ := Nat.find_spec some
  refine ⟨q, qr, y, yx, missing, fun _ z less => ?_, fun p less _ => ?_⟩
  · by_contra absent
    exact Nat.find_min some (m := q + z) (by omega) ⟨q, qr, z, by omega, absent, rfl⟩
  · by_contra absent
    exact Nat.find_min some (m := p + y) (by omega) ⟨p, by omega, y, yx, absent, rfl⟩

/-- **And there are only so many of them**: whoever is not asked twice about the same message leaves at most
`(r + 1) * (x + 1) - 1` looks to be made before that at the rule `r` and the message `x`, however many
rules and messages come later. -/
theorem older_le {schedule : List (ℕ × ℕ)} (single : schedule.Nodup) {r x : ℕ}
    (waits : (r, x) ∉ schedule) :
    (schedule.filter fun p => p.1 ≤ r ∧ p.2 ≤ x).length ≤ (r + 1) * (x + 1) - 1 := by
  classical
  have sub : (schedule.filter fun p => p.1 ≤ r ∧ p.2 ≤ x).toFinset ⊆
      (Finset.range (r + 1) ×ˢ Finset.range (x + 1)).erase (r, x) := by
    rintro ⟨q, y⟩ member
    obtain ⟨looked, older⟩ := List.mem_filter.mp (List.mem_toFinset.mp member)
    have older : q ≤ r ∧ y ≤ x := by simpa using older
    refine Finset.mem_erase.mpr ⟨fun same => waits (same ▸ looked), ?_⟩
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  have count := Finset.card_le_card sub
  rwa [List.toFinset_card_of_nodup (single.filter _), Finset.card_erase_of_mem (by simp),
    Finset.card_product, Finset.card_range, Finset.card_range] at count

/-- Each message goes along the line, one after the other: `m` rules and `n` messages. -/
def byMessage (m n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun x => (List.range m).map fun r => (r, x)

/-- Each rule goes through the messages, one rule after the other. -/
def byRule (m n : ℕ) : List (ℕ × ℕ) :=
  (List.range m).flatMap fun r => (List.range n).map fun x => (r, x)

theorem mem_byMessage {m n r x : ℕ} : (r, x) ∈ byMessage m n ↔ r < m ∧ x < n := by
  simp [byMessage]
  tauto

theorem mem_byRule {m n r x : ℕ} : (r, x) ∈ byRule m n ↔ r < m ∧ x < n := by
  simp [byRule]

theorem byMessage_inOrder (m n : ℕ) : R.InOrder (byMessage m n) := by
  induction n with
  | zero => exact R.inOrder_nil
  | succ n ih =>
      have split : byMessage m (n + 1) = byMessage m n ++ (List.range m).map fun r => (r, n) := by
        simp [byMessage, List.range_succ]
      rw [split]
      suffices ∀ k ≤ m, R.InOrder (byMessage m n ++ (List.range k).map fun r => (r, n)) from this m le_rfl
      intro k
      induction k with
      | zero => exact fun _ => by simpa using ih
      | succ k step =>
          intro few
          rw [List.range_succ, List.map_append, List.map_singleton, ← List.append_assoc]
          refine R.inOrder_snoc.mpr ⟨step (by omega), fun _ y less => ?_, fun q less _ => ?_⟩
          · exact List.mem_append_left _ (mem_byMessage.mpr ⟨by omega, less⟩)
          · exact List.mem_append_right _ (List.mem_map.mpr ⟨q, List.mem_range.mpr less, rfl⟩)

theorem byRule_inOrder (m n : ℕ) : R.InOrder (byRule m n) := by
  induction m with
  | zero => exact R.inOrder_nil
  | succ m ih =>
      have split : byRule (m + 1) n = byRule m n ++ (List.range n).map fun x => (m, x) := by
        simp [byRule, List.range_succ]
      rw [split]
      suffices ∀ k ≤ n, R.InOrder (byRule m n ++ (List.range k).map fun x => (m, x)) from this n le_rfl
      intro k
      induction k with
      | zero => exact fun _ => by simpa using ih
      | succ k step =>
          intro few
          rw [List.range_succ, List.map_append, List.map_singleton, ← List.append_assoc]
          refine R.inOrder_snoc.mpr ⟨step (by omega), fun _ y less => ?_, fun q less _ => ?_⟩
          · exact List.mem_append_right _ (List.mem_map.mpr ⟨y, List.mem_range.mpr less, rfl⟩)
          · exact List.mem_append_left _ (mem_byRule.mpr ⟨less, by omega⟩)

/-- **Whether each message goes along the line of the rules, or each rule goes through the messages, the
same rule gets the same message.** -/
theorem message_or_rule_first (m n : ℕ) : R.outcome (byMessage m n) = R.outcome (byRule m n) :=
  R.same_outcome (R.byMessage_inOrder m n) (R.byRule_inOrder m n) fun ⟨r, x⟩ => by
    rw [mem_byMessage, mem_byRule]

open scoped Classical in
/-- The looks that are made if of each message all rules are told that still wait: `m` rules and `n`
messages. -/
noncomputable def allTold (m n : ℕ) : ℕ :=
  ∑ x ∈ Finset.range n, ((Finset.range m).filter fun r => R.once r = true → ∀ y < x, ¬ R.Serves r y).card

/-- With `m` rules that stay after a message, telling all costs `m * n` looks for `n` messages. -/
theorem allTold_staying (stays : ∀ r, R.once r = false) (m n : ℕ) : R.allTold m n = m * n := by
  simp [allTold, stays, Nat.mul_comm]

/-- Rules of which each takes one message and accepts every message. -/
def receivers : Rules := ⟨fun _ _ => true, fun _ => true, fun _ => true⟩

/-- The rule that has waited longest gets the message that came first, and so on. -/
theorem receivers_serves (r x : ℕ) : receivers.Serves r x ↔ r = x := by
  refine (receivers.serves_unique (serves := fun r x => r = x) (fun r x => ?_) r x).symm
  constructor
  · rintro rfl
    exact ⟨rfl, fun _ y less same => absurd same less.ne', fun q less _ same => absurd same less.ne⟩
  · rintro ⟨-, first, foremost⟩
    rcases lt_trichotomy r x with less | same | more
    · exact absurd rfl (first rfl r less)
    · exact same
    · exact absurd rfl (foremost x more rfl)

open scoped Classical in
/-- **Telling all**: `n` messages for `n` receivers cost `1 + 2 + … + n` looks. -/
theorem allTold_receivers (n : ℕ) : 2 * receivers.allTold n n = n * (n + 1) := by
  have waiting : ∀ x ∈ Finset.range n,
      ((Finset.range n).filter fun r => receivers.once r = true → ∀ y < x, ¬ receivers.Serves r y).card =
        n - x := by
    intro x _
    have same : ((Finset.range n).filter fun r =>
        receivers.once r = true → ∀ y < x, ¬ receivers.Serves r y) = Finset.Ico x n := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range, receivers_serves, Finset.mem_Ico]
      constructor
      · rintro ⟨less, waits⟩
        refine ⟨?_, less⟩
        by_contra early
        exact waits rfl r (by omega) rfl
      · rintro ⟨late, less⟩
        exact ⟨less, fun _ y before same => by omega⟩
    rw [same, Nat.card_Ico]
  rw [allTold, Finset.sum_congr rfl waiting]
  clear waiting
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Finset.sum_range_succ']
      simp only [Nat.reduceSubDiff, Nat.sub_zero]
      rw [Nat.mul_add, ih]
      ring

theorem declinesFrom_eq_zero (all : ∀ r x, R.accepts r x = true) (held : Finset (ℕ × ℕ))
    (schedule : List (ℕ × ℕ)) : R.declinesFrom held schedule = 0 := by
  induction schedule generalizing held with
  | nil => rfl
  | cons p rest ih => simp [declinesFrom, all, ih]

/-- **Handing on**: `n` messages for `n` receivers cost `n` looks. -/
theorem asks_receivers (n : ℕ) : receivers.asks (byMessage n n) = n := by
  have count := receivers.asksFrom_eq (fun _ => rfl) ∅ (byMessage n n)
  rw [receivers.declinesFrom_eq_zero (fun _ _ => rfl)] at count
  have served : receivers.outcomeFrom ∅ (byMessage n n) = (Finset.range n).image fun i => (i, i) := by
    ext ⟨r, x⟩
    refine (receivers.outcome_inOrder (receivers.byMessage_inOrder n n) r x).trans ?_
    rw [mem_byMessage, receivers_serves]
    simp only [Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨less, -⟩, rfl⟩
      exact ⟨r, less, rfl, rfl⟩
    · rintro ⟨i, less, rfl, rfl⟩
      exact ⟨⟨less, less⟩, rfl⟩
  rw [served, Finset.card_image_of_injective _ fun i j same => (Prod.mk.inj same).1,
    Finset.card_range] at count
  simpa [asks] using count

end Rules

/-! ## Controls -/

namespace Controls

open Rules

/-- Rule `0` declines everything, rule `1` accepts everything. -/
def picky : Rules := ⟨fun r _ => r == 1, fun _ => true, fun _ => true⟩

/-- **Telling only the first loses a wake-up**: rule `0` declines the message, rule `1` waits, accepts it, and
is not served. Handed on, the message serves it. -/
theorem first_only_loses :
    (picky.accepts 1 0 = true ∧ picky.Free (picky.outcome [(0, 0)]) 1 0 ∧
        (1, 0) ∉ picky.outcome [(0, 0)]) ∧
      (1, 0) ∈ picky.outcome [(0, 0), (1, 0)] := by
  decide

/-- Both rules accept message `1` alone. -/
def second : Rules := ⟨fun _ x => x == 1, fun _ => true, fun _ => true⟩

/-- **Passing a busy rule changes the outcome**: while rule `0` still looks at message `0`, message `1` is
handed past it to rule `1`. All have looked at all, and nobody waits for a message that is there. But by the
order of the line message `1` is for rule `0`. -/
theorem passing_changes :
    second.outcome [(0, 0), (1, 1), (0, 1), (1, 0)] = {(1, 1)} ∧
      second.outcome (byMessage 2 2) = {(0, 1)} := by
  decide

/-- Rule `0` reads and rule `1` takes. -/
def readerThenTaker : Rules := ⟨fun _ _ => true, fun r => r == 1, fun _ => true⟩

/-- **A taker that is asked before a reader that stands before it** takes the message from it. -/
theorem reader_after_taker :
    readerThenTaker.outcome [(1, 0), (0, 0)] = {(1, 0)} ∧
      readerThenTaker.outcome (byMessage 2 1) = {(0, 0), (1, 0)} := by
  decide

/-- A rule that is done after one message and is asked about a later one first gets the later one. -/
theorem later_message_first :
    receivers.outcome [(0, 1), (0, 0)] = {(0, 1)} ∧ receivers.outcome (byMessage 1 2) = {(0, 0)} := by
  decide

/-- Rules that only read and go on. -/
def readers : Rules := ⟨fun _ _ => true, fun _ => false, fun _ => false⟩

/-- Readers need not wait for each other: every schedule for them is in order. -/
theorem readers_inOrder (schedule : List (ℕ × ℕ)) : readers.InOrder schedule :=
  fun _ _ _ _ _ => ⟨fun once => Bool.noConfusion once,
    fun _ _ takes => takes.elim (fun takes => Bool.noConfusion takes) fun takes => Bool.noConfusion takes⟩

end Controls

end Mettapedia.GSLT.Coordination.Notification.HandingOn
