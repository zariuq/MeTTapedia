module

public import Mettapedia.Machines.Cursor.OrderedReturnLoans

/-!
# Where an ordered consumer commits

A push of a test across an acceptance boundary can leave the visible
reply unchanged and still change a later pull. The receiver can take the
occurrence and then match, or decline the loan when the match fails.
Both policies use the same physical reader, including its possible
one-item read ahead. A finite list of selectors need not all be the same.

For a fixed list of requests, agreement on the number of successes plus
the final suffix length suffices to obtain agreement on every prefix.
The test is pure. A program that can change the reader during the match
would need a separate noninterference or version argument.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.ReturnMatching

open OrderedReturnLoans

variable {State Item Cause Result : Type}

inductive When where
  | before
  | after

def consumes (policy : When) (answer : Option Result) : Bool :=
  match policy with
  | .before => true
  | .after => answer.isSome

/-- Independent specification on the ordered suffix. -/
def attempt (policy : When) (test : Item → Option Result) :
    List Item → Option Result × List Item
  | [] => (none, [])
  | x :: xs =>
    let reply := test x
    (reply, if consumes policy reply then xs else x :: xs)

def step (r : Read State Item Cause) (policy : When) (test : Item → Option Result)
    (loan : Loan State Item) : Option Result × Loan State Item :=
  match borrow r loan with
  | .error _ => (none, loan)
  | .ok (x, offered) =>
    let answer := test x
    (answer, (commit r offered (consumes policy answer) (position r loan)).2)

variable (r : Read State Item Cause)

theorem step_refines {s : State} {loan : Loan State Item} (rel : Related r s loan)
    (policy : When) (test : Item → Option Result) :
    let actual := step r policy test loan
    let expected := attempt policy test (r.view s).1
    actual.1 = expected.1 ∧
      ∃ next, Related r next actual.2 ∧ r.view next = (expected.2, (r.view s).2) := by
  cases h : r.pull s with
  | error why =>
    simp only [step, borrow_exact r rel, h, Except.map, r.stopped_view h, attempt]
    exact ⟨trivial, s, rel, r.stopped_view h⟩
  | ok pair =>
    obtain ⟨x, t⟩ := pair
    simp only [step, borrow_exact r rel, h, Except.map, rel.position, r.pulled_view h, attempt]
    cases take : consumes policy (test x) with
    | false =>
      simp only [refusal_keeps_loan, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, s, .held h, r.pulled_view h⟩
    | true =>
      simp only [commit_exact r h, ↓reduceIte]
      exact ⟨trivial, t, .idle, rfl⟩

/-- The suffix and the stopping cause both survive arbitrary changes of
policy between attempts, even if an earlier selector declined a loan. -/
def run {σ : Type} (advance : When → (Item → Option Result) → σ → Option Result × σ) :
    List (When × (Item → Option Result)) → σ → List (Option Result) × σ
  | [], s => ([], s)
  | (policy, test) :: later, s =>
    let (answer, next) := advance policy test s
    let (answers, last) := run advance later next
    (answer :: answers, last)

theorem run_refines {s : State} {loan : Loan State Item} (rel : Related r s loan)
    (tests : List (When × (Item → Option Result))) :
    let actual := run (step r) tests loan
    let expected := run attempt tests (r.view s).1
    actual.1 = expected.1 ∧
      ∃ last, Related r last actual.2 ∧ r.view last = (expected.2, (r.view s).2) := by
  induction tests generalizing s loan with
  | nil => exact ⟨rfl, s, rel, rfl⟩
  | cons pair tests ih =>
    obtain ⟨policy, test⟩ := pair
    obtain ⟨head, next, nextRel, view⟩ := step_refines r rel policy test
    obtain ⟨tail, last, lastRel, rest⟩ := ih nextRel
    rw [view] at tail rest
    exact ⟨congrArg₂ List.cons head tail, last, lastRel, rest⟩

def observe (policy : When) (tests : List (Item → Option Result)) (xs : List Item) :=
  run attempt (tests.map (fun test => (policy, test))) xs

/-- Only matches at aligned positions matter. Tests after exhaustion and
items beyond the final request impose no condition. -/
def accepts : List (Item → Option Result) → List Item → Prop
  | f :: fs, x :: xs => (f x).isSome = true ∧ accepts fs xs
  | _, _ => True

def kept : List (Option Result) → Nat
  | [] => 0
  | none :: xs => kept xs
  | some _ :: xs => kept xs + 1

def accounted (seen : List (Option Result) × List Item) := kept seen.1 + seen.2.length

theorem after_conservation (tests : List (Item → Option Result)) (xs : List Item) :
    accounted (observe .after tests xs) = xs.length := by
  induction tests generalizing xs with
  | nil => simp [accounted, observe, run, kept]
  | cons f fs ih =>
    cases xs with
    | nil => exact ih []
    | cons x xs =>
      cases reply : f x with
      | none =>
        simpa [accounted, observe, run, attempt, consumes, reply, kept] using ih (x :: xs)
      | some y =>
        specialize ih xs
        simp only [accounted, observe] at ih
        simp [accounted, observe, run, attempt, consumes, reply, kept]
        omega

theorem before_bound (tests : List (Item → Option Result)) (xs : List Item) :
    accounted (observe .before tests xs) ≤ xs.length := by
  induction tests generalizing xs with
  | nil => simp [accounted, observe, run, kept]
  | cons f fs ih =>
    cases xs with
    | nil => exact ih []
    | cons x xs =>
      specialize ih xs
      simp only [accounted, observe] at ih
      cases reply : f x <;>
        simp [accounted, observe, run, attempt, consumes, reply, kept] <;> omega

/-- A numerical observer suffices. One rejected occurrence is a permanent
deficit, even if later tests happen to exhaust both readers. -/
theorem before_exact (tests : List (Item → Option Result)) (xs : List Item) :
    accounted (observe .before tests xs) = xs.length ↔ accepts tests xs := by
  induction tests generalizing xs with
  | nil => simp [accounted, observe, run, kept, accepts]
  | cons f fs ih =>
    cases xs with
    | nil =>
      have bound := before_bound (f :: fs) ([] : List Item)
      simp [accepts, Nat.eq_zero_of_le_zero bound]
    | cons x xs =>
      cases reply : f x with
      | none =>
        have bound := before_bound fs xs
        simp only [accounted, observe] at bound
        simp [accounted, observe, run, attempt, consumes, reply, kept, accepts]
        omega
      | some y =>
        simp only [accepts, reply, Option.isSome_some, true_and, ← ih]
        simp [accounted, observe, run, attempt, consumes, reply, kept]
        omega

theorem accepted_same (tests : List (Item → Option Result)) (xs : List Item)
    (ok : accepts tests xs) :
    observe .before tests xs = observe .after tests xs := by
  induction tests generalizing xs with
  | nil => rfl
  | cons f fs ih =>
    cases xs with
    | nil =>
      have tail := ih [] (by cases fs <;> simp [accepts])
      simp only [observe] at tail
      simp [observe, run, attempt, tail]
    | cons x xs =>
      obtain ⟨hit, later⟩ := ok
      have tail := ih xs later
      simp only [observe] at tail
      simp [observe, run, attempt, consumes, hit, tail]

theorem commute_iff (tests : List (Item → Option Result)) (xs : List Item) :
    observe .before tests xs = observe .after tests xs ↔ accepts tests xs :=
  ⟨fun h => (before_exact tests xs).mp (by rw [h, after_conservation]), accepted_same tests xs⟩

theorem prefix_agreement (tests : List (Item → Option Result)) (xs : List Item) (n : Nat)
    (h : observe .before tests xs = observe .after tests xs) :
    observe .before (tests.take n) xs = observe .after (tests.take n) xs := by
  rw [commute_iff] at h ⊢
  induction n generalizing tests xs with
  | zero => simp [accepts]
  | succ n ih =>
    cases tests with
    | nil => simp [accepts]
    | cons f fs =>
      cases xs with
      | nil => simp [accepts]
      | cons x xs =>
        obtain ⟨hit, later⟩ := h
        exact ⟨hit, ih fs xs later⟩

theorem rejected_same_reply_different_future :
    let test := fun x : Nat => if x = 2 then some x else none
    observe .before [test] [1,2] = ([none], [2]) ∧
    observe .after [test] [1,2] = ([none], [1,2]) ∧
    observe .before [test, test] [1,2] = ([none, some 2], []) ∧
    observe .after [test, test] [1,2] = ([none, none], [1,2]) := by
  decide +kernel

theorem final_suffix_alone_is_insufficient :
    let tests := [(fun _ : Nat => (none : Option Nat)), (fun _ => some 0)]
    (observe .before tests [7]).2 = (observe .after tests [7]).2 ∧
    (observe .before tests [7]).1 ≠ (observe .after tests [7]).1 := by
  decide +kernel

end Mettapedia.Machines.Cursor.ReturnMatching
