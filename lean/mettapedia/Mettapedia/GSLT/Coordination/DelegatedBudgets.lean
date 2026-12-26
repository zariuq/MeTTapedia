module

public import Mettapedia.GSLT.Coordination.Sagas
public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.SplitPhaseRuns

/-!
# Budgets delegated down a tree of holders

A holder of a budget passes a part of it to a helper, the helper passes a part of that to its own
helper, and so on. Any of them may be cut off at any moment, may be waiting for an outside act that
answers late or never, or may stop working. This module proves what such a tree guarantees when the
budgets are occurrences of a store and every change is one commit (`OccurrenceCommits`).

`Escrow` splits a flat pool between fixed sites. Here the sites are created during the run, each
below the holder that created it, and a site can be cut off together with everything below it.

## The tokens and the steps

A holder is its path to the root: `k :: n` was created by `n`. Four kinds of atom matter: a
**licence** of a holder, a **purse** with an amount, an amount **reserved** for an outside act under
way, and a **receipt** of an amount spent. All other atoms of the program are `other`.

`Step` lists the changes: delegate to a new holder, pay, begin an outside act, settle it, merge two
purses, revoke a licence, two clearing steps, and any commit that touches no token. A step that
spends keeps the licences of its holder and of everyone above it (`Licensed`); settling and clearing
need no licence. A step may also take, keep and make atoms that are not tokens.

## Theorems, for every executable run of steps

* **Nothing is made or lost** (`total_run`): purses, reserved amounts and receipts add up to the
  same total.
* **A budget bounds everything below it** (`held_run_le`, `spent_le_granted`): what a holder and all
  holders below it spend is at most what it was given, for every holder and in every order.
* **Cutting off** (`owed_run_le`, `spent_le_at_revocation`): after the licence of a holder is taken,
  no holder below it spends or reserves again; what they have spent can still grow only by amounts
  that were already reserved.
* **What one act must take** (`stopped_iff`): an act stops exactly the enabled payments that use
  something it takes. One licence that a whole group reads is therefore enough, and an act that
  misses one payment's licences and purse does not stop that payment.
* **Nobody below is needed to get the rest back** (`clearing_enabled`, `clearing_length_le`,
  `exists_cleared`): as long as a purse or a licence is left below a revoked holder, a clearing step
  is enabled, and in every order they come to an end; afterwards all that was neither spent nor
  reserved is above the revoked holder.
* **Payments below one licence do not hinder each other** (`payments_independent_iff`): reading a
  common licence is no conflict, so payments from different purses are independent, while
  payments from one purse clash.
* **A budget that falls with each firing bounds the number of firings** (`length_add_worth_le`),
  also for messages that split what they carry between their copies. Copying it does not
  (`Controls.copied_budget`).
* The bounds hold for runs whose attempts overlap (`spent_le_held_of_overlapping`,
  `owed_le_of_overlapping`), when every attempt is validated against the store it commits to.

## Assumptions, and what fails without them

* Every token changes hands by a `Step`. A commit that makes a purse from nothing, or gives a
  reserved amount back without taking the reservation, makes money (`Controls.refund_twice`).
* A licence is never made again for the same holder. If it is, everything below it can spend again
  (`Controls.licence_made_again`); a new name for each delegation avoids that.
* A payment keeps the licences of everyone above, not only its own (`Controls.own_licence_only`),
  and is validated when it commits, not only when it begins (`Controls.late_attempt`).
* Taking the purse of a holder does not stop those below it (`Controls.purse_only`).
* An outside act already begun is not undone by revocation. Its cost is bounded by the reservation
  only if the outside party keeps to it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.DelegatedBudgets

open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits
open Mettapedia.GSLT.Coordination.Sagas (labels_legal)

universe u v w

/-! ## What a store is worth -/

section Worth

variable {O : Type u} {R : Type v} {M : Type w} [AddCommMonoid M]

/-- What a bag of labels is worth. -/
def bagWorth (value : R → M) (bag : Multiset R) : M := (bag.map value).sum

/-- What a set of occurrences is worth. -/
def worth (label : O → R) (value : R → M) (X : Finset O) : M := bagWorth value (labels label X)

theorem bagWorth_add (value : R → M) (a b : Multiset R) :
    bagWorth value (a + b) = bagWorth value a + bagWorth value b := by
  simp [bagWorth]

theorem bagWorth_list_sum (value : R → M) (bags : List (Multiset R)) :
    bagWorth value bags.sum = (bags.map (bagWorth value)).sum := by
  induction bags with
  | nil => simp [bagWorth]
  | cons a rest ih => simp [bagWorth_add, ih]

theorem worth_eq_sum (label : O → R) (value : R → M) (X : Finset O) :
    worth label value X = ∑ o ∈ X, value (label o) := by
  unfold worth bagWorth labels
  rw [Multiset.map_map]
  rfl

/-- A value that is nowhere larger is worth no more. -/
theorem worth_le_worth (label : O → R) {small large : R → ℕ} (le : ∀ r, small r ≤ large r)
    (X : Finset O) : worth label small X ≤ worth label large X := by
  rw [worth_eq_sum, worth_eq_sum]
  exact Finset.sum_le_sum fun o _ => le (label o)

variable [DecidableEq O] [DecidableEq R] {label : O → R}

/-- **Every executable run, weighed**: what the store is worth after it, plus what was taken, equals
what the store was worth before, plus what was made. -/
theorem worth_run (value : R → M) {store : Finset O} {cs : List (Commit O R)}
    (run : Executable label store cs) :
    worth label value (fireList store cs) + (cs.map fun c => worth label value c.taken).sum =
      worth label value store + (cs.map fun c => worth label value c.made).sum := by
  have counted := congrArg (bagWorth value) (labels_legal run)
  simpa only [worth, bagWorth_add, bagWorth_list_sum, List.map_map, Function.comp_def] using counted

/-- One firing, weighed. -/
theorem worth_fire (value : R → M) {store : Finset O} {c : Commit O R}
    (enabled : Enabled label store c) :
    worth label value (fire store c) + worth label value c.taken =
      worth label value store + worth label value c.made := by
  simpa using worth_run value (Executable.cons enabled (Executable.nil _))

/-- **A value that no commit of a run raises does not rise along the run.** -/
theorem worth_run_le {value : R → ℕ} {store : Finset O} {cs : List (Commit O R)}
    (run : Executable label store cs)
    (falls : ∀ c ∈ cs, worth label value c.made ≤ worth label value c.taken) :
    worth label value (fireList store cs) ≤ worth label value store := by
  have weighed := worth_run value run
  have sums : (cs.map fun c => worth label value c.made).sum ≤
      (cs.map fun c => worth label value c.taken).sum := List.sum_le_sum falls
  omega

/-- **A value that every commit of a run keeps is constant along the run.** -/
theorem worth_run_eq {value : R → ℕ} {store : Finset O} {cs : List (Commit O R)}
    (run : Executable label store cs)
    (keeps : ∀ c ∈ cs, worth label value c.made = worth label value c.taken) :
    worth label value (fireList store cs) = worth label value store := by
  have weighed := worth_run value run
  rw [List.map_congr_left keeps] at weighed
  exact Nat.add_right_cancel weighed

/-- **A run whose commits each lower a value has no more commits than the value says**, in any order
and however many of them run at the same time. -/
theorem length_add_worth_le {value : R → ℕ} {store : Finset O} {cs : List (Commit O R)}
    (run : Executable label store cs)
    (falls : ∀ c ∈ cs, worth label value c.made + 1 ≤ worth label value c.taken) :
    cs.length + worth label value (fireList store cs) ≤ worth label value store := by
  have weighed := worth_run value run
  have sums : (cs.map fun c => worth label value c.made + 1).sum ≤
      (cs.map fun c => worth label value c.taken).sum := List.sum_le_sum falls
  rw [List.sum_map_add] at sums
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at sums
  omega

omit [DecidableEq R] in
/-- **A label that is absent and never made is never used.** -/
theorem label_unused_of_absent {r : R} {store : Finset O} {cs : List (Commit O R)}
    (run : Executable label store cs) (absent : ∀ o ∈ store, label o ≠ r)
    (never : ∀ c ∈ cs, ∀ o ∈ c.made, label o ≠ r) :
    ∀ c ∈ cs, ∀ o ∈ c.uses, label o ≠ r := by
  intro c member o used same
  exact notMem_uses_of_absent run (fun inStore => absent o inStore same)
    (fun e inRun made => never e inRun o made same) c member used

end Worth

/-! ## Tokens -/

/-- The atoms of a program that delegates budgets. A holder is its path to the root. -/
inductive Token (K : Type u) (A : Type v) where
  | licence (holder : List K)
  | purse (holder : List K) (amount : ℕ)
  | reserved (holder : List K) (amount : ℕ)
  | receipt (holder : List K) (amount : ℕ)
  | other (atom : A)
  deriving DecidableEq

section Tokens

variable {K : Type u} [DecidableEq K] {A : Type v}

namespace Token

/-- Not one of the program's other atoms. -/
def isToken : Token K A → Bool
  | .other _ => false
  | _ => true

/-- What `n` and everyone below it hold, have reserved or have spent. -/
def held (n : List K) : Token K A → ℕ
  | .purse m a => if n <:+ m then a else 0
  | .reserved m a => if n <:+ m then a else 0
  | .receipt m a => if n <:+ m then a else 0
  | _ => 0

/-- What `n` and everyone below it have reserved or spent. -/
def owed (n : List K) : Token K A → ℕ
  | .reserved m a => if n <:+ m then a else 0
  | .receipt m a => if n <:+ m then a else 0
  | _ => 0

/-- What `n` and everyone below it have spent. -/
def spent (n : List K) : Token K A → ℕ
  | .receipt m a => if n <:+ m then a else 0
  | _ => 0

/-- What `n` and everyone below it have reserved. -/
def pending (n : List K) : Token K A → ℕ
  | .reserved m a => if n <:+ m then a else 0
  | _ => 0

/-- How many clearing steps a token below `n` still needs: one for a licence, and one per level for
a purse. -/
def toClear (n : List K) : Token K A → ℕ
  | .licence m => if n <:+ m then 1 else 0
  | .purse m _ => if n <:+ m then m.length - n.length + 1 else 0
  | _ => 0

/-- Is it the licence of `n`? -/
def isLicence (n : List K) : Token K A → Bool
  | .licence m => decide (m = n)
  | _ => false

theorem isLicence_iff {n : List K} {t : Token K A} : isLicence n t = true ↔ t = .licence n := by
  cases t <;> simp [isLicence]

theorem isLicence_self (n : List K) : isLicence n (.licence n : Token K A) = true :=
  isLicence_iff.mpr rfl

theorem spent_le_owed (n : List K) (t : Token K A) : spent n t ≤ owed n t := by
  cases t <;> simp [spent, owed]

theorem owed_le_held (n : List K) (t : Token K A) : owed n t ≤ held n t := by
  cases t <;> simp [owed, held]

theorem owed_eq (n : List K) (t : Token K A) : owed n t = spent n t + pending n t := by
  cases t <;> simp [owed, spent, pending]

end Token

/-- The tokens of a bag of atoms. -/
def tokens (bag : Multiset (Token K A)) : Multiset (Token K A) := bag.filter (·.isToken = true)

omit [DecidableEq K] in
/-- A value that ignores the other atoms sees only the tokens. -/
theorem bagWorth_tokens {value : Token K A → ℕ} (ignores : ∀ a, value (.other a) = 0)
    (bag : Multiset (Token K A)) : bagWorth value (tokens bag) = bagWorth value bag := by
  induction bag using Multiset.induction with
  | empty => rfl
  | cons t rest ih =>
      by_cases token : t.isToken = true
      · rw [tokens,
          Multiset.filter_cons_of_pos (p := fun t : Token K A => t.isToken = true) _ token]
        simpa [bagWorth, tokens] using ih
      · rw [tokens,
          Multiset.filter_cons_of_neg (p := fun t : Token K A => t.isToken = true) _ token]
        have worthless : value t = 0 := by
          cases t <;> simp_all [Token.isToken]
        simpa [bagWorth, tokens, worthless] using ih

end Tokens

/-! ## Steps -/

section Steps

variable {O : Type w} {K : Type u} {A : Type v} (label : O → Token K A)

/-- `c` keeps the licence of `n` and of every holder above it. -/
def Licensed (n : List K) (c : Commit O (Token K A)) : Prop :=
  ∀ m, m <:+ n → ∃ o ∈ c.kept, label o = .licence m

/-- `c` has a query that sees that `n` has no licence. -/
def Unlicensed (n : List K) (c : Commit O (Token K A)) : Prop :=
  ∃ read ∈ c.queries, read.region (.licence n) = true ∧ read.seen = ∅

/-- What `c` takes and makes, as far as tokens are concerned. -/
def Moves (c : Commit O (Token K A)) (taken made : Multiset (Token K A)) : Prop :=
  tokens (labels label c.taken) = taken ∧ tokens (labels label c.made) = made

/-- The two clearing steps: a holder whose parent has no licence loses its own, and a holder without
a licence gives what it has to its parent. -/
inductive Clearing (c : Commit O (Token K A)) : List K → Prop
  | expire {n : List K} {k : K} (unlicensed : Unlicensed n c)
      (moves : Moves label c {.licence (k :: n)} 0) : Clearing c (k :: n)
  | giveBack {n : List K} {k : K} {a : ℕ} (unlicensed : Unlicensed (k :: n) c)
      (moves : Moves label c {.purse (k :: n) a} {.purse n a}) : Clearing c (k :: n)

/-- The changes of a tree of budgets. -/
inductive Step (c : Commit O (Token K A)) : Prop
  | delegate {n : List K} {k : K} {has gives : ℕ} (enough : gives ≤ has)
      (licensed : Licensed label n c)
      (moves : Moves label c {.purse n has}
        {.purse n (has - gives), .purse (k :: n) gives, .licence (k :: n)})
  | pay {n : List K} {has costs : ℕ} (enough : costs ≤ has) (licensed : Licensed label n c)
      (moves : Moves label c {.purse n has} {.purse n (has - costs), .receipt n costs})
  | begin {n : List K} {has upTo : ℕ} (enough : upTo ≤ has) (licensed : Licensed label n c)
      (moves : Moves label c {.purse n has} {.purse n (has - upTo), .reserved n upTo})
  | settle {n : List K} {upTo costs : ℕ} (within : costs ≤ upTo)
      (moves : Moves label c {.reserved n upTo} {.purse n (upTo - costs), .receipt n costs})
  | merge {n : List K} {a b : ℕ} (moves : Moves label c {.purse n a, .purse n b} {.purse n (a + b)})
  | revoke {n : List K} (moves : Moves label c {.licence n} 0)
  | clear {n : List K} (clearing : Clearing label c n)
  | other (moves : Moves label c 0 0)

variable {label}

/-- What a commit takes and makes is worth what its tokens are worth. -/
theorem Moves.worth {c : Commit O (Token K A)} {taken made : Multiset (Token K A)}
    (moves : Moves label c taken made) {value : Token K A → ℕ}
    (ignores : ∀ a, value (.other a) = 0) :
    worth label value c.taken = bagWorth value taken ∧
      worth label value c.made = bagWorth value made := by
  rw [← moves.1, ← moves.2, bagWorth_tokens ignores, bagWorth_tokens ignores]
  exact ⟨rfl, rfl⟩

variable [DecidableEq K]

omit [DecidableEq K] in
/-- A commit that has seen that `n` has no licence is enabled only where there is none. -/
theorem Unlicensed.absent {n : List K} {store : Finset O} {c : Commit O (Token K A)}
    [DecidableEq O] (unlicensed : Unlicensed n c) (enabled : Enabled label store c) :
    ∀ o ∈ store, label o ≠ .licence n := by
  obtain ⟨read, member, region, seen⟩ := unlicensed
  intro o inStore same
  have holds := enabled.queries_hold read member
  unfold PredicateQuery.Holds at holds
  rw [seen] at holds
  have : o ∈ regionOf label store read.region :=
    mem_regionOf.mpr ⟨inStore, by rw [same]; exact region⟩
  rw [holds] at this
  exact absurd this (Finset.notMem_empty o)

/-- **Every step balances.** -/
theorem Step.balanced {c : Commit O (Token K A)} (step : Step label c) :
    worth label (Token.held []) c.made = worth label (Token.held []) c.taken := by
  have ignores : ∀ a, Token.held ([] : List K) (.other a : Token K A) = 0 := fun _ => rfl
  cases step with
  | delegate enough _ moves | pay enough _ moves | begin enough _ moves | settle enough moves =>
      rw [(moves.worth ignores).1, (moves.worth ignores).2]
      simp [bagWorth, Token.held]; omega
  | merge moves | revoke moves | other moves =>
      simp [(moves.worth ignores).1, (moves.worth ignores).2, bagWorth, Token.held]
  | clear clearing =>
      cases clearing with
      | expire _ moves | giveBack _ moves =>
          rw [(moves.worth ignores).1, (moves.worth ignores).2]
          simp [bagWorth, Token.held]

omit [DecidableEq K] in
/-- What is above a holder is above the holders it creates. -/
theorem suffix_of_suffix_cons {n m : List K} {k : K} (below : n <:+ m) : n <:+ k :: m :=
  below.trans (List.suffix_cons k m)

/-- **Only a new delegation to `n` brings amounts to `n` and those below it.** -/
theorem Step.held_le {n : List K} {c : Commit O (Token K A)} (step : Step label c)
    (never : ∀ o ∈ c.made, label o ≠ .licence n) :
    worth label (Token.held n) c.made ≤ worth label (Token.held n) c.taken := by
  have ignores : ∀ a, Token.held n (.other a : Token K A) = 0 := fun _ => rfl
  cases step with
  | @delegate m k has gives enough _ moves =>
      have apart : k :: m ≠ n := by
        intro same
        have : Token.licence (k :: m) ∈ tokens (labels label c.made) := by rw [moves.2]; simp
        obtain ⟨o, made, is⟩ := Multiset.mem_map.mp (Multiset.mem_filter.mp this).1
        exact never o made (by rw [is, same])
      rw [(moves.worth ignores).1, (moves.worth ignores).2]
      by_cases below : n <:+ m
      · have further := suffix_of_suffix_cons (k := k) below
        simp [bagWorth, Token.held, below, further]; omega
      · have not_further : ¬ n <:+ k :: m := fun h =>
          (List.suffix_cons_iff.mp h).elim (fun same => apart same.symm) below
        simp [bagWorth, Token.held, below, not_further]
  | pay enough _ moves | begin enough _ moves | settle enough moves =>
      rw [(moves.worth ignores).1, (moves.worth ignores).2]
      simp only [bagWorth, Token.held, Multiset.insert_eq_cons, Multiset.map_cons,
        Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton]
      split_ifs <;> omega
  | merge moves =>
      rw [(moves.worth ignores).1, (moves.worth ignores).2]
      simp only [bagWorth, Token.held, Multiset.insert_eq_cons, Multiset.map_cons,
        Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton]
      split_ifs <;> omega
  | revoke moves | other moves =>
      simp [(moves.worth ignores).1, (moves.worth ignores).2, bagWorth, Token.held]
  | clear clearing =>
      cases clearing with
      | expire _ moves =>
          rw [(moves.worth ignores).1, (moves.worth ignores).2]
          simp [bagWorth, Token.held]
      | @giveBack m k a _ moves =>
          rw [(moves.worth ignores).1, (moves.worth ignores).2]
          by_cases below : n <:+ m
          · simp [bagWorth, Token.held, below, suffix_of_suffix_cons (k := k) below]
          · simp [bagWorth, Token.held, below]

/-- **Without the licence of `n`, no step below `n` spends or reserves.** -/
theorem Step.owed_le {n : List K} {c : Commit O (Token K A)} (step : Step label c)
    (revoked : ∀ o ∈ c.kept, label o ≠ .licence n) :
    worth label (Token.owed n) c.made ≤ worth label (Token.owed n) c.taken := by
  have ignores : ∀ a, Token.owed n (.other a : Token K A) = 0 := fun _ => rfl
  cases step with
  | delegate enough _ moves | merge moves | revoke moves | other moves =>
      simp [(moves.worth ignores).1, (moves.worth ignores).2, bagWorth, Token.owed]
  | @pay m has costs enough licensed moves | @begin m has costs enough licensed moves =>
      have outside : ¬ n <:+ m := fun below => by
        obtain ⟨o, kept, is⟩ := licensed n below
        exact revoked o kept is
      rw [(moves.worth ignores).1, (moves.worth ignores).2]
      simp [bagWorth, Token.owed, outside]
  | settle within moves =>
      rw [(moves.worth ignores).1, (moves.worth ignores).2]
      simp only [bagWorth, Token.owed, Multiset.insert_eq_cons, Multiset.map_cons,
        Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton]
      split_ifs <;> omega
  | clear clearing =>
      cases clearing with
      | expire _ moves | giveBack _ moves =>
          rw [(moves.worth ignores).1, (moves.worth ignores).2]
          simp [bagWorth, Token.owed]

end Steps

/-! ## Runs -/

section Runs

variable {O : Type w} [DecidableEq O] {K : Type u} [DecidableEq K] {A : Type v} [DecidableEq A]
  {label : O → Token K A} {store : Finset O} {cs : List (Commit O (Token K A))}

/-- **Nothing is made or lost**: purses, reserved amounts and receipts add up to the same total. -/
theorem total_run (run : Executable label store cs) (steps : ∀ c ∈ cs, Step label c) :
    worth label (Token.held []) (fireList store cs) = worth label (Token.held []) store :=
  worth_run_eq run fun c member => (steps c member).balanced

/-- **What `n` and everyone below it hold, have reserved or have spent does not grow** while nothing
new is delegated to `n`. -/
theorem held_run_le {n : List K} (run : Executable label store cs) (steps : ∀ c ∈ cs, Step label c)
    (never : ∀ c ∈ cs, ∀ o ∈ c.made, label o ≠ .licence n) :
    worth label (Token.held n) (fireList store cs) ≤ worth label (Token.held n) store :=
  worth_run_le run fun c member => (steps c member).held_le (never c member)

/-- What everyone below `n` has spent is at most what they held at the start. -/
theorem spent_le_held {n : List K} (run : Executable label store cs)
    (steps : ∀ c ∈ cs, Step label c) (never : ∀ c ∈ cs, ∀ o ∈ c.made, label o ≠ .licence n) :
    worth label (Token.spent n) (fireList store cs) ≤ worth label (Token.held n) store :=
  (worth_le_worth label (fun t => (Token.spent_le_owed n t).trans (Token.owed_le_held n t)) _).trans
    (held_run_le run steps never)

/-- **A delegated amount bounds what the helper and everyone below it ever spend**, whatever they
delegate further, in every order of the firings: `d` gives `gives` to the new holder `k :: n`, and
nothing is delegated to `k :: n` again. -/
theorem spent_le_granted {n : List K} {k : K} {has gives : ℕ} {d : Commit O (Token K A)}
    (new : worth label (Token.held (k :: n)) store = 0)
    (delegation : Moves label d {.purse n has}
      {.purse n (has - gives), .purse (k :: n) gives, .licence (k :: n)})
    (run : Executable label store (d :: cs)) (steps : ∀ c ∈ cs, Step label c)
    (never : ∀ c ∈ cs, ∀ o ∈ c.made, label o ≠ .licence (k :: n)) :
    worth label (Token.spent (k :: n)) (fireList store (d :: cs)) ≤ gives := by
  obtain ⟨enabled, rest⟩ := executable_cons_iff.mp run
  have ignores : ∀ a, Token.held (k :: n) (.other a : Token K A) = 0 := fun _ => rfl
  have outside : ¬ (k :: n) <:+ n := fun below => by simpa using below.length_le
  have weighed := worth_fire (Token.held (k :: n)) enabled
  rw [new, (delegation.worth ignores).1, (delegation.worth ignores).2] at weighed
  simp [bagWorth, Token.held, outside] at weighed
  have bound := spent_le_held rest steps never
  rw [weighed] at bound
  exact bound

/-- **After the licence of `n` is taken, nobody below `n` spends or reserves anything new.** -/
theorem owed_run_le {n : List K} (run : Executable label store cs) (steps : ∀ c ∈ cs, Step label c)
    (revoked : ∀ o ∈ store, label o ≠ .licence n)
    (never : ∀ c ∈ cs, ∀ o ∈ c.made, label o ≠ .licence n) :
    worth label (Token.owed n) (fireList store cs) ≤ worth label (Token.owed n) store :=
  worth_run_le run fun c member => (steps c member).owed_le fun o kept =>
    label_unused_of_absent run revoked never c member o (Commit.mem_uses.mpr (Or.inr kept))

/-- **What a revoked holder's side has spent grows at most by what was reserved at the
revocation**, whether the outside acts answer late, early or never. -/
theorem spent_le_at_revocation {n : List K} (run : Executable label store cs)
    (steps : ∀ c ∈ cs, Step label c) (revoked : ∀ o ∈ store, label o ≠ .licence n)
    (never : ∀ c ∈ cs, ∀ o ∈ c.made, label o ≠ .licence n) :
    worth label (Token.spent n) (fireList store cs) ≤
      worth label (Token.spent n) store + worth label (Token.pending n) store := by
  have split : worth label (Token.owed n) store =
      worth label (Token.spent n) store + worth label (Token.pending n) store := by
    simp only [worth_eq_sum, Token.owed_eq, Finset.sum_add_distrib]
  rw [← split]
  exact (worth_le_worth label (Token.spent_le_owed n) _).trans (owed_run_le run steps revoked never)

/-! ### Runs whose attempts overlap -/

/-- The bound of a delegated amount, for runs whose attempts overlap and are validated against the
store they commit to. -/
theorem spent_le_held_of_overlapping {n : List K} {es : List (Event O (Token K A))}
    {s : RunState O (Token K A)} (active : SerializableActive s)
    (modes : AllBeginsIn {Mode.serializable} es) (valid : RunValid label s es)
    (steps : ∀ c ∈ history s es, Step label c)
    (never : ∀ c ∈ history s es, ∀ o ∈ c.made, label o ≠ .licence n) :
    worth label (Token.spent n) (final s es).store ≤ worth label (Token.held n) s.store := by
  obtain ⟨run, ends⟩ := executable_history_of_serializable es s active modes valid
  rw [ends]
  exact spent_le_held run steps never

/-- The bound after a revocation, for runs whose attempts overlap. An attempt that began before the
revocation and commits after it is among them: it is validated against a store without the
licence. -/
theorem owed_le_of_overlapping {n : List K} {es : List (Event O (Token K A))}
    {s : RunState O (Token K A)} (active : SerializableActive s)
    (modes : AllBeginsIn {Mode.serializable} es) (valid : RunValid label s es)
    (steps : ∀ c ∈ history s es, Step label c) (revoked : ∀ o ∈ s.store, label o ≠ .licence n)
    (never : ∀ c ∈ history s es, ∀ o ∈ c.made, label o ≠ .licence n) :
    worth label (Token.owed n) (final s es).store ≤ worth label (Token.owed n) s.store := by
  obtain ⟨run, ends⟩ := executable_history_of_serializable es s active modes valid
  rw [ends]
  exact owed_run_le run steps revoked never

end Runs

/-! ## What one act must take, and what may run at the same time -/

section OneAct

variable {O : Type w} [DecidableEq O] {R : Type v} {label : O → R} {store : Finset O}

/-- **An act stops exactly the enabled payments that use something it takes.** A payment here is a
commit without predicate queries, and the two make different occurrences. -/
theorem stopped_iff {r p : Commit O R} (enabledR : Enabled label store r)
    (enabledP : Enabled label store p) (apart : Disjoint p.made r.made)
    (positive : p.queries = []) :
    ¬ Enabled label (fire store r) p ↔ ¬ Disjoint r.taken p.uses := by
  rw [enabled_fire_iff enabledP enabledR, not_iff_not]
  have noWrite : ¬ WritesInto label r p := fun ⟨read, member, _⟩ => by simp [positive] at member
  simp only [Clash, Spoils, apart, noWrite, Commit.uses, Finset.disjoint_union_right,
    not_true_eq_false, or_false, not_not]
  exact ⟨fun ⟨taken, kept⟩ => ⟨taken.symm, kept⟩, fun ⟨taken, kept⟩ => ⟨taken.symm, kept⟩⟩

variable {K : Type u} {A : Type v} {label : O → Token K A}

/-- **Payments that read the same licences do not hinder each other**: two payments are independent
exactly when they take different purses and make different atoms. -/
theorem payments_independent_iff {c d : Commit O (Token K A)}
    (positiveC : c.queries = []) (positiveD : d.queries = [])
    (keepsC : ∀ o ∈ c.kept, ∃ n, label o = .licence n)
    (keepsD : ∀ o ∈ d.kept, ∃ n, label o = .licence n)
    (takesC : ∀ o ∈ c.taken, ∀ n, label o ≠ .licence n)
    (takesD : ∀ o ∈ d.taken, ∀ n, label o ≠ .licence n) :
    Independent label c d ↔ Disjoint c.taken d.taken ∧ Disjoint c.made d.made := by
  have noWrite : ∀ {e f : Commit O (Token K A)}, f.queries = [] → ¬ WritesInto label e f :=
    fun none ⟨read, member, _⟩ => by simp [none] at member
  have apartCD : Disjoint c.taken d.kept := Finset.disjoint_left.mpr fun o taken kept => by
    obtain ⟨n, is⟩ := keepsD o kept
    exact takesC o taken n is
  have apartDC : Disjoint d.taken c.kept := Finset.disjoint_left.mpr fun o taken kept => by
    obtain ⟨n, is⟩ := keepsC o kept
    exact takesD o taken n is
  simp only [Independent, Clash, Spoils, apartCD, apartDC, noWrite positiveC, noWrite positiveD,
    not_true_eq_false, or_false, not_false_eq_true, and_true, not_or, not_not]

end OneAct

/-! ## Getting the rest back -/

section ClearingRuns

variable {O : Type w} {K : Type u} {A : Type v} {label : O → Token K A}

/-- Identities never run out: every atom can be made anew. -/
def Supplied (label : O → Token K A) : Prop := ∀ (t : Token K A) (store : Finset O),
  ∃ o, o ∉ store ∧ label o = t

/-- Occurrences that carry their atom and a number are such a supply. -/
theorem supplied_numbered : Supplied (Prod.snd : ℕ × Token K A → Token K A) := by
  intro t store
  classical
  obtain ⟨i, fresh⟩ := Infinite.exists_notMem_finset (store.image Prod.fst)
  exact ⟨(i, t), fun member => fresh (Finset.mem_image.mpr ⟨(i, t), member, rfl⟩), rfl⟩

/-- A clearing step makes no licence. -/
theorem Clearing.makes_no_licence {m : List K} {c : Commit O (Token K A)}
    (clearing : Clearing label c m) (n : List K) : ∀ o ∈ c.made, label o ≠ .licence n := by
  intro o made is
  have token : Token.licence n ∈ tokens (labels label c.made) :=
    Multiset.mem_filter.mpr ⟨Multiset.mem_map.mpr ⟨o, made, is⟩, rfl⟩
  cases clearing with
  | expire _ moves | giveBack _ moves => rw [moves.2] at token; simp at token

variable [DecidableEq K]

/-- **Each clearing step below `n` brings the end nearer by one.** -/
theorem clearing_lowers {n m : List K} {c : Commit O (Token K A)} (clearing : Clearing label c m)
    (below : n <:+ m) :
    worth label (Token.toClear n) c.made + 1 = worth label (Token.toClear n) c.taken := by
  have ignores : ∀ a, Token.toClear n (.other a : Token K A) = 0 := fun _ => rfl
  cases clearing with
  | expire _ moves =>
      rw [(moves.worth ignores).1, (moves.worth ignores).2]
      simp [bagWorth, Token.toClear, below]
  | @giveBack p k a _ moves =>
      rw [(moves.worth ignores).1, (moves.worth ignores).2]
      by_cases above : n <:+ p
      · have shorter := above.length_le
        simp [bagWorth, Token.toClear, below, above]; omega
      · have same : n = k :: p := (List.suffix_cons_iff.mp below).resolve_right above
        subst same
        simp [bagWorth, Token.toClear, above]

/-- A clearing step below `k :: n` moves nothing out of what `n` and everyone below it have. -/
theorem clearing_stays {n m : List K} {k : K} {c : Commit O (Token K A)}
    (clearing : Clearing label c m) (below : (k :: n) <:+ m) :
    worth label (Token.held n) c.made = worth label (Token.held n) c.taken := by
  have ignores : ∀ a, Token.held n (.other a : Token K A) = 0 := fun _ => rfl
  cases clearing with
  | expire _ moves =>
      rw [(moves.worth ignores).1, (moves.worth ignores).2]
      simp [bagWorth, Token.held]
  | @giveBack p j a _ moves =>
      have above : n <:+ p := by
        rcases List.suffix_cons_iff.mp below with same | further
        · rw [(List.cons.inj same).2]
        · exact (List.suffix_cons k n).trans further
      rw [(moves.worth ignores).1, (moves.worth ignores).2]
      simp [bagWorth, Token.held, above, suffix_of_suffix_cons (k := j) above]

/-- A clearing step neither spends nor reserves, and settles nothing. -/
theorem clearing_owes {n m : List K} {c : Commit O (Token K A)} (clearing : Clearing label c m) :
    worth label (Token.owed n) c.made = worth label (Token.owed n) c.taken := by
  have ignores : ∀ a, Token.owed n (.other a : Token K A) = 0 := fun _ => rfl
  cases clearing with
  | expire _ moves | giveBack _ moves =>
      rw [(moves.worth ignores).1, (moves.worth ignores).2]
      simp [bagWorth, Token.owed]

variable [DecidableEq O] {store : Finset O}

omit [DecidableEq O] in
/-- While `n` has no licence and somebody below it still has one, one of them can lose it now. -/
theorem expire_enabled {n : List K} (revoked : ∀ o ∈ store, label o ≠ .licence n) :
    ∀ {m : List K}, n <:+ m → (∃ o ∈ store, label o = .licence m) →
      ∃ c m', n <:+ m' ∧ Enabled label store c ∧ Clearing label c m'
  | [], below, ⟨o, inStore, is⟩ => by
      rw [List.suffix_nil.mp below] at revoked
      exact absurd is (revoked o inStore)
  | k :: p, below, ⟨o, inStore, is⟩ => by
      rcases List.suffix_cons_iff.mp below with same | above
      · rw [same] at revoked
        exact absurd is (revoked o inStore)
      · by_cases licensed : ∃ o ∈ store, label o = .licence p
        · exact expire_enabled revoked above licensed
        · refine ⟨⟨{o}, ∅, ∅, [⟨Token.isLicence p, ∅⟩]⟩, k :: p, below, ?_, ?_⟩
          · refine ⟨by simpa using inStore, by simp, by simp, by simp, ?_⟩
            intro read member
            rw [List.mem_singleton.mp member]
            refine Finset.eq_empty_iff_forall_notMem.mpr fun o' seen => licensed ?_
            obtain ⟨inStore', region⟩ := mem_regionOf.mp seen
            exact ⟨o', inStore', Token.isLicence_iff.mp region⟩
          · exact .expire ⟨_, List.mem_singleton.mpr rfl, Token.isLicence_self (A := A) _, rfl⟩
              ⟨by simp [tokens, labels, is, Token.isToken, Multiset.filter_singleton],
                by simp [tokens, labels]⟩

omit [DecidableEq O] in
/-- **As long as a purse or a licence is left below a revoked holder, a clearing step is enabled.**
It needs nothing from anybody below. -/
theorem clearing_enabled {n : List K} {k : K} (supplied : Supplied label)
    (revoked : ∀ o ∈ store, label o ≠ .licence (k :: n))
    (left : worth label (Token.toClear (k :: n)) store ≠ 0) :
    ∃ c m, (k :: n) <:+ m ∧ Enabled label store c ∧ Clearing label c m := by
  rw [worth_eq_sum] at left
  obtain ⟨o, inStore, some⟩ := Finset.exists_ne_zero_of_sum_ne_zero left
  cases is : label o with
  | licence m =>
      have below : (k :: n) <:+ m := by
        by_contra not; simp [is, Token.toClear, not] at some
      exact expire_enabled revoked below ⟨o, inStore, is⟩
  | purse m a =>
      have below : (k :: n) <:+ m := by
        by_contra not; simp [is, Token.toClear, not] at some
      by_cases licensed : ∃ o ∈ store, label o = .licence m
      · exact expire_enabled revoked below licensed
      · cases m with
        | nil => exact absurd below.length_le (by simp)
        | cons j p =>
            obtain ⟨o', fresh, is'⟩ := supplied (.purse p a) store
            refine ⟨⟨{o}, ∅, {o'}, [⟨Token.isLicence (j :: p), ∅⟩]⟩, j :: p, below, ?_, ?_⟩
            · refine ⟨by simpa using inStore, by simp, by simp, by simpa using fresh, ?_⟩
              intro read member
              rw [List.mem_singleton.mp member]
              refine Finset.eq_empty_iff_forall_notMem.mpr fun o'' seen => licensed ?_
              obtain ⟨inStore', region⟩ := mem_regionOf.mp seen
              exact ⟨o'', inStore', Token.isLicence_iff.mp region⟩
            · exact .giveBack (a := a)
                ⟨_, List.mem_singleton.mpr rfl, Token.isLicence_self (A := A) _, rfl⟩
                ⟨by simp [tokens, labels, is, Token.isToken, Multiset.filter_singleton],
                  by simp [tokens, labels, is', Token.isToken, Multiset.filter_singleton]⟩
  | reserved m a => simp [is, Token.toClear] at some
  | receipt m a => simp [is, Token.toClear] at some
  | other a => simp [is, Token.toClear] at some

variable [DecidableEq A]

/-- Clearing below `n` ends in every order: a run of clearing steps below `n` has at most as many
steps as `toClear` says. -/
theorem clearing_length_le {n : List K} {cs : List (Commit O (Token K A))}
    (run : Executable label store cs) (clears : ∀ c ∈ cs, ∃ m, n <:+ m ∧ Clearing label c m) :
    cs.length ≤ worth label (Token.toClear n) store :=
  le_of_add_le_left (length_add_worth_le run fun c member => by
    obtain ⟨m, below, clearing⟩ := clears c member
    exact (clearing_lowers clearing below).le)

/-- **The rest comes back without the helper.** From every store in which `k :: n` has no licence
there is a run of clearing steps, as long as `toClear` says, after which no purse and no licence is
left below `k :: n`: what it and everyone below it still have is what they have spent or reserved,
and everything else is with `n` or elsewhere below `n`. -/
theorem exists_cleared {n : List K} {k : K} (supplied : Supplied label) (store : Finset O)
    (revoked : ∀ o ∈ store, label o ≠ .licence (k :: n)) :
    ∃ cs : List (Commit O (Token K A)), Executable label store cs ∧
      (∀ c ∈ cs, ∃ m, (k :: n) <:+ m ∧ Clearing label c m) ∧
      cs.length = worth label (Token.toClear (k :: n)) store ∧
      worth label (Token.toClear (k :: n)) (fireList store cs) = 0 ∧
      worth label (Token.held (k :: n)) (fireList store cs) =
        worth label (Token.owed (k :: n)) store ∧
      worth label (Token.held n) (fireList store cs) = worth label (Token.held n) store := by
  induction size : worth label (Token.toClear (k :: n)) store using Nat.strong_induction_on
    generalizing store with
  | _ size ih =>
  by_cases left : worth label (Token.toClear (k :: n)) store = 0
  · refine ⟨[], Executable.nil _, by simp, by simp [← size, left], left, ?_, rfl⟩
    rw [fireList_nil, worth_eq_sum, worth_eq_sum]
    refine Finset.sum_congr rfl fun o inStore => ?_
    rw [worth_eq_sum] at left
    have none := Finset.sum_eq_zero_iff.mp left o inStore
    cases is : label o with
    | purse m a =>
        have outside : ¬ (k :: n) <:+ m := fun below => by simp [is, Token.toClear, below] at none
        simp [Token.held, Token.owed, outside]
    | _ => simp [Token.held, Token.owed]
  · obtain ⟨c, m, below, enabled, clearing⟩ := clearing_enabled supplied revoked left
    have lowers := clearing_lowers clearing below
    have weighed := worth_fire (Token.toClear (k :: n)) enabled
    have still : ∀ o ∈ fire store c, label o ≠ .licence (k :: n) := by
      intro o member
      rcases mem_fire.mp member with ⟨inStore, _⟩ | made
      · exact revoked o inStore
      · exact clearing.makes_no_licence _ o made
    obtain ⟨rest, run, clears, long, none, owes, stays⟩ :=
      ih (worth label (Token.toClear (k :: n)) (fire store c)) (by omega) (fire store c) still rfl
    have owesOnce := worth_fire (Token.owed (k :: n)) enabled
    rw [clearing_owes clearing] at owesOnce
    have staysOnce := worth_fire (Token.held n) enabled
    rw [clearing_stays clearing below] at staysOnce
    refine ⟨c :: rest, Executable.cons enabled run, ?_, ?_, ?_, ?_, ?_⟩
    · intro e member
      rcases List.mem_cons.mp member with rfl | later
      · exact ⟨m, below, clearing⟩
      · exact clears e later
    · rw [List.length_cons, long]; omega
    · exact none
    · rw [fireList_cons, owes]; omega
    · rw [fireList_cons, stays]; omega

end ClearingRuns

/-! ## Controls -/

namespace Controls

/-- A root with 100, a helper `[0]` with 40, and the helper's helper `[1, 0]` with 15. -/
def label : ℕ → Token ℕ Unit
  | 0 => .licence []
  | 1 => .purse [] 100
  | 2 => .purse [] 60
  | 3 => .purse [0] 40
  | 4 => .licence [0]
  | 5 => .purse [0] 25
  | 6 => .purse [1, 0] 15
  | 7 => .licence [1, 0]
  | 8 => .purse [1, 0] 11
  | 9 => .receipt [1, 0] 4
  | 10 => .purse [0] 11
  | 11 => .purse [] 25
  | 12 => .purse [] 11
  | 13 => .licence [0]
  | 14 => .reserved [] 10
  | 15 => .purse [] 10
  | _ => .other ()

/-- The commits of the controls. -/
abbrev Act := Commit ℕ (Token ℕ Unit)

def delegateFirst : Act := ⟨{1}, {0}, {2, 3, 4}, []⟩
def delegateSecond : Act := ⟨{3}, {0, 4}, {5, 6, 7}, []⟩
def paySecond : Act := ⟨{6}, {0, 4, 7}, {8, 9}, []⟩
def revokeFirst : Act := ⟨{4}, ∅, ∅, []⟩
def expireSecond : Act := ⟨{7}, ∅, ∅, [⟨Token.isLicence [0], ∅⟩]⟩
def backSecond : Act := ⟨{8}, ∅, {10}, [⟨Token.isLicence [1, 0], ∅⟩]⟩
def backFirst : Act := ⟨{5}, ∅, {11}, [⟨Token.isLicence [0], ∅⟩]⟩
def backFirstAgain : Act := ⟨{10}, ∅, {12}, [⟨Token.isLicence [0], ∅⟩]⟩

/-- Two delegations, a payment at the bottom, a revocation in the middle, and the clearing. -/
def treeRun : List (Act) :=
  [delegateFirst, delegateSecond, paySecond, revokeFirst, expireSecond, backSecond, backFirst,
    backFirstAgain]

/-- **The whole life of a small tree is a run.** -/
theorem treeRun_executable : Executable label {0, 1} treeRun := by
  repeat' refine Executable.cons (by decide) ?_
  exact Executable.nil _

/-- At the end the root has 60, 25 and 11, and 4 were spent at the bottom. -/
theorem treeRun_ends : fireList {0, 1} treeRun = {0, 2, 9, 11, 12} := by decide

/-- The store after the second delegation. -/
def twoLevels : Finset ℕ := {0, 2, 4, 5, 6, 7}

theorem twoLevels_eq : fireList {0, 1} [delegateFirst, delegateSecond] = twoLevels := by decide

/-- **Taking one licence stops the payment two levels down.** -/
theorem licence_stops : Enabled label twoLevels paySecond ∧
    ¬ Enabled label (fire twoLevels revokeFirst) paySecond := by decide

/-- **Taking the purse of the helper does not**: its own helper pays on. -/
theorem purse_only : Enabled label (fire twoLevels (⟨{5}, ∅, ∅, []⟩ : Act)) paySecond := by decide

/-- **A licence made again revives everything below it**: the old right reads the new licence. -/
theorem licence_made_again :
    Enabled label (fire (fire twoLevels revokeFirst) (⟨∅, ∅, {13}, []⟩ : Act))
      (⟨{6}, {0, 13, 7}, {8, 9}, []⟩ : Act) := by decide

/-- **A payment that keeps only its own licence is not stopped from above.** -/
theorem own_licence_only :
    Enabled label (fire twoLevels revokeFirst) (⟨{6}, {7}, {8, 9}, []⟩ : Act) := by decide

/-- **An attempt that is not validated spends after the revocation**: it begins before it, checks
only what it takes, and commits after it. Validated in full, the same run is refused. -/
theorem late_attempt :
    RunValid label (RunState.start twoLevels)
        [.begin 0 Mode.snapshot paySecond, .fire revokeFirst, .commit 0 ∅] ∧
      ¬ RunValid label (RunState.start twoLevels)
        [.begin 0 Mode.serializable paySecond, .fire revokeFirst, .commit 0 ∅] := by
  constructor
  · exact ⟨⟨rfl, by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨Mode.snapshot, paySecond, rfl,
      by simp, by simp, fun _ => by decide, fun checked => absurd checked (by decide),
      fun checked => absurd checked (by decide), by decide⟩, trivial⟩
  · rintro ⟨_, _, ⟨mode, c, found, _, _, permits⟩, _⟩
    obtain ⟨rfl, rfl⟩ : mode = Mode.serializable ∧ c = paySecond := by
      simpa [RunState.start, next, eq_comm] using found
    exact absurd (permits.2.1 (by decide)) (by decide)

/-- Seven messages, named by the budget they carry. -/
def message : ℕ → ℕ
  | 0 => 2
  | 1 | 2 => 1
  | _ => 0

/-- **A budget that is copied does not bound the work**: a message with two units goes on as two
messages with one unit each, and so on, and causes three firings. Split between the copies, two
units cause at most two (`length_add_worth_le`). -/
theorem copied_budget :
    worth message id {0} = 2 ∧
      Executable message {0} [(⟨{0}, ∅, {1, 2}, []⟩ : Commit ℕ ℕ), ⟨{1}, ∅, {3, 4}, []⟩,
        ⟨{2}, ∅, {5, 6}, []⟩] := by
  refine ⟨by decide, ?_⟩
  repeat' refine Executable.cons (by decide) ?_
  exact Executable.nil _

/-- **Giving a reserved amount back without taking the reservation makes money.** -/
theorem refund_twice :
    worth label (Token.held []) {14} = 10 ∧
      worth label (Token.held []) (fire {14} (⟨∅, ∅, {15}, []⟩ : Act)) = 20 := by
  decide

/-- Such a commit is not a step. -/
theorem refund_twice_not_step : ¬ Step label (⟨∅, ∅, {15}, []⟩ : Act) := by
  intro step
  exact absurd step.balanced (by decide)

end Controls

end Mettapedia.GSLT.Coordination.DelegatedBudgets
