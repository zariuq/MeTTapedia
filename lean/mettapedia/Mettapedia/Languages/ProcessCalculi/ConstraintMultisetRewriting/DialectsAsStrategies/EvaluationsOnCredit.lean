module

public import Mettapedia.Machines.AttemptsOnCredit
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.EntriesOfCalls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.UnfinishedEvaluations

/-!
# Calls evaluated beside a search, on credit

At any call, a search may try an evaluation first. The evaluation may find the only answer, the
first answer, or that there is none, and then the search goes on from there. It may decline, at once
or after a long time; it may be interrupted; it may never end. Then the search makes the call
itself, as if nothing had happened. This module puts the parts together: the test at the entry of a
call (`EntriesOfCalls`), what an evaluation finds (`CallsAsFunctions`, `MeaningOfStores`), what it
has used when it finds nothing (`UnfinishedEvaluations`), and the account that pays for this and for
all that is copied (`Machines.AttemptsOnCredit`).

## What is proved

* `EvaluationAt`: all that may come of an evaluation at a state of the search, with its time.
* **`evaluations_simulate`**: a search that makes such evaluations as it likes, and gives one up
  when more is copied than the account holds, shows the same answers in the same order and number
  and has the same end as the search without them. What it likes may depend on a memory of all that
  has happened before.
* **`evaluated_query`**, `evaluated_query_ends`, `evaluated_query_shows`: the same for a query, from
  its beginning. If the search alone ends after `m` steps, or has found some answers after `m`
  steps, the search with evaluations does so after at most `b + (pace + share + step) * m` units of
  time, where `b` is what the account holds at first. All work is in this: steps that are made,
  evaluations, copying, and what was lost. It holds for every program and every sequence of calls.

## The numbers

One step of the search takes at most `step` units of time, and puts `share` units into the account.
One unit of work of an evaluation, a head or a goal, takes at most `rate` units of time. `bound` is
what the clauses that are tried for one call can cost if no clause is entered for a call in them
(`rulesCost`): their heads, and the goals of their bodies. The clauses after the one that returns are
among them, since they have to be refuted. If calls in them are inspected for this, the clauses of
these calls count as well (`ClausesTried.Within`). The only condition is `rate * (bound + 1) < pace`.

So `bound` is a fact about the text of the program. For a procedure with a thousand facts it is more
than a thousand (`length_lt_rulesCost`), and an evaluation that looks at all of them can only be
paid at such a pace. It is small if an index leaves out most of the facts. The index may leave out
only clauses that the call does not match (`Sifts`). Or such a procedure is not evaluated at all:
only the procedures count that are evaluated, and an evaluation that comes to a call of another one
declines there.

Copying is counted by itself, and not bounded by anything: `copied i` is what an evaluation has
copied until the moment `i`. If the parts of the call that are not looked into, and the results, are
handed over by reference, `copied` is small, or zero.

An evaluation that finds something out also fills the account, with the shares of the steps that it
has saved. So `member/2`, which copies a list and then walks through it, is never refused once the
account holds the list, and `first/2`, which copies it and saves one step, seldom succeeds
(`Machines.CreditSimulation.Examples`).

## What is not covered

As in the modules named above. And a search that is itself carried out by a machine with stacks or
with compiled clauses: for such machines, see `EvaluationsByReference`.

**Whoever can see what is waiting can tell the difference.** A call that is evaluated leaves nothing
waiting. The search may leave alternatives all of which fail later. The answers, their order and
number and the end are the same; what waits at a given moment is not. So `call_cleanup/2`, which
acts at once if its goal has left no alternative and later otherwise, may act at another moment, and
a prompt that says whether there may be more answers may say something else. `AlternativesOfCalls`
says who can see it, and until when: in a scope whose alternatives somebody will ask for, a call has
to be left to the search, unless a commitment to a scope that holds the call is sure to come before
he asks. The plan may do this, since it may leave any call to the search.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

namespace ISOProlog.ClausesWithControl

open Mettapedia.GSLT.LanguageDef.DefunctionalizedEquationBodies
  (TemplateLanguage StoreAlgebra instArgs unifyAll)
open Mettapedia.GSLT.LanguageDef.DestinationPassing (ExactStore TermValues)
open Mettapedia.Machines.CreditSimulation
  (Machine Simulates GoesOnFor Tariff Attempt WithAccount Covers remembering_simulates_self)
open Search.Commitment

variable {Term Store Rel Op ε : Type} {L : TemplateLanguage Term} {S : StoreAlgebra Term Store Op}
  {X : ExactStore S}

/-- Whoever looks at each of some clauses has more to do than there are clauses. -/
theorem length_lt_rulesCost (rules : List (Rule L (Text L Rel Op))) :
    rules.length < rulesCost rules := by
  induction rules with
  | nil => exact Nat.one_pos
  | cons rule rules ih =>
      simp only [List.length_cons, rulesCost]
      omega

variable [DecidableEq Rel]

/-! ## What may come of an evaluation -/

section Outcomes

variable (V : TermValues L X) (W : World L Store Rel Op ε (Text L Rel Op))

/-- **What has to hold at a call that is evaluated.** The first is the test at the entry. The others
are known before, from the program: the procedure exists, no flag that decides about errors will be
changed, what is left out of the clauses does not match, `rules` are the clauses that are tried for
this call, and the clauses that are tried for one call, of any procedure that is evaluated, cost at
most `bound`, with the calls in them that are inspected in refutations. Procedures that are never
evaluated may be as large as they like. -/
structure EvaluableAt (bound : ℕ) {k : ℕ}
    (tries : ClausesTried Rel (Fin k → V.Value) V) (found : List Store) (rel : Rel)
    (args : List Term) (σ : Store) (parts : Fin k → Term) (places : List (Option (L.Tmpl k)))
    (rules : List (Rule L (Text L Rel Op))) : Prop where
  read : ReadAs V σ args parts places
  known : (W.errors found).unknown rel = none
  steady : Steady W found
  sifts : Sifts V Set.univ tries W found
  tried : tries rel (patternOf V places) rules
  bounded : tries.Within bound

/-- **What may come of an evaluation at a state of the search**, and how long it may take. Until the
moment `i` it has copied `copied i`. The rest of its time was used for the evaluation itself, of
which one unit of work takes at most `rate` units of time. If it finds something out, it may say
that it has saved as many steps of the search as it has got through, and the call itself. -/
inductive EvaluationAt (rate bound : ℕ) :
    PrologState Term Store Rel Op ε → Attempt (PrologState Term Store Rel Op ε) → Prop
  /-- The only answer. Its values are bound to the outputs, and the search goes on after the
  call. -/
  | only {k : ℕ} {tries : ClausesTried Rel (Fin k → V.Value) V}
      {rules : List (Rule L (Text L Rel Op))} {found : List Store} {rel : Rel} {args : List Term}
      {σ σ' : Store} {parts : Fin k → Term} {places : List (Option (L.Tmpl k))}
      {outs : List (L.Tmpl k)} {u : List ℕ} {K : List (Pending (Atom Rel Op Term) (List ℕ))}
      {rest : Waiting (Branch (Atom Rel Op Term) Store) Store} {raised : Option ε} {c b : Bool}
      {m n saved : ℕ} {work : ℕ∞} {copied : ℕ → ℕ} :
      EvaluableAt V W bound tries found rel args σ parts places rules →
      Evaluates V Set.univ (W.errors found) tries c m n b
        (.clauses .only rules (patternOf V places) (some (overParts V outs))) →
      unifyAll S (outputsOf places args) (resultTerms places outs parts) σ = some σ' →
      saved ≤ n + 1 → (∀ i : ℕ, i ≤ work → i ≤ rate * m + copied (i + 1)) →
      EvaluationAt rate bound ⟨found, (u, .inr ⟨.atom (.call rel args) :: K, σ⟩) :: rest, raised⟩
        ⟨work, copied, some (⟨found, (u, .inr ⟨K, σ'⟩) :: rest, raised⟩, saved)⟩
  /-- The first answer, if a commitment comes next, to a scope in which the call is. It is made. -/
  | first {k : ℕ} {tries : ClausesTried Rel (Fin k → V.Value) V}
      {rules : List (Rule L (Text L Rel Op))} {found : List Store} {rel : Rel} {args : List Term}
      {σ σ' : Store} {parts : Fin k → Term} {places : List (Option (L.Tmpl k))}
      {outs : List (L.Tmpl k)} {u s : List ℕ} {K : List (Pending (Atom Rel Op Term) (List ℕ))}
      {rest : Waiting (Branch (Atom Rel Op Term) Store) Store} {raised : Option ε} {c b : Bool}
      {m n saved : ℕ} {work : ℕ∞} {copied : ℕ → ℕ} :
      EvaluableAt V W bound tries found rel args σ parts places rules → s <+: u →
      Evaluates V Set.univ (W.errors found) tries c m n b
        (.clauses .first rules (patternOf V places) (some (overParts V outs))) →
      unifyAll S (outputsOf places args) (resultTerms places outs parts) σ = some σ' →
      saved ≤ n + 1 → (∀ i : ℕ, i ≤ work → i ≤ rate * m + copied (i + 1)) →
      EvaluationAt rate bound
        ⟨found, (u, .inr ⟨.atom (.call rel args) :: .commit s :: K, σ⟩) :: rest, raised⟩
        ⟨work, copied, some (⟨found, (u, .inr ⟨K, σ'⟩) ::
          rest.filter (fun e => !addresses.covers s e.1), raised⟩, saved)⟩
  /-- That there is no answer. The search goes on with what else waits. -/
  | none {k : ℕ} {tries : ClausesTried Rel (Fin k → V.Value) V}
      {rules : List (Rule L (Text L Rel Op))} {found : List Store} {rel : Rel} {args : List Term}
      {σ : Store} {parts : Fin k → Term} {places : List (Option (L.Tmpl k))} {u : List ℕ}
      {K : List (Pending (Atom Rel Op Term) (List ℕ))}
      {rest : Waiting (Branch (Atom Rel Op Term) Store) Store} {raised : Option ε} {c b : Bool}
      {d : Demand} {m n saved : ℕ} {work : ℕ∞} {copied : ℕ → ℕ} :
      EvaluableAt V W bound tries found rel args σ parts places rules →
      Evaluates V Set.univ (W.errors found) tries c m n b
        (.clauses d rules (patternOf V places) .none) →
      saved ≤ n + 1 → (∀ i : ℕ, i ≤ work → i ≤ rate * m + copied (i + 1)) →
      EvaluationAt rate bound ⟨found, (u, .inr ⟨.atom (.call rel args) :: K, σ⟩) :: rest, raised⟩
        ⟨work, copied, some (⟨found, rest, raised⟩, saved)⟩
  /-- Nothing: it declines, or it is interrupted, or it goes on for ever. At every moment of it, the
  evaluation has got through as much as its time allows. -/
  | unfinished {k : ℕ} {tries : ClausesTried Rel (Fin k → V.Value) V}
      {rules : List (Rule L (Text L Rel Op))} {found : List Store} {rel : Rel} {args : List Term}
      {σ : Store} {parts : Fin k → Term} {places : List (Option (L.Tmpl k))} {u : List ℕ}
      {K : List (Pending (Atom Rel Op Term) (List ℕ))}
      {rest : Waiting (Branch (Atom Rel Op Term) Store) Store} {raised : Option ε} {work : ℕ∞}
      {copied : ℕ → ℕ} :
      EvaluableAt V W bound tries found rel args σ parts places rules →
      (∀ i : ℕ, i < work → ∃ c m n, Begun V Set.univ (W.errors found) tries c m n
        (.clauses rules (patternOf V places)) ∧ i ≤ rate * m + copied (i + 1)) →
      EvaluationAt rate bound ⟨found, (u, .inr ⟨.atom (.call rel args) :: K, σ⟩) :: rest, raised⟩
        ⟨work, copied, .none⟩
  /-- It has not even begun: the test at the entry has failed, or it was interrupted there. What was
  looked at counts as copied. This may happen anywhere. -/
  | refused {x : PrologState Term Store Rel Op ε} {work : ℕ∞} {copied : ℕ → ℕ} :
      (∀ i : ℕ, i < work → i < copied (i + 1)) → EvaluationAt rate bound x ⟨work, copied, .none⟩

end Outcomes

/-! ## Why it is right -/

/-- Prolog's search, for somebody who sees the values of the terms `query` in the answers. -/
abbrev searchSeen (V : TermValues L X) (query : List Term)
    (W : World L Store Rel Op ε (Text L Rel Op)) :
    Machine (PrologState Term Store Rel Op ε) (List (Set (List V.Value)) × Option ε) :=
  (treeMachine (prologRules L S W)).watch (shownAs (V.seen query))

section Right

variable {V : TermValues L X} {W : World L Store Rel Op ε (Text L Rel Op)} {query : List Term}
  {rate bound : ℕ} {T : Tariff}

omit [DecidableEq Rel] in
/-- The steps of the search that an evaluation has got through pay for its time. -/
theorem time_is_paid (enough : rate * (bound + 1) < T.pace) {m n i e : ℕ}
    (work : m ≤ (bound + 1) * (n + 1)) (time : i ≤ rate * m + e) : i < T.pace * (n + 1) + e := by
  have used := Nat.mul_le_mul_left rate work
  have paid : rate * (bound + 1) * (n + 1) < T.pace * (n + 1) :=
    Nat.mul_lt_mul_of_pos_right enough n.succ_pos
  rw [← Nat.mul_assoc] at used
  omega

section Machines

variable {A U : Type*} {F : Machine A U} {P : A → Prop} {x x' : A} {m n saved : ℕ} {work : ℕ∞}
  {copied : ℕ → ℕ}

omit [DecidableEq Rel] in
/-- An evaluation that has got through `n` steps of a machine and found where it goes on is right. `P`
is what holds of all states of the machine. -/
theorem found_is_right (enough : rate * (bound + 1) < T.pace) (holds : P x')
    (saves : F.Saves (n + 1) x x') (le : m ≤ (bound + 1) * (n + 1)) (earned : saved ≤ n + 1)
    (time : ∀ i : ℕ, i ≤ work → i ≤ rate * m + copied (i + 1)) :
    (⟨work, copied, some (x', saved)⟩ : Attempt A).Right F T (fun _ a x => a = x) P x := by
  refine .of_self (fun i more => ⟨_, saves.still (.zero _),
    time_is_paid enough le (time i more.le)⟩) fun i ended x'' saved' same => ?_
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj same)
  exact ⟨holds, _, saves, earned, time_is_paid enough le (time i ended.ge)⟩

omit [DecidableEq Rel] in
/-- An evaluation that finds nothing is right, if at every moment of it the machine still has to make
the steps that the evaluation has got through. -/
theorem lost_is_right (enough : rate * (bound + 1) < T.pace)
    (time : ∀ i : ℕ, i < work → ∃ m n, F.Still (n + 1) x ∧ m ≤ (bound + 1) * (n + 1) ∧
      i ≤ rate * m + copied (i + 1)) :
    (⟨work, copied, none⟩ : Attempt A).Right F T (fun _ a x => a = x) P x := by
  refine .of_self (fun i more => ?_) fun _ _ _ _ found => nomatch found
  obtain ⟨m, n, still, le, inTime⟩ := time i more
  exact ⟨n + 1, still, time_is_paid enough le inTime⟩

omit [DecidableEq Rel] in
/-- So is one that has not even begun, if all its time has gone into copying. -/
theorem refused_is_right (time : ∀ i : ℕ, i < work → i < copied (i + 1)) :
    (⟨work, copied, none⟩ : Attempt A).Right F T (fun _ a x => a = x) P x := by
  refine .of_self (fun i more => ⟨0, .zero _, ?_⟩) fun _ _ _ _ found => nomatch found
  have copied := time i more
  dsimp only
  omega

end Machines

/-- **An evaluation is an attempt that is right**, at every state of a search that is in order. -/
theorem EvaluationAt.right (sees : SeesValues V query W) (enough : rate * (bound + 1) < T.pace)
    {x : PrologState Term Store Rel Op ε} {t : Attempt (PrologState Term Store Rel Op ε)}
    (evaluation : EvaluationAt V W rate bound x t) (orderly : Orderly V query x) :
    t.Right (searchSeen V query W) T (fun _ a x => a = x) (Orderly V query) x := by
  cases evaluation with
  | only here eval unified earned time =>
      obtain ⟨σ₁, unified', orderly', saves⟩ :=
        eval.replaces_call sees here.steady here.sifts here.read here.known here.tried orderly
      obtain rfl := Option.some.inj (unified.symm.trans unified')
      exact found_is_right enough orderly' saves
        (eval.begun.work_within here.bounded here.tried) earned time
  | first here within eval unified earned time =>
      obtain ⟨σ₁, unified', orderly', saves⟩ :=
        eval.replaces_first within sees here.steady here.sifts here.read here.known here.tried
          orderly
      obtain rfl := Option.some.inj (unified.symm.trans unified')
      exact found_is_right enough orderly' (saves.fewer (Nat.le_succ _))
        (eval.begun.work_within here.bounded here.tried) earned time
  | none here eval earned time =>
      obtain ⟨orderly', saves⟩ :=
        eval.replaces_failure here.steady here.sifts here.read here.known here.tried orderly
      exact found_is_right enough orderly' saves
        (eval.begun.work_within here.bounded here.tried) earned time
  | @unfinished _ _ _ _ _ _ _ _ _ _ _ _ raised _ _ here time =>
      refine lost_is_right enough fun i more => ?_
      obtain ⟨c, m, n, begun, le⟩ := time i more
      exact ⟨m, n, (begun.still here.steady here.sifts here.tried here.known here.read.called
        orderly.apart raised).watch _, begun.work_within here.bounded here.tried, le⟩
  | refused time => exact refused_is_right time

end Right

/-! ## A search that evaluates calls -/

section Search

variable {N : Type} (V : TermValues L X) (query : List Term)
  (W : World L Store Rel Op ε (Text L Rel Op)) (T : Tariff) (allowed : N → ℤ → ℕ → Bool)
  (plan : N → PrologState Term Store Rel Op ε →
    Option (Attempt (PrologState Term Store Rel Op ε)))
  (learn : N → WithAccount (PrologState Term Store Rel Op ε) →
    WithAccount (PrologState Term Store Rel Op ε) → N)

/-- **The search that also evaluates calls.** `plan` says at which states an evaluation is tried,
and what comes of it; `allowed` looks at the account. Both may depend on a memory of all that has
happened before, and `learn` says what is remembered. -/
abbrev searchEvaluating : Machine (WithAccount (PrologState Term Store Rel Op ε) × N)
    (List (Set (List V.Value)) × Option ε) :=
  (searchSeen V query W).remembering T (fun _ => true) allowed plan learn

variable {V query W T allowed plan learn} {rate bound : ℕ}

/-- **Calls may be evaluated beside a search, at any moment, on credit.** The search shows the same
answers in the same order and number, and has the same end. It is not slower than by the factor
`pace + share + step` and by what the account holds in the beginning. -/
theorem evaluations_simulate (sees : SeesValues V query W) (positive : 0 < T.step)
    (holds : ∀ {n b c}, allowed n b c = true → (c : ℤ) ≤ b)
    (enough : rate * (bound + 1) < T.pace)
    (right : ∀ {n x t}, Orderly V query x → plan n x = some t → EvaluationAt V W rate bound x t) :
    Simulates (searchEvaluating V query W T allowed plan learn) (searchSeen V query W) T.factor
      fun k z y => (Orderly V query z.1.place ∧ z.1.Follows (plan z.2)) ∧
        Covers (searchSeen V query W) T 1 (fun _ a x => a = x) k z.1 y :=
  remembering_simulates_self (progressMachine_onward_map ..)
    (fun _ _ orderly one => orderly_keeps sees orderly one) positive holds
      fun orderly planned => (right orderly planned).right sees enough orderly

variable {q : Query Term Store (Text L Rel Op)}

/-- **A query may be asked with evaluations or without.** With `b` units in the account, and
whatever is remembered in the beginning (`n₀`), the search with evaluations goes on for the
search. -/
theorem evaluated_query (sees : SeesValues V query W) (positive : 0 < T.step)
    (holds : ∀ {n b c}, allowed n b c = true → (c : ℤ) ≤ b)
    (enough : rate * (bound + 1) < T.pace)
    (right : ∀ {n x t}, Orderly V query x → plan n x = some t → EvaluationAt V W rate bound x t)
    (good : V.Good q.store) (frame : ∀ i, V.Knows q.store (q.frame i))
    (seen : ∀ t ∈ query, V.Knows q.store t) (n₀ : N) (b : ℕ) :
    GoesOnFor (searchEvaluating V query W T allowed plan learn) (searchSeen V query W) T.factor b
      (⟨prologStart q, 0, 0, b⟩, n₀) (prologStart q) :=
  (evaluations_simulate sees positive holds enough right).goesOnFor
    ⟨⟨orderly_start q good frame seen, .inl rfl⟩, Covers.start (κ := 0) rfl b⟩

/-- **In time**: if the search for a query ends after `m` steps, the search with evaluations ends
after at most `b + (pace + share + step) * m` units of time, with the same answers and the same
error, if there is one. -/
theorem evaluated_query_ends (sees : SeesValues V query W) (positive : 0 < T.step)
    (holds : ∀ {n b c}, allowed n b c = true → (c : ℤ) ≤ b)
    (enough : rate * (bound + 1) < T.pace)
    (right : ∀ {n x t}, Orderly V query x → plan n x = some t → EvaluationAt V W rate bound x t)
    (good : V.Good q.store) (frame : ∀ i, V.Knows q.store (q.frame i))
    (seen : ∀ t ∈ query, V.Knows q.store t) (n₀ : N) (b : ℕ) {m : ℕ}
    {y : PrologState Term Store Rel Op ε}
    (ran : (treeMachine (prologRules L S W)).run m (prologStart q) = some y)
    (stopped : (treeMachine (prologRules L S W)).next y = none) :
    ∃ n ≤ b + T.factor * m, ∃ z,
      (searchEvaluating V query W T allowed plan learn).run n (⟨prologStart q, 0, 0, b⟩, n₀) =
          some z ∧
        (searchEvaluating V query W T allowed plan learn).next z = none ∧
          z.1.place.found.map (V.seen query) = y.found.map (V.seen query) ∧
            z.1.place.raised = y.raised := by
  obtain ⟨n, inTime, z, ranZ, stoppedZ, same⟩ :=
    (evaluated_query sees positive holds enough right good frame seen n₀ b).ends_within
      ((Machine.watch_run ..).trans ran) stopped
  exact ⟨n, inTime, z, ranZ, stoppedZ, (Prod.mk.inj same).1, (Prod.mk.inj same).2⟩

/-- **Every answer comes in time**, whether the search ever ends or not: the answers that the search
alone has found after `m` steps have been found after at most `b + (pace + share + step) * m` units
of time. -/
theorem evaluated_query_shows (sees : SeesValues V query W) (positive : 0 < T.step)
    (holds : ∀ {n b c}, allowed n b c = true → (c : ℤ) ≤ b)
    (enough : rate * (bound + 1) < T.pace)
    (right : ∀ {n x t}, Orderly V query x → plan n x = some t → EvaluationAt V W rate bound x t)
    (good : V.Good q.store) (frame : ∀ i, V.Knows q.store (q.frame i))
    (seen : ∀ t ∈ query, V.Knows q.store t) (n₀ : N) (b : ℕ) {m : ℕ}
    {y : PrologState Term Store Rel Op ε}
    (ran : (treeMachine (prologRules L S W)).run m (prologStart q) = some y) :
    ∃ n ≤ b + T.factor * m, ∃ z,
      (searchEvaluating V query W T allowed plan learn).run n (⟨prologStart q, 0, 0, b⟩, n₀) =
          some z ∧
        y.found.map (V.seen query) <+: z.1.place.found.map (V.seen query) :=
  (evaluated_query sees positive holds enough right good frame seen n₀ b).sees_within
    ((Nat.zero_le _).trans_lt (enough.trans_le T.pace_le))
    (answers_last_map addresses (prologRules L S W) (V.seen query) (y.found.map (V.seen query)))
    ((Machine.watch_run ..).trans ran) List.prefix_rfl

end Search

end ISOProlog.ClausesWithControl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

/-! ## Axioms -/

section Axioms

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

#print axioms ISOProlog.ClausesWithControl.EvaluationAt.right
#print axioms ISOProlog.ClausesWithControl.evaluations_simulate
#print axioms ISOProlog.ClausesWithControl.evaluated_query
#print axioms ISOProlog.ClausesWithControl.evaluated_query_ends
#print axioms ISOProlog.ClausesWithControl.evaluated_query_shows

end Axioms
