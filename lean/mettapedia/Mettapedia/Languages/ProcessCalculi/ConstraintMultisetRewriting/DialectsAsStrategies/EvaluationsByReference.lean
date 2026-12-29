module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.KnownGoals
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.EvaluationsOfTerms

/-!
# Calls evaluated beside the machine for compiled clauses

`ClausesByReference` has a machine for Prolog with compiled clauses: the branches wait on a stack,
the frames of all clauses lie in one arena, a last call takes the place of the frame of its clause,
conditions of tests are plain branches, goals are held by reference to their frames, and each of
this may be used or not at every step. `EvaluationsOnCredit` evaluates calls as functions, beside
Prolog's search. This module does both at once.

## The idea

An evaluation is about a call of the search. The machine is about to make the same call, read in the
frame of its clause (`CompiledClauses.related_top`). If the evaluation finds what the call comes to,
the machine goes on as if it had done the goal itself (`CompiledClauses.afterGoal`): with the store
in which the results are bound to the places, without the goal, and without the frame of the clause
if nothing else is left to do in it. Nothing is read out of the machine and nothing is put back but
the store.

## What is proved

* `EvaluationIn`: all that may come of an evaluation of the next goal of the machine, with its time.
* `EvaluationIn.right`: it is an attempt that is right.
* **`evaluations_in_machine`**: the machine with evaluations goes on for Prolog's search, whatever is
  compiled and whichever calls are evaluated.
* **`prolog_with_evaluations`**: the same for a query, from its beginning: the same answers in the
  same order and number, and the same end. If at most `most` clauses are tried for a call, the
  machine is not slower than by the factor `pace + share + 2 * (most + 2) * step`, and by what the
  account holds in the beginning.
* `tryNextIn_right`: the evaluator of `EvaluatorOfCalls`, asked about the next goal of the machine.
* **`compiled_and_evaluated`**: for terms of first order, every program may be run with any of its
  clauses compiled and with any of its calls evaluated.

## What has to hold

What `EvaluationsOnCredit` asks for, and `rate * (bound + 1) + 2 * (most + 2) * step < pace`: an
evaluation leaves the machine in a state from which it may first have to make some steps that are
none of the search, and it has to pay for these, too.

## The first answer

A call that is asked for its first answer has a commitment after it. The machine makes this
commitment itself, in its next step. **It has to be one that takes away what the call leaves
waiting**: that of a cut, of `->`, of `\+` or of `once`. The commitment of a soft condition, `*->`,
takes away only the other branch of the condition, and all answers of the test count. On the stack
one can see which of the two it is: the scope of the first kind covers the height at which the call
is made, and that of the second kind does not (`askedBefore`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

namespace ISOProlog.ClausesWithControl

open Mettapedia.GSLT.LanguageDef.DefunctionalizedEquationBodies
  (TemplateLanguage StoreAlgebra instArgs unifyAll)
open Mettapedia.GSLT.LanguageDef.DestinationPassing (ExactStore TermValues)
open Mettapedia.Machines.CreditSimulation
open Search.Commitment

/-! ## A call of which it is known what it comes to -/

section Known

variable {Term Store Rel Op : Type}

open Classical in
/-- It is known that in the store `σ` the call of `rel` with `args` comes to `o`: a store, or no
answer. Of all other goals nothing is known. -/
noncomputable def callKnown (rel : Rel) (args : List Term) (σ : Store) (o : Option Store) :
    ∀ S : Type, Pending (Atom Rel Op Term) S → Store → Option (Option Store)
  | _, .atom a, τ => if a = .call rel args ∧ τ = σ then some o else none
  | _, _, _ => none

theorem callKnown_blind {rel : Rel} {args : List Term} {σ : Store} {o : Option Store}
    {S T : Type} (f : S → T) (p : Pending (Atom Rel Op Term) S) (τ : Store) :
    callKnown rel args σ o T (rename f p) τ = callKnown rel args σ o S p τ := by
  cases p <;> rfl

theorem callKnown_here {rel : Rel} {args : List Term} {σ : Store} {o : Option Store} {S : Type} :
    callKnown rel args σ o S (.atom (.call rel args) : Pending (Atom Rel Op Term) S) σ = some o :=
  ite_eq_left ⟨rfl, rfl⟩

/-- A goal with another name for its scope, if it is an atomic goal, is this goal. -/
theorem atom_of_rename {A S S' T : Type} {f : S → T} {g : S' → T} {p : Pending A S} {a : A}
    (same : rename f p = rename g (.atom a : Pending A S')) : p = .atom a := by
  cases p with
  | atom b =>
      obtain rfl : b = a := Pending.atom.inj same
      rfl
  | _ => cases same

theorem commit_of_rename {A S S' T : Type} {f : S → T} {g : S' → T} {p : Pending A S} {s : S'}
    (same : rename f p = rename g (.commit s : Pending A S')) :
    ∃ s', p = .commit s' ∧ f s' = g s := by
  cases p with
  | commit s' => exact ⟨s', rfl, Pending.commit.inj same⟩
  | _ => cases same

/-- **A commitment that comes next in the machine comes next in the search**, and if it covers the
branch on the stack, it does so in the search. -/
theorem commit_of_same {u : List ℕ} {j : ℕ} {goals : List (Pending (Atom Rel Op Term) (List ℕ))}
    {s : Height} {K : List (Pending (Atom Rel Op Term) Height)} {σ : Store}
    (same : SameBranch u (⟨goals, σ⟩ : Branch (Atom Rel Op Term) Store (List ℕ)) j
      ⟨.commit s :: K, σ⟩) (covers : heights.covers s j = true) :
    ∃ s' goals', goals = .commit s' :: goals' ∧ s' <+: u := by
  obtain ⟨f, g, own, own', equal⟩ := same
  have equal := (Agenda.mk.inj equal).1
  cases goals with
  | nil => cases equal
  | cons p goals =>
      obtain ⟨s', rfl, names⟩ := commit_of_rename (List.cons.inj equal).1
      have inside : addresses.covers s' u = true := by rw [← own, names, own', covers]
      exact ⟨s', goals, rfl, of_decide_eq_true inside⟩

end Known

/-! ## What may come of an evaluation -/

section Outcomes

variable {Term Store Rel Op ε : Type} [DecidableEq Rel] {L : TemplateLanguage Term}
  {S : StoreAlgebra Term Store Op} {X : ExactStore S} (V : TermValues L X)
  (W : World L Store Rel Op ε (Text L Rel Op)) {R : Type → Type} [Scoped R] {Env Call Clause : Type}
  [Inhabited Env]
  (C : CompiledClauses R (Pending (Atom Rel Op Term)) Env Call Clause Store Store ε)
  (keep : ℕ → ℕ → ℕ)

/-- A state of the machine for compiled clauses. -/
abbrev MachineState (R : Type → Type) (Env Call Clause Term Store Rel Op ε : Type) : Type :=
  SharedStack (Activity Call Clause Store (EitherForm R (Pending (Atom Rel Op Term))))
    (GoalFrame Env (EitherForm R (Pending (Atom Rel Op Term)))) Store ε

omit [DecidableEq Rel] [Scoped R] [Inhabited Env] in
/-- The height of the branch that the machine runs: how many places there are below it. -/
def topHeight (m : MachineState R Env Call Clause Term Store Rel Op ε) : ℕ := m.places.length - 1

/-- **The machine is about to make a call**: `rel` with `args` in the store `σ`, and then the goals
`K`. The goals are read in the frames of their clauses. -/
def AboutToCall (m : MachineState R Env Call Clause Term Store Rel Op ε) (rel : Rel)
    (args : List Term) (K : List (Pending (Atom Rel Op Term) Height)) (σ : Store) : Prop :=
  ∃ a goals root below, m.places = some (.inr (.run σ (a :: goals), root)) :: below ∧
    C.readAll (a :: goals) (m.arena.expand root) = .atom (.call rel args) :: K

/-- **What may come of an evaluation of the next goal of the machine**, and how long it may take. As
`EvaluationAt`, but for the state in which the machine goes on. -/
inductive EvaluationIn (rate bound : ℕ) : MachineState R Env Call Clause Term Store Rel Op ε →
    Attempt (MachineState R Env Call Clause Term Store Rel Op ε) → Prop
  /-- The only answer. -/
  | only {k : ℕ} {tries : ClausesTried Rel (Fin k → V.Value) V}
      {rules : List (Rule L (Text L Rel Op))} {m : MachineState R Env Call Clause Term Store Rel Op ε}
      {rel : Rel} {args : List Term} {K : List (Pending (Atom Rel Op Term) Height)} {σ σ' : Store}
      {parts : Fin k → Term} {places : List (Option (L.Tmpl k))} {outs : List (L.Tmpl k)}
      {c b : Bool} {j n saved : ℕ} {work : ℕ∞} {copied : ℕ → ℕ} :
      AboutToCall C m rel args K σ →
      EvaluableAt V W bound tries m.found rel args σ parts places rules →
      Evaluates V Set.univ (W.errors m.found) tries c j n b
        (.clauses .only rules (patternOf V places) (some (overParts V outs))) →
      unifyAll S (outputsOf places args) (resultTerms places outs parts) σ = some σ' →
      saved ≤ n + 1 → (∀ i : ℕ, i ≤ work → i ≤ rate * j + copied (i + 1)) →
      EvaluationIn rate bound m ⟨work, copied, some (C.afterGoal keep (some σ') m, saved)⟩
  /-- The first answer, if a commitment comes next that covers the branch in which the call is made,
  and so takes away what the call would leave waiting. -/
  | first {k : ℕ} {tries : ClausesTried Rel (Fin k → V.Value) V}
      {rules : List (Rule L (Text L Rel Op))} {m : MachineState R Env Call Clause Term Store Rel Op ε}
      {rel : Rel} {args : List Term} {s : Height} {K : List (Pending (Atom Rel Op Term) Height)}
      {σ σ' : Store} {parts : Fin k → Term} {places : List (Option (L.Tmpl k))}
      {outs : List (L.Tmpl k)} {c b : Bool} {j n saved : ℕ} {work : ℕ∞} {copied : ℕ → ℕ} :
      AboutToCall C m rel args (.commit s :: K) σ → heights.covers s (topHeight m) = true →
      EvaluableAt V W bound tries m.found rel args σ parts places rules →
      Evaluates V Set.univ (W.errors m.found) tries c j n b
        (.clauses .first rules (patternOf V places) (some (overParts V outs))) →
      unifyAll S (outputsOf places args) (resultTerms places outs parts) σ = some σ' →
      saved ≤ n + 1 → (∀ i : ℕ, i ≤ work → i ≤ rate * j + copied (i + 1)) →
      EvaluationIn rate bound m ⟨work, copied, some (C.afterGoal keep (some σ') m, saved)⟩
  /-- That there is no answer. -/
  | none {k : ℕ} {tries : ClausesTried Rel (Fin k → V.Value) V}
      {rules : List (Rule L (Text L Rel Op))} {m : MachineState R Env Call Clause Term Store Rel Op ε}
      {rel : Rel} {args : List Term} {K : List (Pending (Atom Rel Op Term) Height)} {σ : Store}
      {parts : Fin k → Term} {places : List (Option (L.Tmpl k))} {c b : Bool} {d : Demand}
      {j n saved : ℕ} {work : ℕ∞} {copied : ℕ → ℕ} :
      AboutToCall C m rel args K σ →
      EvaluableAt V W bound tries m.found rel args σ parts places rules →
      Evaluates V Set.univ (W.errors m.found) tries c j n b
        (.clauses d rules (patternOf V places) .none) →
      saved ≤ n + 1 → (∀ i : ℕ, i ≤ work → i ≤ rate * j + copied (i + 1)) →
      EvaluationIn rate bound m ⟨work, copied, some (C.afterGoal keep .none m, saved)⟩
  /-- Nothing: it declines, or it is interrupted, or it goes on for ever. -/
  | unfinished {k : ℕ} {tries : ClausesTried Rel (Fin k → V.Value) V}
      {rules : List (Rule L (Text L Rel Op))} {m : MachineState R Env Call Clause Term Store Rel Op ε}
      {rel : Rel} {args : List Term} {K : List (Pending (Atom Rel Op Term) Height)} {σ : Store}
      {parts : Fin k → Term} {places : List (Option (L.Tmpl k))} {work : ℕ∞} {copied : ℕ → ℕ} :
      AboutToCall C m rel args K σ →
      EvaluableAt V W bound tries m.found rel args σ parts places rules →
      (∀ i : ℕ, i < work → ∃ c j n, Begun V Set.univ (W.errors m.found) tries c j n
        (.clauses rules (patternOf V places)) ∧ i ≤ rate * j + copied (i + 1)) →
      EvaluationIn rate bound m ⟨work, copied, .none⟩
  /-- It has not even begun. -/
  | refused {m : MachineState R Env Call Clause Term Store Rel Op ε} {work : ℕ∞}
      {copied : ℕ → ℕ} : (∀ i : ℕ, i < work → i < copied (i + 1)) →
        EvaluationIn rate bound m ⟨work, copied, .none⟩

end Outcomes

/-! ## Why it is right -/

section Right

variable {Term Store Rel Op ε : Type} [DecidableEq Rel] {L : TemplateLanguage Term}
  {S : StoreAlgebra Term Store Op} {X : ExactStore S} {V : TermValues L X} {query : List Term}
  {W : World L Store Rel Op ε (Text L Rel Op)} {R : Type → Type} [Scoped R]
  {Env Call Clause : Type} [Inhabited Env]
  {C : CompiledClauses R (Pending (Atom Rel Op Term)) Env Call Clause Store Store ε}
  {written : ∀ S : Type, R S → List (Use S)} {most : ℕ} {keep : ℕ → ℕ → ℕ} {rate bound : ℕ}
  {T : Tariff}

omit [DecidableEq Rel] in
/-- **The search is about to make the same call**, and then the same goals. -/
theorem AboutToCall.search {m : MachineState R Env Call Clause Term Store Rel Op ε} {rel : Rel}
    {args : List Term} {K : List (Pending (Atom Rel Op Term) Height)} {σ : Store}
    (about : AboutToCall C m rel args K σ) {κ : ℕ} {x : PrologState Term Store Rel Op ε}
    (related : C.Related written (fun _ => Pending.uses) most κ m x) :
    ∃ u goals rest, x = ⟨m.found, (u, .inr ⟨.atom (.call rel args) :: goals, σ⟩) :: rest,
        m.raised⟩ ∧
      SameBranch u (⟨goals, σ⟩ : Branch (Atom Rel Op Term) Store (List ℕ)) (topHeight m)
        ⟨K, σ⟩ := by
  obtain ⟨a, left, root, below, shape, reads⟩ := about
  obtain ⟨u, goals, rest, same, f, g, own, own', equal⟩ :=
    CompiledClauses.related_top related shape
  rw [reads] at equal
  have equal := (Agenda.mk.inj equal).1
  cases goals with
  | nil => cases equal
  | cons p goals =>
      obtain ⟨first, later⟩ := List.cons.inj equal
      obtain rfl := atom_of_rename first
      refine ⟨u, goals, rest, same, f, g, own, fun s => ?_, ?_⟩
      · rw [own' s, topHeight, shape, List.length_cons, Nat.add_sub_cancel]
      · exact congrArg
          (fun goals => (⟨goals, σ⟩ : Branch (Atom Rel Op Term) Store Cover)) later

/-- **The state after the goal stands for the state of the search after the call.** -/
theorem AboutToCall.steps {m : MachineState R Env Call Clause Term Store Rel Op ε} {rel : Rel}
    {args : List Term} {K : List (Pending (Atom Rel Op Term) Height)} {σ : Store}
    (about : AboutToCall C m rel args K σ)
    (ok : C.Admissible (searchGoals L S W) written (fun _ => Pending.uses) most)
    (enough : ∀ n l, n ≤ l → n ≤ keep n l) (o : Option Store) :
    StepsAs (progressMachine addresses ((searchGoals L S W).knowing (callKnown rel args σ o)).rules)
      (2 * (most + 2)) (C.Related written (fun _ => Pending.uses) most) (· = 1) m
        (C.afterGoal keep o m) := by
  obtain ⟨a, left, root, below, shape, reads⟩ := about
  rw [CompiledClauses.readAll_cons] at reads
  refine CompiledClauses.known_step ok enough callKnown_blind shape ?_
  rw [(List.cons.inj reads).1]
  exact callKnown_here

variable (V query C written most) in
/-- The states of the machine and of the search that belong together, if the search is in order. -/
abbrev Together (κ : ℕ) (m : MachineState R Env Call Clause Term Store Rel Op ε)
    (x : PrologState Term Store Rel Op ε) : Prop :=
  Orderly V query x ∧ C.Related written (fun _ => Pending.uses) most κ m x

variable (V query C written most) in
/-- The machine stands for some state of the search. -/
def Standing (m : MachineState R Env Call Clause Term Store Rel Op ε) : Prop :=
  ∃ κ x, Together V query C written most κ m x

omit [DecidableEq Rel] in
/-- An evaluation pays for its time, and for the steps of the machine that its result may bring. -/
theorem result_is_paid (paid : rate * (bound + 1) + T.step * (2 * (most + 2)) < T.pace)
    {j n i e : ℕ} (work : j ≤ (bound + 1) * (n + 1)) (time : i ≤ rate * j + e) :
    i + T.step * (2 * (most + 2)) < T.pace * (n + 1) + e := by
  have used := Nat.mul_le_mul_left rate work
  rw [← Nat.mul_assoc] at used
  have total : (rate * (bound + 1) + T.step * (2 * (most + 2))) * (n + 1) < T.pace * (n + 1) :=
    Nat.mul_lt_mul_of_pos_right paid n.succ_pos
  rw [Nat.add_mul] at total
  have once : T.step * (2 * (most + 2)) ≤ T.step * (2 * (most + 2)) * (n + 1) :=
    Nat.le_mul_of_pos_right _ n.succ_pos
  omega

/-- An attempt that finds the state after the goal is right, if this is right for the search. `next`
is the state of the search after the call. -/
theorem AboutToCall.right {m : MachineState R Env Call Clause Term Store Rel Op ε} {rel : Rel}
    {args : List Term} {K : List (Pending (Atom Rel Op Term) Height)} {σ : Store}
    (about : AboutToCall C m rel args K σ)
    (ok : C.Admissible (searchGoals L S W) written (fun _ => Pending.uses) most)
    (enough : ∀ n l, n ≤ l → n ≤ keep n l) (stands : Standing V query C written most m)
    {o : Option Store} {saved : ℕ} {work : ℕ∞} {copied : ℕ → ℕ}
    (inTime : ∀ ⦃i : ℕ⦄, i < work → ∀ ⦃x⦄, Orderly V query x →
      (∃ u goals rest, x = ⟨m.found, (u, .inr ⟨.atom (.call rel args) :: goals, σ⟩) :: rest,
        m.raised⟩) → ∃ n, (searchSeen V query W).Still n x ∧ i < T.pace * n + copied (i + 1))
    (found : ∀ ⦃i : ℕ⦄, work = i → ∀ {u : List ℕ}
      {goals : List (Pending (Atom Rel Op Term) (List ℕ))}
      {rest : Waiting (Branch (Atom Rel Op Term) Store) Store},
      SameBranch u (⟨goals, σ⟩ : Branch (Atom Rel Op Term) Store (List ℕ)) (topHeight m) ⟨K, σ⟩ →
        Orderly V query
          ⟨m.found, (u, .inr ⟨.atom (.call rel args) :: goals, σ⟩) :: rest, m.raised⟩ →
            let next : PrologState Term Store Rel Op ε := match o with
              | some σ' => ⟨m.found, (u, .inr ⟨goals, σ'⟩) :: rest, m.raised⟩
              | none => ⟨m.found, rest, m.raised⟩
            Orderly V query next ∧ ∃ n, (searchSeen V query W).Saves n
              ⟨m.found, (u, .inr ⟨.atom (.call rel args) :: goals, σ⟩) :: rest, m.raised⟩ next ∧
                saved ≤ n ∧ i + T.step * (2 * (most + 2)) < T.pace * n + copied (i + 1)) :
    (⟨work, copied, some (C.afterGoal keep o m, saved)⟩ :
        Attempt (MachineState R Env Call Clause Term Store Rel Op ε)).Right (searchSeen V query W) T
      (Together V query C written most) (Standing V query C written most) m := by
  have steps := about.steps ok enough o
  have there : ∀ ⦃i : ℕ⦄, work = i → ∀ ⦃κ x x'⦄, Orderly V query x →
      C.Related written (fun _ => Pending.uses) most κ m x →
        (progressMachine addresses ((searchGoals L S W).knowing
          (callKnown rel args σ o)).rules).next x = some x' →
            Orderly V query x' ∧ ∃ n, (searchSeen V query W).Saves n x x' ∧ saved ≤ n ∧
              i + T.step * (2 * (most + 2)) < T.pace * n + copied (i + 1) := by
    intro i ended κ x x' orderly related one
    obtain ⟨u, goals, rest, rfl, names⟩ := about.search related
    obtain rfl := Option.some.inj ((knowing_next callKnown_here).symm.trans one)
    exact found ended names orderly
  refine .of_steps (W := List Store × Option ε) (s := 2 * (most + 2))
    (fun i more κ x orderly related => ?_) fun i ended a' saved' same => ?_
  · obtain ⟨u, goals, rest, same, -⟩ := about.search related
    exact inTime more orderly ⟨u, goals, rest, same⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj same)
    refine ⟨?_, _, steps, there ended⟩
    obtain ⟨κ, x, orderly, related⟩ := stands
    obtain ⟨_, x', κ', rfl, ran, related', -⟩ := steps related
    rw [Machine.run_one] at ran
    exact ⟨κ', x', (there ended orderly related ran).1, related'⟩

/-- **An evaluation of the next goal is an attempt that is right**, in every state of the machine
that stands for a state of the search. -/
theorem EvaluationIn.right (sees : SeesValues V query W)
    (ok : C.Admissible (searchGoals L S W) written (fun _ => Pending.uses) most)
    (enough : ∀ n l, n ≤ l → n ≤ keep n l)
    (paid : rate * (bound + 1) + T.step * (2 * (most + 2)) < T.pace)
    {m : MachineState R Env Call Clause Term Store Rel Op ε}
    {t : Attempt (MachineState R Env Call Clause Term Store Rel Op ε)}
    (evaluation : EvaluationIn V W C keep rate bound m t)
    (stands : Standing V query C written most m) :
    t.Right (searchSeen V query W) T (Together V query C written most)
      (Standing V query C written most) m := by
  have pace : rate * (bound + 1) < T.pace := (Nat.le_add_right ..).trans_lt paid
  -- while the evaluation goes on, the search shows nothing
  have silent : ∀ {k : ℕ} {tries : ClausesTried Rel (Fin k → V.Value) V}
      {rules : List (Rule L (Text L Rel Op))} {rel : Rel} {args : List Term} {σ : Store}
      {parts : Fin k → Term} {places : List (Option (L.Tmpl k))} {c : Bool} {j n i e : ℕ}
      {x : PrologState Term Store Rel Op ε},
      EvaluableAt V W bound tries m.found rel args σ parts places rules →
      Begun V Set.univ (W.errors m.found) tries c j n (.clauses rules (patternOf V places)) →
      i ≤ rate * j + e → Orderly V query x →
      (∃ u goals rest, x = ⟨m.found, (u, .inr ⟨.atom (.call rel args) :: goals, σ⟩) :: rest,
        m.raised⟩) → ∃ n, (searchSeen V query W).Still n x ∧ i < T.pace * n + e := by
    rintro k tries rules rel args σ parts places c j n i e _ here begun time orderly
      ⟨u, goals, rest, rfl⟩
    exact ⟨n + 1, (begun.still here.steady here.sifts here.tried here.known here.read.called
      orderly.apart m.raised).watch _,
      time_is_paid pace (begun.work_within here.bounded here.tried) time⟩
  cases evaluation with
  | only about here eval unified earned time =>
      refine about.right ok enough stands
        (fun i more x orderly calls => silent here eval.begun (time i more.le) orderly calls)
          fun i ended u goals rest names orderly => ?_
      obtain ⟨σ₁, unified', orderly', saves⟩ :=
        eval.replaces_call sees here.steady here.sifts here.read here.known here.tried orderly
      obtain rfl := Option.some.inj (unified.symm.trans unified')
      exact ⟨orderly', _, saves, earned,
        result_is_paid paid (eval.begun.work_within here.bounded here.tried) (time i ended.ge)⟩
  | first about covers here eval unified earned time =>
      refine about.right ok enough stands
        (fun i more x orderly calls => silent here eval.begun (time i more.le) orderly calls)
          fun i ended u goals rest names orderly => ?_
      obtain ⟨s', goals, rfl, within⟩ := commit_of_same names covers
      obtain ⟨σ₁, unified', -, saves⟩ := eval.replaces_first within sees here.steady here.sifts
        here.read here.known here.tried orderly
      obtain rfl := Option.some.inj (unified.symm.trans unified')
      obtain ⟨σ₂, unified₂, returned⟩ := eval.binds here.read
      obtain rfl := Option.some.inj (unified.symm.trans unified₂)
      exact ⟨orderly.later returned.good returned.keeps, _, saves.earlier rfl rfl, earned,
        result_is_paid paid (eval.begun.work_within here.bounded here.tried) (time i ended.ge)⟩
  | none about here eval earned time =>
      refine about.right ok enough stands
        (fun i more x orderly calls => silent here eval.begun (time i more.le) orderly calls)
          fun i ended u goals rest names orderly => ?_
      obtain ⟨orderly', saves⟩ :=
        eval.replaces_failure here.steady here.sifts here.read here.known here.tried orderly
      exact ⟨orderly', _, saves, earned,
        result_is_paid paid (eval.begun.work_within here.bounded here.tried) (time i ended.ge)⟩
  | unfinished about here time =>
      refine .of_steps (W := Unit) (s := 0) (fun i more κ x orderly related => ?_)
        fun _ _ _ _ found => nomatch found
      obtain ⟨c, j, n, begun, le⟩ := time i more
      obtain ⟨u, goals, rest, same, -⟩ := about.search related
      exact silent here begun le orderly ⟨u, goals, rest, same⟩
  | refused time =>
      refine .of_steps (W := Unit) (s := 0) (fun i more κ x orderly related => ⟨0, .zero _, ?_⟩)
        fun _ _ _ _ found => nomatch found
      have copied := time i more
      dsimp only
      omega

end Right

/-! ## The machine with evaluations -/

section Machine

variable {N Term Store Rel Op ε : Type} [DecidableEq Rel] {L : TemplateLanguage Term}
  {S : StoreAlgebra Term Store Op} {X : ExactStore S} (V : TermValues L X) (query : List Term)
  (W : World L Store Rel Op ε (Text L Rel Op)) {R : Type → Type} [Scoped R]
  {Env Call Clause : Type} [Inhabited Env]
  (C : CompiledClauses R (Pending (Atom Rel Op Term)) Env Call Clause Store Store ε)
  (keep : ℕ → ℕ → ℕ) (T : Tariff) (allowed : N → ℤ → ℕ → Bool)
  (plan : N → MachineState R Env Call Clause Term Store Rel Op ε →
    Option (Attempt (MachineState R Env Call Clause Term Store Rel Op ε)))
  (learn : N → WithAccount (MachineState R Env Call Clause Term Store Rel Op ε) →
    WithAccount (MachineState R Env Call Clause Term Store Rel Op ε) → N)

/-- Does the machine do a goal now? Then its step puts something into the account. The other steps
try a clause or take a dead place away. -/
def onGoal (m : MachineState R Env Call Clause Term Store Rel Op ε) : Bool :=
  match m.places with
  | some (.inr (.run _ _, _)) :: _ => true
  | _ => false

/-- **The machine for compiled clauses that also evaluates calls.** `plan` says in which states an
evaluation is tried, and what comes of it; `allowed` looks at the account; both may depend on a
memory of what has happened before, and `learn` says what is remembered. -/
abbrev machineEvaluating :
    Machine (WithAccount (MachineState R Env Call Clause Term Store Rel Op ε) × N)
      (List (Set (List V.Value)) × Option ε) :=
  ((sharedMachine keep (C.rules (searchGoals L S W))).watch
    (shownAs (V.seen query))).remembering T onGoal allowed plan learn

variable {V query W C keep T allowed plan learn} {written : ∀ S : Type, R S → List (Use S)}
  {most rate bound : ℕ}

/-- **Compiled clauses, last calls that give their frames up, conditions that are branches, and
calls that are evaluated as functions, all in one machine**, are Prolog's search: the same answers
in the same order and number, and the same end, from all states that belong together. What `plan`
says has to be right only in states of the machine that stand for a state of the search. -/
theorem evaluations_in_machine (sees : SeesValues V query W)
    (ok : C.Admissible (searchGoals L S W) written (fun _ => Pending.uses) most)
    (enough : ∀ n l, n ≤ l → n ≤ keep n l) (positive : 0 < T.step)
    (holds : ∀ {n b c}, allowed n b c = true → (c : ℤ) ≤ b)
    (paid : rate * (bound + 1) + T.step * (2 * (most + 2)) < T.pace)
    (right : ∀ {n m t}, Standing V query C written most m → plan n m = some t →
      EvaluationIn V W C keep rate bound m t) :
    Simulates (machineEvaluating V query W C keep T allowed plan learn) (searchSeen V query W)
      (T.scaled (2 * (most + 2))).factor
        fun k z x => (Standing V query C written most z.1.place ∧ z.1.Follows (plan z.2)) ∧
          Covers (searchSeen V query W) T (2 * (most + 2)) (Together V query C written most) k z.1
            x := by
  have kept : (searchSeen V query W).Keeps (Orderly V query) := fun _ _ orderly one =>
    orderly_keeps sees orderly one
  have goes := CompiledClauses.goes_on ok enough
  rw [searchGoals_rules] at goes
  have sim := (goes.watch (shownAs (V.seen query))).keeping kept
  refine remembering_simulates (P := Standing V query C written most) sim
    (progressMachine_onward_map ..) ?_ positive holds ?_ fun stands planned =>
      (right stands planned).right sees ok enough paid stands
  · rintro m m' ⟨κ, x, together⟩ one
    obtain ⟨c, x', κ', -, together', -⟩ := sim.next together one
    exact ⟨κ', x', together'⟩
  · intro m m' _ full moved
    unfold onGoal at full
    split at full
    · next σ goals root below shape =>
        have advances := CompiledClauses.running_advances ok enough shape
        rw [searchGoals_rules] at advances
        have here : sharedStep keep (C.rules (searchGoals L S W)) m = m' := by
          have moved' : (sharedMachine keep (C.rules (searchGoals L S W))).next m = some m' := moved
          simpa only [sharedMachine, shape, Option.some.injEq] using moved'
        subst here
        exact (advances.watch _).keeping kept
    · cases full

end Machine

/-! ## The evaluator beside the machine -/

section Trials

variable {Term Store Rel Op ε : Type} {L : TemplateLanguage Term}
  (S : StoreAlgebra Term Store Op) {X : ExactStore S} {R : Type → Type} [Scoped R]
  {Env Call Clause : Type} [Inhabited Env]
  (C : CompiledClauses R (Pending (Atom Rel Op Term)) Env Call Clause Store Store ε)
  (keep : ℕ → ℕ → ℕ) (I : List Store → (k : ℕ) → Insight L Rel Op k)
  (index : CallIndex L Store Rel Op) (rate : ℕ)

/-- **What is asked of a call** at the height `j`, before the goals `K`: its first answer, if a
commitment comes next that covers this height; otherwise its only answer. -/
def askedBefore (j : ℕ) : List (Pending (Atom Rel Op Term) Height) → Demand
  | .commit s :: _ => if heights.covers s j then .first else .only
  | _ => .only

/-- **Try the next goal of the machine**, if it is the call of a procedure that exists, `trial` has a
proposal for a call of `rel` with `args` in the store `σ`, and the index gives clauses for it. -/
def tryNextIn (trial : MachineState R Env Call Clause Term Store Rel Op ε → Rel → List Term → Store →
      Option (Trial L)) (m : MachineState R Env Call Clause Term Store Rel Op ε) :
    Option (Attempt (MachineState R Env Call Clause Term Store Rel Op ε)) :=
  match m.places with
  | some (.inr (.run σ (a :: goals), root)) :: _ =>
      match C.readAll (a :: goals) (m.arena.expand root) with
      | .atom (.call rel args) :: K =>
          (trial m rel args σ).bind fun t =>
            if (I m.found t.size).known rel = true then
              ((index m.found t.size).now rel t.places).map fun rules =>
                match (evaluator (I m.found t.size) .careful (index m.found t.size) t.depth).clauses
                    true (askedBefore (topHeight m) K) rules t.places with
                | .found j n (_, some outs) => timed t.before (rate * j) t.after
                    ((unifyAll S (outputsOf t.places args) (resultTerms t.places outs t.parts)
                      σ).map fun σ' => (C.afterGoal keep (some σ') m, min t.claimed (n + 1)))
                | .found j n (_, none) => timed t.before (rate * j) 0
                    (some (C.afterGoal keep none m, min t.claimed (n + 1)))
                | .declined j _ => timed t.before (rate * j) 0 none
                | .interrupted j _ => timed t.before (rate * j) 0 none
            else none
      | _ => none
  | _ => none

variable {S C keep I index rate} [DecidableEq Rel] {W : World L Store Rel Op ε (Text L Rel Op)}
  {V : TermValues L X} {bound : ℕ}
  {trial : MachineState R Env Call Clause Term Store Rel Op ε → Rel → List Term → Store →
    Option (Trial L)}

/-- **Whatever is proposed, what comes of it is right**, if the call is read in the right way and the
index is right. -/
theorem tryNextIn_right (right : ∀ found k, (I found k).Right V (W.errors found))
    (any : ∀ n, Fin n → V.Value) (steady : ∀ found, Steady W found)
    (indexed : index.Right V W bound) {m : MachineState R Env Call Clause Term Store Rel Op ε}
    (read : ∀ {rel args K σ t}, AboutToCall C m rel args K σ → trial m rel args σ = some t →
      ReadAs V σ args t.parts t.places)
    {a : Attempt (MachineState R Env Call Clause Term Store Rel Op ε)}
    (tried : tryNextIn S C keep I index rate trial m = some a) :
    EvaluationIn V W C keep rate bound m a := by
  unfold tryNextIn at tried
  split at tried
  · next σ a₀ goals root below shape =>
      split at tried
      · next rel args K reads =>
          have about : AboutToCall C m rel args K σ := ⟨a₀, goals, root, below, shape, reads⟩
          obtain ⟨t, chosen, tried⟩ := Option.bind_eq_some_iff.mp tried
          split at tried
          · next known =>
              obtain ⟨rules, given, rfl⟩ := Option.map_eq_some_iff.mp tried
              have reading := read about chosen
              have here : EvaluableAt V W bound (index.tries V m.found t.size) m.found rel args σ
                  t.parts t.places rules :=
                ⟨reading, (right m.found t.size).known known, steady m.found,
                  indexed.sifts m.found t.size, ⟨_, rfl, given⟩, indexed.within m.found t.size⟩
              have report := (evaluator_right (tries := index.tries V m.found t.size)
                (right m.found t.size) any (index m.found t.size).gives t.depth).clauses true
                  (askedBefore (topHeight m) K) rules t.places
              generalize (evaluator (I m.found t.size) .careful (index m.found t.size)
                t.depth).clauses true (askedBefore (topHeight m) K) rules t.places = r at report ⊢
              cases r with
              | found j n result =>
                  have earned : min t.claimed (n + 1) ≤ n + 1 := Nat.min_le_right ..
                  obtain ⟨waits, result⟩ := result
                  cases result with
                  | none => exact .none about here report earned fun i le => timed_inTime le
                  | some outs =>
                      obtain ⟨σ', unified, -⟩ := Evaluates.binds reading report
                      simp only [unified, Option.map_some]
                      cases K with
                      | nil =>
                          exact .only about here report unified earned fun i le => timed_inTime le
                      | cons p K =>
                          cases p with
                          | commit s =>
                              by_cases covers : heights.covers s (topHeight m) = true
                              · simp only [askedBefore, ite_eq_left covers] at report
                                exact .first about covers here report unified earned
                                  fun i le => timed_inTime le
                              · simp only [askedBefore, ite_eq_right covers] at report
                                exact .only about here report unified earned
                                  fun i le => timed_inTime le
                          | _ =>
                              exact .only about here report unified earned
                                fun i le => timed_inTime le
              | declined j n =>
                  exact .unfinished about here fun i less =>
                    ⟨true, j, n, report, timed_inTime less.le⟩
              | interrupted j n =>
                  exact .unfinished about here fun i less =>
                    ⟨true, j, n, report, timed_inTime less.le⟩
          · cases tried
      · cases tried
  · cases tried

end Trials

/-! ## Queries -/

section Queries

variable {N Term Store Rel Op ε : Type} [DecidableEq Rel] {L : TemplateLanguage Term}
  {S : StoreAlgebra Term Store Op} {X : ExactStore S} {V : TermValues L X} {query : List Term}
  {W : World L Store Rel Op ε (Text L Rel Op)} [Inhabited Term] {clauses : Plan L Store Rel Op}
  {keep : ℕ → ℕ → ℕ} {T : Tariff} {allowed : N → ℤ → ℕ → Bool} {most rate bound : ℕ}
  {plan : N → ReferenceState L Store Rel Op ε →
    Option (Attempt (ReferenceState L Store Rel Op ε))}
  {learn : N → WithAccount (ReferenceState L Store Rel Op ε) →
    WithAccount (ReferenceState L Store Rel Op ε) → N}

/-- **A query may be run with compiled clauses and with evaluations of calls, both at once**, for
every program: whatever is compiled, whatever is left to the search, and whichever calls are
evaluated, as long as the plans are right. It shows the answers of Prolog's search, in the same
order and number, and has the same end. All its work together is at most
`b + (pace + share + 2 * (most + 2) * step) * m` units of time for `m` steps of the search alone,
where `b` is what the account holds in the beginning (`GoesOnFor.ends_within`,
`GoesOnFor.sees_within`). -/
theorem prolog_with_evaluations (sees : SeesValues V query W) (right : clauses.Right L S W)
    (few : ∀ rel args τ, (clauses.clauses rel args τ).length ≤ most)
    (enough : ∀ n l, n ≤ l → n ≤ keep n l) (positive : 0 < T.step)
    (holds : ∀ {n b c}, allowed n b c = true → (c : ℤ) ≤ b)
    (paid : rate * (bound + 1) + T.step * (2 * (most + 2)) < T.pace)
    (evaluates : ∀ {n m t}, Standing V query (clauses.bodies L S W.errors).clauses
      (fun _ => Pending.uses) most m → plan n m = some t →
        EvaluationIn V W (clauses.bodies L S W.errors).clauses keep rate bound m t)
    {q : Query Term Store (Text L Rel Op)} (good : V.Good q.store)
    (frame : ∀ i, V.Knows q.store (q.frame i)) (seen : ∀ t ∈ query, V.Knows q.store t) (n₀ : N)
    (b : ℕ) :
    GoesOnFor
      (machineEvaluating V query W (clauses.bodies L S W.errors).clauses keep T allowed plan learn)
      (searchSeen V query W) (T.scaled (2 * (most + 2))).factor b
        (⟨startByReference q, 0, 0, b⟩, n₀) (prologStart q) :=
  have start := ⟨orderly_start q good frame seen, right.start few q⟩
  (evaluations_in_machine sees (right.admissible few) enough positive holds paid
    evaluates).goesOnFor ⟨⟨⟨0, _, start⟩, .inl rfl⟩, Covers.start (κ := 0) start b⟩

end Queries

/-! ## Terms of first order -/

section Terms

open Mettapedia.Logic.LP
open Mettapedia.GSLT.LanguageDef.CompiledTwoSidedHeadProgram
open Mettapedia.GSLT.LanguageDef.PartlyKnownTerms

universe r

variable {σ : LPSignature.{0, 0, r, 0}} [DecidableEq σ.vars] [DecidableEq σ.constants]
  [DecidableEq σ.functionSymbols] [Inhabited (Term σ)] {name : ℕ → σ.vars}
  {injective : Function.Injective name} {Rel Op ε : Type}

/-- **Every call of the machine may be tried**, in the way that the policy says. -/
def tryCallsIn (policy : Policy (ReferenceState (headTemplates σ) (Subst σ × ℕ) Rel Op ε))
    (m : ReferenceState (headTemplates σ) (Subst σ × ℕ) Rel Op ε) (_ : Rel) (args : List (Term σ))
    (store : Subst σ × ℕ) : Option (Trial (headTemplates σ)) :=
  if policy.use m then
    some ⟨_, fun i => .var ((partsOf (args.map store.1.applyTerm)).get i),
      placesOf (args.map store.1.applyTerm), policy.depth m, policy.before m, policy.after m,
      policy.claimed m⟩
  else none

variable [DecidableEq Rel] {N : Type} {G : TermGoals σ Op ε} {unknown : Rel → Option ε}
  {query : List (Term σ)} {P : Program (headTemplates σ) Rel (Text (headTemplates σ) Rel Op)}
  {clauses : Plan (headTemplates σ) (Subst σ × ℕ) Rel Op} {keep : ℕ → ℕ → ℕ} {T : Tariff}
  {rate : ℕ} {allowed : N → ℤ → ℕ → Bool}
  {indexes : N → CallIndex (headTemplates σ) (Subst σ × ℕ) Rel Op}
  {policies : N → Policy (ReferenceState (headTemplates σ) (Subst σ × ℕ) Rel Op ε)}
  {learn : N → WithAccount (ReferenceState (headTemplates σ) (Subst σ × ℕ) Rel Op ε) →
    WithAccount (ReferenceState (headTemplates σ) (Subst σ × ℕ) Rel Op ε) → N}

variable (name) (G) (unknown) (P) (clauses) in
/-- The compiled clauses of a program, as the plan says. -/
abbrev compiledClauses :=
  (clauses.bodies (headTemplates σ) (termStore name G) (termWorld P G unknown).errors).clauses

variable (injective) (G) (unknown) (query) (P) (clauses) (keep) (T) (rate) (allowed) (indexes)
  (policies) (learn) in
/-- **The machine that runs a program** with the clauses compiled that the plan says, and with the
calls evaluated that the policies say. -/
abbrev programByReference :
    Machine (WithAccount (ReferenceState (headTemplates σ) (Subst σ × ℕ) Rel Op ε) × N)
      (List (Set (List (termValues injective G).Value)) × Option ε) :=
  machineEvaluating (termValues injective G) query (termWorld P G unknown)
    (compiledClauses name G unknown P clauses) keep T allowed
      (fun n => tryNextIn (termStore name G) (compiledClauses name G unknown P clauses) keep
        (fun _ => termInsight G unknown) (indexes n) rate (tryCallsIn (policies n))) learn

/-- **Every program may be run with any of its clauses compiled and any of its calls evaluated.**
Whatever is compiled (`clauses`), whichever calls are tried, however deep the evaluator goes,
however long it takes to copy inputs and results, and whatever is learned: from the start of every
query, the machine with one arena for all frames shows the answers of Prolog's search, in the same
order and number, and has the same end. -/
theorem compiled_and_evaluated {most bound : ℕ} (blind : G.Blind)
    (right : clauses.Right (headTemplates σ) (termStore name G) (termWorld P G unknown))
    (few : ∀ rel args τ, (clauses.clauses rel args τ).length ≤ most)
    (indexed : ∀ n, (indexes n).Right (termValues injective G) (termWorld P G unknown) bound)
    (enough : ∀ n l, n ≤ l → n ≤ keep n l) (positive : 0 < T.step)
    (holds : ∀ {n b c}, allowed n b c = true → (c : ℤ) ≤ b)
    (paid : rate * (bound + 1) + T.step * (2 * (most + 2)) < T.pace)
    {q : Query (Term σ) (Subst σ × ℕ) (Text (headTemplates σ) Rel Op)}
    (good : (termValues injective G).Good q.store)
    (frame : ∀ i, (termValues injective G).Knows q.store (q.frame i))
    (seen : ∀ t ∈ query, (termValues injective G).Knows q.store t) (n₀ : N) (b : ℕ) :
    GoesOnFor
      (programByReference injective G unknown query P clauses keep T rate allowed indexes policies
        learn)
      (searchSeen (termValues injective G) query (termWorld P G unknown))
      (T.scaled (2 * (most + 2))).factor b (⟨startByReference q, 0, 0, b⟩, n₀) (prologStart q) := by
  refine prolog_with_evaluations (seesValues_termWorld blind) right few enough positive holds paid
    (fun stands tried => tryNextIn_right (fun _ _ => termInsight_right blind)
      (fun _ _ => (Term.var (name 0) : Term σ)) (fun _ _ _ => ⟨rfl, rfl⟩) (indexed _) ?_ tried)
        good frame seen n₀ b
  intro rel args K store t about chosen
  obtain ⟨κ, x, orderly, related⟩ := stands
  obtain ⟨u, goals, rest, rfl, -⟩ := about.search related
  simp only [tryCallsIn] at chosen
  split at chosen
  · obtain rfl := Option.some.inj chosen
    have inOrder := orderly.inOrder u _ (List.mem_cons_self ..)
    refine placesOf_readAs inOrder.good fun a member => inOrder.knows a ?_
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.mem_cons_self .., member⟩)
  · cases chosen

end Terms

end ISOProlog.ClausesWithControl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

/-! ## Axioms -/

section Axioms

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

#print axioms ISOProlog.ClausesWithControl.AboutToCall.search
#print axioms ISOProlog.ClausesWithControl.AboutToCall.steps
#print axioms ISOProlog.ClausesWithControl.EvaluationIn.right
#print axioms ISOProlog.ClausesWithControl.evaluations_in_machine
#print axioms ISOProlog.ClausesWithControl.tryNextIn_right
#print axioms ISOProlog.ClausesWithControl.prolog_with_evaluations
#print axioms ISOProlog.ClausesWithControl.compiled_and_evaluated

end Axioms
