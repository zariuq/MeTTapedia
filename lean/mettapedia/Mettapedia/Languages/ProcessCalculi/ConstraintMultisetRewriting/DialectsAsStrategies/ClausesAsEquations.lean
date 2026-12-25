module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.PrologOnTheStep
public import Mettapedia.GSLT.LanguageDef.DefunctionalizedEquationBodies
public import Mettapedia.GSLT.Dynamics.RegionPortfolio

/-!
# Definite clauses run as equations of value `true`

A definite clause `h(ps) :- body` becomes the equation `h(ps) = body` of value `true`: each goal of
the body but the last is a call whose value must be `true`, the last goal is a last call, and an
empty body returns `true`. The machine that runs compiled equations
(`LanguageDef.DefunctionalizedEquationBodies.compiled`) can then run Prolog clauses. This module
proves that it runs them as Prolog does: the same answers, in the same order and number, and an end
exactly when Prolog's search ends. Runs with infinitely many answers, and runs that neither answer
nor end, are included; nothing here assumes that a search ends.

## The two evaluators

* **Prolog** (`prologStep`, `prologRun`): the SLD tree of the program over open terms under the
  leftmost rule (`sldOpen`), searched depth first with the clauses in program order. Compare Börger
  and Rosenzweig's rules for pure Prolog (Sections 2.1 to 2.3): they leave open which clauses a call
  takes as candidates, as long as every clause whose head unifies with it is among them, and here
  there are no others. On ground programs the tree is `ISOProlog.sld` (`sldOpen_ground`).
* **Equations** (`equationStep`, `equationRun`): the compiled equation machine on `equations T P`.

Both take their terms from one `TemplateLanguage`, and unification and renaming apart from one
`StoreAlgebra`. An answer is the store in which a derivation ends, so equal answers bind every
variable alike.

The program may change between answers: `P answers` is the program in force once `answers` have
been delivered, as when the caller asserts or retracts clauses before it asks for the next answer.
A call keeps the clauses it was entered with, which is the logical view of the database (Börger
and Rosenzweig, Section 4).

## What is proved

For every program, every such caller and every query:

* `equations_hand_over`: after `n` steps the machine can stop and give its state to Prolog's
  search, which goes on as if it had run the query from the start. That state is a state of
  Prolog's search, at most `2 * n` steps in.
* `prolog_answers_are_delivered`: what Prolog's search has delivered after `k` steps, the machine
  has delivered, in the same order, after at most `2 * k + 1`.
* `same_termination`: the one ends exactly when the other does.
* `equations_return_true`: every answer of the machine has the value `true`, so its store is all
  that it tells.
* `definite_clauses_admissible`: so the two are the same to a caller, who sees the answers in their
  order and whether they end, but no clock (`asSequence`). In the terms of `RegionPortfolio` the
  equations are an available plan for every input. `same_sequence_of_answers` says it by places: at
  every place, however far, both deliver the same answer or neither delivers one. By
  `Run.Lawful.equivalent_iff` this, with the common end, is exactly what `asSequence` observes.

**A unifier with an occurs check.** Most Prolog systems unify without one (Apt and Pellegrini,
Section 1); a machine that has one declines a cyclic binding. A `Cautious` unifier may decline, and
agrees with Prolog's wherever it does not. Its region is `Decided`: the inputs on which Prolog's
own search meets no clause head that it declines.

* `cautious_admissible`: in the region the equations are Prolog's search.
* `cautious_equivalent_iff`: on any one input they are so exactly when declining heads makes no
  difference to Prolog's search itself; the machine adds none.
* `cautious_hands_over`: as long as every call it has made was decided, the machine can stop before
  the next, decided or not, and give its state to Prolog's search with Prolog's own unifier.
* `decided_iff_machine`: the region seen from the machine, which never sees Prolog's search. An
  input is in it exactly when the machine makes no call it cannot decide.
* `decided_of_ended`: a run that has ended, with decided calls only, shows that its query was in
  the region.

**Unknown procedures.** Depending on a flag, Prolog raises an error at the call of a relation that
is neither defined nor declared (Börger and Rosenzweig, Section 6). The equations just fail there.

* `known_calls_admissible`: on the inputs that call only known relations (`CallsKnown`) the
  equations are Prolog's search, also to a caller who sees errors.
* `equations_equivalent_iff_no_error`: on any one input they are so exactly when Prolog's search
  raises no error.

**A check before each call.** Let the machine check, before each call, that the relation is known
and that every clause head the call meets is decided, and leave the first call that fails the
check, with its whole state, to Prolog's search. The check is computed from the state of the
machine and the program in force (`decidableMachineNext`, `decidableSafeCall`); it does not look at
Prolog's search.

* `checked_machine_admissible`: this machine is Prolog's search on every query, errors included.
* `never_hands_over_iff`: it runs a query wholly by itself exactly when no call of Prolog's search
  has a declined head and the search raises no error. A declined head counts even where the search
  never comes to its clause, because a call opens all its clauses at once here. A machine that
  always handed over would meet the first statement and not this one.

## How it is proved

`equationStep_simulates`: a step of the machine is zero, one or two steps of Prolog's search. A call
is one. Delivering an answer is two: one finds that no goal is left, the other records the store.
Returning `true` to a frame is none. So `n` steps of the machine make at most `2 * n` of the search
(`follows`). No two returns are adjacent, because a last goal is a last call and so every frame has
a goal left (`searchSteps_after_return`); so `2 * k + 1` steps of the machine are enough for `k` of
the search (`covers`).

`LanguageDef.HostCallMachine.simulates_repeats_stutter` is the tree's general simulation of one such
machine by another that may take more steps. It is not used here, because it bounds no number of
steps, and because the program of a `SharedContinuation` machine is fixed, while here it depends on
the answers already delivered.

## What is assumed

* `Truth`: the value `true` is a closed template, and unifies with itself without changing the
  store. The law of the store is needed (`Controls.unify_self_needed`). That the template reads no
  slot (`support_tmpl`) is used by no proof below.
* `Cautious`: where the unifier answers, Prolog's gives the same answer. It is also asked for a
  `Truth` of its own, so it must not decline the value
  (`Controls.declining_everything_has_no_value`).
* Nothing is asked of `fresh`, and nothing more of `unify`. How far `sldOpen` is Prolog's search
  over real terms therefore depends on the store algebra it is given.

The regions `Decided` and `CallsKnown` are sufficient and not necessary
(`Controls.undecided_yet_admissible`, `Controls.uncalled_yet_admissible`). The examples and
counterexamples are in `ClausesAsEquationsControls`.

## What is not covered

* Cut, if-then-else, negation, exceptions other than the one for an unknown procedure, built-in and
  all-solutions procedures, and goals that wait for a variable to be bound. A clause read without
  its cut has other answers (`Controls.cut_not_admissible`).
* Clauses asserted or retracted by the running goal itself. Only the caller changes the program,
  and only between answers.
* Conditions on the text of a program under which no clause head is declined, such as Apt and
  Pellegrini's; `Decided` is a condition on the run.
* Time and memory. The step counts compare two definitions.
* Any implementation of either evaluator.

## Related work

* E. Börger and D. Rosenzweig, *A mathematical definition of full Prolog*, Science of Computer
  Programming 24(3), 1995, 249-286. The sections are cited as numbered in the authors' preprint.
* S. K. Debray and P. Mishra, *Denotational and operational semantics for Prolog*, Journal of Logic
  Programming 5(1), 1988, 61-91. The meaning of a goal is a finite or infinite sequence of
  substitutions, with an undefined sequence for nontermination; compare
  `Run.Lawful.equivalent_iff`.
* C. Pusch, *Verification of compiler correctness for the WAM*, Theorem Proving in Higher Order
  Logics 1996, LNCS 1125, 347-361. Four refinement steps from Prolog with cut towards the Warren
  Abstract Machine in Isabelle/HOL, for one answer.
* J. Kriener, A. King and S. Blazy, *Proofs you can believe in: proving equivalences between Prolog
  semantics in Coq*, Principles and Practice of Declarative Programming 2013, 37-48. The forward
  meaning of a disjunction is the join of its branches (Definitions 10 and 11), so the order and the
  number of answers are not recorded.
* O. Danvy and L. R. Nielsen, *Defunctionalization at work*, Principles and Practice of Declarative
  Programming 2001, 162-174. The machine's return frames are a continuation in first-order form;
  `handOver` reads them back as the goals that are left.
* K. R. Apt and A. Pellegrini, *On the occur-check-free PROLOG programs*, ACM Transactions on
  Programming Languages and Systems 16(3), 1994, 687-726. Their Definition 2.6 asks that no set of
  equations met in any derivation under the leftmost rule can call for an occurs check. `Decided`
  asks this only of the clause heads that Prolog's search meets, and only of the given unifier.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

namespace ISOProlog.ClausesAsEquations

open Mettapedia.GSLT.LanguageDef.DefunctionalizedEquationBodies
open Mettapedia.GSLT.Dynamics.ContextIndexedSwitching (repeats)
open Mettapedia.GSLT.Dynamics.ObservationQualified
open Mettapedia.GSLT.Dynamics.RegionObservations (Family)

variable {Term Store Rel Op : Type}

/-! ## Definite clauses over open terms -/

/-- A definite clause: its variables are activation slots, its head's arguments
are templates over them, and its body is a list of goals. -/
structure Clause (L : TemplateLanguage Term) (Rel : Type) where
  slots : Nat
  params : List (L.Tmpl slots)
  body : List (Rel × List (L.Tmpl slots))

/-- A definite program: clauses in program order, each under the relation of its head. -/
abbrev ClauseProgram (L : TemplateLanguage Term) (Rel : Type) := List (Rel × Clause L Rel)

/-- A goal: a relation and its argument terms. -/
abbrev Goal (Term Rel : Type) := Rel × List Term

/-- The goals of a body under an activation frame. -/
def instGoals (L : TemplateLanguage Term) {k : Nat} (frame : Fin k → Term)
    (body : List (Rel × List (L.Tmpl k))) : List (Goal Term Rel) :=
  body.map fun g => (g.1, instArgs L g.2 frame)

/-- The clauses a goal enters, in program order.  Each is renamed apart (`fresh`) and its
head unified with the goal; a clause whose head does not unify contributes nothing. -/
def enter [DecidableEq Rel] (L : TemplateLanguage Term) (S : StoreAlgebra Term Store Op)
    (P : ClauseProgram L Rel) (g : Goal Term Rel) (σ : Store) :
    List (List (Goal Term Rel) × Store) :=
  (P.filter fun c => c.1 == g.1).filterMap fun c =>
    let fresh := S.fresh σ c.2.slots
    (unifyAll S (instArgs L c.2.params fresh.1) g.2 fresh.2).map fun σ' =>
      (instGoals L fresh.1 c.2.body, σ')

/-- **The SLD tree of a definite program over open terms**, under the leftmost rule.  An
answer is the store reached when no goal is left.  `ISOProlog.sld` is its ground instance. -/
def sldOpen [DecidableEq Rel] (L : TemplateLanguage Term) (S : StoreAlgebra Term Store Op)
    (P : ClauseProgram L Rel) : Search.Space (List (Goal Term Rel) × Store) Store where
  unfold
    | ([], σ) => [.inl σ]
    | (g :: rest, σ) => (enter L S P g σ).map fun b => .inr (b.1 ++ rest, b.2)

/-! ## The same clauses as equations of value `true` -/

/-- The value of a clause: a closed template whose value unifies with itself without
changing the store.  This law is all the translation asks of the unifier. -/
structure Truth (L : TemplateLanguage Term) (S : StoreAlgebra Term Store Op) where
  tmpl : {k : Nat} → L.Tmpl k
  value : Term
  inst_tmpl : ∀ {k : Nat} (frame : Fin k → Term), L.inst tmpl frame = value
  support_tmpl : ∀ {k : Nat}, L.support (tmpl (k := k)) = ∅
  unify_self : ∀ σ : Store, S.unify value value σ = some σ

variable {L : TemplateLanguage Term} {S : StoreAlgebra Term Store Op}

/-- A body as code: the last goal is a last call, every earlier goal a call whose value must
be `true`, and an empty body returns `true`. -/
def bodyCode (T : Truth L S) {k : Nat} : List (Rel × List (L.Tmpl k)) → Code L Rel Op k
  | [] => .ret T.tmpl
  | [g] => .tail g.1 g.2
  | g :: next :: rest => .letCall T.tmpl g.1 g.2 (bodyCode T (next :: rest))

/-- `h(ps) :- body` as the equation `h(ps) = body`, of value `true`. -/
def equations (T : Truth L S) (P : ClauseProgram L Rel) : EqProgram L Rel Op :=
  P.map fun c => (c.1, ⟨c.2.slots, c.2.params, bodyCode T c.2.body⟩)

/-! ## The two evaluators, under a program its caller may change

`P answers` is the program in force once `answers` have been delivered.  A caller that asserts or
retracts clauses between answers is such a function.  A call entered earlier keeps the clauses it
entered with in both evaluators: they are already alternatives. -/

/-- A query: a body under a frame for its variables, and the store it starts in. -/
structure Query (L : TemplateLanguage Term) (Store Rel : Type) where
  slots : Nat
  body : List (Rel × List (L.Tmpl slots))
  frame : Fin slots → Term
  store : Store

abbrev PrologState (Term Store Rel : Type) :=
  Search.Config (List (Goal Term Rel) × Store) Store

abbrev EquationState (L : TemplateLanguage Term) (Rel Op Store : Type) :=
  Mettapedia.Machines.SharedContinuation.State Unit (Control L Rel Op Store)
    (ReturnFrame L Rel Op) (Answer Term Store)

abbrev EquationTask (L : TemplateLanguage Term) (Rel Op Store : Type) :=
  Mettapedia.Machines.SharedContinuation.Task Unit (Control L Rel Op Store)
    (ReturnFrame L Rel Op)

/-- Prolog's order: leftmost goal, clauses in program order, depth first. -/
def prologStep [DecidableEq Rel] (L : TemplateLanguage Term) (S : StoreAlgebra Term Store Op)
    (P : List Store → ClauseProgram L Rel) (c : PrologState Term Store Rel) :
    PrologState Term Store Rel :=
  (sldOpen L S (P (c.found.map Prod.snd))).step .dfs c

def prologStart (q : Query L Store Rel) : PrologState Term Store Rel :=
  .start (.inr (instGoals L q.frame q.body, q.store))

def equationStep [Inhabited Term] [DecidableEq Rel] (T : Truth L S)
    (P : List Store → ClauseProgram L Rel) (s : EquationState L Rel Op Store) :
    EquationState L Rel Op Store :=
  Mettapedia.Machines.SharedContinuation.step
    (compiled L S (equations T (P (s.emitted.map fun a => a.2.2)))) s

def equationStart (T : Truth L S) (q : Query L Store Rel) : EquationState L Rel Op Store :=
  ⟨[⟨(), ⟨q.slots, bodyCode T q.body, q.frame, q.store⟩, []⟩], []⟩

/-! ## The state of one evaluator read as a state of the other -/

/-- The goals still to run in a piece of translated code. -/
def codeGoals {k : Nat} (frame : Fin k → Term) : Code L Rel Op k → List (Goal Term Rel)
  | .letCall _ rel args body => (rel, instArgs L args frame) :: codeGoals frame body
  | .tail rel args => [(rel, instArgs L args frame)]
  | _ => []

/-- A task of the equation machine as a Prolog goal list and its store: the goals of its
code, then those of its return frames, innermost first. -/
def taskGoals [Inhabited Term] (t : EquationTask L Rel Op Store) :
    List (Goal Term Rel) × Store :=
  (codeGoals t.control.frame t.control.code ++
      t.returns.flatMap fun f => codeGoals (reconstruct f.captured) f.body,
    t.control.store)

/-- What a state of Prolog's search holds apart from the addresses of its entries: the
answers delivered so far and the alternatives waiting, both in order. -/
def view (c : PrologState Term Store Rel) :
    List Store × List (Store ⊕ (List (Goal Term Rel) × Store)) :=
  (c.found.map Prod.snd, c.pending.map Prod.snd)

/-- **Handing over**: a state of the equation machine as a state of Prolog's search. -/
def handOver [Inhabited Term] (s : EquationState L Rel Op Store) : PrologState Term Store Rel :=
  ⟨s.emitted.map fun a => ([], a.2.2), s.frontier.map fun t => ([], .inr (taskGoals t))⟩

/-! ## Observation -/

/-- A run that delivers answers one after another and may end. -/
structure Run (α : Type) where
  answers : ℕ → List α
  ended : ℕ → Prop

/-- What the caller of a goal can observe: which answers are delivered, in order and with
multiplicity, and whether the goal ends with exactly these.  It does not observe a clock. -/
inductive Asked (α : Type) where
  | delivered (answers : List α)
  | completed (answers : List α)

def asSequence (α : Type) : Family (Run α) where
  Question := Asked α
  Answer _ := Prop
  read
    | .delivered xs, r => ∃ n, xs <+: r.answers n
    | .completed xs, r => ∃ n, r.ended n ∧ r.answers n = xs

inductive Evaluator where
  | prolog
  | equations

abbrev Input (L : TemplateLanguage Term) (Store Rel : Type) :=
  (List Store → ClauseProgram L Rel) × Query L Store Rel

/-- The meaning of a query: Prolog's own search. -/
def prologRun [DecidableEq Rel] (L : TemplateLanguage Term) (S : StoreAlgebra Term Store Op)
    (i : Input L Store Rel) : Run Store where
  answers k := ((prologStep L S i.1)^[k] (prologStart i.2)).found.map Prod.snd
  ended k := ((prologStep L S i.1)^[k] (prologStart i.2)).pending = []

def equationRun [Inhabited Term] [DecidableEq Rel] (T : Truth L S) (i : Input L Store Rel) :
    Run Store where
  answers n := (repeats (equationStep T i.1) n (equationStart T i.2)).emitted.map fun a => a.2.2
  ended n := (repeats (equationStep T i.1) n (equationStart T i.2)).frontier = []

def evaluate [Inhabited Term] [DecidableEq Rel] (T : Truth L S) :
    Evaluator → Input L Store Rel → Run Store
  | .prolog => prologRun L S
  | .equations => equationRun T

/-! ## A machine whose unifier may decline

The machine binds with an occurs check; Prolog's `=` has none.  `verdict` is what the machine's
unifier can tell: a store, a clash, or that it declines (the binding would be cyclic). -/

inductive Verdict (Store : Type) where
  | bound (store : Store)
  | clash
  | declined

/-- A unifier that answers only where Prolog's would answer the same. -/
structure Cautious (S : StoreAlgebra Term Store Op) where
  verdict : Term → Term → Store → Verdict Store
  bound_exact : ∀ {a b σ σ'}, verdict a b σ = .bound σ' → S.unify a b σ = some σ'
  clash_exact : ∀ {a b σ}, verdict a b σ = .clash → S.unify a b σ = none

/-- The store algebra of a machine that takes a declined binding for a failure. -/
def Cautious.algebra (C : Cautious S) : StoreAlgebra Term Store Op :=
  { S with
    unify := fun a b σ =>
      match C.verdict a b σ with
      | .bound σ' => some σ'
      | _ => none }

/-- Head unification under a cautious unifier meets no declined binding. -/
def HeadDecided (C : Cautious S) : List Term → List Term → Store → Prop
  | p :: ps, a :: as, σ =>
      match C.verdict p a σ with
      | .bound σ' => HeadDecided C ps as σ'
      | .clash => True
      | .declined => False
  | _, _, _ => True

/-- Every clause head that a goal meets is decided. -/
def GoalDecided (C : Cautious S) (P : ClauseProgram L Rel) (g : Goal Term Rel) (σ : Store) : Prop :=
  ∀ e ∈ P, e.1 = g.1 →
    HeadDecided C (instArgs L e.2.params (S.fresh σ e.2.slots).1) g.2 (S.fresh σ e.2.slots).2

/-- The goal Prolog resolves next, if it resolves one, is decided. -/
def PrologDecided (C : Cautious S) (P : List Store → ClauseProgram L Rel)
    (c : PrologState Term Store Rel) : Prop :=
  match c.pending with
  | (_, .inr (g :: _, σ)) :: _ => GoalDecided C (P (c.found.map Prod.snd)) g σ
  | _ => True

/-- The call the machine makes next, if its next step is a call, is decided.  A step that only
returns to a frame meets no head. -/
def MachineDecided (C : Cautious S) (P : List Store → ClauseProgram L Rel)
    (s : EquationState L Rel Op Store) : Prop :=
  match s.frontier with
  | [] => True
  | t :: _ =>
      match inspectCode L C.algebra t.control.frame t.control.store t.control.code with
      | .call (rel, args, σ) _ => GoalDecided C (P (s.emitted.map fun a => a.2.2)) (rel, args) σ
      | .tail (rel, args, σ) => GoalDecided C (P (s.emitted.map fun a => a.2.2)) (rel, args) σ
      | _ => True

/-- The region: along Prolog's own search no head unification is declined. -/
def Decided [DecidableEq Rel] (C : Cautious S) (i : Input L Store Rel) : Prop :=
  ∀ k, PrologDecided C i.1 ((prologStep L S i.1)^[k] (prologStart i.2))

/-! ## Unknown procedures

In the ISO profile a call of a relation that is neither defined nor declared raises an existence
error, which ends the search.  The equation machine finds no equation and fails. -/

/-- A run that may also end by raising: the relation whose call raised. -/
structure StrictState (Term Store Rel : Type) where
  search : PrologState Term Store Rel
  raised : Option Rel

/-- Prolog's step when an unknown procedure is an error. `known answers` are the relations that
are defined or declared at that point. -/
def strictStep [DecidableEq Rel] (L : TemplateLanguage Term) (S : StoreAlgebra Term Store Op)
    (known : List Store → Rel → Bool) (P : List Store → ClauseProgram L Rel)
    (c : StrictState Term Store Rel) : StrictState Term Store Rel :=
  match c.search.pending with
  | (_, .inr (g :: _, _)) :: _ =>
      if known (c.search.found.map Prod.snd) g.1 then ⟨prologStep L S P c.search, c.raised⟩
      else ⟨⟨c.search.found, []⟩, some g.1⟩
  | _ => ⟨prologStep L S P c.search, c.raised⟩

/-- A run with its possible error. -/
structure StrictRun (α Rel : Type) where
  run : Run α
  raised : ℕ → Option Rel

/-- The caller also observes which error ended the goal. -/
def asSequenceOrError (α Rel : Type) : Family (StrictRun α Rel) where
  Question := Asked α ⊕ Rel
  Answer _ := Prop
  read
    | .inl question, r => (asSequence α).read question r.run
    | .inr rel, r => ∃ n, r.raised n = some rel

/-- The meaning of a query in the ISO profile. -/
def strictRun [DecidableEq Rel] (L : TemplateLanguage Term) (S : StoreAlgebra Term Store Op)
    (known : List Store → Rel → Bool) (i : Input L Store Rel) : StrictRun Store Rel :=
  let state := fun k => (strictStep L S known i.1)^[k] ⟨prologStart i.2, none⟩
  { run :=
      { answers := fun k => (state k).search.found.map Prod.snd
        ended := fun k => (state k).search.pending = [] ∧ (state k).raised = none }
    raised := fun k => (state k).raised }

/-- The region: every relation that is called, by the query or by a clause of a program in force,
is known, and stays known. -/
def CallsKnown (known : List Store → Rel → Bool) (i : Input L Store Rel) : Prop :=
  (∀ g ∈ i.2.body, ∀ answers, known answers g.1 = true) ∧
    ∀ before, ∀ e ∈ i.1 before, ∀ g ∈ e.2.body, ∀ answers, known answers g.1 = true

/-! ## The ground instance -/

/-- No templates and no terms: every relation is an atom of `ISOProlog.sld`. -/
def noTerms : TemplateLanguage Unit where
  Tmpl _ := Empty
  inst t _ := t.elim
  support t := t.elim
  inst_congr t := t.elim

def noStore : StoreAlgebra Unit Unit Empty where
  unify _ _ σ := some σ
  fresh σ _ := (fun _ => (), σ)
  prim op := op.elim
  test op := op.elim

def ofGround (prog : Program) : ClauseProgram noTerms ℕ :=
  prog.map fun c => (c.1, ⟨0, [], c.2.map fun a => (a, [])⟩)

/-! ## Prolog's search without addresses -/

/-- A state of Prolog's search without the addresses of its entries. -/
abbrev View (Term Store Rel : Type) :=
  List Store × List (Store ⊕ (List (Goal Term Rel) × Store))

/-- The entries that replace an expanded state are its alternatives, in order. -/
theorem children_map_snd {σ α : Type*} (space : Search.Space σ α) (w : List ℕ) (s : σ) :
    (space.children w s).map Prod.snd = space.unfold s := by
  rw [Search.Space.children, List.map_map]
  exact List.map_getElem_finRange (space.unfold s)

section Views

variable [DecidableEq Rel]

/-- One step of Prolog's search on views. -/
def viewStep (L : TemplateLanguage Term) (S : StoreAlgebra Term Store Op)
    (P : List Store → ClauseProgram L Rel) : View Term Store Rel → View Term Store Rel
  | (found, []) => (found, [])
  | (found, .inl σ :: rest) => (found ++ [σ], rest)
  | (found, .inr goals :: rest) => (found, (sldOpen L S (P found)).unfold goals ++ rest)

/-- A step of Prolog's search reads and changes only the view of its state. -/
theorem view_prologStep (P : List Store → ClauseProgram L Rel) (c : PrologState Term Store Rel) :
    view (prologStep L S P c) = viewStep L S P (view c) := by
  rcases c with ⟨found, _ | ⟨⟨w, σ | goals⟩, rest⟩⟩
  · rfl
  · simp [view, prologStep, Search.Space.step, viewStep]
  · simp [view, prologStep, Search.Space.step, Search.Policy.dfs, viewStep, children_map_snd]

theorem view_prologSteps (P : List Store → ClauseProgram L Rel) (k : ℕ)
    (c : PrologState Term Store Rel) :
    view ((prologStep L S P)^[k] c) = (viewStep L S P)^[k] (view c) :=
  Function.Semiconj.iterate_right (view_prologStep P) k c

end Views

/-! ## The goals of translated code -/

/-- The goals of a piece of code depend only on the slots it reads. -/
theorem codeGoals_congr {k : Nat} (code : Code L Rel Op k) (frame frame' : Fin k → Term)
    (agree : ∀ i ∈ code.support L, frame i = frame' i) :
    codeGoals frame code = codeGoals frame' code := by
  induction code with
  | letCall p rel args body ih =>
      simp only [codeGoals]
      rw [instArgs_congr L args frame frame' fun i hi => agree i (by simp [Code.support, hi]),
        ih fun i hi => agree i (by simp [Code.support, hi])]
  | tail rel args =>
      simp only [codeGoals]
      rw [instArgs_congr L args frame frame' fun i hi => agree i (by simpa [Code.support] using hi)]
  | ret _ => rfl
  | fail => rfl
  | letPrim _ _ _ _ _ => rfl
  | bind _ _ _ _ => rfl
  | ite _ _ _ _ _ _ => rfl

/-- The code of a body holds exactly the goals of the body. -/
theorem codeGoals_bodyCode (T : Truth L S) {k : Nat} (frame : Fin k → Term) :
    ∀ body : List (Rel × List (L.Tmpl k)),
      codeGoals frame (bodyCode T body) = instGoals L frame body
  | [] => rfl
  | [_] => rfl
  | g :: next :: rest =>
      congrArg (List.cons (g.1, instArgs L g.2 frame)) (codeGoals_bodyCode T frame (next :: rest))

/-- A return frame holds the goals its caller had left, although it keeps only the slots that
the rest of the body reads. -/
theorem codeGoals_captured [Inhabited Term] {k : Nat} (pattern : L.Tmpl k)
    (code : Code L Rel Op k) (frame : Fin k → Term) :
    codeGoals (reconstruct (capture frame (frameSupport L pattern code))) code =
      codeGoals frame code :=
  codeGoals_congr code _ _ fun i hi =>
    reconstruct_capture frame _ i (by simp [frameSupport, hi])

/-- The equations a call enters are the clauses the goal enters, in the same order, each with
the frame and the store of its head unification. -/
theorem activate_equations [DecidableEq Rel] (T : Truth L S) (P : ClauseProgram L Rel)
    (rel : Rel) (args : List Term) (σ : Store) :
    activate L S (equations T P) (rel, args, σ) =
      (P.filter fun c => c.1 == rel).filterMap fun c =>
        (unifyAll S (instArgs L c.2.params (S.fresh σ c.2.slots).1) args
            (S.fresh σ c.2.slots).2).map fun σ' =>
          (⟨c.2.slots, (S.fresh σ c.2.slots).1, σ', bodyCode T c.2.body⟩ :
            Activation L Rel Op Store) := by
  simp only [activate, EqProgram.equations, equations, List.filter_map, List.filterMap_map,
    List.map_map]
  congr 1

/-- The tasks a call opens hold the goal lists that Prolog's step puts in the goal's place. -/
theorem taskGoals_activate [Inhabited Term] [DecidableEq Rel] (T : Truth L S)
    (P : ClauseProgram L Rel) (rel : Rel) (args : List Term) (σ : Store)
    (returns : List (ReturnFrame L Rel Op)) :
    (activate L S (equations T P) (rel, args, σ)).map
        (fun a => taskGoals (⟨(), ⟨a.slots, a.code, a.frame, a.store⟩, returns⟩ :
          EquationTask L Rel Op Store)) =
      (enter L S P (rel, args) σ).map fun b =>
        (b.1 ++ returns.flatMap fun f => codeGoals (reconstruct f.captured) f.body, b.2) := by
  simp only [activate_equations, enter, List.map_filterMap, Option.map_map, taskGoals,
    Function.comp_def, codeGoals_bodyCode]

/-! ## One step of the machine is zero, one or two steps of the search -/

/-- A return frame of the translation: it waits for `true` and goes on with the goals its caller
had left, of which there is at least one, since a last goal is a last call. -/
def FrameTranslated (T : Truth L S) (f : ReturnFrame L Rel Op) : Prop :=
  f.pattern = T.tmpl ∧ ∃ g rest, f.body = bodyCode T (g :: rest)

/-- A task of the translation: its code is that of a body, and so are its return frames. -/
def TaskTranslated (T : Truth L S) (t : EquationTask L Rel Op Store) : Prop :=
  (∃ body, t.control.code = bodyCode T body) ∧ ∀ f ∈ t.returns, FrameTranslated T f

/-- A state of the machine running translated clauses. -/
def Translated (T : Truth L S) (s : EquationState L Rel Op Store) : Prop :=
  ∀ t ∈ s.frontier, TaskTranslated T t

theorem translated_start (T : Truth L S) (q : Query L Store Rel) :
    Translated T (equationStart T q) := by
  intro t member
  obtain rfl := List.mem_singleton.mp member
  exact ⟨⟨q.body, rfl⟩, by simp⟩

/-- How many steps of Prolog's search one step of the machine makes.  Delivering an answer is
two: one finds that no goal is left, the other records the store.  Returning `true` to a frame is
none.  A call is one. -/
def searchSteps (s : EquationState L Rel Op Store) : ℕ :=
  match s.frontier with
  | [] => 0
  | t :: _ =>
      match t.control.code, t.returns with
      | .ret _, [] => 2
      | .ret _, _ :: _ => 0
      | _, _ => 1

theorem searchSteps_le_two (s : EquationState L Rel Op Store) : searchSteps s ≤ 2 := by
  unfold searchSteps
  split
  · omega
  · split <;> omega

section Steps

variable [Inhabited Term]

theorem view_handOver (s : EquationState L Rel Op Store) :
    view (handOver s) =
      (s.emitted.map fun a => a.2.2, s.frontier.map fun t => .inr (taskGoals t)) := by
  simp [view, handOver, Function.comp_def]

/-- A call's branches, handed over: what Prolog's step puts in the place of the goal. -/
theorem handOver_branches [DecidableEq Rel] (T : Truth L S) (P : ClauseProgram L Rel)
    (rel : Rel) (args : List Term) (σ : Store) (returns : List (ReturnFrame L Rel Op)) :
    (((compiled L S (equations T P)).branches () (rel, args, σ)).map fun next =>
        (.inr (taskGoals (⟨next.1, next.2, returns⟩ : EquationTask L Rel Op Store)) :
          Store ⊕ (List (Goal Term Rel) × Store))) =
      (enter L S P (rel, args) σ).map fun b =>
        .inr (b.1 ++ returns.flatMap fun f => codeGoals (reconstruct f.captured) f.body, b.2) := by
  have opened :=
    congrArg (List.map (Sum.inr (α := Store))) (taskGoals_activate T P rel args σ returns)
  rw [List.map_map, List.map_map] at opened
  rw [compiled, List.map_map]
  exact opened

/-- A call's branches run translated code. -/
theorem taskTranslated_branches [DecidableEq Rel] (T : Truth L S) (P : ClauseProgram L Rel)
    (rel : Rel) (args : List Term) (σ : Store) (returns : List (ReturnFrame L Rel Op))
    (frames : ∀ f ∈ returns, FrameTranslated T f) :
    ∀ next ∈ (compiled L S (equations T P)).branches () (rel, args, σ),
      TaskTranslated T (⟨next.1, next.2, returns⟩ : EquationTask L Rel Op Store) := by
  intro next member
  simp only [compiled, activate_equations, List.mem_map, List.mem_filterMap] at member
  obtain ⟨a, ⟨c, _, found⟩, rfl⟩ := member
  obtain ⟨σ', _, rfl⟩ := Option.map_eq_some_iff.mp found
  exact ⟨⟨c.2.body, rfl⟩, frames⟩

/-- **One step of the machine.**  From a state of translated code, a step of the machine makes
exactly `searchSteps` steps of Prolog's search, and leaves a state of translated code. -/
theorem equationStep_simulates [DecidableEq Rel] (T : Truth L S)
    (P : List Store → ClauseProgram L Rel) (s : EquationState L Rel Op Store)
    (translated : Translated T s) :
    view (handOver (equationStep T P s)) =
        (viewStep L S P)^[searchSteps s] (view (handOver s)) ∧
      Translated T (equationStep T P s) := by
  rcases s with ⟨_ | ⟨⟨⟨⟩, ⟨k, code, frame, σ⟩, returns⟩, rest⟩, emitted⟩
  · exact ⟨rfl, translated⟩
  · obtain ⟨⟨body, shape⟩, frames⟩ := translated _ (List.mem_cons_self ..)
    have others : ∀ t ∈ rest, TaskTranslated T t :=
      fun t member => translated t (List.mem_cons_of_mem _ member)
    dsimp only at body shape frames
    subst shape
    match body, returns, frames with
    | [], [], _ =>
        refine ⟨?_, others⟩
        simp [view_handOver, equationStep, Mettapedia.Machines.SharedContinuation.step, compiled,
          inspectCode, bodyCode, searchSteps, viewStep, taskGoals, codeGoals, sldOpen]
    | [], f :: pending, frames =>
        obtain ⟨waits, g, more, continues⟩ := frames f (List.mem_cons_self ..)
        have resumed : resumeControl L S f (L.inst T.tmpl frame, σ) =
            ⟨f.slots, f.body, reconstruct f.captured, σ⟩ := by
          simp only [resumeControl, waits, T.inst_tmpl, T.unify_self]
        have next : equationStep T P ⟨⟨(), ⟨k, bodyCode T [], frame, σ⟩, f :: pending⟩ :: rest,
            emitted⟩ =
            ⟨⟨(), ⟨f.slots, f.body, reconstruct f.captured, σ⟩, pending⟩ :: rest, emitted⟩ := by
          simp only [equationStep, Mettapedia.Machines.SharedContinuation.step, compiled,
            inspectCode, bodyCode, resumed]
        rw [next]
        refine ⟨?_, ?_⟩
        · simp [view_handOver, bodyCode, searchSteps, taskGoals, codeGoals]
        · intro t member
          rcases List.mem_cons.mp member with rfl | member
          · exact ⟨⟨g :: more, continues⟩, fun f' member' =>
              frames f' (List.mem_cons_of_mem _ member')⟩
          · exact others t member
    | [g], returns, frames =>
        have next : equationStep T P ⟨⟨(), ⟨k, bodyCode T [g], frame, σ⟩, returns⟩ :: rest,
            emitted⟩ =
            ⟨((compiled L S (equations T (P (emitted.map fun a => a.2.2)))).branches ()
                (g.1, instArgs L g.2 frame, σ)).map
                  (fun next => ⟨next.1, next.2, returns⟩) ++ rest, emitted⟩ := rfl
        rw [next]
        refine ⟨?_, ?_⟩
        · simp only [view_handOver, List.map_append, List.map_map, Function.comp_def,
            handOver_branches]
          simp [bodyCode, searchSteps, viewStep, taskGoals, codeGoals, sldOpen]
        · intro t member
          rcases List.mem_append.mp member with member | member
          · obtain ⟨n, inBranches, rfl⟩ := List.mem_map.mp member
            exact taskTranslated_branches T _ _ _ _ returns frames n inBranches
          · exact others t member
    | g :: g' :: more, returns, frames =>
        let kept : ReturnFrame L Rel Op :=
          ⟨k, T.tmpl, bodyCode T (g' :: more),
            capture frame (frameSupport L T.tmpl (bodyCode T (g' :: more)))⟩
        have next : equationStep T P ⟨⟨(), ⟨k, bodyCode T (g :: g' :: more), frame, σ⟩, returns⟩ ::
            rest, emitted⟩ =
            ⟨((compiled L S (equations T (P (emitted.map fun a => a.2.2)))).branches ()
                (g.1, instArgs L g.2 frame, σ)).map
                  (fun next => ⟨next.1, next.2, kept :: returns⟩) ++ rest, emitted⟩ := rfl
        have framesKept : ∀ f ∈ kept :: returns, FrameTranslated T f := by
          intro f member
          rcases List.mem_cons.mp member with rfl | member
          · exact ⟨rfl, g', more, rfl⟩
          · exact frames f member
        rw [next]
        refine ⟨?_, ?_⟩
        · simp only [view_handOver, List.map_append, List.map_map, Function.comp_def,
            handOver_branches]
          simp [kept, bodyCode, searchSteps, viewStep, taskGoals, codeGoals, sldOpen,
            codeGoals_captured]
        · intro t member
          rcases List.mem_append.mp member with member | member
          · obtain ⟨n, inBranches, rfl⟩ := List.mem_map.mp member
            exact taskTranslated_branches T _ _ _ _ (kept :: returns) framesKept n inBranches
          · exact others t member

/-- Two returns are never adjacent: after a step that only returned to a frame, the machine calls,
because a frame has a goal left. -/
theorem searchSteps_after_return [DecidableEq Rel] (T : Truth L S)
    (P : List Store → ClauseProgram L Rel) (s : EquationState L Rel Op Store)
    (translated : Translated T s) (none : searchSteps s = 0) :
    s.frontier = [] ∨ 0 < searchSteps (equationStep T P s) := by
  rcases s with ⟨_ | ⟨⟨⟨⟩, ⟨k, code, frame, σ⟩, returns⟩, rest⟩, emitted⟩
  · exact .inl rfl
  · obtain ⟨⟨body, shape⟩, frames⟩ := translated _ (List.mem_cons_self ..)
    dsimp only at body shape frames
    subst shape
    match body, returns, frames with
    | [], [], _ => simp [searchSteps, bodyCode] at none
    | [_], _, _ => simp [searchSteps, bodyCode] at none
    | _ :: _ :: _, _, _ => simp [searchSteps, bodyCode] at none
    | [], ⟨slots, pattern, code, captured⟩ :: pending, frames =>
        obtain ⟨waits, g, more, continues⟩ := frames _ (List.mem_cons_self ..)
        dsimp only at waits g more continues
        subst waits continues
        refine .inr ?_
        have next : equationStep T P ⟨⟨(), ⟨k, bodyCode T [], frame, σ⟩,
            ⟨slots, T.tmpl, bodyCode T (g :: more), captured⟩ :: pending⟩ :: rest, emitted⟩ =
            ⟨⟨(), ⟨slots, bodyCode T (g :: more), reconstruct captured, σ⟩, pending⟩ :: rest,
              emitted⟩ := by
          simp only [equationStep, Mettapedia.Machines.SharedContinuation.step, compiled,
            inspectCode, bodyCode, resumeControl, T.inst_tmpl, T.unify_self]
        rw [next]
        cases more <;> simp [searchSteps, bodyCode]

/-- A step of translated code delivers no other value than `true`. -/
theorem equationStep_returns_true [DecidableEq Rel] (T : Truth L S)
    (P : List Store → ClauseProgram L Rel) (s : EquationState L Rel Op Store)
    (translated : Translated T s) (before : ∀ a ∈ s.emitted, a.2.1 = T.value) :
    ∀ a ∈ (equationStep T P s).emitted, a.2.1 = T.value := by
  rcases s with ⟨_ | ⟨⟨⟨⟩, ⟨k, code, frame, σ⟩, returns⟩, rest⟩, emitted⟩
  · exact before
  · obtain ⟨⟨body, shape⟩, _⟩ := translated _ (List.mem_cons_self ..)
    dsimp only at body shape
    subst shape
    match body, returns with
    | [], [] =>
        intro a member
        rcases List.mem_append.mp member with member | member
        · exact before a member
        · rw [List.mem_singleton.mp member]
          exact T.inst_tmpl frame
    | [], _ :: _ => exact before
    | [_], _ => exact before
    | _ :: _ :: _, _ => exact before

end Steps

/-! ## Whole runs -/

/-- `repeats` is iteration. -/
theorem repeats_eq_iterate {State : Type} (step : State → State) (n : ℕ) (s : State) :
    repeats step n s = step^[n] s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [repeats, ih, Function.iterate_succ_apply]

/-- **Following.**  Let every step of `f` be `cost` steps of `g`, as read off its state.  Then every
state `f` reaches is read as a state `g` reaches. -/
theorem follows {α β : Type*} {f : α → α} {g : β → β} {read : α → β} {cost : α → ℕ}
    {Good : α → Prop} {most : ℕ}
    (step : ∀ x, Good x → read (f x) = g^[cost x] (read x) ∧ Good (f x))
    (bounded : ∀ x, Good x → cost x ≤ most) (n : ℕ) :
    ∀ x, Good x → Good (f^[n] x) ∧ ∃ k ≤ most * n, read (f^[n] x) = g^[k] (read x) := by
  induction n with
  | zero => exact fun x good => ⟨good, 0, le_rfl, rfl⟩
  | succ n ih =>
      intro x good
      obtain ⟨good', k, bound, reach⟩ := ih x good
      obtain ⟨one, good''⟩ := step _ good'
      rw [Function.iterate_succ_apply']
      refine ⟨good'', cost (f^[n] x) + k, ?_, ?_⟩
      · rw [Nat.mul_succ, Nat.add_comm]
        exact Nat.add_le_add bound (bounded _ good')
      · rw [one, reach, ← Function.iterate_add_apply]

/-- **Coverage, with steps that cost nothing paid for in advance.**  Let every step of `f` be `cost`
steps of `g`, as read off its state.  A step that costs nothing uses up some `potential`, unless `f`
has stopped, and `cost` steps of `g` add at most `gain * cost` to it.  Then `f` passes every state
of `g`: within `(gain + 1) * k` steps and the potential at the start, `f` is at a state from which
`g` is after `k` steps, up to `j` steps of `g` that the next step of `f` makes at once. -/
theorem covers_of_potential {α β : Type*} {f : α → α} {g : β → β} {read : α → β}
    {cost potential : α → ℕ} {Good Stopped : α → Prop} {gain : ℕ}
    (step : ∀ x, Good x → read (f x) = g^[cost x] (read x) ∧ Good (f x))
    (still : ∀ x, Stopped x → g (read x) = read x)
    (idle : ∀ x, Good x → cost x = 0 → Stopped x ∨ potential (f x) < potential x)
    (paid : ∀ x, Good x → potential (f x) ≤ potential x + gain * cost x) (k : ℕ) :
    ∀ x, Good x → ∃ n ≤ (gain + 1) * k + potential x, ∃ i j, i + j = k ∧
      read (f^[n] x) = g^[i] (read x) ∧ Good (f^[n] x) ∧
        (j < cost (f^[n] x) ∨ j = 0 ∧ Stopped (f^[n] x)) := by
  intro x good
  obtain ⟨budget, spend⟩ : ∃ budget, (gain + 1) * k + potential x = budget := ⟨_, rfl⟩
  induction budget using Nat.strong_induction_on generalizing k x with
  | _ budget ih =>
      rcases Nat.lt_or_ge k (cost x) with inside | beyond
      · exact ⟨0, Nat.zero_le _, 0, k, Nat.zero_add k, rfl, good, .inl inside⟩
      obtain ⟨one, good'⟩ := step x good
      rcases Nat.eq_zero_or_pos (cost x) with free | _
      · rcases idle x good free with stopped | less
        · exact ⟨0, Nat.zero_le _, k, 0, rfl, (Function.iterate_fixed (still x stopped) k).symm,
            good, .inr ⟨rfl, stopped⟩⟩
        · obtain ⟨n, bound, i, j, sum, reach, rest⟩ := ih _ (by omega) k (f x) good' rfl
          rw [free, Function.iterate_zero_apply] at one
          rw [one] at reach
          exact ⟨n + 1, by omega, i, j, sum, reach, rest⟩
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le beyond
        have pay := paid x good
        have split : (gain + 1) * (cost x + d) = gain * cost x + cost x + (gain + 1) * d := by ring
        obtain ⟨n, bound, i, j, sum, reach, rest⟩ := ih _ (by omega) d (f x) good' rfl
        rw [one, ← Function.iterate_add_apply] at reach
        exact ⟨n + 1, by omega, i + cost x, j, by omega, reach, rest⟩

/-- **Coverage.**  Let every step of `f` be `cost` steps of `g`, as read off its state, and let `f`
make no two steps in a row that cost nothing, unless it has stopped.  Then `f` passes every state
of `g`: the state after `k` steps of `g` is read off a state `f` reaches within `2 * k + 1` steps,
up to the steps of `g` that the next step of `f` makes at once. -/
theorem covers {α β : Type*} {f : α → α} {g : β → β} {read : α → β} {cost : α → ℕ}
    {Good Stopped : α → Prop}
    (step : ∀ x, Good x → read (f x) = g^[cost x] (read x) ∧ Good (f x))
    (still : ∀ x, Stopped x → g (read x) = read x)
    (idle : ∀ x, Good x → cost x = 0 → Stopped x ∨ 0 < cost (f x)) (k : ℕ) :
    ∀ x, Good x → ∃ n ≤ 2 * k + 1, ∃ j, g^[k] (read x) = g^[j] (read (f^[n] x)) ∧
      Good (f^[n] x) ∧ (j < cost (f^[n] x) ∨ j = 0 ∧ Stopped (f^[n] x)) := by
  intro x good
  obtain ⟨n, bound, i, j, sum, reach, rest⟩ := covers_of_potential
    (potential := fun x => if cost x = 0 then 1 else 0) (gain := 1) step still
    (fun x good free => (idle x good free).imp_right fun later => by
      rw [ite_eq_left free, ite_eq_right (Nat.pos_iff_ne_zero.mp later)]
      exact Nat.one_pos)
    (fun x _ => by split <;> split <;> omega) k x good
  refine ⟨n, bound.trans ?_, j, ?_, rest⟩
  · split <;> omega
  · rw [reach, ← Function.iterate_add_apply, Nat.add_comm, sum]

theorem view_handOver_start [Inhabited Term] (T : Truth L S) (q : Query L Store Rel) :
    view (handOver (equationStart T q)) = view (prologStart q) := by
  rw [view_handOver]
  simp [equationStart, taskGoals, codeGoals_bodyCode, view, prologStart, Search.Config.start]

section Runs

variable [Inhabited Term] [DecidableEq Rel]

/-- After `n` steps the machine stands, up to handing over, where Prolog's search stands after
some `k ≤ 2 * n`. -/
theorem equationSteps_simulate (T : Truth L S) (P : List Store → ClauseProgram L Rel)
    (q : Query L Store Rel) (n : ℕ) :
    Translated T ((equationStep T P)^[n] (equationStart T q)) ∧
      ∃ k ≤ 2 * n, view (handOver ((equationStep T P)^[n] (equationStart T q))) =
        (viewStep L S P)^[k] (view (prologStart q)) := by
  rw [← view_handOver_start T q]
  exact follows (read := fun s => view (handOver s)) (cost := searchSteps) (Good := Translated T)
    (fun s translated => equationStep_simulates T P s translated)
    (fun s _ => searchSteps_le_two s) n (equationStart T q) (translated_start T q)

/-- **Every answer of the machine has the value `true`**: nothing is lost when only its store is
observed. -/
theorem equations_return_true (T : Truth L S) (P : List Store → ClauseProgram L Rel)
    (q : Query L Store Rel) (n : ℕ) :
    ∀ a ∈ (repeats (equationStep T P) n (equationStart T q)).emitted, a.2.1 = T.value := by
  rw [repeats_eq_iterate]
  induction n with
  | zero => simp [equationStart]
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact equationStep_returns_true T P _ (equationSteps_simulate T P q n).1 ih

/-- **Handing over.**  At any step the machine can stop and give its state to Prolog's search,
which goes on as if it had run the query from the start. -/
theorem equations_hand_over (T : Truth L S) (P : List Store → ClauseProgram L Rel)
    (q : Query L Store Rel) :
    ∀ n : ℕ, ∃ k ≤ 2 * n, ∀ j : ℕ,
      view ((prologStep L S P)^[j] (handOver (repeats (equationStep T P) n (equationStart T q)))) =
        view ((prologStep L S P)^[k + j] (prologStart q)) := by
  intro n
  obtain ⟨_, k, bound, reach⟩ := equationSteps_simulate T P q n
  refine ⟨k, bound, fun j => ?_⟩
  rw [repeats_eq_iterate, view_prologSteps, view_prologSteps, reach, Nat.add_comm k j,
    Function.iterate_add_apply]

/-- Between two steps of the machine Prolog's search delivers nothing and does not end. -/
theorem observed_inside (P : List Store → ClauseProgram L Rel) (s : EquationState L Rel Op Store)
    (j : ℕ) (inside : j < searchSteps s ∨ j = 0 ∧ s.frontier = []) :
    ((viewStep L S P)^[j] (view (handOver s))).1 = s.emitted.map (fun a => a.2.2) ∧
      (((viewStep L S P)^[j] (view (handOver s))).2 = [] ↔ s.frontier = []) := by
  have atZero : ((viewStep L S P)^[0] (view (handOver s))).1 = s.emitted.map (fun a => a.2.2) ∧
      (((viewStep L S P)^[0] (view (handOver s))).2 = [] ↔ s.frontier = []) := by
    simp [view_handOver]
  match j, inside with
  | 0, _ => exact atZero
  | 1, .inl two =>
      rcases s with ⟨_ | ⟨⟨⟨⟩, ⟨k, code, frame, σ⟩, returns⟩, rest⟩, emitted⟩
      · simp [searchSteps] at two
      · cases code <;> cases returns <;> simp [searchSteps] at two
        simp [view_handOver, taskGoals, codeGoals, viewStep, sldOpen]
  | j + 2, .inl two => exact absurd (searchSteps_le_two s) (by omega)

/-- **Every state of the machine is observed on Prolog's search**: the same answers have been
delivered, and the one has ended exactly when the other has. -/
theorem equations_observed (T : Truth L S) (P : List Store → ClauseProgram L Rel)
    (q : Query L Store Rel) (n : ℕ) :
    ∃ k ≤ 2 * n,
      (repeats (equationStep T P) n (equationStart T q)).emitted.map (fun a => a.2.2) =
          ((prologStep L S P)^[k] (prologStart q)).found.map Prod.snd ∧
        ((repeats (equationStep T P) n (equationStart T q)).frontier = [] ↔
          ((prologStep L S P)^[k] (prologStart q)).pending = []) := by
  obtain ⟨_, k, bound, reach⟩ := equationSteps_simulate T P q n
  rw [← view_prologSteps, view_handOver] at reach
  refine ⟨k, bound, ?_, ?_⟩
  · rw [repeats_eq_iterate]
    exact congrArg Prod.fst reach
  · have pending := congrArg Prod.snd reach
    rw [repeats_eq_iterate, ← List.map_eq_nil_iff (f := Prod.snd)
      (l := ((prologStep L S P)^[k] (prologStart q)).pending),
      ← List.map_eq_nil_iff (f := fun t => (.inr (taskGoals t) :
        Store ⊕ (List (Goal Term Rel) × Store)))]
    exact iff_of_eq (congrArg (· = []) pending)

/-- **The machine passes every state of Prolog's search**, up to the two steps with which Prolog's
search delivers an answer. -/
theorem equations_cover (T : Truth L S) (P : List Store → ClauseProgram L Rel)
    (q : Query L Store Rel) (k : ℕ) :
    ∃ n ≤ 2 * k + 1, ∃ j, (viewStep L S P)^[k] (view (prologStart q)) =
        (viewStep L S P)^[j] (view (handOver ((equationStep T P)^[n] (equationStart T q)))) ∧
      Translated T ((equationStep T P)^[n] (equationStart T q)) ∧
      (j < searchSteps ((equationStep T P)^[n] (equationStart T q)) ∨
        j = 0 ∧ ((equationStep T P)^[n] (equationStart T q)).frontier = []) := by
  rw [← view_handOver_start T q]
  exact covers (f := equationStep T P) (g := viewStep L S P) (read := fun s => view (handOver s))
    (cost := searchSteps) (Good := Translated T) (Stopped := fun s => s.frontier = [])
    (fun s translated => equationStep_simulates T P s translated)
    (fun s stopped => by rw [view_handOver, stopped]; rfl)
    (fun s translated none => searchSteps_after_return T P s translated none)
    k (equationStart T q) (translated_start T q)

/-- **Every state of Prolog's search is observed on the machine**, within `2 * k + 1` steps. -/
theorem prolog_observed (T : Truth L S) (P : List Store → ClauseProgram L Rel)
    (q : Query L Store Rel) (k : ℕ) :
    ∃ n ≤ 2 * k + 1,
      ((prologStep L S P)^[k] (prologStart q)).found.map Prod.snd =
          (repeats (equationStep T P) n (equationStart T q)).emitted.map (fun a => a.2.2) ∧
        (((prologStep L S P)^[k] (prologStart q)).pending = [] ↔
          (repeats (equationStep T P) n (equationStart T q)).frontier = []) := by
  obtain ⟨n, bound, j, reach, _, inside⟩ := equations_cover T P q k
  rw [← view_prologSteps] at reach
  obtain ⟨answers, ended⟩ := observed_inside P _ j inside
  refine ⟨n, bound, ?_, ?_⟩
  · rw [repeats_eq_iterate, ← answers, ← reach]
    rfl
  · rw [repeats_eq_iterate, ← ended, ← reach]
    exact (List.map_eq_nil_iff).symm

/-- **Prolog's answers are delivered**, in Prolog's order, within `2 * k + 1` steps. -/
theorem prolog_answers_are_delivered (T : Truth L S) (P : List Store → ClauseProgram L Rel)
    (q : Query L Store Rel) :
    ∀ k : ℕ, ∃ n ≤ 2 * k + 1,
      ((prologStep L S P)^[k] (prologStart q)).found.map Prod.snd <+:
        (repeats (equationStep T P) n (equationStart T q)).emitted.map fun a => a.2.2 := by
  intro k
  obtain ⟨n, bound, answers, _⟩ := prolog_observed T P q k
  exact ⟨n, bound, answers ▸ List.prefix_refl _⟩

/-- **The one ends exactly when the other does.** -/
theorem same_termination (T : Truth L S) (P : List Store → ClauseProgram L Rel)
    (q : Query L Store Rel) :
    (∃ k, ((prologStep L S P)^[k] (prologStart q)).pending = []) ↔
      ∃ n, (repeats (equationStep T P) n (equationStart T q)).frontier = [] := by
  constructor
  · rintro ⟨k, ended⟩
    obtain ⟨n, _, _, same⟩ := prolog_observed T P q k
    exact ⟨n, same.mp ended⟩
  · rintro ⟨n, ended⟩
    obtain ⟨k, _, _, same⟩ := equations_observed T P q n
    exact ⟨k, same.mp ended⟩

end Runs

/-! ## What the caller observes -/

/-- Two runs each of whose states is matched by a state of the other, with the same answers and
ended exactly when it is, are one sequence of answers to their caller. -/
theorem asSequence_equivalent {α : Type} {r r' : Run α}
    (forth : ∀ n, ∃ m, r.answers n = r'.answers m ∧ (r.ended n ↔ r'.ended m))
    (back : ∀ m, ∃ n, r'.answers m = r.answers n ∧ (r'.ended m ↔ r.ended n)) :
    (asSequence α).Equivalent r r' := by
  intro question
  cases question with
  | delivered xs =>
      refine propext ⟨?_, ?_⟩
      · rintro ⟨n, isPrefix⟩
        obtain ⟨m, answers, _⟩ := forth n
        exact ⟨m, answers ▸ isPrefix⟩
      · rintro ⟨m, isPrefix⟩
        obtain ⟨n, answers, _⟩ := back m
        exact ⟨n, answers ▸ isPrefix⟩
  | completed xs =>
      refine propext ⟨?_, ?_⟩
      · rintro ⟨n, ended, all⟩
        obtain ⟨m, answers, same⟩ := forth n
        exact ⟨m, same.mp ended, answers ▸ all⟩
      · rintro ⟨m, ended, all⟩
        obtain ⟨n, answers, same⟩ := back m
        exact ⟨n, same.mp ended, answers ▸ all⟩

/-- A run as a search makes it: answers are only added at the end, and a run that has ended stays
as it is. -/
structure Run.Lawful {α : Type} (r : Run α) : Prop where
  grows : ∀ n d, r.answers n <+: r.answers (n + d)
  stays : ∀ n d, r.ended n → r.ended (n + d) ∧ r.answers (n + d) = r.answers n

/-- A lawful run ends with one list of answers. -/
theorem Run.Lawful.completed_unique {α : Type} {r : Run α} (lawful : r.Lawful) {xs ys : List α}
    (left : (asSequence α).read (.completed xs) r) (right : (asSequence α).read (.completed ys) r) :
    xs = ys := by
  obtain ⟨m, endedLeft, rfl⟩ := left
  obtain ⟨n, endedRight, rfl⟩ := right
  rw [← (lawful.stays m n endedLeft).2, Nat.add_comm, (lawful.stays n m endedRight).2]

/-- To the caller a lawful run is the same run when its first `k` states are not looked at. -/
theorem Run.Lawful.later {α : Type} {r : Run α} (lawful : r.Lawful) (k : ℕ) :
    (asSequence α).Equivalent
      ⟨fun j => r.answers (k + j), fun j => r.ended (k + j)⟩ r := by
  intro question
  cases question with
  | delivered xs =>
      refine propext ⟨fun ⟨j, isPrefix⟩ => ⟨k + j, isPrefix⟩, fun ⟨n, isPrefix⟩ => ⟨n, ?_⟩⟩
      dsimp only
      rw [Nat.add_comm]
      exact isPrefix.trans (lawful.grows n k)
  | completed xs =>
      refine propext ⟨fun ⟨j, ended, all⟩ => ⟨k + j, ended, all⟩, fun ⟨n, ended, all⟩ => ⟨n, ?_⟩⟩
      dsimp only
      rw [Nat.add_comm]
      exact ⟨(lawful.stays n k ended).1, (lawful.stays n k ended).2.trans all⟩

/-- Lawful runs that end with the same answers are the same to the caller. -/
theorem Run.Lawful.equivalent_of_completed {α : Type} {r r' : Run α} (lawful : r.Lawful)
    (lawful' : r'.Lawful) {xs : List α} (left : (asSequence α).read (.completed xs) r)
    (right : (asSequence α).read (.completed xs) r') : (asSequence α).Equivalent r r' := by
  have oneWay : ∀ {s s' : Run α}, s.Lawful → s'.Lawful →
      (asSequence α).read (.completed xs) s → (asSequence α).read (.completed xs) s' →
      ∀ question, (asSequence α).read question s → (asSequence α).read question s' := by
    intro s s' law law' all all' question
    cases question with
    | delivered ys =>
        rintro ⟨n, isPrefix⟩
        obtain ⟨m, ended, rfl⟩ := all
        obtain ⟨m', _, same⟩ := all'
        refine ⟨m', ?_⟩
        rw [same, ← (law.stays m n ended).2, Nat.add_comm]
        exact isPrefix.trans (law.grows n m)
    | completed ys =>
        intro all''
        rwa [← law.completed_unique all all'']
  exact fun question =>
    propext ⟨oneWay lawful lawful' left right question, oneWay lawful' lawful right left question⟩

/-- Lawful runs that end with different answers are told apart. -/
theorem Run.Lawful.not_equivalent_of_completed {α : Type} {r r' : Run α} (lawful' : r'.Lawful)
    {xs ys : List α} (left : (asSequence α).read (.completed xs) r)
    (right : (asSequence α).read (.completed ys) r') (different : xs ≠ ys) :
    ¬ (asSequence α).Equivalent r r' := fun same =>
  different (lawful'.completed_unique ((iff_of_eq (same (.completed xs))).mp left) right)

/-- The answer that a run delivers at place `m`: the run as a sequence of answers, which may be
infinite. -/
def Run.AnswerAt {α : Type} (r : Run α) (m : ℕ) (a : α) : Prop := ∃ n, (r.answers n)[m]? = some a

theorem getElem?_of_prefix {α : Type*} {xs ys : List α} (isPrefix : xs <+: ys) {m : ℕ} {a : α}
    (here : xs[m]? = some a) : ys[m]? = some a := by
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp here
  exact List.prefix_iff_getElem?.mp isPrefix m inside

/-- A lawful run delivers a list exactly when it delivers each of its answers at its place. -/
theorem Run.Lawful.delivered_iff {α : Type} {r : Run α} (lawful : r.Lawful) (xs : List α) :
    (asSequence α).read (.delivered xs) r ↔ ∀ m a, xs[m]? = some a → r.AnswerAt m a := by
  constructor
  · rintro ⟨n, isPrefix⟩ m a here
    exact ⟨n, getElem?_of_prefix isPrefix here⟩
  · intro each
    have together : ∀ k : ℕ, ∃ n, ∀ m : ℕ, m < k → ∀ a : α,
        xs[m]? = some a → (r.answers n)[m]? = some a := by
      intro k
      induction k with
      | zero => exact ⟨0, fun m none => absurd none (Nat.not_lt_zero m)⟩
      | succ k ih =>
          obtain ⟨n, before⟩ := ih
          cases last : xs[k]? with
          | none =>
              refine ⟨n, fun m inside a here => ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp inside with earlier | rfl
              · exact before m earlier a here
              · rw [last] at here
                cases here
          | some b =>
              obtain ⟨n', there⟩ := each k b last
              refine ⟨n + n', fun m inside a here => ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp inside with earlier | rfl
              · exact getElem?_of_prefix (lawful.grows n n') (before m earlier a here)
              · obtain rfl := Option.some.inj (last.symm.trans here)
                rw [Nat.add_comm]
                exact getElem?_of_prefix (lawful.grows n' n) there
    obtain ⟨n, all⟩ := together xs.length
    exact ⟨n, List.prefix_iff_getElem?.mpr fun m inside =>
      all m inside _ (List.getElem?_eq_getElem inside)⟩

/-- The answers of a run that has ended are all its answers. -/
theorem Run.Lawful.answerAt_of_ended {α : Type} {r : Run α} (lawful : r.Lawful) {n : ℕ}
    (ended : r.ended n) (m : ℕ) (a : α) : r.AnswerAt m a ↔ (r.answers n)[m]? = some a := by
  refine ⟨fun ⟨k, here⟩ => ?_, fun here => ⟨n, here⟩⟩
  rw [← (lawful.stays n k ended).2, Nat.add_comm]
  exact getElem?_of_prefix (lawful.grows k n) here

/-- **What the caller observes is the sequence of answers, finite or infinite, and whether it
ends**: two lawful runs are the same to the caller exactly when they deliver the same answer at
every place, and either both end or neither does. -/
theorem Run.Lawful.equivalent_iff {α : Type} {r r' : Run α} (lawful : r.Lawful)
    (lawful' : r'.Lawful) :
    (asSequence α).Equivalent r r' ↔
      (∀ m a, r.AnswerAt m a ↔ r'.AnswerAt m a) ∧ ((∃ n, r.ended n) ↔ ∃ n, r'.ended n) := by
  constructor
  · intro same
    have oneWay : ∀ {s s' : Run α}, (asSequence α).Equivalent s s' →
        (∀ m a, s.AnswerAt m a → s'.AnswerAt m a) ∧ ((∃ n, s.ended n) → ∃ n, s'.ended n) := by
      intro s s' same
      refine ⟨fun m a ⟨n, here⟩ => ?_, fun ⟨n, ended⟩ => ?_⟩
      · obtain ⟨n', isPrefix⟩ :=
          (iff_of_eq (same (.delivered (s.answers n)))).mp ⟨n, List.prefix_refl _⟩
        exact ⟨n', getElem?_of_prefix isPrefix here⟩
      · obtain ⟨n', ended', _⟩ :=
          (iff_of_eq (same (.completed (s.answers n)))).mp ⟨n, ended, rfl⟩
        exact ⟨n', ended'⟩
    have back : (asSequence α).Equivalent r' r := fun question => (same question).symm
    exact ⟨fun m a => ⟨(oneWay same).1 m a, (oneWay back).1 m a⟩, (oneWay same).2, (oneWay back).2⟩
  · rintro ⟨answers, ends⟩ (xs | xs)
    · refine propext
        ((lawful.delivered_iff xs).trans (Iff.trans ?_ (lawful'.delivered_iff xs).symm))
      exact forall₂_congr fun m a => imp_congr_right fun _ => answers m a
    · have oneWay : ∀ {s s' : Run α}, s.Lawful → s'.Lawful →
          (∀ m a, s.AnswerAt m a ↔ s'.AnswerAt m a) → ((∃ n, s.ended n) → ∃ n, s'.ended n) →
          (asSequence α).read (.completed xs) s → (asSequence α).read (.completed xs) s' := by
        rintro s s' law law' answers ends ⟨n, ended, all⟩
        obtain ⟨n', ended'⟩ := ends ⟨n, ended⟩
        refine ⟨n', ended', List.ext_getElem? fun m => Option.ext fun a => ?_⟩
        rw [← all, ← law'.answerAt_of_ended ended', ← law.answerAt_of_ended ended, answers]
      exact propext ⟨oneWay lawful lawful' answers ends.1,
        oneWay lawful' lawful (fun m a => (answers m a).symm) ends.2⟩

/-- A run read off the iterates of a step is lawful when a step only adds answers and keeps an
ended state. -/
theorem lawful_of_step {α β : Type} (step : β → β) (answers : β → List α) (ended : β → Prop)
    (grows : ∀ x, answers x <+: answers (step x)) (stays : ∀ x, ended x → step x = x) (x : β) :
    Run.Lawful ⟨fun n => answers (step^[n] x), fun n => ended (step^[n] x)⟩ where
  grows n d := by
    induction d with
    | zero => exact List.prefix_refl _
    | succ d ih =>
        refine ih.trans ?_
        dsimp only
        rw [← Nat.add_assoc, Function.iterate_succ_apply']
        exact grows _
  stays n d done := by
    have fixed : step^[n + d] x = step^[n] x := by
      rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_fixed (stays _ done)]
    dsimp only at done ⊢
    rw [fixed]
    exact ⟨done, rfl⟩

section Laws

variable [DecidableEq Rel]

theorem viewStep_grows (P : List Store → ClauseProgram L Rel) (v : View Term Store Rel) :
    v.1 <+: (viewStep L S P v).1 := by
  rcases v with ⟨found, _ | ⟨σ | goals, rest⟩⟩
  · exact List.prefix_refl _
  · exact List.prefix_append _ _
  · exact List.prefix_refl _

theorem viewStep_ended (P : List Store → ClauseProgram L Rel) (v : View Term Store Rel)
    (ended : v.2 = []) : viewStep L S P v = v := by
  rcases v with ⟨found, pending⟩
  dsimp only at ended
  subst ended
  rfl

/-- The meaning of a query is read off the views of its search. -/
theorem prologRun_eq_views (i : Input L Store Rel) :
    prologRun L S i =
      ⟨fun k => ((viewStep L S i.1)^[k] (view (prologStart i.2))).1,
        fun k => ((viewStep L S i.1)^[k] (view (prologStart i.2))).2 = []⟩ := by
  simp only [prologRun, ← view_prologSteps]
  simp only [view, List.map_eq_nil_iff]

theorem prologRun_lawful (i : Input L Store Rel) : (prologRun L S i).Lawful := by
  rw [prologRun_eq_views]
  exact lawful_of_step (viewStep L S i.1) Prod.fst (fun v => v.2 = []) (viewStep_grows i.1)
    (viewStep_ended i.1) _

theorem equationRun_lawful [Inhabited Term] (T : Truth L S) (i : Input L Store Rel) :
    (equationRun T i).Lawful := by
  simp only [equationRun, repeats_eq_iterate]
  refine lawful_of_step (equationStep T i.1) (fun s => s.emitted.map fun a => a.2.2)
    (fun s => s.frontier = []) (fun s => ?_) (fun s ended => ?_) _
  · obtain ⟨added, more⟩ := Mettapedia.Machines.SharedContinuation.step_emitted_extension
      (compiled L S (equations T (i.1 (s.emitted.map fun a => a.2.2)))) s
    dsimp only [equationStep]
    rw [more, List.map_append]
    exact List.prefix_append _ _
  · rcases s with ⟨frontier, emitted⟩
    dsimp only at ended
    subst ended
    rfl

end Laws

section Admissible

variable [Inhabited Term] [DecidableEq Rel]

/-- The two runs of a query are one sequence of answers to its caller. -/
theorem equationRun_equivalent (T : Truth L S) (i : Input L Store Rel) :
    (asSequence Store).Equivalent (equationRun T i) (prologRun L S i) :=
  asSequence_equivalent
    (fun n => (equations_observed T i.1 i.2 n).imp fun _ found => found.2)
    (fun k => (prolog_observed T i.1 i.2 k).imp fun _ found => found.2)

/-- The same in plain terms: at every place, however far, the machine delivers the answer that
Prolog's search delivers there, if there is one; and it ends exactly when the search does. -/
theorem same_sequence_of_answers (T : Truth L S) (i : Input L Store Rel) :
    (∀ m σ, (equationRun T i).AnswerAt m σ ↔ (prologRun L S i).AnswerAt m σ) ∧
      ((∃ n, (equationRun T i).ended n) ↔ ∃ n, (prologRun L S i).ended n) :=
  ((equationRun_lawful T i).equivalent_iff (prologRun_lawful i)).mp (equationRun_equivalent T i)

/-- **Definite clauses are in the region**: for every program its caller may change between
answers, and every query, running the clauses as equations is Prolog's search to the caller. -/
theorem definite_clauses_admissible (T : Truth L S) :
    (Evaluator.equations ∈ Applicability.available (evaluate (Rel := Rel) T) (prologRun L S)
      (asSequence Store) Set.univ) :=
  fun i _ => equationRun_equivalent T i

end Admissible

/-! ## The next call

A machine that checks each call before it makes it reads the check off its own state: the relation,
the arguments and the store of the call.  The same check on Prolog's search is a condition on the
goal it resolves next.  The two are the same along the two runs. -/

/-- A condition on the goal that Prolog's search resolves next, if it resolves one. -/
def ViewNext (check : List Store → Goal Term Rel → Store → Prop) : View Term Store Rel → Prop
  | (found, .inr (g :: _, σ) :: _) => check found g σ
  | _ => True

/-- The same condition on the call the machine makes next, if its next step is a call. -/
def MachineNext (S : StoreAlgebra Term Store Op)
    (check : List Store → Goal Term Rel → Store → Prop) (s : EquationState L Rel Op Store) : Prop :=
  match s.frontier with
  | [] => True
  | t :: _ =>
      match inspectCode L S t.control.frame t.control.store t.control.code with
      | .call (rel, args, σ) _ => check (s.emitted.map fun a => a.2.2) (rel, args) σ
      | .tail (rel, args, σ) => check (s.emitted.map fun a => a.2.2) (rel, args) σ
      | _ => True

/-- A check that can be computed can be computed for the machine's next call, from the state of the
machine alone. -/
instance decidableMachineNext {check : List Store → Goal Term Rel → Store → Prop}
    [∀ answers g σ, Decidable (check answers g σ)] (s : EquationState L Rel Op Store) :
    Decidable (MachineNext S check s) :=
  match s with
  | ⟨[], _⟩ => .isTrue trivial
  | ⟨t :: _, emitted⟩ =>
      match found : inspectCode L S t.control.frame t.control.store t.control.code with
      | .call (rel, args, σ) _ | .tail (rel, args, σ) =>
          decidable_of_iff (check (emitted.map fun a => a.2.2) (rel, args) σ)
            (by simp only [MachineNext, found])
      | .ret _ | .fail => .isTrue (by simp only [MachineNext, found])

/-- The next goal meets two conditions together exactly when it meets each. -/
theorem viewNext_and {first second : List Store → Goal Term Rel → Store → Prop}
    (v : View Term Store Rel) :
    ViewNext (fun answers g σ => first answers g σ ∧ second answers g σ) v ↔
      ViewNext first v ∧ ViewNext second v := by
  rcases v with ⟨found, _ | ⟨σ | ⟨_ | ⟨g, goals⟩, σ⟩, rest⟩⟩ <;> simp [ViewNext]

/-- Two steps that agree along the run of the first have one run. -/
theorem iterate_eq_of_agree {β : Type*} {f g : β → β} {x : β} (k : ℕ)
    (agree : ∀ j < k, g (f^[j] x) = f (f^[j] x)) : g^[k] x = f^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        ih fun j before => agree j (Nat.lt_succ_of_lt before), agree k (Nat.lt_succ_self k)]

/-- Two steps that agree wherever `Q` holds satisfy `Q` along the one run exactly when they do
along the other. -/
theorem always_iff_of_agree {β : Type*} {f g : β → β} {Q : β → Prop}
    (agree : ∀ x, Q x → f x = g x) (x : β) : (∀ k, Q (f^[k] x)) ↔ ∀ k, Q (g^[k] x) := by
  constructor
  · intro all k
    rw [iterate_eq_of_agree k fun j _ => (agree _ (all j)).symm]
    exact all k
  · intro all k
    rw [iterate_eq_of_agree k fun j _ => agree _ (all j)]
    exact all k

section NextCall

variable [Inhabited Term] [DecidableEq Rel]

/-- The machine's next call passes a check exactly when the goals that Prolog's search resolves,
in the steps this step makes, pass it. -/
theorem machineNext_iff (T : Truth L S) (P : List Store → ClauseProgram L Rel)
    (check : List Store → Goal Term Rel → Store → Prop) (s : EquationState L Rel Op Store)
    (translated : Translated T s) :
    MachineNext S check s ↔ ∀ j < searchSteps s,
      ViewNext check ((viewStep L S P)^[j] (view (handOver s))) := by
  rcases s with ⟨_ | ⟨⟨⟨⟩, ⟨k, code, frame, σ⟩, returns⟩, rest⟩, emitted⟩
  · simp [MachineNext, searchSteps]
  · obtain ⟨⟨body, shape⟩, -⟩ := translated _ (List.mem_cons_self ..)
    dsimp only at body shape
    subst shape
    match body, returns with
    | [], [] =>
        refine iff_of_true trivial fun j inside => ?_
        match j, inside with
        | 0, _ => rw [Function.iterate_zero_apply, view_handOver]; trivial
        | 1, _ => rw [Function.iterate_one, view_handOver]; trivial
        | j + 2, inside => exact absurd inside (by simp [searchSteps, bodyCode])
    | [], _ :: _ =>
        exact iff_of_true trivial fun j inside => absurd inside (by simp [searchSteps, bodyCode])
    | [_], _ | _ :: _ :: _, _ =>
        simp only [searchSteps, bodyCode, Nat.lt_one_iff, forall_eq, Function.iterate_zero_apply,
          view_handOver]
        exact Iff.rfl

/-- While the calls the machine makes pass a check, it stands where Prolog's search stands, and
every goal that search has resolved on the way passes it. -/
theorem checkedSteps_simulate (T : Truth L S) (P : List Store → ClauseProgram L Rel)
    (check : List Store → Goal Term Rel → Store → Prop) (q : Query L Store Rel) (n : ℕ)
    (checked : ∀ m < n, MachineNext S check ((equationStep T P)^[m] (equationStart T q))) :
    ∃ k ≤ 2 * n,
      view (handOver ((equationStep T P)^[n] (equationStart T q))) =
          (viewStep L S P)^[k] (view (prologStart q)) ∧
        ∀ j < k, ViewNext check ((viewStep L S P)^[j] (view (prologStart q))) := by
  induction n with
  | zero => exact ⟨0, le_rfl, view_handOver_start T q, by simp⟩
  | succ n ih =>
      obtain ⟨k, bound, reach, before⟩ := ih fun m earlier => checked m (by omega)
      have translated := (equationSteps_simulate T P q n).1
      have here := (machineNext_iff T P check _ translated).mp (checked n (Nat.lt_succ_self n))
      have one := (equationStep_simulates T P _ translated).1
      rw [← Function.iterate_succ_apply' (equationStep T P)] at one
      refine ⟨searchSteps ((equationStep T P)^[n] (equationStart T q)) + k, ?_, ?_, ?_⟩
      · have := searchSteps_le_two ((equationStep T P)^[n] (equationStart T q))
        omega
      · rw [one, reach, ← Function.iterate_add_apply]
      · intro j inside
        rcases Nat.lt_or_ge j k with early | late
        · exact before j early
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le late
          have := here d (by omega)
          rwa [reach, ← Function.iterate_add_apply, Nat.add_comm d k] at this

/-- All the calls of the machine pass a check exactly when all the goals of the search do. -/
theorem machineNext_always_iff (T : Truth L S) (P : List Store → ClauseProgram L Rel)
    (check : List Store → Goal Term Rel → Store → Prop) (q : Query L Store Rel) :
    (∀ n, MachineNext S check ((equationStep T P)^[n] (equationStart T q))) ↔
      ∀ k, ViewNext check ((viewStep L S P)^[k] (view (prologStart q))) := by
  constructor
  · intro all k
    obtain ⟨n, _, j, reach, translated, inside⟩ := equations_cover T P q k
    rw [reach]
    rcases inside with inside | ⟨rfl, stopped⟩
    · exact (machineNext_iff T P check _ translated).mp (all n) j inside
    · rw [Function.iterate_zero_apply, view_handOver, stopped]
      trivial
  · intro all n
    obtain ⟨translated, k, _, reach⟩ := equationSteps_simulate T P q n
    refine (machineNext_iff T P check _ translated).mpr fun j _ => ?_
    rw [reach, ← Function.iterate_add_apply]
    exact all (j + k)

end NextCall

/-! ## A unifier that may decline -/

/-- Whether a head is decided is computed by unifying it. -/
instance decidableHeadDecided (C : Cautious S) :
    ∀ (ps as : List Term) (σ : Store), Decidable (HeadDecided C ps as σ)
  | [], _, _ => .isTrue (by simp only [HeadDecided])
  | _ :: _, [], _ => .isTrue (by simp only [HeadDecided])
  | p :: ps, a :: as, σ =>
      match found : C.verdict p a σ with
      | .bound σ' =>
          have := decidableHeadDecided C ps as σ'
          decidable_of_iff (HeadDecided C ps as σ') (by simp only [HeadDecided, found])
      | .clash => .isTrue (by simp only [HeadDecided, found])
      | .declined => .isFalse (by simp only [HeadDecided, found, not_false_eq_true])

instance decidableGoalDecided [DecidableEq Rel] (C : Cautious S) (P : ClauseProgram L Rel)
    (g : Goal Term Rel) (σ : Store) : Decidable (GoalDecided C P g σ) :=
  inferInstanceAs (Decidable (∀ e ∈ P, e.1 = g.1 →
    HeadDecided C (instArgs L e.2.params (S.fresh σ e.2.slots).1) g.2 (S.fresh σ e.2.slots).2))

/-- Where the cautious unifier declines nothing, it unifies a head as Prolog does. -/
theorem unifyAll_cautious (C : Cautious S) :
    ∀ (ps as : List Term) (σ : Store), HeadDecided C ps as σ →
      unifyAll C.algebra ps as σ = unifyAll S ps as σ
  | [], [], _, _ => rfl
  | [], _ :: _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | p :: ps, a :: as, σ, decided => by
      unfold HeadDecided at decided
      cases found : C.verdict p a σ with
      | bound σ' =>
          rw [found] at decided
          simp only [unifyAll, Cautious.algebra, found, C.bound_exact found, Option.bind_some]
          exact unifyAll_cautious C ps as σ' decided
      | clash =>
          simp only [unifyAll, Cautious.algebra, found, C.clash_exact found, Option.bind_none]
      | declined =>
          rw [found] at decided
          exact decided.elim

section CautiousRegion

variable [DecidableEq Rel]

/-- A decided goal enters the same clauses under both unifiers. -/
theorem enter_cautious (C : Cautious S) (P : ClauseProgram L Rel) (g : Goal Term Rel) (σ : Store)
    (decided : GoalDecided C P g σ) : enter L C.algebra P g σ = enter L S P g σ := by
  refine List.filterMap_congr fun c member => ?_
  obtain ⟨inProgram, head⟩ := List.mem_filter.mp member
  have same := unifyAll_cautious C _ _ _ (decided c inProgram (by simpa using head))
  exact congrArg (Option.map _) same

/-- The check of a cautious machine: every clause head that the call meets is decided. -/
def DecidedCall (C : Cautious S) (P : List Store → ClauseProgram L Rel)
    (answers : List Store) (g : Goal Term Rel) (σ : Store) : Prop :=
  GoalDecided C (P answers) g σ

omit [DecidableEq Rel] in
theorem prologDecided_iff (C : Cautious S) (P : List Store → ClauseProgram L Rel)
    (c : PrologState Term Store Rel) :
    PrologDecided C P c ↔ ViewNext (DecidedCall C P) (view c) := by
  rcases c with ⟨found, _ | ⟨⟨w, σ | ⟨_ | ⟨g, goals⟩, σ⟩⟩, rest⟩⟩ <;> exact Iff.rfl

omit [DecidableEq Rel] in
theorem machineDecided_iff (C : Cautious S) (P : List Store → ClauseProgram L Rel)
    (s : EquationState L Rel Op Store) :
    MachineDecided C P s ↔ MachineNext C.algebra (DecidedCall C P) s := Iff.rfl

instance decidableDecidedCall (C : Cautious S) (P : List Store → ClauseProgram L Rel)
    (answers : List Store) (g : Goal Term Rel) (σ : Store) :
    Decidable (DecidedCall C P answers g σ) :=
  decidableGoalDecided C (P answers) g σ

/-- A machine can tell from its own state whether its next call is decided. -/
instance decidableMachineDecided (C : Cautious S) (P : List Store → ClauseProgram L Rel)
    (s : EquationState L Rel Op Store) : Decidable (MachineDecided C P s) :=
  decidableMachineNext (S := C.algebra) (check := DecidedCall C P) s

/-- At a decided state the two unifiers make the same step of the search. -/
theorem viewStep_cautious (C : Cautious S) (P : List Store → ClauseProgram L Rel)
    (v : View Term Store Rel) (decided : ViewNext (DecidedCall C P) v) :
    viewStep L C.algebra P v = viewStep L S P v := by
  rcases v with ⟨found, _ | ⟨σ | ⟨_ | ⟨g, goals⟩, σ⟩, rest⟩⟩
  · rfl
  · rfl
  · rfl
  · simp only [viewStep, sldOpen]
    rw [enter_cautious C (P found) g σ decided]

theorem decided_iff_views (C : Cautious S) (i : Input L Store Rel) :
    Decided C i ↔
      ∀ k, ViewNext (DecidedCall C i.1) ((viewStep L S i.1)^[k] (view (prologStart i.2))) := by
  simp only [Decided, prologDecided_iff, view_prologSteps]

/-- In the region Prolog's search is the same search under the cautious unifier. -/
theorem viewSteps_cautious (C : Cautious S) (i : Input L Store Rel) (decided : Decided C i)
    (k : ℕ) : (viewStep L C.algebra i.1)^[k] (view (prologStart i.2)) =
      (viewStep L S i.1)^[k] (view (prologStart i.2)) :=
  iterate_eq_of_agree k fun j _ =>
    viewStep_cautious C i.1 _ ((decided_iff_views C i).mp decided j)

variable [Inhabited Term]

/-- **A machine that may decline is in the region wherever it declines nothing**: on every input
whose search under Prolog's unifier meets no declined head, the equations run with the cautious
unifier are Prolog's search to the caller. -/
theorem cautious_admissible (C : Cautious S) (T' : Truth L C.algebra) :
    (Evaluator.equations ∈ Applicability.available
      (fun p (i : Input L Store Rel) => match p with
        | .prolog => prologRun L S i
        | .equations => equationRun T' i)
      (prologRun L S) (asSequence Store) {i | Decided C i}) := by
  intro i decided
  have same : prologRun L C.algebra i = prologRun L S i := by
    simp only [prologRun_eq_views, viewSteps_cautious C i decided]
  change (asSequence Store).Equivalent (equationRun T' i) (prologRun L S i)
  rw [← same]
  exact equationRun_equivalent T' i

/-- **The exact boundary for one input**: with the cautious unifier the equations are Prolog's
search to the caller exactly when declining heads makes no difference to that search itself.  What
difference there is comes from the unifier, never from the machine. -/
theorem cautious_equivalent_iff (C : Cautious S) (T' : Truth L C.algebra)
    (i : Input L Store Rel) :
    (asSequence Store).Equivalent (equationRun T' i) (prologRun L S i) ↔
      (asSequence Store).Equivalent (prologRun L C.algebra i) (prologRun L S i) :=
  ⟨fun same question => (equationRun_equivalent T' i question).symm.trans (same question),
    fun same question => (equationRun_equivalent T' i question).trans (same question)⟩

/-- **Handing over at the boundary.**  As long as every call the machine has made was decided, it
can give its state to Prolog's search with Prolog's own unifier, which goes on as if it had run
the query from the start.  The next call need not be decided. -/
theorem cautious_hands_over (C : Cautious S) (T' : Truth L C.algebra)
    (P : List Store → ClauseProgram L Rel) (q : Query L Store Rel) :
    ∀ n : ℕ,
      (∀ m < n, MachineDecided C P (repeats (equationStep T' P) m (equationStart T' q))) →
      ∃ k ≤ 2 * n, ∀ j : ℕ,
        view ((prologStep L S P)^[j]
            (handOver (repeats (equationStep T' P) n (equationStart T' q)))) =
          view ((prologStep L S P)^[k + j] (prologStart q)) := by
  intro n decided
  simp only [repeats_eq_iterate, machineDecided_iff] at decided ⊢
  obtain ⟨k, bound, reach, before⟩ := checkedSteps_simulate T' P (DecidedCall C P) q n decided
  refine ⟨k, bound, fun j => ?_⟩
  have same : (viewStep L S P)^[k] (view (prologStart q)) =
      (viewStep L C.algebra P)^[k] (view (prologStart q)) :=
    iterate_eq_of_agree k fun j inside => (viewStep_cautious C P _ (before j inside)).symm
  rw [view_prologSteps, view_prologSteps, reach, Nat.add_comm k j, Function.iterate_add_apply,
    same]

/-- **The region seen from the machine**: Prolog's own search meets no declined head exactly when
the machine, which never sees that search, makes no call it cannot decide. -/
theorem decided_iff_machine (C : Cautious S) (T' : Truth L C.algebra) (i : Input L Store Rel) :
    Decided C i ↔
      ∀ n, MachineDecided C i.1 (repeats (equationStep T' i.1) n (equationStart T' i.2)) := by
  simp only [repeats_eq_iterate, machineDecided_iff]
  rw [machineNext_always_iff, decided_iff_views]
  exact (always_iff_of_agree (viewStep_cautious C i.1) _).symm

/-- **A query that ends is settled by its own run**: when the machine has ended and has made only
decided calls, the query is in the region, so its answers are Prolog's. -/
theorem decided_of_ended (C : Cautious S) (T' : Truth L C.algebra) (i : Input L Store Rel) (n : ℕ)
    (ended : (equationRun T' i).ended n)
    (checked : ∀ m < n,
      MachineDecided C i.1 (repeats (equationStep T' i.1) m (equationStart T' i.2))) :
    Decided C i := by
  refine (decided_iff_machine C T' i).mpr fun m => ?_
  rcases Nat.lt_or_ge m n with before | after
  · exact checked m before
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le after
    have stopped := ((equationRun_lawful T' i).stays n d ended).1
    simp only [equationRun] at stopped
    simp only [MachineDecided, stopped]

end CautiousRegion

/-! ## Unknown procedures are errors in Prolog -/

section Errors

variable [DecidableEq Rel]

/-- A step of the strict search that raises nothing is Prolog's step. -/
theorem strictStep_of_no_error (known : List Store → Rel → Bool)
    (P : List Store → ClauseProgram L Rel) (c : StrictState Term Store Rel)
    (quiet : (strictStep L S known P c).raised = none) :
    strictStep L S known P c = ⟨prologStep L S P c.search, none⟩ := by
  unfold strictStep at quiet ⊢
  split at quiet
  · split at quiet
    · rename_i isKnown
      rw [ite_eq_left isKnown]
      exact congrArg _ quiet
    · cases quiet
  · exact congrArg _ quiet

/-- A strict search that never raises is Prolog's search. -/
theorem strictSteps_of_no_error (known : List Store → Rel → Bool) (i : Input L Store Rel)
    (quiet : ∀ n, (strictRun L S known i).raised n = none) (k : ℕ) :
    (strictStep L S known i.1)^[k] ⟨prologStart i.2, none⟩ =
      ⟨(prologStep L S i.1)^[k] (prologStart i.2), none⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have next := quiet (k + 1)
      simp only [strictRun, Function.iterate_succ_apply', ih] at next
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact strictStep_of_no_error known i.1 _ next

/-- Every goal that waits in the search is a call of a known relation. -/
def PendingKnown (known : List Store → Rel → Bool) (v : View Term Store Rel) : Prop :=
  ∀ goals σ, .inr (goals, σ) ∈ v.2 → ∀ g ∈ goals, ∀ answers, known answers g.1 = true

/-- What a goal enters are instances of bodies of the program. -/
theorem mem_enter {P : ClauseProgram L Rel} {g : Goal Term Rel} {σ : Store}
    {b : List (Goal Term Rel) × Store} (member : b ∈ enter L S P g σ) :
    ∃ e ∈ P, ∃ frame, b.1 = instGoals L frame e.2.body := by
  obtain ⟨e, inProgram, found⟩ := List.mem_filterMap.mp member
  obtain ⟨σ', _, rfl⟩ := Option.map_eq_some_iff.mp found
  exact ⟨e, (List.mem_filter.mp inProgram).1, _, rfl⟩

omit [DecidableEq Rel] in
theorem known_instGoals {known : List Store → Rel → Bool} {k : Nat} {frame : Fin k → Term}
    {body : List (Rel × List (L.Tmpl k))}
    (all : ∀ g ∈ body, ∀ answers, known answers g.1 = true) :
    ∀ g ∈ instGoals L frame body, ∀ answers, known answers g.1 = true := by
  intro g member
  obtain ⟨g', inBody, rfl⟩ := List.mem_map.mp member
  exact all g' inBody

theorem pendingKnown_step (known : List Store → Rel → Bool) (P : List Store → ClauseProgram L Rel)
    (bodies : ∀ before, ∀ e ∈ P before, ∀ g ∈ e.2.body, ∀ answers, known answers g.1 = true)
    (v : View Term Store Rel) (all : PendingKnown known v) :
    PendingKnown known (viewStep L S P v) := by
  rcases v with ⟨found, _ | ⟨σ | ⟨_ | ⟨g, goals⟩, σ⟩, rest⟩⟩
  · exact all
  · exact fun goals σ' member => all goals σ' (List.mem_cons_of_mem _ member)
  · intro goals σ' member
    rcases List.mem_cons.mp member with this | member
    · cases this
    · exact all goals σ' (List.mem_cons_of_mem _ member)
  · intro goals' σ' member
    rcases List.mem_append.mp member with member | member
    · obtain ⟨b, entered, same⟩ := List.mem_map.mp member
      obtain ⟨e, inProgram, frame, body⟩ := mem_enter entered
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj same)
      intro g' member'
      rcases List.mem_append.mp member' with inBody | later
      · exact known_instGoals (bodies found e inProgram) g' (body ▸ inBody)
      · exact all (g :: goals) σ (List.mem_cons_self ..) g' (List.mem_cons_of_mem _ later)
    · exact all goals' σ' (List.mem_cons_of_mem _ member)

/-- Where every waiting goal is known, a strict step is Prolog's step. -/
theorem strictStep_of_known (known : List Store → Rel → Bool)
    (P : List Store → ClauseProgram L Rel) (c : PrologState Term Store Rel)
    (all : PendingKnown known (view c)) :
    strictStep L S known P ⟨c, none⟩ = ⟨prologStep L S P c, none⟩ := by
  rcases c with ⟨found, _ | ⟨⟨w, σ | ⟨_ | ⟨g, goals⟩, σ⟩⟩, rest⟩⟩
  · rfl
  · rfl
  · rfl
  · have next : known (found.map Prod.snd) g.1 = true :=
      all (g :: goals) σ (List.mem_cons_self ..) g (List.mem_cons_self ..) _
    simp only [strictStep, next, ite_true]

/-- In the region no call raises. -/
theorem callsKnown_no_error (known : List Store → Rel → Bool) (i : Input L Store Rel)
    (region : CallsKnown known i) (n : ℕ) : (strictRun L S known i).raised n = none := by
  have along : (strictStep L S known i.1)^[n] ⟨prologStart i.2, none⟩ =
        ⟨(prologStep L S i.1)^[n] (prologStart i.2), none⟩ ∧
      PendingKnown known (view ((prologStep L S i.1)^[n] (prologStart i.2))) := by
    induction n with
    | zero =>
        refine ⟨rfl, fun goals σ member => ?_⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (List.mem_singleton.mp member))
        exact known_instGoals region.1
    | succ n ih =>
        obtain ⟨same, all⟩ := ih
        simp only [Function.iterate_succ_apply', same, view_prologStep]
        exact ⟨strictStep_of_known known i.1 _ all, pendingKnown_step known i.1 region.2 _ all⟩
  exact congrArg StrictState.raised along.1

/-- **The exact boundary for one input**: to a caller who sees errors, the equations are Prolog's
search exactly when Prolog's search raises no error. -/
theorem equations_equivalent_iff_no_error [Inhabited Term] (T : Truth L S)
    (known : List Store → Rel → Bool) (i : Input L Store Rel) :
    (asSequenceOrError Store Rel).Equivalent ⟨equationRun T i, fun _ => none⟩
        (strictRun L S known i) ↔
      ∀ n, (strictRun L S known i).raised n = none := by
  constructor
  · intro same n
    cases raised : (strictRun L S known i).raised n with
    | none => rfl
    | some rel =>
        have seen : ∃ _ : ℕ, (none : Option Rel) = some rel :=
          (iff_of_eq (same (.inr rel))).mpr ⟨n, raised⟩
        obtain ⟨_, impossible⟩ := seen
        cases impossible
  · intro quiet
    have run : strictRun L S known i = ⟨prologRun L S i, fun _ => none⟩ := by
      simp only [strictRun, strictSteps_of_no_error known i quiet, and_true]
      rfl
    rw [run]
    intro question
    cases question with
    | inl question => exact equationRun_equivalent T i question
    | inr rel => rfl

/-- **Where every relation that is called is known, unknown procedures make no difference**: the
equations are Prolog's search also to a caller who would see the error. -/
theorem known_calls_admissible [Inhabited Term] (T : Truth L S) :
    ∀ known : List Store → Rel → Bool,
      Evaluator.equations ∈ Applicability.available
        (fun p (i : Input L Store Rel) => match p with
          | .prolog => strictRun L S known i
          | .equations => ⟨equationRun T i, fun _ => none⟩)
        (strictRun L S known) (asSequenceOrError Store Rel) {i | CallsKnown known i} :=
  fun known i region =>
    (equations_equivalent_iff_no_error T known i).mpr (callsKnown_no_error known i region)

end Errors

/-! ## The boundary: a machine that checks each call

The region is left at the first call that is of an unknown relation or meets an undecided head.  A
machine that checks each call before it makes it, and at the first that fails the check gives its
state to Prolog's search, is Prolog's search on every query. -/

section Boundary

variable [DecidableEq Rel]

/-- The check: the relation is known, and every clause head that the call meets is decided. -/
def SafeCall (C : Cautious S) (known : List Store → Rel → Bool)
    (P : List Store → ClauseProgram L Rel) (answers : List Store) (g : Goal Term Rel)
    (σ : Store) : Prop :=
  known answers g.1 = true ∧ DecidedCall C P answers g σ

instance decidableSafeCall (C : Cautious S) (known : List Store → Rel → Bool)
    (P : List Store → ClauseProgram L Rel) (answers : List Store) (g : Goal Term Rel)
    (σ : Store) : Decidable (SafeCall C known P answers g σ) :=
  inferInstanceAs (Decidable (known answers g.1 = true ∧ DecidedCall C P answers g σ))

/-- What a state of the strict search holds apart from addresses. -/
def strictView (c : StrictState Term Store Rel) : View Term Store Rel × Option Rel :=
  (view c.search, c.raised)

/-- One step of the strict search on views. -/
def strictViewStep (L : TemplateLanguage Term) (S : StoreAlgebra Term Store Op)
    (known : List Store → Rel → Bool) (P : List Store → ClauseProgram L Rel) :
    View Term Store Rel × Option Rel → View Term Store Rel × Option Rel
  | ((found, .inr (g :: goals, σ) :: rest), raised) =>
      if known found g.1 then (viewStep L S P (found, .inr (g :: goals, σ) :: rest), raised)
      else ((found, []), some g.1)
  | (v, raised) => (viewStep L S P v, raised)

theorem strictView_step (known : List Store → Rel → Bool) (P : List Store → ClauseProgram L Rel)
    (c : StrictState Term Store Rel) :
    strictView (strictStep L S known P c) = strictViewStep L S known P (strictView c) := by
  rcases c with ⟨⟨found, _ | ⟨⟨w, σ | ⟨_ | ⟨g, goals⟩, σ⟩⟩, rest⟩⟩, raised⟩
  · exact congrArg (·, raised) (view_prologStep P _)
  · exact congrArg (·, raised) (view_prologStep P _)
  · exact congrArg (·, raised) (view_prologStep P _)
  · by_cases isKnown : known (found.map Prod.snd) g.1 = true
    · have left : strictStep L S known P
          ⟨⟨found, (w, .inr (g :: goals, σ)) :: rest⟩, raised⟩ =
          ⟨prologStep L S P ⟨found, (w, .inr (g :: goals, σ)) :: rest⟩, raised⟩ := by
        simp only [strictStep, isKnown, ite_true]
      rw [left]
      simp only [strictView, view, List.map_cons, strictViewStep, isKnown, ite_true]
      exact congrArg (·, raised) (view_prologStep P _)
    · simp [strictStep, strictView, view, strictViewStep, isKnown]

/-- Before a safe call the strict search makes the machine's step. -/
theorem strictViewStep_of_safe (C : Cautious S) (known : List Store → Rel → Bool)
    (P : List Store → ClauseProgram L Rel) (v : View Term Store Rel)
    (safe : ViewNext (SafeCall C known P) v) :
    strictViewStep L S known P (v, none) = (viewStep L C.algebra P v, none) := by
  rcases v with ⟨found, _ | ⟨σ | ⟨_ | ⟨g, goals⟩, σ⟩, rest⟩⟩
  · rfl
  · rfl
  · rfl
  · rw [viewStep_cautious C P (found, .inr (g :: goals, σ) :: rest) safe.2]
    simp only [strictViewStep, safe.1, ite_true]

theorem strictViewSteps_of_safe (C : Cautious S) (known : List Store → Rel → Bool)
    (P : List Store → ClauseProgram L Rel) (v : View Term Store Rel) (k : ℕ)
    (safe : ∀ j < k, ViewNext (SafeCall C known P) ((viewStep L C.algebra P)^[j] v)) :
    (strictViewStep L S known P)^[k] (v, none) = ((viewStep L C.algebra P)^[k] v, none) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        ih fun j before => safe j (Nat.lt_succ_of_lt before),
        strictViewStep_of_safe C known P _ (safe k (Nat.lt_succ_self k))]

variable [Inhabited Term]

/-- A state of the checking machine: the equation machine's, or, once it has handed over, one of
Prolog's search. -/
abbrev CheckedState (L : TemplateLanguage Term) (Rel Op Store : Type) :=
  EquationState L Rel Op Store ⊕ StrictState Term Store Rel

/-- One step of the checking machine.  A call that passes the check is made on the equations; one
that does not is left to Prolog's search, which gets the whole state and keeps it.  The check is
computed from the machine's own state. -/
def checkedStep (C : Cautious S) (T' : Truth L C.algebra)
    (known : List Store → Rel → Bool) (P : List Store → ClauseProgram L Rel) :
    CheckedState L Rel Op Store → CheckedState L Rel Op Store
  | .inl s =>
      if MachineNext C.algebra (SafeCall C known P) s then .inl (equationStep T' P s)
      else .inr (strictStep L S known P ⟨handOver s, none⟩)
  | .inr c => .inr (strictStep L S known P c)

/-- A state of the checking machine read as one of the strict search. -/
def checkedView : CheckedState L Rel Op Store → View Term Store Rel × Option Rel
  | .inl s => (view (handOver s), none)
  | .inr c => strictView c

omit [DecidableEq Rel] in
/-- Until it hands over, what is seen of the checking machine is what the equation machine itself
has delivered, whether it has ended, and no error. -/
theorem checkedView_machine (s : EquationState L Rel Op Store) :
    (checkedView (.inl s)).1.1 = s.emitted.map (fun a => a.2.2) ∧
      ((checkedView (.inl s)).1.2 = [] ↔ s.frontier = []) ∧ (checkedView (.inl s)).2 = none := by
  simp [checkedView, view_handOver]

/-- What the caller sees of a sequence of states of the strict search: the answers, whether the
search has ended without an error, and the error. -/
def runOfViews (state : ℕ → View Term Store Rel × Option Rel) : StrictRun Store Rel where
  run :=
    { answers := fun n => (state n).1.1
      ended := fun n => (state n).1.2 = [] ∧ (state n).2 = none }
  raised := fun n => (state n).2

/-- What the caller of the checking machine sees. -/
def checkedRun (C : Cautious S) (T' : Truth L C.algebra)
    (known : List Store → Rel → Bool) (i : Input L Store Rel) : StrictRun Store Rel :=
  runOfViews fun n =>
    checkedView ((checkedStep C T' known i.1)^[n] (.inl (equationStart T' i.2)))

omit [Inhabited Term] in
theorem strictRun_eq_views (known : List Store → Rel → Bool) (i : Input L Store Rel) :
    strictRun L S known i = runOfViews fun k =>
      (strictViewStep L S known i.1)^[k] (view (prologStart i.2), none) := by
  have along : ∀ k, (strictViewStep L S known i.1)^[k] (view (prologStart i.2), none) =
      strictView ((strictStep L S known i.1)^[k] ⟨prologStart i.2, none⟩) := fun k =>
    (Function.Semiconj.iterate_right (f := strictView) (ga := strictStep L S known i.1)
      (gb := strictViewStep L S known i.1) (strictView_step known i.1) k
      ⟨prologStart i.2, none⟩).symm
  simp only [along]
  simp only [strictRun, runOfViews, strictView, view, List.map_eq_nil_iff]

omit [Inhabited Term] in
/-- The strict search raises no error exactly when every goal that Prolog's search resolves is a
call of a known relation. -/
theorem no_error_iff_views (known : List Store → Rel → Bool) (i : Input L Store Rel) :
    (∀ n, (strictRun L S known i).raised n = none) ↔
      ∀ k, ViewNext (fun answers g _ => known answers g.1 = true)
        ((viewStep L S i.1)^[k] (view (prologStart i.2))) := by
  have step (v : View Term Store Rel) :
      (ViewNext (fun answers g _ => known answers g.1 = true) v →
          strictViewStep L S known i.1 (v, none) = (viewStep L S i.1 v, none)) ∧
        ((strictViewStep L S known i.1 (v, none)).2 = none →
          ViewNext (fun answers g _ => known answers g.1 = true) v) := by
    rcases v with ⟨found, _ | ⟨σ | ⟨_ | ⟨g, goals⟩, σ⟩, rest⟩⟩
    · exact ⟨fun _ => rfl, fun _ => trivial⟩
    · exact ⟨fun _ => rfl, fun _ => trivial⟩
    · exact ⟨fun _ => rfl, fun _ => trivial⟩
    · by_cases isKnown : known found g.1 = true <;> simp [strictViewStep, ViewNext, isKnown]
  have along (n : ℕ) (all : ∀ k < n, ViewNext (fun answers g _ => known answers g.1 = true)
      ((viewStep L S i.1)^[k] (view (prologStart i.2)))) :
      (strictViewStep L S known i.1)^[n] (view (prologStart i.2), none) =
        ((viewStep L S i.1)^[n] (view (prologStart i.2)), none) := by
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          ih fun k before => all k (Nat.lt_succ_of_lt before),
          (step _).1 (all n (Nat.lt_succ_self n))]
  rw [strictRun_eq_views]
  simp only [runOfViews]
  constructor
  · intro quiet k
    induction k using Nat.strong_induction_on with
    | _ k before =>
        have next := quiet (k + 1)
        rw [Function.iterate_succ_apply', along k before] at next
        exact (step _).2 next
  · intro all n
    rw [along n fun k _ => all k]

/-- Two states that a caller cannot tell apart: the same answers, the same error, and alternatives
left in both or in neither. -/
def SameSeen (x y : View Term Store Rel × Option Rel) : Prop :=
  x.1.1 = y.1.1 ∧ (x.1.2 = [] ↔ y.1.2 = []) ∧ x.2 = y.2

omit [DecidableEq Rel] [Inhabited Term] in
/-- Two sequences of states each of which matches the states of the other are the same to a caller
who sees errors. -/
theorem runOfViews_equivalent {state state' : ℕ → View Term Store Rel × Option Rel}
    (forth : ∀ n, ∃ m, SameSeen (state n) (state' m))
    (back : ∀ m, ∃ n, SameSeen (state' m) (state n)) :
    (asSequenceOrError Store Rel).Equivalent (runOfViews state) (runOfViews state') := by
  intro question
  cases question with
  | inl question =>
      refine asSequence_equivalent (fun n => ?_) (fun m => ?_) question
      · obtain ⟨m, answers, ended, raised⟩ := forth n
        exact ⟨m, answers, and_congr ended (iff_of_eq (congrArg (· = none) raised))⟩
      · obtain ⟨n, answers, ended, raised⟩ := back m
        exact ⟨n, answers, and_congr ended (iff_of_eq (congrArg (· = none) raised))⟩
  | inr rel =>
      refine propext ⟨fun ⟨n, error⟩ => ?_, fun ⟨m, error⟩ => ?_⟩
      · obtain ⟨m, _, _, raised⟩ := forth n
        exact ⟨m, raised.symm.trans error⟩
      · obtain ⟨n, _, _, raised⟩ := back m
        exact ⟨n, raised.symm.trans error⟩

/-- How many steps of the strict search one step of the checking machine makes. -/
def checkedSteps (C : Cautious S) (known : List Store → Rel → Bool)
    (P : List Store → ClauseProgram L Rel) : CheckedState L Rel Op Store → ℕ
  | .inl s => if MachineNext C.algebra (SafeCall C known P) s then searchSteps s else 1
  | .inr _ => 1

/-- As long as the machine has not handed over, it runs translated code. -/
def CheckedTranslated (T : Truth L S) (x : CheckedState L Rel Op Store) : Prop :=
  ∀ s, x = .inl s → Translated T s

theorem checkedStep_simulates (C : Cautious S) (T' : Truth L C.algebra)
    (known : List Store → Rel → Bool) (P : List Store → ClauseProgram L Rel)
    (x : CheckedState L Rel Op Store) (translated : CheckedTranslated T' x) :
    checkedView (checkedStep C T' known P x) =
        (strictViewStep L S known P)^[checkedSteps C known P x] (checkedView x) ∧
      CheckedTranslated T' (checkedStep C T' known P x) := by
  rcases x with s | c
  · by_cases safe : MachineNext C.algebra (SafeCall C known P) s
    · obtain ⟨one, translated'⟩ := equationStep_simulates T' P s (translated s rfl)
      have along := (machineNext_iff T' P _ s (translated s rfl)).mp safe
      simp only [checkedStep, checkedSteps, safe, ite_true, checkedView]
      rw [strictViewSteps_of_safe C known P _ _ along, one]
      exact ⟨rfl, fun s' same => Sum.inl.inj same ▸ translated'⟩
    · simp only [checkedStep, checkedSteps, safe, ite_false, checkedView, Function.iterate_one]
      exact ⟨strictView_step known P _, fun s' same => by cases same⟩
  · exact ⟨strictView_step known P c, fun s' same => by cases same⟩

omit [Inhabited Term] in
theorem checkedSteps_le_two (C : Cautious S) (known : List Store → Rel → Bool)
    (P : List Store → ClauseProgram L Rel) (x : CheckedState L Rel Op Store) :
    checkedSteps C known P x ≤ 2 := by
  rcases x with s | c
  · simp only [checkedSteps]
    split
    · exact searchSteps_le_two s
    · omega
  · exact Nat.le_succ 1

theorem checkedSteps_after_return (C : Cautious S) (T' : Truth L C.algebra)
    (known : List Store → Rel → Bool) (P : List Store → ClauseProgram L Rel)
    (x : CheckedState L Rel Op Store) (translated : CheckedTranslated T' x)
    (none : checkedSteps C known P x = 0) :
    (checkedView x).1.2 = [] ∨ 0 < checkedSteps C known P (checkedStep C T' known P x) := by
  rcases x with s | c
  · by_cases safe : MachineNext C.algebra (SafeCall C known P) s
    · simp only [checkedSteps, safe, ite_true] at none
      rcases searchSteps_after_return T' P s (translated s rfl) none with stopped | later
      · exact .inl (by simp [checkedView, view_handOver, stopped])
      · refine .inr ?_
        simp only [checkedStep, safe, ite_true, checkedSteps]
        split
        · exact later
        · exact Nat.one_pos
    · simp [checkedSteps, safe] at none
  · simp [checkedSteps] at none

/-- Inside a step of the checking machine the strict search shows its caller nothing new. -/
theorem checked_inside (C : Cautious S) (known : List Store → Rel → Bool)
    (P : List Store → ClauseProgram L Rel) (x : CheckedState L Rel Op Store) (j : ℕ)
    (inside : j < checkedSteps C known P x ∨ j = 0) :
    SameSeen ((strictViewStep L S known P)^[j] (checkedView x)) (checkedView x) := by
  match j, inside with
  | 0, _ => exact ⟨rfl, Iff.rfl, rfl⟩
  | 1, .inl two =>
      rcases x with ⟨_ | ⟨⟨⟨⟩, ⟨k, code, frame, σ⟩, returns⟩, rest⟩, emitted⟩ | c
      · simp only [checkedSteps, searchSteps] at two
        split at two <;> simp at two
      · cases code <;> cases returns <;> simp only [checkedSteps, searchSteps] at two <;>
          split at two <;> simp at two
        simp [SameSeen, checkedView, view_handOver, taskGoals, codeGoals, strictViewStep, viewStep,
          sldOpen]
      · simp [checkedSteps] at two
  | j + 2, .inl two => exact absurd (checkedSteps_le_two C known P x) (by omega)

/-- **With the check, every query is Prolog's.**  Whatever the program its caller changes between
answers, whatever the query, and whether it ends, delivers without end, runs without answers or
raises: a machine that runs the equations with a cautious unifier, checks each call, and leaves the
first that fails the check to Prolog's search, is Prolog's search to a caller who sees errors. -/
theorem checked_machine_admissible (C : Cautious S) (T' : Truth L C.algebra)
    (known : List Store → Rel → Bool) :
    Evaluator.equations ∈ Applicability.available
      (fun p (i : Input L Store Rel) => match p with
        | .prolog => strictRun L S known i
        | .equations => checkedRun C T' known i)
      (strictRun L S known) (asSequenceOrError Store Rel) Set.univ := by
  intro i _
  change (asSequenceOrError Store Rel).Equivalent (checkedRun C T' known i) (strictRun L S known i)
  have start : checkedView (.inl (equationStart T' i.2) : CheckedState L Rel Op Store) =
      (view (prologStart i.2), none) := congrArg (·, none) (view_handOver_start T' i.2)
  have translated : CheckedTranslated T' (.inl (equationStart T' i.2)) := fun s same =>
    Sum.inl.inj same ▸ translated_start T' i.2
  rw [strictRun_eq_views, checkedRun]
  refine runOfViews_equivalent (fun n => ?_) (fun k => ?_)
  · obtain ⟨_, k, _, reach⟩ := follows (checkedStep_simulates C T' known i.1)
      (fun x _ => checkedSteps_le_two C known i.1 x) n (.inl (equationStart T' i.2)) translated
    rw [start] at reach
    exact ⟨k, by rw [reach]; exact ⟨rfl, Iff.rfl, rfl⟩⟩
  · obtain ⟨n, _, j, reach, _, inside⟩ := covers (Stopped := fun x => (checkedView x).1.2 = [])
      (checkedStep_simulates C T' known i.1)
      (fun x stopped => by
        rcases read : checkedView x with ⟨⟨found, pending⟩, raised⟩
        rw [read] at stopped
        dsimp only at stopped
        subst stopped
        rfl)
      (checkedSteps_after_return C T' known i.1) k (.inl (equationStart T' i.2)) translated
    rw [start] at reach
    refine ⟨n, ?_⟩
    rw [reach]
    exact checked_inside C known i.1 _ j (inside.imp_right And.left)

/-- While its calls pass the check, the checking machine is the equation machine. -/
theorem checkedSteps_stay (C : Cautious S) (T' : Truth L C.algebra)
    (known : List Store → Rel → Bool) (i : Input L Store Rel) (n : ℕ)
    (safe : ∀ m < n, MachineNext C.algebra (SafeCall C known i.1)
      ((equationStep T' i.1)^[m] (equationStart T' i.2))) :
    (checkedStep C T' known i.1)^[n] (.inl (equationStart T' i.2)) =
      .inl ((equationStep T' i.1)^[n] (equationStart T' i.2)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        ih fun m earlier => safe m (Nat.lt_succ_of_lt earlier)]
      simp only [checkedStep, safe n (Nat.lt_succ_self n), ite_true]

/-- **When the check never hands over**: the machine runs a query wholly by itself, to its end or for
ever, exactly when no call of Prolog's search has a clause head that the machine declines, and the
search raises no error.  A call opens all its clauses at once here, so a declined head counts even
where Prolog's search never comes to that clause. -/
theorem never_hands_over_iff (C : Cautious S) (T' : Truth L C.algebra)
    (known : List Store → Rel → Bool) (i : Input L Store Rel) :
    (∀ n, ∃ s, (checkedStep C T' known i.1)^[n] (.inl (equationStart T' i.2)) = .inl s) ↔
      Decided C i ∧ ∀ n, (strictRun L S known i).raised n = none := by
  have machine :
      (∀ n, ∃ s, (checkedStep C T' known i.1)^[n] (.inl (equationStart T' i.2)) = .inl s) ↔
        ∀ n, MachineNext C.algebra (SafeCall C known i.1)
          ((equationStep T' i.1)^[n] (equationStart T' i.2)) := by
    constructor
    · intro stays n
      induction n using Nat.strong_induction_on with
      | _ n before =>
          by_contra fails
          obtain ⟨s, next⟩ := stays (n + 1)
          rw [Function.iterate_succ_apply', checkedSteps_stay C T' known i n before] at next
          simp only [checkedStep, fails, ite_false, reduceCtorEq] at next
    · exact fun safe n => ⟨_, checkedSteps_stay C T' known i n fun m _ => safe m⟩
  have both (v : View Term Store Rel) : ViewNext (SafeCall C known i.1) v ↔
      ViewNext (fun answers g _ => known answers g.1 = true) v ∧
        ViewNext (DecidedCall C i.1) v := viewNext_and v
  rw [machine, machineNext_always_iff, always_iff_of_agree (g := viewStep L S i.1)
    fun v safe => viewStep_cautious C i.1 v ((both v).mp safe).2]
  simp only [both, forall_and, decided_iff_views, no_error_iff_views, and_comm]

end Boundary

/-! ## Ground programs -/

/-- **The ground instance**: over no terms, the open SLD tree of a ground program is
`ISOProlog.sld`. -/
theorem sldOpen_ground :
    ∀ (prog : Program) (goals : List ℕ),
      (sldOpen noTerms noStore (ofGround prog)).unfold (goals.map fun a => (a, []), ()) =
        ((sld prog).unfold goals).map (Sum.map id fun gs => (gs.map fun a => (a, []), ()))
  | _, [] => rfl
  | prog, a :: rest => by
      simp only [List.map_cons, sldOpen, enter, ofGround, List.filter_map, List.filterMap_map,
        List.map_filterMap, sld_unfold_cons, List.map_map]
      refine List.filterMap_eq_map_iff_forall_eq_some.mpr fun c _ => ?_
      simp [instGoals, instArgs, unifyAll, noStore, Function.comp_def]

#print axioms equations_hand_over
#print axioms prolog_answers_are_delivered
#print axioms same_termination
#print axioms definite_clauses_admissible
#print axioms cautious_admissible
#print axioms cautious_hands_over
#print axioms known_calls_admissible
#print axioms sldOpen_ground
#print axioms equations_observed
#print axioms prolog_observed
#print axioms equations_return_true
#print axioms Run.Lawful.equivalent_iff
#print axioms same_sequence_of_answers
#print axioms cautious_equivalent_iff
#print axioms decided_iff_machine
#print axioms decided_of_ended
#print axioms equations_equivalent_iff_no_error
#print axioms checked_machine_admissible
#print axioms never_hands_over_iff

end ISOProlog.ClausesAsEquations

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies
