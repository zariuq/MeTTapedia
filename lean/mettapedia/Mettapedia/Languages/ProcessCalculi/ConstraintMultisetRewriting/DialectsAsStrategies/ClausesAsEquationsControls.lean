module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.ClausesAsEquations
public import Mettapedia.GSLT.Examples.DefunctionalizedEquationBodies

/-!
# Controls for definite clauses run as equations

Examples and counterexamples for `ClausesAsEquations`, over the terms and the store of
`GSLT.Examples.DefunctionalizedEquationBodies`. The finite runs are evaluated by the kernel; the
runs without an end are proved by induction.

## Where the equations are Prolog's search

* **Several answers** (`split_on_machine`, `split_on_prolog`): `app/3` splits `[a, b]` in three
  ways. Both evaluators deliver the three in the same order and end, the machine after 6 steps and
  Prolog's search after 9.
* **Infinitely many answers**, `nat(z). nat(s(X)) :- nat(X).`: at every place `m` the machine
  delivers the answer `X = s(... s(z))` with `m` occurrences of `s` (`nat_answerAt`,
  `natAnswer_reads`), and it never ends (`nat_never_ends`). Prolog's search delivers the same
  infinite sequence (`nat_on_prolog`). These equations have no `Denotation` (`nat_no_denotation`),
  which gives every call one finite list of answers and which `compiled_prefix` and
  `compiled_completed` assume.
* **No answer and no end** (`loop_silent`): `p :- p. p.` on both evaluators, at every step.
* **A caller that changes the program between answers** (`changed_on_machine`, `changed_on_prolog`):
  `?- p(X), p(Y).` over `p(a). p(b).`, where the caller replaces `p(b)` by `p(c)` when it gets the
  first answer. On both evaluators the calls already entered still give `b`, and the call of `p(Y)`
  entered later gives `c`. Neither program gives these answers by itself (`changed_is_neither`).

## Where they are not

* **A cyclic binding** (`cyclic_not_admissible`): `p(X, f(X)).`, asked `?- p(A, A).` Without an
  occurs check, as in most Prolog systems, there is one answer. A machine that takes the declined
  binding for a failure ends without any. The input is not in the region (`cyclic_not_decided`), and
  the machine that checks its calls has the answer (`cyclic_checked`).
* **An unknown procedure** (`unknown_not_admissible`): in `p :- q. p.` without a clause for `q`,
  Prolog raises an error at the call of `q`, and the machine goes on to an answer. The input calls
  an unknown relation (`unknown_not_callsKnown`), and the machine that checks its calls raises the
  error (`unknown_checked`).
* On both of these the machine that checks its calls does hand over
  (`cyclic_and_unknown_hand_over`), and on the split of a list it never does
  (`split_never_hands_over`).
* **A cut** (`cut_not_admissible`): `p :- !, fail. p.` has no answer, by
  `ISOProlog.Controls.cut_changes_answers`, and read without its cut it has one. With `true` in the
  place of the cut both have one (`noCut_admissible`).

## The law of the value

Over a store where the value does not unify with itself, the machine loses the answer of
`p :- q, r. q. r.` (`unify_self_needed`), because `q` returns the value to a frame that waits for
it. A body of one goal needs no such law (`last_call_needs_no_law`).

## The steps

On `p :- q, r. q. r.` the five steps of the machine are 1, 1, 0, 1 and 2 steps of Prolog's search
(`steps_of_two_goals`). The machine never returns twice in a row, because every frame has a goal
left. A state with frames that have none is no state of translated clauses, and from it the machine
does so (`withoutLastCalls_not_translated`, `withoutLastCalls_returns_twice`).

## The regions are sufficient, not necessary

`undecided_yet_admissible`: a head whose cyclic binding is declined clashes at a later argument, so
that Prolog has no answer either. `uncalled_yet_admissible`: a clause calls an unknown relation, but
is never entered.

## Limits of the controls

* `prologUnifyN` is `unifyN` without its occurs check and has the same bound on its depth. So it
  compares two cyclic terms only to that depth and then fails, where a Prolog with rational trees
  may succeed. The cyclic terms here are built and never compared.
* The tree's Prolog evaluator has goals and no procedures. The clauses of `p` with their cut are
  written as the goal `(!, fail ; true)`, whose left branch ends at the cut (`cut_commits`). That
  evaluator gives the answers of a goal all at once, and over other environments than the stores
  here, so the two runs are compared by the number of their answers.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

namespace ISOProlog.ClausesAsEquations.Controls

open Mettapedia.GSLT.LanguageDef.DefunctionalizedEquationBodies
open Mettapedia.GSLT.LanguageDef.CompiledContinuationAnswerProducer (Denotation)
open Mettapedia.GSLT.Examples.DefunctionalizedEquationBodies
  (Tm Tp St Op templates store unifyN unifyDepth)
open Mettapedia.GSLT.Dynamics.ContextIndexedSwitching (repeats)
open Mettapedia.GSLT.Dynamics.ObservationQualified

/-! ## The value `true` on the concrete store -/

/-- The procedures of the control programs. -/
inductive Proc where
  | app | nat | p | q | r | fail
  deriving DecidableEq, Repr

theorem walk_atom (σ : St) (s : String) : σ.walk (.atom s) = .atom s := by
  unfold St.walk
  cases σ.bindings.length <;> rfl

theorem unify_atom_self (s : String) (σ : St) :
    store.unify (.atom s) (.atom s) σ = some σ := by
  change unifyN (999 + 1) (.atom s) (.atom s) σ = some σ
  simp [unifyN, walk_atom]

/-- The atom `true` as the value of a clause, over any store on which it unifies with itself. -/
def truthOf (S : StoreAlgebra Tm St Op)
    (self : ∀ σ, S.unify (.atom "true") (.atom "true") σ = some σ) : Truth templates S where
  tmpl := Tp.atom "true"
  value := .atom "true"
  inst_tmpl _ := rfl
  support_tmpl := rfl
  unify_self := self

def truth : Truth templates store := truthOf store (unify_atom_self "true")

/-- The answers of a run, each read at the query's variables. -/
def readAt (vars : List Nat) (answers : List St) : List (List Tm) :=
  answers.map fun σ => vars.map fun v => σ.resolve (.var v)

/-! ## Inside: a finite search with three answers -/

/-- `app([], Ys, Ys).  app([X|Xs], Ys, [X|Zs]) :- app(Xs, Ys, Zs).` -/
def appProgram : ClauseProgram templates Proc :=
  [(.app, ⟨1, [.atom "[]", .slot 0, .slot 0], []⟩),
   (.app, ⟨4, [.pair (.slot 0) (.slot 1), .slot 2, .pair (.slot 0) (.slot 3)],
      [(.app, [.slot 1, .slot 2, .slot 3])]⟩)]

/-- A goal enters the clauses whose heads unify with it, in program order, and no others: with a
variable as its first argument `app` enters both, with `[]` only the first, and a procedure without
clauses enters none.  Each entry is shown by the relations its body calls. -/
theorem goal_enters_matching_clauses :
    (enter templates store appProgram (.app, [.var 0, .var 1, .var 2]) ⟨[], 3⟩).map
          (fun b => b.1.map Prod.fst) = [[], [.app]] ∧
      (enter templates store appProgram (.app, [.atom "[]", .var 0, .var 1]) ⟨[], 2⟩).map
          (fun b => b.1.map Prod.fst) = [[]] ∧
        enter templates store appProgram (.q, []) ⟨[], 2⟩ = [] :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `?- app(A, B, [a, b]).` -/
def splitInput : Input templates St Proc :=
  (fun _ => appProgram,
    ⟨2, [(.app, [.slot 0, .slot 1, .pair (.atom "a") (.pair (.atom "b") (.atom "[]"))])],
      fun i => .var i.val, ⟨[], 2⟩⟩)

/-- The three splits, in Prolog's order: `[]` and `[a, b]`; `[a]` and `[b]`; `[a, b]` and `[]`. -/
def splits : List (List Tm) :=
  [[.atom "[]", .pair (.atom "a") (.pair (.atom "b") (.atom "[]"))],
   [.pair (.atom "a") (.atom "[]"), .pair (.atom "b") (.atom "[]")],
   [.pair (.atom "a") (.pair (.atom "b") (.atom "[]")), .atom "[]"]]

theorem split_on_machine :
    readAt [0, 1] ((equationRun truth splitInput).answers 6) = splits ∧
      (equationRun truth splitInput).ended 6 :=
  ⟨by decide +kernel, List.eq_nil_of_length_eq_zero (by decide +kernel)⟩

theorem split_on_prolog :
    readAt [0, 1] ((prologRun templates store splitInput).answers 9) = splits ∧
      (prologRun templates store splitInput).ended 9 :=
  ⟨by decide +kernel, List.eq_nil_of_length_eq_zero (by decide +kernel)⟩

/-! ## Inside: a search that never answers -/

/-- `?- p.` -/
def callP : Query templates St Proc := ⟨0, [(.p, [])], fun i => .var i.val, ⟨[], 0⟩⟩

/-- `p :- p.  p.`, asked `?- p.` -/
def loopInput : Input templates St Proc :=
  (fun _ => [(.p, ⟨0, [], [(.p, [])]⟩), (.p, ⟨0, [], []⟩)], callP)

theorem loop_machine_state (n : ℕ) : ∃ frame σ rest,
    (equationStep truth loopInput.1)^[n] (equationStart truth loopInput.2) =
      ⟨⟨(), ⟨0, .tail .p [], frame, σ⟩, []⟩ :: rest, []⟩ := by
  induction n with
  | zero => exact ⟨_, _, _, rfl⟩
  | succ n ih =>
      obtain ⟨frame, σ, rest, same⟩ := ih
      rw [Function.iterate_succ_apply', same]
      exact ⟨_, _, _, rfl⟩

theorem loop_prolog_state (n : ℕ) : ∃ w σ rest,
    (prologStep templates store loopInput.1)^[n] (prologStart loopInput.2) =
      ⟨[], (w, .inr ([(.p, [])], σ)) :: rest⟩ := by
  induction n with
  | zero => exact ⟨_, _, _, rfl⟩
  | succ n ih =>
      obtain ⟨w, σ, rest, same⟩ := ih
      rw [Function.iterate_succ_apply', same]
      exact ⟨_, _, _, rfl⟩

/-- **Neither evaluator ever delivers anything or ends**, although `p` has a proof: its second
clause waits behind the first for ever. -/
theorem loop_silent (n : ℕ) :
    ((equationRun truth loopInput).answers n = [] ∧ ¬ (equationRun truth loopInput).ended n) ∧
      (prologRun templates store loopInput).answers n = [] ∧
        ¬ (prologRun templates store loopInput).ended n := by
  obtain ⟨_, _, _, machine⟩ := loop_machine_state n
  obtain ⟨_, _, _, prolog⟩ := loop_prolog_state n
  simp [equationRun, repeats_eq_iterate, machine, prologRun, prolog]

/-- So there is no place at which either delivers an answer. -/
theorem loop_no_answerAt (m : ℕ) (σ : St) :
    ¬ (equationRun truth loopInput).AnswerAt m σ ∧
      ¬ (prologRun templates store loopInput).AnswerAt m σ :=
  ⟨fun ⟨n, here⟩ => by simp [(loop_silent n).1.1] at here,
    fun ⟨n, here⟩ => by simp [(loop_silent n).2.1] at here⟩

/-! ## Inside: a search that answers without end -/

/-- `nat(z).  nat(s(X)) :- nat(X).` -/
def natProgram : ClauseProgram templates Proc :=
  [(.nat, ⟨0, [.atom "z"], []⟩),
   (.nat, ⟨1, [.pair (.atom "s") (.slot 0)], [(.nat, [.slot 0])]⟩)]

/-- `?- nat(X).` -/
def natInput : Input templates St Proc :=
  (fun _ => natProgram, ⟨1, [(.nat, [.slot 0])], fun i => .var i.val, ⟨[], 1⟩⟩)

/-- The variable `v` is unbound in `σ`, and every bound variable is older than the next fresh
one. -/
structure Unbound (σ : St) (v : Nat) : Prop where
  allocated : v < σ.next
  free : ∀ b ∈ σ.bindings, v ≠ b.1
  older : ∀ b ∈ σ.bindings, b.1 < σ.next

theorem lookup_unbound {l : List (Nat × Tm)} {v : Nat} (free : ∀ b ∈ l, v ≠ b.1) :
    List.lookup v l = none := by
  rw [List.lookup_eq_none_iff]
  intro b member
  simpa using free b member

theorem walk_unbound {σ : St} {v : Nat} (free : ∀ b ∈ σ.bindings, v ≠ b.1) :
    σ.walk (.var v) = .var v := by
  unfold St.walk
  cases σ.bindings.length <;> simp [St.walkN, lookup_unbound free]

theorem walk_pair (σ : St) (a b : Tm) : σ.walk (.pair a b) = .pair a b := by
  unfold St.walk
  cases σ.bindings.length <;> rfl

/-- The two clauses of `nat` that a call with an unbound argument enters. -/
theorem nat_activate {σ : St} {v : Nat} (unbound : Unbound σ v) :
    activate templates store (equations truth natProgram) (.nat, [.var v], σ) =
      [⟨0, fun i => .var (σ.next + i.val), (⟨σ.bindings, σ.next + 0⟩ : St).bind v (.atom "z"),
          bodyCode truth []⟩,
        ⟨1, fun i => .var (σ.next + i.val),
          (⟨σ.bindings, σ.next + 1⟩ : St).bind v (.pair (.atom "s") (.var σ.next)),
          bodyCode truth [(.nat, [.slot 0])]⟩] := by
  have free' : ∀ b ∈ σ.bindings, σ.next ≠ b.1 := fun b member => (unbound.older b member).ne'
  have zero : store.unify (.atom "z") (.var v) ⟨σ.bindings, σ.next + 0⟩ =
      some ((⟨σ.bindings, σ.next + 0⟩ : St).bind v (.atom "z")) := by
    change unifyN (999 + 1) _ _ _ = _
    simp [unifyN, walk_atom, walk_unbound (σ := ⟨σ.bindings, σ.next⟩) unbound.free, St.resolve,
      St.resolveN, Tm.subst, Tm.mentions]
  have succ : store.unify (.pair (.atom "s") (.var σ.next)) (.var v) ⟨σ.bindings, σ.next + 1⟩ =
      some ((⟨σ.bindings, σ.next + 1⟩ : St).bind v (.pair (.atom "s") (.var σ.next))) := by
    change unifyN (999 + 1) _ _ _ = _
    simp [unifyN, walk_pair, walk_unbound (σ := ⟨σ.bindings, σ.next + 1⟩) unbound.free,
      St.resolve, St.resolveN, Tm.subst, Tm.mentions, lookup_unbound free',
      unbound.allocated.ne']
  have first : unifyAll store (instArgs templates [Tp.atom "z"] (store.fresh σ 0).1) [.var v]
      (store.fresh σ 0).2 = some ((⟨σ.bindings, σ.next + 0⟩ : St).bind v (.atom "z")) := by
    change (store.unify (.atom "z") (.var v) ⟨σ.bindings, σ.next + 0⟩).bind _ = _
    rw [zero]
    rfl
  have second : unifyAll store
      (instArgs templates [Tp.pair (.atom "s") (.slot 0)] (store.fresh σ 1).1) [.var v]
      (store.fresh σ 1).2 =
      some ((⟨σ.bindings, σ.next + 1⟩ : St).bind v (.pair (.atom "s") (.var σ.next))) := by
    change (store.unify (.pair (.atom "s") (.var σ.next)) (.var v)
      ⟨σ.bindings, σ.next + 1⟩).bind _ = _
    rw [succ]
    rfl
  rw [activate_equations, show (natProgram.filter fun c => c.1 == Proc.nat) = natProgram from rfl]
  simp only [natProgram, List.filterMap_cons, List.filterMap_nil, first, second, Option.map_some]
  rfl

/-- The numeral `s(... s(z))` with `n` occurrences of `s`. -/
def numeral : ℕ → Tm
  | 0 => .atom "z"
  | n + 1 => .pair (.atom "s") (numeral n)

/-- What `n` uses of the second clause bind: the variable `0`, which is `X`, to `s(1)`, the variable
`1` to `s(2)`, and so on.  The variable `n` is what is left to find. -/
def chain : ℕ → List (Nat × Tm)
  | 0 => []
  | n + 1 => (n, .pair (.atom "s") (.var (n + 1))) :: chain n

/-- The store of the answer at place `n`: the first clause binds what is left to `z`. -/
def natAnswer (n : ℕ) : St := ⟨(n, .atom "z") :: chain n, n + 1⟩

theorem chain_older (n : ℕ) : ∀ b ∈ chain n, b.1 < n := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
      intro b member
      rcases List.mem_cons.mp member with rfl | member
      · exact Nat.lt_succ_self n
      · exact Nat.lt_succ_of_lt (ih b member)

theorem chain_length (n : ℕ) : (chain n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [chain, ih]

theorem lookup_chain {n i : ℕ} (older : i < n) :
    List.lookup i (chain n) = some (.pair (.atom "s") (.var (i + 1))) := by
  induction n with
  | zero => exact absurd older (Nat.not_lt_zero i)
  | succ n ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp older with before | rfl
      · have other : (i == n) = false := by simpa using before.ne
        simp only [chain, List.lookup_cons, other, ih before]
      · simp [chain]

/-- Read through the store of the answer at place `n`, the variable `i` is the numeral of the uses
of the second clause that came after it. -/
theorem natAnswer_resolveN (n d : ℕ) : ∀ i fuel, i + d = n → d < fuel →
    (natAnswer n).resolveN fuel (.var i) = numeral d := by
  induction d with
  | zero =>
      rintro i (_ | fuel) rfl enough
      · cases enough
      · cases fuel <;> simp [natAnswer, St.resolveN, Tm.subst, numeral]
  | succ d ih =>
      rintro i (_ | fuel) same enough
      · cases enough
      · have before : i < n := by omega
        have other : (i == n) = false := by simpa using before.ne
        have found : List.lookup i (natAnswer n).bindings =
            some (.pair (.atom "s") (.var (i + 1))) := by
          simp only [natAnswer, List.lookup_cons, other, lookup_chain before]
        have next := ih (i + 1) fuel (by omega) (by omega)
        obtain ⟨fuel, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show fuel ≠ 0 by omega)
        rw [show (natAnswer n).resolveN (fuel + 1 + 1) (.var i) =
          (natAnswer n).resolveN (fuel + 1) (.pair (.atom "s") (.var (i + 1))) by
            simp only [St.resolveN, Tm.subst, found]]
        exact congrArg (Tm.pair (.atom "s")) next

/-- **The answer at place `n` is `X = s(... s(z))`**, with `n` occurrences of `s`. -/
theorem natAnswer_reads (n : ℕ) : (natAnswer n).resolve (.var 0) = numeral n :=
  natAnswer_resolveN n n 0 _ (Nat.zero_add n) (by simp [natAnswer, chain_length])

/-- The call opens the answer at place `n` and the next call. -/
theorem nat_call {n : ℕ} {frame : Fin 1 → Tm} (here : frame 0 = .var n)
    (emitted : List (Unit × Answer Tm St)) :
    equationStep truth natInput.1
      ⟨[⟨(), ⟨1, .tail .nat [.slot 0], frame, ⟨chain n, n + 1⟩⟩, []⟩], emitted⟩ =
      ⟨[⟨(), ⟨0, bodyCode truth [], fun i => .var (n + 1 + i.val), natAnswer n⟩, []⟩,
          ⟨(), ⟨1, .tail .nat [.slot 0], fun i => .var (n + 1 + i.val), ⟨chain (n + 1), n + 2⟩⟩,
            []⟩], emitted⟩ := by
  have entered := nat_activate (σ := ⟨chain n, n + 1⟩) (v := n) ⟨Nat.lt_succ_self n,
    fun b member => (chain_older n b member).ne',
    fun b member => Nat.lt_succ_of_lt (chain_older n b member)⟩
  rw [← here] at entered
  simp only [equationStep, natInput, Mettapedia.Machines.SharedContinuation.step, compiled,
    inspectCode]
  rw [show instArgs templates [Tp.slot 0] frame = [frame 0] from rfl, entered]
  rfl

/-- After `2 * n` steps the machine has delivered the first `n` answers, and what is left is the
call of `nat` on the variable `n`. -/
theorem nat_machine_state (n : ℕ) : ∃ frame emitted,
    (equationStep truth natInput.1)^[2 * n] (equationStart truth natInput.2) =
        ⟨[⟨(), ⟨1, .tail .nat [.slot 0], frame, ⟨chain n, n + 1⟩⟩, []⟩], emitted⟩ ∧
      frame 0 = .var n ∧ emitted.map (fun a => a.2.2) = (List.range n).map natAnswer := by
  induction n with
  | zero => exact ⟨_, _, rfl, rfl, rfl⟩
  | succ n ih =>
      obtain ⟨frame, emitted, same, here, answers⟩ := ih
      rw [Nat.mul_succ, Function.iterate_succ_apply', Function.iterate_succ_apply', same,
        nat_call here]
      refine ⟨_, _, rfl, rfl, ?_⟩
      rw [List.range_succ, List.map_append, List.map_append, answers]
      rfl

/-- **The machine delivers any number of answers**: the first `n` after `2 * n` steps. -/
theorem nat_answers (n : ℕ) :
    (equationRun truth natInput).answers (2 * n) = (List.range n).map natAnswer := by
  obtain ⟨_, _, same, _, answers⟩ := nat_machine_state n
  simp only [equationRun, repeats_eq_iterate, same, answers]

theorem nat_delivers (n : ℕ) : ((equationRun truth natInput).answers (2 * n)).length = n := by
  rw [nat_answers, List.length_map, List.length_range]

/-- **The machine never ends.** -/
theorem nat_never_ends (n : ℕ) : ¬ (equationRun truth natInput).ended n := by
  simp only [equationRun, repeats_eq_iterate]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩ <;>
    obtain ⟨_, _, same, here, _⟩ := nat_machine_state k
  · simp [same]
  · simp [Function.iterate_succ_apply', same, nat_call here]

/-- **The whole infinite run**: at every place `m` the machine delivers one answer,
`natAnswer m`. -/
theorem nat_answerAt (m : ℕ) (σ : St) :
    (equationRun truth natInput).AnswerAt m σ ↔ σ = natAnswer m := by
  constructor
  · rintro ⟨n, here⟩
    have later := getElem?_of_prefix ((equationRun_lawful truth natInput).grows n n) here
    rw [← Nat.two_mul, nat_answers, List.getElem?_map] at later
    obtain ⟨m', inRange, rfl⟩ := Option.map_eq_some_iff.mp later
    rw [(List.getElem?_eq_some_iff.mp inRange).2.symm, List.getElem_range]
  · rintro rfl
    exact ⟨2 * (m + 1), by simp [nat_answers]⟩

/-- **Prolog's search delivers the same infinite sequence**, and it does not end either. -/
theorem nat_on_prolog :
    (∀ m σ, (prologRun templates store natInput).AnswerAt m σ ↔ σ = natAnswer m) ∧
      ∀ k, ¬ (prologRun templates store natInput).ended k := by
  obtain ⟨answers, ends⟩ := same_sequence_of_answers truth natInput
  exact ⟨fun m σ => (answers m σ).symm.trans (nat_answerAt m σ), fun k ended =>
    (ends.mpr ⟨k, ended⟩).elim nat_never_ends⟩

/-- After its first step, the machine started on the query is the compiled machine started on the
call `nat(X)`. -/
theorem nat_start (n : ℕ) :
    repeats (equationStep truth natInput.1) (n + 1) (equationStart truth natInput.2) =
      repeats (Mettapedia.Machines.SharedContinuation.step
        (compiled templates store (equations truth natProgram))) n
        (initial templates store (equations truth natProgram) (.nat, [.var 0], ⟨[], 1⟩)) := rfl

/-- **These equations have no denotation** in the sense of the compiled machine's own correctness
theorem, which gives each call one finite list of answers: `compiled_prefix` would bound the number
of answers.  So that theorem says nothing about this query, while the theorems here do. -/
theorem nat_no_denotation :
    IsEmpty (Denotation (sourceMachine templates store (equations truth natProgram))) := by
  refine ⟨fun denotation => ?_⟩
  have delivered (n : ℕ) := (compiled_prefix templates store (equations truth natProgram)
    denotation (.nat, [.var 0], ⟨[], 1⟩) n).length_le
  generalize (denotation.value (.nat, [.var 0], ⟨[], 1⟩)).length = bound at delivered
  have enough := delivered (2 * bound + 1)
  have count := nat_delivers (bound + 1)
  simp only [equationRun, Nat.mul_succ, nat_start, List.length_map] at count enough
  omega

/-! ## Inside: a caller that changes the program between answers -/

/-- `p(x).` for each `x`, in order. -/
def facts (names : List String) : ClauseProgram templates Proc :=
  names.map fun name => (.p, ⟨0, [.atom name], []⟩)

/-- `?- p(X), p(Y).` -/
def pairQuery : Query templates St Proc :=
  ⟨2, [(.p, [.slot 0]), (.p, [.slot 1])], fun i => .var i.val, ⟨[], 2⟩⟩

/-- The caller replaces `p(a). p(b).` by `p(a). p(c).` when it gets the first answer. -/
def changedInput : Input templates St Proc :=
  (fun answers => if answers.isEmpty then facts ["a", "b"] else facts ["a", "c"], pairQuery)

/-- What the caller gets: `(a, b)` and the answers for `X = b`, although `p(b)` is gone, because
those calls had been entered; and `(b, c)`, not `(b, b)`, because the last call of `p` is made after
the change. -/
def changedAnswers : List (List Tm) :=
  [[.atom "a", .atom "a"], [.atom "a", .atom "b"], [.atom "b", .atom "a"], [.atom "b", .atom "c"]]

theorem changed_on_machine :
    readAt [0, 1] ((equationRun truth changedInput).answers 9) = changedAnswers ∧
      (equationRun truth changedInput).ended 9 :=
  ⟨by decide +kernel, List.eq_nil_of_length_eq_zero (by decide +kernel)⟩

theorem changed_on_prolog :
    readAt [0, 1] ((prologRun templates store changedInput).answers 11) = changedAnswers ∧
      (prologRun templates store changedInput).ended 11 :=
  ⟨by decide +kernel, List.eq_nil_of_length_eq_zero (by decide +kernel)⟩

/-- Neither program alone gives these answers: the change is seen, and not from the start. -/
theorem changed_is_neither :
    readAt [0, 1] ((equationRun truth (fun _ => facts ["a", "b"], pairQuery)).answers 9) =
        [[.atom "a", .atom "a"], [.atom "a", .atom "b"], [.atom "b", .atom "a"],
          [.atom "b", .atom "b"]] ∧
      readAt [0, 1] ((equationRun truth (fun _ => facts ["a", "c"], pairQuery)).answers 9) =
        [[.atom "a", .atom "a"], [.atom "a", .atom "c"], [.atom "c", .atom "a"],
          [.atom "c", .atom "c"]] :=
  ⟨by decide +kernel, by decide +kernel⟩

/-! ## A unifier that declines a cyclic binding -/

/-- `unifyN` without its occurs check, as most Prolog systems unify: `X = f(X)` succeeds and leaves
a cyclic store. -/
def prologUnifyN : Nat → Tm → Tm → St → Option St
  | 0, _, _, _ => none
  | fuel + 1, s, t, σ =>
      match σ.walk s, σ.walk t with
      | .var m, .var n => if m = n then some σ else some (σ.bind m (.var n))
      | .var m, u => some (σ.bind m u)
      | u, .var n => some (σ.bind n u)
      | .atom a, .atom b => if a = b then some σ else none
      | .num a, .num b => if a = b then some σ else none
      | .pair a b, .pair c d => (prologUnifyN fuel a c σ).bind (prologUnifyN fuel b d)
      | _, _ => none

/-- The concrete store with that unifier, which is Prolog's `=` in these controls. -/
def prologStore : StoreAlgebra Tm St Op := { store with unify := prologUnifyN unifyDepth }

/-- `unifyN`, saying why it has no answer: the terms clash, or it declines, because the binding
would be cyclic or its depth is used up. -/
def verdictN : Nat → Tm → Tm → St → Verdict St
  | 0, _, _, _ => .declined
  | fuel + 1, s, t, σ =>
      match σ.walk s, σ.walk t with
      | .var m, .var n => if m = n then .bound σ else .bound (σ.bind m (.var n))
      | .var m, u => if (σ.resolve u).mentions m then .declined else .bound (σ.bind m u)
      | u, .var n => if (σ.resolve u).mentions n then .declined else .bound (σ.bind n u)
      | .atom a, .atom b => if a = b then .bound σ else .clash
      | .num a, .num b => if a = b then .bound σ else .clash
      | .pair a b, .pair c d =>
          match verdictN fuel a c σ with
          | .bound σ' => verdictN fuel b d σ'
          | other => other
      | _, _ => .clash

theorem verdictN_exact (fuel : Nat) (s t : Tm) (σ : St) :
    match verdictN fuel s t σ with
    | .bound σ' => prologUnifyN fuel s t σ = some σ' ∧ unifyN fuel s t σ = some σ'
    | .clash => prologUnifyN fuel s t σ = none ∧ unifyN fuel s t σ = none
    | .declined => unifyN fuel s t σ = none := by
  induction fuel generalizing s t σ with
  | zero => rfl
  | succ fuel ih =>
      cases left : σ.walk s <;> cases right : σ.walk t <;>
        simp only [verdictN, prologUnifyN, unifyN, left, right]
      case pair.pair a b c d =>
        have first := ih a c σ
        cases found : verdictN fuel a c σ with
        | bound σ' =>
            rw [found] at first
            simp only [first.1, first.2, Option.bind_some]
            exact ih b d σ'
        | clash =>
            rw [found] at first
            simp only [first.1, first.2, Option.bind_none, and_self]
        | declined =>
            rw [found] at first
            simp only [first, Option.bind_none]
      all_goals first | (split_ifs <;> simp) | simp

/-- The machine's unifier: the concrete store's own, with the reason for a failure. -/
def cautious : Cautious prologStore where
  verdict := verdictN unifyDepth
  bound_exact {a b σ σ'} found := by
    have exact := verdictN_exact unifyDepth a b σ
    rw [found] at exact
    exact exact.1
  clash_exact {a b σ} found := by
    have exact := verdictN_exact unifyDepth a b σ
    rw [found] at exact
    exact exact.1

/-- A machine that takes a declined binding for a failure has the concrete store with its occurs
check. -/
theorem cautious_algebra : cautious.algebra = store := by
  have same : cautious.algebra.unify = store.unify := by
    funext a b σ
    have exact := verdictN_exact unifyDepth a b σ
    simp only [Cautious.algebra, cautious, store]
    cases found : verdictN unifyDepth a b σ <;> rw [found] at exact
    · exact exact.2.symm
    · exact exact.2.symm
    · exact exact.symm
  exact congrArg (fun unify => ({ store with unify := unify } : StoreAlgebra Tm St Op)) same

def cautiousTruth : Truth templates cautious.algebra :=
  truthOf cautious.algebra (cautious_algebra ▸ unify_atom_self "true")

/-! ## Outside: a cyclic binding -/

/-- `p(X, f(X)).`, asked `?- p(A, A).` -/
def cyclicInput : Input templates St Proc :=
  (fun _ => [(.p, ⟨1, [.slot 0, .pair (.atom "f") (.slot 0)], []⟩)],
    ⟨1, [(.p, [.slot 0, .slot 0])], fun i => .var i.val, ⟨[], 1⟩⟩)

theorem cyclic_on_prolog :
    (prologRun templates prologStore cyclicInput).answers 3 =
        [⟨[(0, .pair (.atom "f") (.var 1)), (1, .var 0)], 2⟩] ∧
      (prologRun templates prologStore cyclicInput).ended 3 :=
  ⟨by decide +kernel, List.eq_nil_of_length_eq_zero (by decide +kernel)⟩

theorem cyclic_on_machine :
    (equationRun cautiousTruth cyclicInput).answers 1 = [] ∧
      (equationRun cautiousTruth cyclicInput).ended 1 :=
  ⟨by decide +kernel, List.eq_nil_of_length_eq_zero (by decide +kernel)⟩

/-- The input is not in the region: the machine's unifier declines the head of `p`. -/
theorem cyclic_not_decided : ¬ Decided cautious cyclicInput := fun decided =>
  absurd (show GoalDecided cautious (cyclicInput.1 []) (.p, [.var 0, .var 0]) ⟨[], 1⟩ from
    decided 0) (by decide +kernel)

/-- **Outside the region a declined binding taken for a failure loses an answer.** -/
theorem cyclic_not_admissible :
    Evaluator.equations ∉ Applicability.available
      (fun p (i : Input templates St Proc) => match p with
        | .prolog => prologRun templates prologStore i
        | .equations => equationRun cautiousTruth i)
      (prologRun templates prologStore) (asSequence St) {cyclicInput} := fun admissible =>
  (prologRun_lawful cyclicInput).not_equivalent_of_completed
    ⟨1, cyclic_on_machine.2, cyclic_on_machine.1⟩ ⟨3, cyclic_on_prolog.2, cyclic_on_prolog.1⟩
    (by simp) (admissible (Set.mem_singleton _))

/-- With the check, the machine leaves that call to Prolog's search, and the answer is there. -/
theorem cyclic_checked :
    (checkedRun cautious cautiousTruth (fun _ _ => true) cyclicInput).run.answers 3 =
        [⟨[(0, .pair (.atom "f") (.var 1)), (1, .var 0)], 2⟩] ∧
      (checkedRun cautious cautiousTruth (fun _ _ => true) cyclicInput).run.ended 3 :=
  ⟨by decide +kernel, List.eq_nil_of_length_eq_zero (by decide +kernel), by decide +kernel⟩

/-- A query in the region: the machine splits the list to the end without declining a binding. -/
theorem split_decided : Decided cautious splitInput :=
  decided_of_ended cautious cautiousTruth splitInput 6
    (List.eq_nil_of_length_eq_zero (by decide +kernel)) (by decide +kernel)

/-- `p(X, f(X), a).`, asked `?- p(A, A, b).` -/
def clashInput : Input templates St Proc :=
  (fun _ => [(.p, ⟨1, [.slot 0, .pair (.atom "f") (.slot 0), .atom "a"], []⟩)],
    ⟨1, [(.p, [.slot 0, .slot 0, .atom "b"])], fun i => .var i.val, ⟨[], 1⟩⟩)

/-- **The region is sufficient, not necessary.**  Here the machine declines a cyclic binding too,
but the last arguments clash, and both evaluators end with no answer. -/
theorem undecided_yet_admissible :
    ¬ Decided cautious clashInput ∧
      Evaluator.equations ∈ Applicability.available
        (fun p (i : Input templates St Proc) => match p with
          | .prolog => prologRun templates prologStore i
          | .equations => equationRun cautiousTruth i)
        (prologRun templates prologStore) (asSequence St) {clashInput} := by
  refine ⟨fun decided => absurd (show GoalDecided cautious (clashInput.1 [])
    (.p, [.var 0, .var 0, .atom "b"]) ⟨[], 1⟩ from decided 0) (by decide +kernel),
    fun i member => ?_⟩
  obtain rfl := Set.mem_singleton_iff.mp member
  change (asSequence St).Equivalent (equationRun cautiousTruth clashInput)
    (prologRun templates prologStore clashInput)
  exact (equationRun_lawful cautiousTruth clashInput).equivalent_of_completed
    (prologRun_lawful clashInput) (xs := [])
    ⟨1, List.eq_nil_of_length_eq_zero (by decide +kernel), by decide +kernel⟩
    ⟨1, List.eq_nil_of_length_eq_zero (by decide +kernel), by decide +kernel⟩

/-- A unifier that reports a cyclic binding as a clash is not cautious: Prolog's `=` binds it. -/
theorem cyclic_clash_not_cautious :
    ¬ ∃ C : Cautious prologStore,
      C.verdict (.var 0) (.pair (.atom "f") (.var 0)) ⟨[], 1⟩ = .clash := fun ⟨C, clash⟩ =>
  absurd (C.clash_exact clash) (by decide +kernel)

/-- A unifier that declines every question is cautious too, but no value serves for its clauses: it
declines the value itself.  So the `Truth` of the machine's own algebra, which the theorems on
cautious unifiers ask for, is a condition on that unifier. -/
theorem declining_everything_has_no_value :
    ∃ C : Cautious prologStore, IsEmpty (Truth templates C.algebra) :=
  ⟨⟨fun _ _ _ => .declined, fun found => (by cases found), fun found => (by cases found)⟩,
    ⟨fun T => by cases T.unify_self ⟨[], 0⟩⟩⟩

/-! ## Outside: an unknown procedure -/

/-- The relations that have a clause in the program in force. -/
def defined (P : List St → ClauseProgram templates Proc) (answers : List St) (rel : Proc) : Bool :=
  (P answers).any fun c => c.1 == rel

/-- A query in the region: `app` calls nothing but `app`, which has clauses. -/
theorem split_callsKnown : CallsKnown (defined splitInput.1) splitInput := by
  refine ⟨fun g member answers => ?_, fun _ e inProgram g called answers => ?_⟩
  · obtain rfl := List.mem_singleton.mp member
    rfl
  · rcases List.mem_cons.mp inProgram with rfl | inProgram
    · cases called
    · obtain rfl := List.mem_singleton.mp inProgram
      obtain rfl := List.mem_singleton.mp called
      rfl

/-- `p :- q.  p.`, asked `?- p.`; there is no clause for `q`. -/
def unknownInput : Input templates St Proc :=
  (fun _ => [(.p, ⟨0, [], [(.q, [])]⟩), (.p, ⟨0, [], []⟩)], callP)

/-- Prolog raises at the call of `q` and never answers. -/
theorem unknown_on_prolog (n : ℕ) :
    (strictRun templates store (defined unknownInput.1) unknownInput).run.answers n = [] ∧
      (strictRun templates store (defined unknownInput.1) unknownInput).raised (n + 2) =
        some .q := by
  have raised : ∀ m, (strictStep templates store (defined unknownInput.1) unknownInput.1)^[m + 2]
      ⟨prologStart unknownInput.2, none⟩ = ⟨⟨[], []⟩, some .q⟩ := fun m => by
    rw [Function.iterate_add_apply]
    exact Function.iterate_fixed (x := (⟨⟨[], []⟩, some .q⟩ : StrictState Tm St Proc)) rfl m
  refine ⟨?_, congrArg StrictState.raised (raised n)⟩
  match n with
  | 0 => rfl
  | 1 => rfl
  | n + 2 => exact congrArg (fun c => c.search.found.map Prod.snd) (raised n)

/-- The machine fails there and goes on to the second clause, which answers. -/
theorem unknown_on_machine :
    (equationRun truth unknownInput).answers 3 = [⟨[], 0⟩] ∧
      (equationRun truth unknownInput).ended 3 :=
  ⟨by decide +kernel, List.eq_nil_of_length_eq_zero (by decide +kernel)⟩

theorem unknown_not_callsKnown : ¬ CallsKnown (defined unknownInput.1) unknownInput := fun region =>
  absurd (region.2 [] _ (List.mem_cons_self ..) _ (List.mem_singleton_self _) []) (by decide)

/-- **An unknown procedure is outside the region**: where Prolog raises, the machine fails. -/
theorem unknown_not_admissible :
    Evaluator.equations ∉ Applicability.available
      (fun p (i : Input templates St Proc) => match p with
        | .prolog => strictRun templates store (defined unknownInput.1) i
        | .equations => ⟨equationRun truth i, fun _ => none⟩)
      (strictRun templates store (defined unknownInput.1)) (asSequenceOrError St Proc)
      {unknownInput} := fun admissible => by
  have quiet := (equations_equivalent_iff_no_error truth _ unknownInput).mp
    (admissible (Set.mem_singleton _)) 2
  rw [(unknown_on_prolog 0).2] at quiet
  cases quiet

/-- With the check, the machine leaves the call of `q` to Prolog's search, and the caller gets the
error. -/
theorem unknown_checked :
    (checkedRun cautious cautiousTruth (defined unknownInput.1) unknownInput).run.answers 2 = [] ∧
      (checkedRun cautious cautiousTruth (defined unknownInput.1) unknownInput).raised 2 =
        some .q :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- Once `q` is declared, its call fails in Prolog too, and the same input is in the region. -/
theorem unknown_declared : CallsKnown (fun _ _ => true) unknownInput :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

/-- `r :- q.  p.`, asked `?- p.` -/
def uncalledInput : Input templates St Proc :=
  (fun _ => [(.r, ⟨0, [], [(.q, [])]⟩), (.p, ⟨0, [], []⟩)], callP)

/-- **This region too is sufficient, not necessary**: a clause that calls an unknown procedure does
no harm while the clause itself is never entered. -/
theorem uncalled_yet_admissible :
    ¬ CallsKnown (defined uncalledInput.1) uncalledInput ∧
      Evaluator.equations ∈ Applicability.available
        (fun p (i : Input templates St Proc) => match p with
          | .prolog => strictRun templates store (defined uncalledInput.1) i
          | .equations => ⟨equationRun truth i, fun _ => none⟩)
        (strictRun templates store (defined uncalledInput.1)) (asSequenceOrError St Proc)
        {uncalledInput} := by
  refine ⟨fun region => absurd
    (region.2 [] _ (List.mem_cons_self ..) _ (List.mem_singleton_self _) []) (by decide),
    fun i member => ?_⟩
  obtain rfl := Set.mem_singleton_iff.mp member
  refine (equations_equivalent_iff_no_error truth _ uncalledInput).mpr fun n => ?_
  match n with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n + 3 =>
      have ended : (strictStep templates store (defined uncalledInput.1) uncalledInput.1)^[n + 3]
          ⟨prologStart uncalledInput.2, none⟩ = ⟨⟨[([0, 0], ⟨[], 0⟩)], []⟩, none⟩ := by
        rw [Function.iterate_add_apply]
        exact Function.iterate_fixed
          (x := (⟨⟨[([0, 0], ⟨[], 0⟩)], []⟩, none⟩ : StrictState Tm St Proc)) rfl n
      exact congrArg StrictState.raised ended

/-! ## A query that the check never hands over, and two that it does -/

/-- The machine that checks its calls splits the list without ever handing over. -/
theorem split_never_hands_over (n : ℕ) :
    ∃ s, (checkedStep cautious cautiousTruth (defined splitInput.1) splitInput.1)^[n]
      (.inl (equationStart cautiousTruth splitInput.2)) = .inl s :=
  (never_hands_over_iff cautious cautiousTruth (defined splitInput.1) splitInput).mpr
    ⟨split_decided, callsKnown_no_error _ _ split_callsKnown⟩ n

/-- The cyclic binding and the unknown procedure it does leave to Prolog's search. -/
theorem cyclic_and_unknown_hand_over :
    (¬ ∀ n, ∃ s, (checkedStep cautious cautiousTruth (fun _ _ => true) cyclicInput.1)^[n]
        (.inl (equationStart cautiousTruth cyclicInput.2)) = .inl s) ∧
      ¬ ∀ n, ∃ s, (checkedStep cautious cautiousTruth (defined unknownInput.1) unknownInput.1)^[n]
        (.inl (equationStart cautiousTruth unknownInput.2)) = .inl s :=
  ⟨fun stays => cyclic_not_decided
      ((never_hands_over_iff cautious cautiousTruth (fun _ _ => true) cyclicInput).mp stays).1,
    fun stays => absurd (((never_hands_over_iff cautious cautiousTruth (defined unknownInput.1)
      unknownInput).mp stays).2 2) (by decide +kernel)⟩

/-! ## Outside: a cut -/

open Mettapedia.Languages.Prolog (PrologGoal PrologEval PrologEvalResult EvalOracle PEnv)

/-- The clause bodies that a goal of `true`, `fail`, `!`, `,` and `;` stands for, **with `!` read as
`true`**: one for each way through its disjunctions.  `fail` is a call of a procedure without
clauses.  Other goals are not read, and get no body. -/
def bodiesWithoutCut : PrologGoal → List (List (Proc × List (Tp 0)))
  | .succeed | .cut => [[]]
  | .fail => [[(.fail, [])]]
  | .conj g h => (bodiesWithoutCut g).flatMap fun b => (bodiesWithoutCut h).map (b ++ ·)
  | .disj g h => bodiesWithoutCut g ++ bodiesWithoutCut h
  | _ => []

/-- The same run, its answers only counted. -/
def counted {α : Type} (r : Run α) : Run Unit := ⟨fun n => (r.answers n).map fun _ => (), r.ended⟩

theorem counted_lawful {α : Type} {r : Run α} (lawful : r.Lawful) : (counted r).Lawful :=
  ⟨fun n d => (lawful.grows n d).map _, fun n d ended =>
    ⟨(lawful.stays n d ended).1, congrArg (List.map _) (lawful.stays n d ended).2⟩⟩

/-- `?- p.` over the clauses `p :- b.` for these bodies `b`, run as equations. -/
def runWithoutCut (goal : PrologGoal) : Run Unit :=
  counted (equationRun truth
    (fun _ => (bodiesWithoutCut goal).map fun body => (.p, ⟨0, [], body⟩), callP))

open Classical in
/-- The run of a goal in the tree's evaluator, its answers counted.  That evaluator gives all the
answers of an evaluation at once; a goal without one delivers nothing and does not end. -/
noncomputable def runWithCut (oracle : EvalOracle) (env : PEnv) (goal : PrologGoal) : Run Unit where
  answers _ :=
    if evaluated : ∃ r, PrologEval oracle goal env r then
      evaluated.choose.answers.map fun _ => ()
    else []
  ended _ := ∃ r, PrologEval oracle goal env r

theorem runWithCut_lawful (oracle : EvalOracle) (env : PEnv) (goal : PrologGoal) :
    (runWithCut oracle env goal).Lawful :=
  ⟨fun _ _ => List.prefix_refl _, fun _ _ ended => ⟨ended, rfl⟩⟩

/-- A goal that has an evaluation, and all of whose evaluations have `n` answers, ends with `n`. -/
theorem runWithCut_completed {oracle : EvalOracle} {env : PEnv} {goal : PrologGoal} {n : ℕ}
    (evaluated : ∃ r, PrologEval oracle goal env r)
    (all : ∀ r, PrologEval oracle goal env r → r.answers.length = n) :
    (asSequence Unit).read (.completed (List.replicate n ())) (runWithCut oracle env goal) := by
  refine ⟨0, evaluated, ?_⟩
  simp only [runWithCut, dite_eq_left evaluated, List.map_const', all _ evaluated.choose_spec]

/-- `p :- !, fail.  p.`, as the tree's evaluator writes the clauses of `p`: a disjunction, whose
left branch ends at the cut. -/
def cutGoal : PrologGoal := .disj (.conj .cut .fail) .succeed

/-- `p :- true, fail.  p.` -/
def noCutGoal : PrologGoal := .disj (.conj .succeed .fail) .succeed

/-- Without the cut the two procedures are one, `p :- fail.  p.` -/
theorem same_without_cut :
    bodiesWithoutCut cutGoal = [[(.fail, [])], []] ∧
      bodiesWithoutCut noCutGoal = [[(.fail, [])], []] := ⟨rfl, rfl⟩

theorem withoutCut_completed (goal : PrologGoal)
    (same : bodiesWithoutCut goal = [[(.fail, [])], []]) :
    (asSequence Unit).read (.completed [()]) (runWithoutCut goal) := by
  rw [runWithoutCut, same]
  exact ⟨3, List.eq_nil_of_length_eq_zero (by decide +kernel), by decide +kernel⟩

/-- **A cut is outside the region**: Prolog has no answer, by `cut_changes_answers`, and the clauses
read without their cut answer once. -/
theorem cut_not_admissible (oracle : EvalOracle) (env : PEnv) :
    Evaluator.equations ∉ Applicability.available
      (fun p goal => match p with
        | .prolog => runWithCut oracle env goal
        | .equations => runWithoutCut goal)
      (runWithCut oracle env) (asSequence Unit) {cutGoal} := fun admissible => by
  have evaluated : PrologEval oracle cutGoal env (.normal []) :=
    cut_commits oracle .fail .succeed env [] (.fail_eval env)
  have none : ∀ r, PrologEval oracle cutGoal env r → r.answers.length = 0 := fun r eval =>
    List.length_eq_zero_iff.mpr ((ISOProlog.Controls.cut_changes_answers oracle env).1 r eval)
  exact (runWithCut_lawful oracle env cutGoal).not_equivalent_of_completed
    (withoutCut_completed cutGoal same_without_cut.1) (runWithCut_completed ⟨_, evaluated⟩ none)
    (by simp) (admissible (Set.mem_singleton _))

theorem succeed_fail_result {oracle : EvalOracle} {env : PEnv} {r : PrologEvalResult}
    (h : PrologEval oracle (.conj .succeed .fail) env r) : r = .normal [] := by
  cases h with
  | conj_normal _ _ _ _ pairs _ _ each =>
      have empty : ∀ p ∈ pairs, p.2 = [] := fun p member =>
        PrologEvalResult.normal.inj (ISOProlog.Controls.fail_result (each p member))
      rw [List.flatMap_eq_nil_iff.mpr empty]
  | conj_g2_cut _ _ _ _ _ _ _ _ _ _ _ cut => cases ISOProlog.Controls.fail_result cut
  | conj_g1_cut _ _ _ _ _ first _ _ => cases first
  | conj_g1_cut_g2_cut _ _ _ _ _ _ _ _ first _ _ _ => cases first

/-- The same clauses where nothing is cut: both evaluators answer once. -/
theorem noCut_admissible (oracle : EvalOracle) (env : PEnv) :
    Evaluator.equations ∈ Applicability.available
      (fun p goal => match p with
        | .prolog => runWithCut oracle env goal
        | .equations => runWithoutCut goal)
      (runWithCut oracle env) (asSequence Unit) {noCutGoal} := by
  intro goal member
  obtain rfl := Set.mem_singleton_iff.mp member
  have once : ∀ r, PrologEval oracle noCutGoal env r → r.answers.length = 1 := by
    intro r eval
    cases eval with
    | disj_g1_cut _ _ _ _ first => cases succeed_fail_result first
    | disj_normal _ _ _ _ _ first second =>
        cases succeed_fail_result first
        cases second
        rfl
    | disj_g2_cut _ _ _ _ _ _ second => cases second
  change (asSequence Unit).Equivalent (runWithoutCut noCutGoal) (runWithCut oracle env noCutGoal)
  exact Run.Lawful.equivalent_of_completed (counted_lawful (equationRun_lawful truth _))
    (runWithCut_lawful oracle env noCutGoal) (withoutCut_completed noCutGoal same_without_cut.2)
    (runWithCut_completed ⟨_, (ISOProlog.Controls.cut_changes_answers oracle env).2⟩ once)

/-! ## The law: the value unifies with itself -/

/-- The concrete store, except that two occurrences of the atom `true` do not unify. -/
def refusing : StoreAlgebra Tm St Op :=
  { store with
    unify := fun a b σ =>
      if a = .atom "true" ∧ b = .atom "true" then none else unifyN unifyDepth a b σ }

/-- Over this store the atom `true` is no value for clauses. -/
theorem true_no_value : ¬ ∃ T : Truth templates refusing, T.value = .atom "true" := by
  rintro ⟨T, value⟩
  have self := T.unify_self ⟨[], 0⟩
  rw [value] at self
  exact absurd self (by decide +kernel)

/-- The run of the same equations over this store: `equations` reads the value of a `Truth`, not
its laws, so the code is that of `truth`. -/
def refusingRun (i : Input templates St Proc) : Run St where
  answers n := (repeats (Mettapedia.Machines.SharedContinuation.step
    (compiled templates refusing (equations truth (i.1 [])))) n
      (equationStart truth i.2)).emitted.map fun a => a.2.2
  ended n := (repeats (Mettapedia.Machines.SharedContinuation.step
    (compiled templates refusing (equations truth (i.1 [])))) n
      (equationStart truth i.2)).frontier = []

/-- `p :- q, r.  q.  r.`, asked `?- p.` -/
def twoGoals : Input templates St Proc :=
  (fun _ => [(.p, ⟨0, [], [(.q, []), (.r, [])]⟩), (.q, ⟨0, [], []⟩), (.r, ⟨0, [], []⟩)], callP)

/-- `p :- q.  q.`, asked `?- p.` -/
def oneGoal : Input templates St Proc :=
  (fun _ => [(.p, ⟨0, [], [(.q, [])]⟩), (.q, ⟨0, [], []⟩)], callP)

/-- `p :- q, r.` as an equation: call `q`, wait for the value `true`, and call `r` last, whose value
is then that of `p`.  A fact returns `true`. -/
theorem two_goals_as_equations :
    equations truth (twoGoals.1 []) =
      [(.p, ⟨0, [], .letCall (Tp.atom "true") .q [] (.tail .r [])⟩),
        (.q, ⟨0, [], .ret (Tp.atom "true")⟩), (.r, ⟨0, [], .ret (Tp.atom "true")⟩)] := rfl

/-- **The law `unify_self` is needed.**  Over a store on which the value does not unify with itself,
the machine loses the answer of `p :- q, r.`: the value `true` that `q` returns does not pass the
frame that waits for it.  Prolog's search, which never unifies the value, has the answer. -/
theorem unify_self_needed :
    ((refusingRun twoGoals).answers 4 = [] ∧ (refusingRun twoGoals).ended 4) ∧
      (prologRun templates refusing twoGoals).answers 5 = [⟨[], 0⟩] ∧
        (prologRun templates refusing twoGoals).ended 5 :=
  ⟨⟨by decide +kernel, List.eq_nil_of_length_eq_zero (by decide +kernel)⟩,
    by decide +kernel, List.eq_nil_of_length_eq_zero (by decide +kernel)⟩

/-- The law is used only where a value is returned to a frame: a body of one goal is a last call,
and its answer is delivered even here. -/
theorem last_call_needs_no_law :
    (refusingRun oneGoal).answers 3 = [⟨[], 0⟩] ∧ (refusingRun oneGoal).ended 3 :=
  ⟨by decide +kernel, List.eq_nil_of_length_eq_zero (by decide +kernel)⟩

/-- Over the lawful store the same clauses answer on the machine. -/
theorem two_goals_answer :
    (equationRun truth twoGoals).answers 5 = [⟨[], 0⟩] ∧ (equationRun truth twoGoals).ended 5 :=
  ⟨by decide +kernel, List.eq_nil_of_length_eq_zero (by decide +kernel)⟩

/-! ## The steps, and the invariant of the machine's states -/

/-- The five steps of the machine on `p :- q, r.  q.  r.`, each counted in steps of Prolog's search:
the calls of `p` and `q`, the return of `true` to the frame of `p`, the call of `r`, and the
delivery of the answer. -/
theorem steps_of_two_goals :
    ((List.range 5).map fun n => searchSteps
      (repeats (equationStep truth twoGoals.1) n (equationStart truth twoGoals.2))) =
        [1, 1, 0, 1, 2] := by
  decide +kernel

/-- A state in which a fact returns `true` to two frames that have no goal left, as it would if the
only goal of a body were not a last call. -/
def withoutLastCalls : EquationState templates Proc Op St :=
  let waiting : ReturnFrame templates Proc Op :=
    ⟨0, Tp.atom "true", .ret (Tp.atom "true"), fun i => i.elim0⟩
  ⟨[⟨(), ⟨0, .ret (Tp.atom "true"), fun i => i.elim0, ⟨[], 0⟩⟩, [waiting, waiting]⟩], []⟩

/-- It is no state of the machine on translated clauses, whose frames each have a goal left. -/
theorem withoutLastCalls_not_translated : ¬ Translated truth withoutLastCalls :=
  fun translated => by
    obtain ⟨_, _, rest, left⟩ :=
      (translated _ (List.mem_singleton.mpr rfl)).2 _ (List.mem_cons_self ..)
    cases rest <;> cases left

/-- From it the machine returns twice in a row, which it never does on translated clauses
(`searchSteps_after_return`); the bound of `prolog_answers_are_delivered` rests on that. -/
theorem withoutLastCalls_returns_twice :
    searchSteps withoutLastCalls = 0 ∧
      searchSteps (equationStep truth (fun _ => []) withoutLastCalls) = 0 := by
  decide +kernel

/-! ## Handing over, and what a caller observes -/

/-- After the first call of `?- p(X), p(Y).` the goal `p(Y)` waits in the return frame of each
branch, and the state handed to Prolog's search has it. -/
theorem handed_over_midway :
    view (handOver (repeats (equationStep truth changedInput.1) 1
      (equationStart truth changedInput.2))) =
        ([], [.inr ([(.p, [.var 1])], ⟨[(0, .atom "a")], 2⟩),
          .inr ([(.p, [.var 1])], ⟨[(0, .atom "b")], 2⟩)]) := rfl

/-- The code of those branches alone has no goal left: without the return frames, Prolog's search
would take each for an answer. -/
theorem frames_hold_the_goals :
    (repeats (equationStep truth changedInput.1) 1
      (equationStart truth changedInput.2)).frontier.map
        (fun t => codeGoals t.control.frame t.control.code) = [[], []] := by
  decide +kernel

/-- The run that has delivered these answers and ended from its first state on. -/
def atOnce (answers : List St) : Run St := ⟨fun _ => answers, fun _ => True⟩

theorem atOnce_lawful (answers : List St) : (atOnce answers).Lawful :=
  ⟨fun _ _ => List.prefix_refl _, fun _ _ ended => ⟨ended, rfl⟩⟩

theorem atOnce_equivalent_iff (answers answers' : List St) :
    (asSequence St).Equivalent (atOnce answers) (atOnce answers') ↔ answers = answers' :=
  ⟨fun same => (atOnce_lawful answers').completed_unique
      ((iff_of_eq (same (.completed answers))).mp ⟨0, trivial, rfl⟩) ⟨0, trivial, rfl⟩,
    fun same _ => by rw [same]⟩

/-- A caller tells apart runs with the same answers in another order, and with an answer given
twice. -/
theorem order_and_multiplicity_are_observed {a b : St} (different : a ≠ b) :
    ¬ (asSequence St).Equivalent (atOnce [a, b]) (atOnce [b, a]) ∧
      ¬ (asSequence St).Equivalent (atOnce [a]) (atOnce [a, a]) := by
  simp [atOnce_equivalent_iff, different]

/-- Two runs with the same answers, of which only one ends, are not the same to a caller. -/
theorem termination_is_observed (answers : List St) :
    ¬ (asSequence St).Equivalent ⟨fun _ => answers, fun _ => True⟩
      ⟨fun _ => answers, fun _ => False⟩ := fun same => by
  obtain ⟨_, ended, _⟩ := (iff_of_eq (same (.completed answers))).mp ⟨0, trivial, rfl⟩
  exact ended

/-- Two runs that deliver the same answers at different steps are the same to a caller: it has no
clock. -/
theorem steps_are_not_observed (answer : St) :
    (asSequence St).Equivalent ⟨fun n => if n = 0 then [] else [answer], fun n => n ≠ 0⟩
      ⟨fun n => if n ≤ 7 then [] else [answer], fun n => 7 < n⟩ := by
  refine asSequence_equivalent (fun n => ?_) (fun n => ?_)
  · rcases Nat.eq_zero_or_pos n with rfl | pos
    · exact ⟨0, by simp⟩
    · exact ⟨8, by simp [pos.ne']⟩
  · rcases Nat.lt_or_ge 7 n with late | early
    · exact ⟨1, by simp [late, Nat.not_le.mpr late]⟩
    · exact ⟨0, by simp [early, Nat.not_lt.mpr early]⟩

/-- A run that takes an answer back is not lawful. -/
theorem taking_back_not_lawful (answer : St) :
    ¬ (⟨fun n => if n = 0 then [answer] else [], fun _ => False⟩ : Run St).Lawful :=
  fun lawful => by simpa using lawful.grows 0 1

#print axioms split_on_machine
#print axioms split_on_prolog
#print axioms nat_answerAt
#print axioms natAnswer_reads
#print axioms nat_delivers
#print axioms nat_never_ends
#print axioms nat_on_prolog
#print axioms nat_no_denotation
#print axioms loop_silent
#print axioms loop_no_answerAt
#print axioms changed_on_machine
#print axioms changed_on_prolog
#print axioms changed_is_neither
#print axioms cyclic_on_prolog
#print axioms cyclic_on_machine
#print axioms cyclic_not_decided
#print axioms cyclic_not_admissible
#print axioms cyclic_checked
#print axioms unknown_on_prolog
#print axioms unknown_on_machine
#print axioms unknown_not_callsKnown
#print axioms unknown_not_admissible
#print axioms unknown_checked
#print axioms split_never_hands_over
#print axioms cyclic_and_unknown_hand_over
#print axioms cut_not_admissible
#print axioms noCut_admissible
#print axioms unify_self_needed
#print axioms last_call_needs_no_law
#print axioms undecided_yet_admissible
#print axioms uncalled_yet_admissible
#print axioms goal_enters_matching_clauses
#print axioms split_decided
#print axioms split_callsKnown
#print axioms cyclic_clash_not_cautious
#print axioms declining_everything_has_no_value
#print axioms unknown_declared
#print axioms true_no_value
#print axioms two_goals_as_equations
#print axioms two_goals_answer
#print axioms steps_of_two_goals
#print axioms withoutLastCalls_not_translated
#print axioms withoutLastCalls_returns_twice
#print axioms handed_over_midway
#print axioms frames_hold_the_goals
#print axioms order_and_multiplicity_are_observed
#print axioms termination_is_observed
#print axioms steps_are_not_observed
#print axioms taking_back_not_lawful

end ISOProlog.ClausesAsEquations.Controls

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies
